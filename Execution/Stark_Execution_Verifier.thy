(*  Title:      Stark_Execution_Verifier.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Verifier
  imports Stark_Execution_Prover
begin

context verifier
begin

lemma execution_maxDegree_code:
"maxDegree = foldl (\<lambda>x (_,rs,d). max x (d * (clength - 1) - length rs)) 0 spec"
proof -
  let ?deg = "\<lambda>(_, rs, d). d * (clength - 1) - length rs"
  have Max_insert_max:
    "finite A \<Longrightarrow> Max (insert (max x y) A) = Max (insert x (insert y A))"
    for A :: "nat set" and x y
    by (cases "A = {}") (auto)
  have deg_set: "{d * (clength - 1) - length rs | a rs d. (a,rs,d) \<in> set spec} =
      ?deg ` set spec"
    by force
  have aux: "foldl (\<lambda>x s. max x (?deg s)) n spec = Max (insert n (?deg ` set spec))"
    for n
  proof (induction spec arbitrary: n)
    case Nil
    then show ?case by simp
  next
    case (Cons s spec)
    then show ?case
      by (simp add: Max_insert_max)
  qed
  from aux[of 0] show ?thesis
    unfolding maxDegree_def using deg_set by (simp add: degrees_def split_beta')
qed

definition e_receive_fri
  where "e_receive_fri challenge = do {
    r \<leftarrow> e_read concat;
    b \<leftarrow> challenge;
    EReturn (b,r)
  }"

lemma run_ro_receive_fri [simp]:
  "run_ro (e_receive_fri challenge) = receive_fri_commits_with (run_ro challenge)"
  by (simp add: e_receive_fri_def receive_fri_commits_with_def read_def)

definition e_check_query
  where "e_check_query fr idx = map (\<lambda>i. do {
    qh \<leftarrow> e_read concat;
    let len = scale * clength;
    qh_path \<leftarrow> e_ntimes (e_read concat) (floor_log len);
    ap \<leftarrow> e_check_path len i qh qh_path;
    e_assert (ap = fr);
    EReturn qh
  }) (powers_scaled idx)"

definition e_receive_queries
  where "e_receive_queries fl = map (\<lambda>(b,f) (i,x,len,pow). do {
    xp \<leftarrow> e_read concat;
    xp' \<leftarrow> e_ntimes (e_read concat) (floor_log len);
    xn \<leftarrow> e_read concat;
    xn' \<leftarrow> e_ntimes (e_read concat) (floor_log len);
    e_assert (xp = x);
    ap \<leftarrow> e_check_path len i xp xp';
    e_assert (ap = f);
    let sidx = (i + len div 2) mod len;
    ap \<leftarrow> e_check_path len sidx xn xn';
    e_assert (ap = f);
    let gp = (xp + xn) div 2;
    let hp = (xp - xn) div (2 * ((h^i) * shift)^pow);
    let x = gp + b * hp;
    EReturn (i mod (len div 2), x, len div 2, pow+pow)
  }) fl"

lemma run_ro_check_query:
  "map (\<lambda>p. run_ro p) (e_check_query fr idx) = check_decommit_on_query fr idx"
  by (simp add: e_check_query_def check_decommit_on_query_def
      read_def check_authentication_path_def comp_def Let_def)

lemma run_ro_receive_queries:
  "map (\<lambda>p x. run_ro (p x)) (e_receive_queries fl) = receive_query_commits fl"
  by (simp add: e_receive_queries_def receive_query_commits_def
      read_def check_authentication_path_def comp_def Let_def split_def)

definition verifier_program :: "('f,unit list) protocol_program"
  where "verifier_program = do {
    fr \<leftarrow> e_read concat;
    f_fl \<leftarrow> e_ntimes (e_receive_fri e_trace_challenge) (ceil_log clength);
    f_final \<leftarrow> e_read concat;
    as \<leftarrow> e_mmap (replicate (length spec) (do {
      a0 \<leftarrow> e_alpha_challenge;
      a1 \<leftarrow> e_read concat;
      e_assert (a0 = a1);
      EReturn a1
    }));
    dg \<leftarrow> e_read concat;
    e_assert (to_nat dg \<le> maxDegree);
    fl \<leftarrow> e_ntimes (e_receive_fri e_composition_challenge) (ceil_log (to_nat dg + 1));
    final \<leftarrow> e_read concat;
    e_ntimes (do {
      idx \<leftarrow> e_query_challenge;
      let idx' = index (to_nat idx);
      fv \<leftarrow> e_mmap (e_check_query fr idx');
      (f_i,f_x,f_len,f_pow) \<leftarrow>
        e_mfold (idx',hd fv,clength * scale,1) (e_receive_queries f_fl);
      e_assert (f_x = f_final);
      (i,x,len,pow) \<leftarrow>
        e_mfold (idx',cp_eval as fv (h^idx' * shift),clength * scale,1) (e_receive_queries fl);
      e_assert (x = final)
    }) rounds
  }"

theorem run_ro_verifier_program:
  "run_ro verifier_program = verify_monad"
  by (simp add: verifier_program_def verify_monad_def
      run_ro_check_query run_ro_receive_queries read_def
      receive_trace_fri_commits_def receive_composition_fri_commits_def
      comp_def Let_def split_def)

corollary fixed_hash_verifier_program:
  "map_pmf erase_result
      ((run_fixed hash_fn verifier_program) (with_cache fmempty s)) =
    return_pmf (run_det hash_fn verifier_program s)"
  by (rule fixed_hash_empty_cache)

end

end
