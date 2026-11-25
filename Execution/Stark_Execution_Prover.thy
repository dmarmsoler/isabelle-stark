(*  Title:      Stark_Execution_Prover.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Prover
  imports Stark_Execution_Merkle
begin

text \<open>The protocol's pure parity filter keeps its executable list equation.
  This avoids enumerating an unbounded set of natural-number indices.\<close>
lemma execution_nths_pred_code [code]:
  "nths_pred xs P = map fst (filter (\<lambda>p. P (snd p)) (zip xs [0..<length xs]))"
  unfolding nths_pred_def nths_def by simp

context prover
begin

primrec e_fri_commit ::
  "('f,'f) protocol_program \<Rightarrow> nat \<Rightarrow> 'f poly list \<Rightarrow> 'f list list \<Rightarrow>
    'f list list \<Rightarrow> 'f tree list \<Rightarrow>
    ('f,'f poly list \<times> 'f list list \<times> 'f list list \<times> 'f tree list) protocol_program"
where
  "e_fri_commit challenge 0 ps ds ls ms = EReturn (ps,ds,ls,ms)"
| "e_fri_commit challenge (Suc n) ps ds ls ms = do {
    e_send concat (value (last ms));
    b \<leftarrow> challenge;
    let (next_poly,next_domain,next_layer) = next_fri_layer (last ps) (last ds) b;
    m \<leftarrow> e_create next_layer;
    e_fri_commit challenge n (ps @ [next_poly]) (ds @ [next_domain])
      (ls @ [next_layer]) (ms @ [m])
  }"

lemma run_ro_fri_commit [simp]:
  "run_ro (e_fri_commit challenge n ps ds ls ms) =
    fri_commit_with (run_ro challenge) n ps ds ls ms"
  by (induction n arbitrary: ps ds ls ms)
     (simp_all add: send_def[abs_def] create_def split_def Let_def)

definition e_decommit_fri
  where "e_decommit_fri fs = map (\<lambda>(l,m) idx. do {
    let len = length l;
    let idx' = idx mod len;
    let sidx = (idx' + len div 2) mod len;
    e_send concat (l ! idx');
    e_mfold2 (e_send concat) (get_authentication_path len idx' m);
    e_send concat (l ! sidx);
    e_mfold2 (e_send concat) (get_authentication_path len sidx m);
    EReturn idx'
  }) fs"

definition e_decommit_query
  where "e_decommit_query idx f_merkle = map (\<lambda>i. do {
    e_send concat (f_eval ! i);
    e_mfold2 (e_send concat) (get_authentication_path (length f_eval) i f_merkle)
  }) (powers_scaled idx)"

lemma run_ro_decommit_fri:
  "map (\<lambda>p x. run_ro (p x)) (e_decommit_fri fs) = decommit_on_fri_layers fs"
  by (simp add: e_decommit_fri_def decommit_on_fri_layers_def
      send_def[abs_def] comp_def split_def Let_def)

lemma run_ro_decommit_query:
  "map (\<lambda>p. run_ro p) (e_decommit_query idx m) = decommit_on_query idx m"
  by (simp add: e_decommit_query_def decommit_on_query_def send_def[abs_def] comp_def)

definition prover_program :: "('f,unit list) protocol_program"
  where "prover_program = do {
    f_merkle \<leftarrow> e_create f_eval;
    e_send concat (value f_merkle);
    let f_nrounds = ceil_log clength;
    (f_ps,f_ds,f_ls,f_ms) \<leftarrow>
      e_fri_commit e_trace_challenge f_nrounds [f] [eval_domain] [f_eval] [f_merkle];
    e_send concat (hd (last f_ls));
    as \<leftarrow> e_mmap (replicate (length spec) (do {
      a \<leftarrow> e_alpha_challenge;
      e_send concat a;
      EReturn a
    }));
    let cp' = cp as f_powers;
    e_send concat (of_nat (degree cp'));
    cp_merkle \<leftarrow> e_create (cp_eval as);
    let nrounds = ceil_log (degree cp' + 1);
    (ps,ds,ls,ms) \<leftarrow>
      e_fri_commit e_composition_challenge nrounds [cp'] [eval_domain] [cp_eval as] [cp_merkle];
    e_send concat (hd (last ls));
    e_ntimes (do {
      idx \<leftarrow> e_query_challenge;
      let idx' = index (to_nat idx);
      e_mmap (e_decommit_query idx' f_merkle);
      e_mfold idx' (e_decommit_fri (butlast (zip f_ls f_ms)));
      e_mfold idx' (e_decommit_fri (butlast (zip ls ms)));
      EReturn ()
    }) rounds
  }"

theorem run_ro_prover_program:
  "run_ro prover_program = prover_monad"
  by (simp add: prover_program_def prover_monad_def
      run_ro_decommit_query run_ro_decommit_fri
      send_def[abs_def] create_def trace_fri_commit_def composition_fri_commit_def
      comp_def Let_def split_def)

corollary fixed_hash_prover_program:
  "map_pmf erase_result
      ((run_fixed hash_fn prover_program) (with_cache fmempty s)) =
    return_pmf (run_det hash_fn prover_program s)"
  by (rule fixed_hash_empty_cache)

end

end
