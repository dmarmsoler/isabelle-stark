(*  Title:      Staged_Security_Experiment_RO_Checked.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Checked
  imports
  "Stark.Soundness_Oracle_Verifier" "Stark.Security_Experiment" "Stark.Staged_Security_Experiment_Core"
  "Stark.Soundness_FRI_Weighted_Staged_Logging"
begin

context soundness
begin

definition ro_receive_fri_commits_with
  :: "('f, 'f protocol_channel) state_monad \<Rightarrow>
      ('f \<times> 'f, 'f protocol_channel) state_monad"
  where
    "ro_receive_fri_commits_with receive_challenge =
      do {
        r \<leftarrow> protocol_absorb_read;
        b \<leftarrow> receive_challenge;
        return (b, r)
      }"

definition ro_receive_trace_fri_commits
  :: "('f \<times> 'f, 'f protocol_channel) state_monad"
  where
    "ro_receive_trace_fri_commits =
      ro_receive_fri_commits_with receive_trace_fri_challenge"

definition ro_receive_composition_fri_commits
  :: "('f \<times> 'f, 'f protocol_channel) state_monad"
  where
    "ro_receive_composition_fri_commits =
      ro_receive_fri_commits_with receive_composition_fri_challenge"

definition ro_query_decommitment_step
  :: "'f \<Rightarrow> nat \<Rightarrow> ('f, 'f protocol_channel) state_monad"
  where
    "ro_query_decommitment_step fr i = (do {
      qh \<leftarrow> protocol_absorb_read;
      let len = scale * clength;
      qh_path \<leftarrow> ntimes protocol_absorb_read (floor_log len);
      ap \<leftarrow> check_authentication_path len i qh qh_path;
      assert (ap = fr);
      return qh
    })"

definition ro_check_decommit_on_query
  :: "'f \<Rightarrow> nat \<Rightarrow> ('f, 'f protocol_channel) state_monad list"
  where
    "ro_check_decommit_on_query fr idx =
      map (ro_query_decommitment_step fr) (powers_scaled idx)"

definition ro_fri_layer_opening_step
  :: "'f \<times> 'f \<Rightarrow> nat \<times> 'f \<times> nat \<times> nat \<Rightarrow>
      (nat \<times> 'f \<times> nat \<times> nat, 'f protocol_channel) state_monad"
  where
    "ro_fri_layer_opening_step bf st =
      (case bf of (b, f) \<Rightarrow> case st of (i, x, len, pw) \<Rightarrow> do {
        xp \<leftarrow> protocol_absorb_read;
        xp_path \<leftarrow> ntimes protocol_absorb_read (floor_log len);
        xn \<leftarrow> protocol_absorb_read;
        xn_path \<leftarrow> ntimes protocol_absorb_read (floor_log len);
        fri_layer_opening_finish b f i x len pw xp xp_path xn xn_path
      })"

definition ro_receive_query_commits
  where
    "ro_receive_query_commits fl = map ro_fri_layer_opening_step fl"

definition ro_alpha_round
  :: "('f, 'f protocol_channel) state_monad"
  where
    "ro_alpha_round = (do {
      a0 \<leftarrow> receive_alpha_challenge;
      let a0' = a0;
      a1 \<leftarrow> protocol_absorb_read;
      let a1' = a1;
      assert (a0' = a1');
      return a1'
    })"

definition ro_verifier_query_round_program
  :: "'f \<Rightarrow> ('f \<times> 'f) list \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> ('f \<times> 'f) list \<Rightarrow> 'f \<Rightarrow>
      (unit, 'f protocol_channel) state_monad"
  where
    "ro_verifier_query_round_program fr f_fl f_final as fl final = (do {
      idx \<leftarrow> receive_query_index_challenge;
      let idx' = index (to_nat idx);
      fv \<leftarrow> mmap (ro_check_decommit_on_query fr idx');

      (f_i, f_x, f_len, f_pow) \<leftarrow>
        mfold (idx', hd fv, clength * scale, 1)
          (ro_receive_query_commits f_fl);
      assert (f_x = f_final);

      (i, x, len, pow) \<leftarrow>
        mfold (idx', cp_eval as fv (h ^ idx' * shift), clength * scale, 1)
          (ro_receive_query_commits fl);

      assert (x = final)
    })"

definition ro_verify_monad
  :: "(unit list, 'f protocol_channel) state_monad"
  where
    "ro_verify_monad = (do {
      fr \<leftarrow> protocol_absorb_read;
      f_fl \<leftarrow> ntimes ro_receive_trace_fri_commits (ceil_log clength);
      f_final \<leftarrow> protocol_absorb_read;
      as \<leftarrow> mmap (replicate (length spec) ro_alpha_round);
      dg \<leftarrow> protocol_absorb_read;
      assert (to_nat dg \<le> maxDegree);
      fl \<leftarrow> ntimes ro_receive_composition_fri_commits
        (ceil_log (to_nat dg + 1));
      final \<leftarrow> protocol_absorb_read;
      ntimes (ro_verifier_query_round_program fr f_fl f_final as fl final)
        rounds
    })"

definition ro_verifier_fri_layer_hash_budget :: nat
  where
    "ro_verifier_fri_layer_hash_budget =
      2 * verifier_fri_layer_hash_budget"

definition ro_verifier_query_decommit_hash_budget :: nat
  where
    "ro_verifier_query_decommit_hash_budget =
      2 * verifier_query_decommit_hash_budget"

definition ro_verifier_query_round_hash_budget :: nat
  where
    "ro_verifier_query_round_hash_budget =
      1 + ro_verifier_query_decommit_hash_budget +
        (ceil_log clength + ceil_log (maxDegree + 1)) *
          ro_verifier_fri_layer_hash_budget"

definition ro_verifier_header_hash_budget :: nat
  where
    "ro_verifier_header_hash_budget =
      4 + 2 * verifier_header_hash_budget"

definition ro_verifier_hash_query_budget :: nat
  where
    "ro_verifier_hash_query_budget =
      ro_verifier_header_hash_budget +
        rounds * ro_verifier_query_round_hash_budget"

lemma ntimes_outcome_length:
  assumes "Some (xs, t) \<in> set_pmf ((ntimes m n) s)"
  shows "length xs = n"
  using assms
proof (induction n arbitrary: s xs t)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain x s1 ys where
    head: "Some (x, s1) \<in> set_pmf (m s)"
    and tail: "Some (ys, t) \<in> set_pmf ((ntimes m n) s1)"
    and xs_eq: "xs = x # ys"
    by (auto elim!: set_pmf_bindE)
  have "length ys = n"
    by (rule Suc.IH[OF tail])
  then show ?case
    unfolding xs_eq by simp
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Verifier_Logging"\<close>

context soundness
begin

text \<open>Canonical logging costs for verifier primitives. Numerical budget views reuse these certificates.\<close>

lemmas lc_program_modify_preserves_hash_map = lc_program_modify

lemma lc_program_mmap:
  fixes ms :: "('x, 'f protocol_channel) state_monad list"
  assumes ms: "\<And>m. m \<in> set ms \<Longrightarrow> lc_program n m"
  shows "lc_program (length ms * n) (mmap ms)"
  using ms
proof (induction ms)
  case Nil
  then show ?case by (simp add: lc_program_return)
next
  case (Cons m ms)
  have tail: "lc_program (length ms * n) (mmap ms)"
    using Cons.IH Cons.prems by simp
  have "lc_program (n + (length ms * n + 0)) (mmap (m # ms))"
    by (simp only: mmap.simps; rule lc_program_bind)
       (use Cons.prems in simp, rule lc_program_bind[OF tail lc_program_return])
  then show ?case by simp
qed

lemma lc_program_ntimes:
  fixes m :: "('x, 'f protocol_channel) state_monad"
  assumes m: "lc_program n m"
  shows "lc_program (k * n) (ntimes m k)"
  using lc_program_mmap[where ms="replicate k m" and n=n] m
  by (simp add: ntimes_mmap_replicate)

lemma lc_program_protocol_absorb_read:
  "lc_program 1
    (protocol_absorb_read :: ('f, 'f, unit) protocol_c_monad)"
proof -
  have "lc_program (0 + (0 + (1 + (0 + 0)))) protocol_absorb_read"
    unfolding protocol_absorb_read_def
    by (rule lc_program_bind[OF lc_program_get],
        rule lc_program_bind[OF lc_program_assert],
        rule lc_program_bind[OF lc_program_hash],
        rule lc_program_bind)
       (rule lc_program_modify_preserves_hash_map, simp, rule lc_program_return)
  then show ?thesis by simp
qed

lemma lc_program_protocol_check_authentication_path_raw:
  fixes leaf :: "'f protocol_hash_input"
  shows "lc_program (Suc (length path))
    (protocol_merkle.check_authentication_path len i leaf path ::
      ('f, 'f protocol_channel) state_monad)"
proof (induction path arbitrary: len i)
  case Nil
  then show ?case using lc_program_hash[where k=leaf] by simp
next
  case (Cons a path)
  have "lc_program (Suc (length path) + 1)
      (protocol_merkle.check_authentication_path len i leaf (a # path))"
    by (cases "i < len div 2";
        simp only: protocol_merkle.check_authentication_path.simps if_True if_False;
        rule lc_program_bind[OF Cons.IH lc_program_hash])
  then show ?case by simp
qed

lemma lc_program_check_authentication_path:
  "lc_program (Suc (length path))
    (check_authentication_path len i v path)"
  unfolding check_authentication_path_def protocol_check_authentication_path_def
  by (rule lc_program_protocol_check_authentication_path_raw)

lemma lc_program_ntimes_protocol_absorb_read_bind:
  fixes k :: "'f list \<Rightarrow> ('y, 'f protocol_channel) state_monad"
  assumes k: "\<And>xs. length xs = n \<Longrightarrow> lc_program b (k xs)"
  shows "lc_program (n + b)
    ((ntimes protocol_absorb_read n :: ('f list, 'f protocol_channel) state_monad) \<bind> k)"
proof -
  have reads:
    "lc_program (n * 1)
      (ntimes protocol_absorb_read n ::
        ('f list, 'f protocol_channel) state_monad)"
    by (rule lc_program_ntimes)
      (rule lc_program_protocol_absorb_read)
  have "lc_program (n * 1 + b)
      ((ntimes protocol_absorb_read n ::
        ('f list, 'f protocol_channel) state_monad) \<bind> k)"
  proof (rule lc_program_bind_on_outcomes[OF reads])
    fix s xs t
    assume out:
      "Some (xs, t) \<in>
        set_pmf ((ntimes protocol_absorb_read n ::
            ('f list, 'f protocol_channel) state_monad) s)"
    show "lc_program b (k xs)"
      by (rule k) (rule ntimes_outcome_length[OF out])
  qed
  then show ?thesis by simp
qed

lemma lc_program_check_authentication_path_assert_return:
  fixes path :: "'f list"
    and v root :: "'f"
    and r :: "'r"
  shows
  "lc_program (Suc (length path))
    (((check_authentication_path len i v path ::
        ('f, 'f protocol_channel) state_monad) \<bind>
      (\<lambda>ap. assert (ap = root) \<bind> (\<lambda>_. return r))))"
  by (rule lc_program_bind[where r=0, simplified,
        OF lc_program_check_authentication_path],
      rule lc_program_bind[OF lc_program_assert lc_program_return, simplified])

lemma lc_program_check_authentication_path_assert_bind:
  fixes path :: "'f list"
    and v root :: "'f"
    and k :: "unit \<Rightarrow> ('r, 'f protocol_channel) state_monad"
  assumes k: "\<And>u. lc_program n (k u)"
  shows
  "lc_program (Suc (length path) + n)
    (((check_authentication_path len i v path ::
        ('f, 'f protocol_channel) state_monad) \<bind>
      (\<lambda>ap. assert (ap = root) \<bind> k)))"
  by (rule lc_program_bind[OF lc_program_check_authentication_path],
      rule lc_program_bind[where q=0, simplified, OF lc_program_assert k])

lemma lc_program_fri_layer_opening_finish:
  assumes xp_path_len: "length xp_path = floor_log len"
    and xn_path_len: "length xn_path = floor_log len"
  shows
    "lc_program (Suc (floor_log len) + Suc (floor_log len))
      (fri_layer_opening_finish b f i x len pw xp xp_path xn xn_path)"
proof -
  have "lc_program (Suc (length xp_path) + Suc (length xn_path))
    (fri_layer_opening_finish b f i x len pw xp xp_path xn xn_path)"
    unfolding fri_layer_opening_finish_def Let_def
    by (rule lc_program_bind[where q=0, simplified, OF lc_program_assert],
        rule lc_program_check_authentication_path_assert_bind,
        rule lc_program_check_authentication_path_assert_return)
  then show ?thesis using xp_path_len xn_path_len by simp
qed

lemma lc_program_ro_query_decommitment_step:
  "lc_program (2 * Suc (floor_log (scale * clength)))
    (ro_query_decommitment_step fr i)"
proof -
  let ?L = "floor_log (scale * clength)"
  have tail: "lc_program (Suc ?L)
    (check_authentication_path (scale * clength) i qh path \<bind>
      (\<lambda>ap. assert (ap = fr) \<bind> (\<lambda>_. return qh)))"
    if path_len: "length path = ?L" for qh path
    by (subst path_len[symmetric])
      (rule lc_program_check_authentication_path_assert_return)
  have whole: "lc_program (1 + (?L + Suc ?L)) (ro_query_decommitment_step fr i)"
    unfolding ro_query_decommitment_step_def Let_def
    by (rule lc_program_bind[OF lc_program_protocol_absorb_read],
        rule lc_program_ntimes_protocol_absorb_read_bind,
        rule tail)
  have cost: "1 + (?L + Suc ?L) = 2 * Suc ?L" by simp
  show ?thesis using whole unfolding cost .
qed

lemma lc_program_ro_check_decommit_on_query:
  "lc_program ro_verifier_query_decommit_hash_budget
    (mmap (ro_check_decommit_on_query fr idx))"
proof -
  have "lc_program
      (length (map (ro_query_decommitment_step fr) (powers_scaled idx)) *
        (2 * Suc (floor_log (scale * clength)))) (mmap (ro_check_decommit_on_query fr idx))"
    unfolding ro_check_decommit_on_query_def
    by (rule lc_program_mmap) (auto intro: lc_program_ro_query_decommitment_step[simplified])
  then show ?thesis unfolding ro_verifier_query_decommit_hash_budget_def
    verifier_query_decommit_hash_budget_def powers_scaled_def by (simp add: algebra_simps)
qed

lemma lc_program_ro_fri_layer_opening_step:
  assumes len_le: "floor_log len \<le> L"
  shows "lc_program (2 * (Suc L + Suc L))
    (ro_fri_layer_opening_step (b, f) (i, x, len, pw))"
proof -
  let ?l = "floor_log len"
  let ?cost = "1 + (?l + (1 + (?l + (Suc ?l + Suc ?l))))"
  have whole: "lc_program ?cost (ro_fri_layer_opening_step (b, f) (i, x, len, pw))"
    unfolding ro_fri_layer_opening_step_def
    by (simp only: split_conv,
        rule lc_program_bind[OF lc_program_protocol_absorb_read],
        rule lc_program_ntimes_protocol_absorb_read_bind,
        rule lc_program_bind[OF lc_program_protocol_absorb_read],
        rule lc_program_ntimes_protocol_absorb_read_bind,
        rule lc_program_fri_layer_opening_finish; assumption)
  have cost: "?cost \<le> 2 * (Suc L + Suc L)"
    using len_le by simp
  show ?thesis by (rule lc_program_mono[OF cost whole])
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Checked"\<close>

context soundness
begin

lemma ro_fri_layer_opening_step_outcome_len:
  assumes out:
    "Some (z, t) \<in>
      set_pmf ((ro_fri_layer_opening_step (b, f) (i, x, len, pw)) s)"
  shows "case z of (j, y, len', pw') \<Rightarrow> len' = len div 2"
  using out
  unfolding ro_fri_layer_opening_step_def fri_layer_opening_finish_def
  by (auto elim!: set_pmf_bindE split: prod.splits)

lemma ro_fri_layer_opening_step_preserves_floor_log_bound:
  assumes len_bound: "floor_log len \<le> L"
    and out:
      "Some (z, t) \<in>
        set_pmf ((ro_fri_layer_opening_step (b, f) (i, x, len, pw)) s)"
  shows "case z of (j, y, len', pw') \<Rightarrow> floor_log len' \<le> L"
proof -
  have len_eq: "case z of (j, y, len', pw') \<Rightarrow> len' = len div 2"
    by (rule ro_fri_layer_opening_step_outcome_len[OF out])
  have next_bound: "floor_log (len div 2) \<le> L"
    using floor_log_div2_le_self[of len] len_bound by linarith
  show ?thesis
    using len_eq next_bound by (cases z) auto
qed


end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Verifier_Budgets"\<close>

context soundness
begin

lemma ro_receive_query_commits_eq_fri_layer_opening_steps:
  "ro_receive_query_commits fl = map ro_fri_layer_opening_step fl"
  unfolding ro_receive_query_commits_def by simp

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_Weighted_Verifier_Logging"\<close>

context soundness
begin

text \<open>Supported layer invariants and exact query-round costs compose into the whole-verifier certificate.\<close>

lemma lc_program_ro_fri_layer_opening_steps_mfold_state:
  fixes st :: "nat \<times> 'f \<times> nat \<times> nat"
  assumes init:
    "case st of (i, x, len, pw) \<Rightarrow> floor_log len \<le> L"
  shows
    "lc_program
      (length fl * (2 * (Suc L + Suc L)))
      (mfold st (map ro_fri_layer_opening_step fl) ::
        (nat \<times> 'f \<times> nat \<times> nat, 'f protocol_channel) state_monad)"
  using init
proof (induction fl arbitrary: st)
  case Nil
  then show ?case
    by (simp add: lc_program_return)
next
  case (Cons bf fl)
  obtain i x len pw where st_eq: "st = (i, x, len, pw)"
    by (cases st)
  obtain b f where bf_eq: "bf = (b, f)"
    by (cases bf)
  let ?B = "2 * (Suc L + Suc L)"
  have len_le: "floor_log len \<le> L"
    using Cons.prems unfolding st_eq by simp
  have head:
    "lc_program ?B
      (ro_fri_layer_opening_step bf st ::
        (nat \<times> 'f \<times> nat \<times> nat, 'f protocol_channel) state_monad)"
    unfolding bf_eq st_eq
    by (rule lc_program_ro_fri_layer_opening_step[OF len_le])
  have tail:
    "lc_program (length fl * ?B)
      (mfold z (map ro_fri_layer_opening_step fl) ::
        (nat \<times> 'f \<times> nat \<times> nat, 'f protocol_channel) state_monad)"
    if out:
      "Some (z, t) \<in>
        set_pmf ((ro_fri_layer_opening_step bf st) s)"
    for z and s :: "'f protocol_channel"
      and t :: "'f protocol_channel"
  proof -
    have z_inv:
      "case z of (i, x, len, pw) \<Rightarrow> floor_log len \<le> L"
      unfolding bf_eq st_eq
      by (rule ro_fri_layer_opening_step_preserves_floor_log_bound[OF len_le out[unfolded bf_eq st_eq]])
    show ?thesis
      by (rule Cons.IH[OF z_inv])
  qed
  have "lc_program (?B + length fl * ?B)
      ((ro_fri_layer_opening_step bf st ::
        (nat \<times> 'f \<times> nat \<times> nat, 'f protocol_channel) state_monad) \<bind>
        (\<lambda>z. mfold z (map ro_fri_layer_opening_step fl)))"
    by (rule lc_program_bind_on_outcomes[OF head]) (rule tail)
  then show ?case
    by (simp add: add.assoc add.commute add.left_commute)
qed

lemma lc_program_ro_receive_query_commits_mfold:
  assumes init: "floor_log len \<le> L"
  shows
    "lc_program
      (length fl * (2 * (Suc L + Suc L)))
      (mfold (i, x, len, pw) (ro_receive_query_commits fl))"
  unfolding ro_receive_query_commits_eq_fri_layer_opening_steps
proof -
  have st_inv:
    "case (i, x, len, pw) of
      (i, x, len, pw) \<Rightarrow> floor_log len \<le> L"
    using init by simp
  show "lc_program (length fl * (2 * (Suc L + Suc L)))
    (mfold (i, x, len, pw) (map ro_fri_layer_opening_step fl) ::
      (nat \<times> 'f \<times> nat \<times> nat, 'f protocol_channel) state_monad)"
    by (rule lc_program_ro_fri_layer_opening_steps_mfold_state
        [OF st_inv])
qed

lemma lc_program_ro_verifier_query_round_program_exact:
  "lc_program
    (1 + ro_verifier_query_decommit_hash_budget +
      (length f_fl + length fl) * ro_verifier_fri_layer_hash_budget)
    (ro_verifier_query_round_program fr f_fl f_final as fl final)"
proof -
  let ?B = "ro_verifier_fri_layer_hash_budget"
  have layers:
    "lc_program (length fs * ?B)
      (mfold (i, v, clength * scale, 1) (ro_receive_query_commits fs))"
    for fs i v
    unfolding ro_verifier_fri_layer_hash_budget_def
      verifier_fri_layer_hash_budget_def
    by (rule lc_program_ro_receive_query_commits_mfold) simp
  have "lc_program
    (1 + (ro_verifier_query_decommit_hash_budget +
      (length f_fl * ?B + (0 + (length fl * ?B + 0)))))
    (ro_verifier_query_round_program fr f_fl f_final as fl final)"
    unfolding ro_verifier_query_round_program_def Let_def
    by (rule lc_program_bind[OF lc_program_receive_query_index_challenge],
        rule lc_program_bind[OF lc_program_ro_check_decommit_on_query],
        rule lc_program_bind[OF layers],
        clarify,
        rule lc_program_bind[OF lc_program_assert],
        rule lc_program_bind[OF layers])
       (simp add: lc_program_assert split: prod.splits)
  then show ?thesis by (simp add: algebra_simps)
qed

lemma lc_program_ro_verifier_query_round_program:
  assumes trace_len: "length f_fl \<le> ceil_log clength"
    and comp_len: "length fl \<le> ceil_log (maxDegree + 1)"
  shows "lc_program ro_verifier_query_round_hash_budget
    (ro_verifier_query_round_program fr f_fl f_final as fl final)"
proof -
  let ?exact = "1 + ro_verifier_query_decommit_hash_budget +
    (length f_fl + length fl) * ro_verifier_fri_layer_hash_budget"
  have exact:
    "lc_program ?exact
      (ro_verifier_query_round_program fr f_fl f_final as fl final)"
    by (rule lc_program_ro_verifier_query_round_program_exact)
  have len_le:
    "length f_fl + length fl \<le> ceil_log clength + ceil_log (maxDegree + 1)"
    using trace_len comp_len by simp
  have le: "?exact \<le> ro_verifier_query_round_hash_budget"
    unfolding ro_verifier_query_round_hash_budget_def
    using mult_right_mono[OF len_le, of ro_verifier_fri_layer_hash_budget]
    by simp
  show ?thesis
    by (rule lc_program_mono[OF le exact])
qed

lemma lc_program_ro_receive_fri_commits_with:
  assumes challenge: "lc_program q receive_challenge"
  shows "lc_program (1 + q)
    (ro_receive_fri_commits_with receive_challenge)"
proof -
  have cont:
    "\<And>r. lc_program (q + 0)
      (receive_challenge \<bind> (\<lambda>b. return (b, r)))"
    by (rule lc_program_bind)
      (rule challenge, rule lc_program_return)
  have budget:
    "lc_program (1 + (q + 0))
      (ro_receive_fri_commits_with receive_challenge)"
    unfolding ro_receive_fri_commits_with_def
    by (rule lc_program_bind)
      (rule lc_program_protocol_absorb_read, rule cont)
  then show ?thesis by simp
qed

lemma lc_program_ro_receive_trace_fri_commits:
  "lc_program (1 + 1) ro_receive_trace_fri_commits"
  using lc_program_ro_receive_fri_commits_with
    [OF lc_program_receive_trace_fri_challenge]
  unfolding ro_receive_trace_fri_commits_def by simp

lemma lc_program_ro_receive_composition_fri_commits:
  "lc_program (1 + 1) ro_receive_composition_fri_commits"
  using lc_program_ro_receive_fri_commits_with
    [OF lc_program_receive_composition_fri_challenge]
  unfolding ro_receive_composition_fri_commits_def by simp

lemma lc_program_ro_alpha_round:
  "lc_program (1 + 1) ro_alpha_round"
proof -
  have "lc_program (1 + (1 + (0 + 0))) ro_alpha_round"
    unfolding ro_alpha_round_def Let_def
    by (rule lc_program_bind[OF lc_program_receive_alpha_challenge],
        rule lc_program_bind[OF lc_program_protocol_absorb_read],
        rule lc_program_bind[OF lc_program_assert lc_program_return])
  then show ?thesis by simp
qed

lemma lc_program_ntimes_ro_receive_trace_fri_commits_bound:
  assumes "n \<le> N"
  shows "lc_program (N * (1 + 1))
    (ntimes ro_receive_trace_fri_commits n)"
proof -
  have exact: "lc_program (n * (1 + 1))
    (ntimes ro_receive_trace_fri_commits n)"
    by (rule lc_program_ntimes)
      (rule lc_program_ro_receive_trace_fri_commits)
  have le: "n * (1 + 1) \<le> N * (1 + 1)"
    using assms by (simp add: mult_right_mono)
  show ?thesis by (rule lc_program_mono[OF le exact])
qed

lemma lc_program_ntimes_ro_receive_composition_fri_commits_bound:
  assumes "n \<le> N"
  shows "lc_program (N * (1 + 1))
    (ntimes ro_receive_composition_fri_commits n)"
proof -
  have exact: "lc_program (n * (1 + 1))
    (ntimes ro_receive_composition_fri_commits n)"
    by (rule lc_program_ntimes)
      (rule lc_program_ro_receive_composition_fri_commits)
  have le: "n * (1 + 1) \<le> N * (1 + 1)"
    using assms by (simp add: mult_right_mono)
  show ?thesis by (rule lc_program_mono[OF le exact])
qed

lemma lc_program_ro_verify_monad:
  "lc_program ro_verifier_hash_query_budget ro_verify_monad"
proof -
  let ?T = "ceil_log clength * (1 + 1)"
  let ?A = "length spec * (1 + 1)"
  let ?C = "ceil_log (maxDegree + 1) * (1 + 1)"
  let ?Q = "rounds * ro_verifier_query_round_hash_budget"
  let ?K = "\<lambda>fr f_fl f_final as dg.
    ntimes ro_receive_composition_fri_commits (ceil_log (to_nat dg + 1)) \<bind> (\<lambda>fl.
      protocol_absorb_read \<bind> (\<lambda>final.
        ntimes (ro_verifier_query_round_program fr f_fl f_final as fl final) rounds))"
  have alphas: "lc_program ?A (mmap (replicate (length spec) ro_alpha_round))"
    using lc_program_mmap[where ms="replicate (length spec) ro_alpha_round" and n="1 + 1"]
      lc_program_ro_alpha_round by simp
  have queries: "lc_program (1 + ?Q) (protocol_absorb_read \<bind> (\<lambda>final.
      ntimes (ro_verifier_query_round_program fr f_fl f_final as fl final) rounds))"
    if trace_len: "length f_fl \<le> ceil_log clength"
      and comp_len: "length fl \<le> ceil_log (maxDegree + 1)" for fr f_fl f_final as fl
    by (rule lc_program_bind[OF lc_program_protocol_absorb_read], rule lc_program_ntimes,
        rule lc_program_ro_verifier_query_round_program[OF trace_len comp_len])
  have composition: "lc_program (?C + (1 + ?Q)) (?K fr f_fl f_final as dg)"
    if trace_len: "length f_fl \<le> ceil_log clength" and degree: "to_nat dg \<le> maxDegree"
    for fr f_fl f_final as dg
    apply (rule lc_program_bind_on_outcomes)
    subgoal by (rule lc_program_ntimes_ro_receive_composition_fri_commits_bound)
      (rule ceil_log_to_nat_degree_bound[OF degree])
    subgoal premises out for s fl t
      by (rule queries[OF trace_len])
         (use ntimes_outcome_length[OF out] ceil_log_to_nat_degree_bound[OF degree] in simp)
    done
  have guarded: "lc_program (0 + (?C + (1 + ?Q)))
      (assert (to_nat dg \<le> maxDegree) \<bind> (\<lambda>_. ?K fr f_fl f_final as dg))"
    if trace_len: "length f_fl \<le> ceil_log clength" for fr f_fl f_final as dg
    apply (rule lc_program_bind_on_outcomes[OF lc_program_assert])
    subgoal premises out for s u t
      by (rule composition[OF trace_len])
         (use out in \<open>auto simp: assert_def throw_no_outcome split: if_splits\<close>)
    done
  let ?budget = "1 + (?T + (1 + (?A + (1 + (0 + (?C + (1 + ?Q)))))))"
  have whole: "lc_program ?budget ro_verify_monad"
    unfolding ro_verify_monad_def
    apply (rule lc_program_bind[OF lc_program_protocol_absorb_read], rule lc_program_bind_on_outcomes)
    subgoal by (rule lc_program_ntimes_ro_receive_trace_fri_commits_bound) simp
    subgoal premises out for fr s f_fl t
      by (rule lc_program_bind[OF lc_program_protocol_absorb_read], rule lc_program_bind[OF alphas],
          rule lc_program_bind[OF lc_program_protocol_absorb_read], rule guarded)
         (use ntimes_outcome_length[OF out] in simp)
    done
  have cost: "?budget = ro_verifier_hash_query_budget"
    unfolding ro_verifier_hash_query_budget_def
      ro_verifier_header_hash_budget_def verifier_header_hash_budget_def
    by presburger
  show ?thesis using whole unfolding cost .
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Checked"\<close>

context soundness
begin

definition ro_absorb_checked_staged_security_experiment
  :: "'f staged_adversary \<Rightarrow>
      (unit list, 'f protocol_channel) state_monad"
  where
    "ro_absorb_checked_staged_security_experiment A =
      ro_checked_staged_transcript_program A \<bind> (\<lambda>data.
        get \<bind> (\<lambda>s.
          put
            (verifier_state_from_adversary s
              (staged_proof_transcript data)) \<bind>
            (\<lambda>_. ro_verify_monad)))"

definition ro_absorb_checked_staged_security_experiment_with_data_state
  :: "'f staged_adversary \<Rightarrow>
      (('f staged_proof_data \<times> 'f protocol_channel) \<times> unit list,
        'f protocol_channel) state_monad"
  where
    "ro_absorb_checked_staged_security_experiment_with_data_state A =
      ro_checked_staged_transcript_program A \<bind> (\<lambda>data.
        get \<bind> (\<lambda>s.
          put
            (verifier_state_from_adversary s
              (staged_proof_transcript data)) \<bind>
            (\<lambda>_.
              ro_verify_monad \<bind>
                (\<lambda>result. return ((data, s), result)))))"

lemma ro_absorb_checked_staged_security_experiment_with_data_state_projection:
  "ro_absorb_checked_staged_security_experiment_with_data_state A \<bind>
    (\<lambda>x. return (snd x)) =
    ro_absorb_checked_staged_security_experiment A"
  unfolding ro_absorb_checked_staged_security_experiment_with_data_state_def
    ro_absorb_checked_staged_security_experiment_def
  by (simp add: sm_bind_assoc split: prod.splits)

lemma wp_ro_security_with_saved_state_event:
  "wp_event (ro_absorb_checked_staged_security_experiment_with_data_state A)
      (outcome_state_event b E) s =
    wp_event (ro_absorb_checked_staged_security_experiment A) (outcome_state_event b E) s"
  by (rule sym, rule wp_event_state_projection[OF
    ro_absorb_checked_staged_security_experiment_with_data_state_projection])

definition ro_absorb_checked_staged_adversary_acceptance_probability
  :: "'f staged_adversary \<Rightarrow> real"
  where
    "ro_absorb_checked_staged_adversary_acceptance_probability A =
      wp_event (ro_absorb_checked_staged_security_experiment A)
        (\<lambda>out. \<not> Option.is_none out) adversary_initial_state"

lemma hash_target_program_verifier_state_transfer:
  "hash_target_program B 0 (verifier_state_transfer tr)"
  by (rule hash_map_preserving_imp_hash_target_program_zero)
    (rule hash_map_preserving_verifier_state_transfer)

definition ro_checked_verifier_state_transfer_with_saved
  :: "'f list \<Rightarrow> ('f protocol_channel, 'f protocol_channel) state_monad"
  where
    "ro_checked_verifier_state_transfer_with_saved tr =
      get \<bind> (\<lambda>s.
        put (verifier_state_from_adversary s tr) \<bind>
        (\<lambda>_. return s))"

lemma hash_map_preserving_ro_checked_verifier_state_transfer_with_saved:
  "hash_map_preserving
    (ro_checked_verifier_state_transfer_with_saved tr)"
  unfolding hash_map_preserving_def
    ro_checked_verifier_state_transfer_with_saved_def
  by (auto elim!: set_pmf_bindE)

lemma hash_target_program_ro_checked_verifier_state_transfer_with_saved:
  "hash_target_program B 0
    (ro_checked_verifier_state_transfer_with_saved tr)"
  by (rule hash_map_preserving_imp_hash_target_program_zero)
    (rule hash_map_preserving_ro_checked_verifier_state_transfer_with_saved)

end

end
