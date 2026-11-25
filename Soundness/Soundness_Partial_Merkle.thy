(*  Title:      Soundness_Partial_Merkle.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_Partial_Merkle
  imports
  "Stark.Soundness_Execution_Query" "Stark.Soundness_Core_Events" "Deterministic_Evidence.Lookup_Path_Collision"
  "Stark.SPMF_Cached_Oracle" "Oracle_Accounting.Merkle_Collision_Reduction"
begin

hide_type (open) Monomorphic_Monad.prob
hide_const (open) result results Resumption.result Monomorphic_Monad.result prefix
setup \<open>Native_Probability_Visibility.restore\<close>


setup \<open>Sign.root_path #> Sign.add_path "Soundness_Oracle_Budgets"\<close>

context soundness
begin

lemma protocol_check_authentication_path_native:
  "exec_gpv fs_native_oracle
    (merkle_path_gpv id
      (\<lambda>(len,i) child sibling.
        if i<len div 2 then MerkleNode child sibling else MerkleNode sibling child)
      (\<lambda>(len,i). (len div 2, if i<len div 2 then i else i-len div 2))
      (len,i) leaf path) s =
    (protocol_merkle.check_authentication_path len i leaf path ::
      ('f,('f,'a) protocol_channel_scheme) state_monad) s"
  by (induction path arbitrary: len i s)
     (auto simp: exec_gpv_bind fs_native_oracle_eq_hash Prob_Monad.sm_bind_def
       split_def protocol_merkle.check_authentication_path.simps split: if_splits)

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_Partial_Merkle"\<close>


record 'f authenticated_opening =
  opening_root :: 'f
  opening_length :: nat
  opening_index :: nat
  opening_value :: 'f
  opening_path :: "'f list"

fun merkle_path_bound
  :: "'f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
where
  "merkle_path_bound rt len idx v [] s \<longleftrightarrow>
    fmlookup (HashMap s) (MerkleLeaf v) = Some rt"
| "merkle_path_bound rt len idx v (sibling # path) s \<longleftrightarrow>
    (if idx < len div 2 then
      (\<exists>child.
        merkle_path_bound child (len div 2) idx v path s \<and>
        fmlookup (HashMap s) (MerkleNode child sibling) = Some rt)
    else
      (\<exists>child.
        merkle_path_bound child (len div 2) (idx - len div 2)
          v path s \<and>
        fmlookup (HashMap s) (MerkleNode sibling child) = Some rt))"

lemma merkle_path_lookup_certificate_iff:
  "lookup_path_certificate MerkleLeaf
    (\<lambda>(len,idx) child sibling.
      if idx<len div 2 then MerkleNode child sibling else MerkleNode sibling child)
    (\<lambda>(len,idx). (len div 2, if idx<len div 2 then idx else idx-len div 2))
    (HashMap s) rt (len,idx) v path \<longleftrightarrow> merkle_path_bound rt len idx v path s"
  by (induction path arbitrary: rt len idx) (auto split: if_splits)

definition authenticated_opening_collision where
  "authenticated_opening_collision s opn opn' =
    lookup_path_collision MerkleLeaf
      (\<lambda>(len,idx) child sibling.
        if idx<len div 2 then MerkleNode child sibling else MerkleNode sibling child)
      (\<lambda>(len,idx). (len div 2, if idx<len div 2 then idx else idx-len div 2))
      (HashMap s) (opening_length opn,opening_index opn)
      (opening_value opn) (opening_path opn)
      (opening_value opn') (opening_path opn')"

context soundness
begin

definition authenticated_opening_in
  :: "('f, 'a) protocol_channel_scheme \<Rightarrow>
      'f authenticated_opening \<Rightarrow> bool"
where
  "authenticated_opening_in s opening \<longleftrightarrow>
    opening_index opening < opening_length opening \<and>
    length (opening_path opening) =
      floor_log (opening_length opening) \<and>
    merkle_path_bound
      (opening_root opening)
      (opening_length opening)
      (opening_index opening)
      (opening_value opening)
      (opening_path opening)
      s"

definition partial_authenticated_table
  :: "'f \<Rightarrow> nat \<Rightarrow> 'f authenticated_opening list \<Rightarrow>
      ('f, 'a) protocol_channel_scheme \<Rightarrow> bool"
where
  "partial_authenticated_table rt len openings s \<longleftrightarrow>
    (\<forall>opening \<in> set openings.
      opening_root opening = rt \<and>
      opening_length opening = len \<and>
      authenticated_opening_in s opening)"

lemma merkle_path_bound_mono:
  assumes bound: "merkle_path_bound rt len idx v path s"
    and ext: "s \<le> t"
  shows "merkle_path_bound rt len idx v path t"
  using bound
  unfolding merkle_path_lookup_certificate_iff[symmetric]
  by (rule lookup_path_certificate_preserve)
    (use ext in \<open>auto intro: hash_extension_lookup\<close>)

lemma authenticated_opening_in_mono:
  assumes opn_auth: "authenticated_opening_in s opn"
    and ext: "s \<le> t"
  shows "authenticated_opening_in t opn"
  using opn_auth merkle_path_bound_mono[OF _ ext]
  unfolding authenticated_opening_in_def by blast

lemma partial_authenticated_table_mono:
  assumes table: "partial_authenticated_table rt len openings s"
    and ext: "s \<le> t"
  shows "partial_authenticated_table rt len openings t"
  using table authenticated_opening_in_mono[OF _ ext]
  unfolding partial_authenticated_table_def by blast

lemma check_authentication_path_outcome_bound:
  fixes s t :: "('f, 'a) protocol_channel_scheme"
  assumes outcome:
    "Some (rt, t) \<in>
      set_pmf ((check_authentication_path len idx v path) s)"
  shows "merkle_path_bound rt len idx v path t"
proof -
  let ?node = "\<lambda>(len,idx) child sibling.
    if idx<len div 2 then MerkleNode child sibling else MerkleNode sibling child"
  let ?next = "\<lambda>(len,idx). (len div 2, if idx<len div 2 then idx else idx-len div 2)"
  have native: "(rt,t)\<in>set_spmf (exec_gpv fs_native_oracle
      (merkle_path_gpv id ?node ?next (len,idx) (MerkleLeaf v) path) s)"
    using outcome by (simp add: protocol_check_authentication_path_native
      check_authentication_path_def protocol_check_authentication_path_def in_set_spmf)
  have keep: "\<And>s key value t k x. (value,t)\<in>set_spmf (fs_native_oracle s key) \<Longrightarrow>
      fmlookup (HashMap s) k=Some x \<Longrightarrow> fmlookup (HashMap t) k=Some x"
    by (meson fs_native_oracle_outcome(1) hash_extension_lookup)
  have cert: "lookup_path_certificate id ?node ?next (HashMap t) rt (len,idx) (MerkleLeaf v) path"
    by (rule merkle_path_exec_certificate[OF keep fs_native_oracle_outcome(2) native])
  show ?thesis using cert
    by (simp only: lookup_path_certificate_map_leaf merkle_path_lookup_certificate_iff)
qed

lemma fri_layer_opening_finish_successE:
  fixes s t :: "('f, 'a) protocol_channel_scheme"
  assumes outcome: "Some (out,t) \<in> set_pmf
    ((fri_layer_opening_finish b rt idx x len pw xp xp_path xn xn_path) s)"
  obtains u where
    "xp = x"
    "out = (idx mod (len div 2),
      fri_fold_value b xp xn (fri_fold_denominator ((h ^ idx) * shift) pw),
      len div 2, pw + pw)"
    "Some (rt,u) \<in> set_pmf
      ((check_authentication_path len idx xp xp_path) s)"
    "Some (rt,t) \<in> set_pmf
      ((check_authentication_path len ((idx + len div 2) mod len) xn xn_path) u)"
  using outcome unfolding fri_layer_opening_finish_def assert_def
    fri_fold_value_def fri_fold_denominator_def
  by (auto simp: Let_def elim!: set_pmf_bindE split: if_splits)

lemma fri_layer_opening_finish_authenticated_openings:
  fixes s t :: "('f, 'a) protocol_channel_scheme"
  assumes idx_bound: "idx < len"
    and sibling_bound: "(idx + len div 2) mod len < len"
    and xp_path_length: "length xp_path = floor_log len"
    and xn_path_length: "length xn_path = floor_log len"
    and outcome:
      "Some (out, t) \<in>
        set_pmf
          ((fri_layer_opening_finish b rt idx x len pw
              xp xp_path xn xn_path) s)"
  obtains xp_opening xn_opening where
    "xp_opening =
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = idx,
       opening_value = xp,
       opening_path = xp_path\<rparr>"
    "xn_opening =
      \<lparr>opening_root = rt,
       opening_length = len,
       opening_index = (idx + len div 2) mod len,
       opening_value = xn,
       opening_path = xn_path\<rparr>"
    "authenticated_opening_in t xp_opening"
    "authenticated_opening_in t xn_opening"
proof -
  from fri_layer_opening_finish_successE[OF outcome]
  obtain u where
    first: "Some (rt,u) \<in> set_pmf
      ((check_authentication_path len idx xp xp_path) s)"
    and second: "Some (rt,t) \<in> set_pmf
      ((check_authentication_path len ((idx + len div 2) mod len) xn xn_path) u)"
    by blast
  have xp_bound: "merkle_path_bound rt len idx xp xp_path t"
    by (rule merkle_path_bound_mono[
      OF check_authentication_path_outcome_bound[OF first]
        check_authentication_path_hash_extends[OF second]])
  have xn_bound:
    "merkle_path_bound rt len ((idx + len div 2) mod len) xn xn_path t"
    by (rule check_authentication_path_outcome_bound[OF second])
  show thesis
    by (rule that)
      (use idx_bound sibling_bound xp_path_length xn_path_length
        xp_bound xn_bound in \<open>auto simp: authenticated_opening_in_def\<close>)
qed

definition table_agrees_with_authenticated_openings
  :: "'f list \<Rightarrow> nat \<Rightarrow> 'f authenticated_opening list \<Rightarrow> bool"
where
  "table_agrees_with_authenticated_openings table len openings \<longleftrightarrow>
    length table = len \<and>
    (\<forall>opening \<in> set openings.
      opening_index opening < len \<and>
      table ! opening_index opening = opening_value opening)"

lemma merkle_path_bound_unique_value_if_clean:
  assumes clean: "\<not> hash_map_output_collision s"
    and first: "merkle_path_bound rt len idx v path s"
    and second: "merkle_path_bound rt len idx v' path' s"
    and same_length: "length path = length path'"
  shows "v = v'"
  using first second same_length
  unfolding merkle_path_lookup_certificate_iff[symmetric]
  by (rule lookup_path_certificate_unique_payload)
    (use clean in \<open>auto simp: hash_map_output_collision_def inj_def split: prod.splits if_splits\<close>)

lemma authenticated_opening_collision_sound:
  assumes "authenticated_opening_collision s opn opn'=Some(x,y)"
  shows "hash_map_output_collision s"
  using lookup_path_collision_sound[OF assms[unfolded authenticated_opening_collision_def]]
  unfolding hash_map_output_collision_def by blast

lemma inconsistent_authenticated_openings_collision:
  assumes first: "authenticated_opening_in s opening"
    and second: "authenticated_opening_in s opening'"
    and same_root: "opening_root opening = opening_root opening'"
    and same_length: "opening_length opening = opening_length opening'"
    and same_index: "opening_index opening = opening_index opening'"
    and different_value: "opening_value opening \<noteq> opening_value opening'"
  shows "\<exists>x y. authenticated_opening_collision s opening opening'=Some(x,y)"
proof -
  let ?node = "\<lambda>(len,idx) child sibling.
    if idx<len div 2 then MerkleNode child sibling else MerkleNode sibling child"
  let ?next = "\<lambda>(len,idx). (len div 2, if idx<len div 2 then idx else idx-len div 2)"
  have a: "lookup_path_certificate MerkleLeaf ?node ?next (HashMap s)
    (opening_root opening) (opening_length opening,opening_index opening)
    (opening_value opening) (opening_path opening)"
    using first by (simp add: merkle_path_lookup_certificate_iff authenticated_opening_in_def)
  have b: "lookup_path_certificate MerkleLeaf ?node ?next (HashMap s)
    (opening_root opening) (opening_length opening,opening_index opening)
    (opening_value opening') (opening_path opening')"
    using second same_root same_length same_index
    by (simp add: merkle_path_lookup_certificate_iff authenticated_opening_in_def)
  have lengths: "length(opening_path opening)=length(opening_path opening')"
    using first second same_length unfolding authenticated_opening_in_def by simp
  show ?thesis unfolding authenticated_opening_collision_def
    by (rule lookup_path_collision_complete[OF a b lengths different_value])
       (auto simp: inj_def split: prod.splits if_splits)
qed

lemma inconsistent_authenticated_openings_imp_hash_collision:
  assumes first: "authenticated_opening_in s opening"
    and second: "authenticated_opening_in s opening'"
    and same_root: "opening_root opening = opening_root opening'"
    and same_length: "opening_length opening = opening_length opening'"
    and same_index: "opening_index opening = opening_index opening'"
    and different_value: "opening_value opening \<noteq> opening_value opening'"
  shows "hash_map_output_collision s"
using inconsistent_authenticated_openings_collision[OF first second same_root same_length
    same_index different_value] authenticated_opening_collision_sound
  by blast

end

end
