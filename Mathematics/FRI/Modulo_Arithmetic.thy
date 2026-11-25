(*  Title:      Modulo_Arithmetic.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Modulo_Arithmetic
imports Main "Code_Proximity_Library.Dyadic_Arithmetic"
begin

text \<open>Exact residue-fiber counting and cyclic half-turn arithmetic. The
counting declarations retain their existing qualified names; none of these
results requires a protocol, a field, or a probability model.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Soundness_Query_Index_Modulo_Bounds"\<close>

definition modulo_preimage_card_envelope :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
  where "modulo_preimage_card_envelope N q k =
    (N div q) * k + min k (N mod q)"

lemma card_modulo_residue_preimage:
  assumes q_pos: "0 < q"
    and b_lt: "b < q"
  shows "card {n. n < N \<and> n mod q = b} =
    N div q + (if b < N mod q then 1 else 0)"
proof (induction N)
  case 0
  show ?case by simp
next
  case (Suc N)
  let ?S = "{n. n < N \<and> n mod q = b}"
  have step: "{n. n < Suc N \<and> n mod q = b} =
      (if N mod q = b then insert N ?S else ?S)"
    by (auto simp: less_Suc_eq)
  have finite: "finite ?S" by simp
  have count: "card {n. n < Suc N \<and> n mod q = b} =
      card ?S + (if N mod q = b then 1 else 0)"
    by (cases "N mod q = b") (simp_all add: step finite)
  have remainder: "N mod q < q" using q_pos by simp
  show ?case
    using Suc.IH b_lt remainder
    by (auto simp: count div_Suc mod_Suc split: if_splits; arith)
qed

lemma modulo_residue_preimage_union:
  assumes subset: "B \<subseteq> {..<q}"
  shows "{n. n < N \<and> n mod q \<in> B} =
    (\<Union>b\<in>B. {n. n < N \<and> n mod q = b})"
  using subset by auto

lemma modulo_residue_preimages_disjoint:
  assumes neq: "b \<noteq> c"
  shows "{n. n < N \<and> n mod q = b} \<inter>
    {n. n < N \<and> n mod q = c} = {}"
  using neq by auto

lemma card_modulo_set_preimage:
  assumes q_pos: "0 < q"
    and subset: "B \<subseteq> {..<q}"
  shows "card {n. n < N \<and> n mod q \<in> B} =
    (N div q) * card B + card (B \<inter> {..<N mod q})"
  proof -
  let ?A = "\<lambda>b. {n. n < N \<and> n mod q = b}"
  have finite_B: "finite B"
    by (rule finite_subset[OF subset]) simp
  have finite_A: "\<forall>b\<in>B. finite (?A b)"
    by simp
  have disjoint:
    "\<forall>b\<in>B. \<forall>c\<in>B. b \<noteq> c \<longrightarrow> ?A b \<inter> ?A c = {}"
    by (auto intro: modulo_residue_preimages_disjoint)
  have preimage_eq:
    "{n. n < N \<and> n mod q \<in> B} = \<Union>(?A ` B)"
    using modulo_residue_preimage_union[OF subset] by simp
  have indicator:
    "(\<Sum>b\<in>B. if b < N mod q then 1 else 0) =
      card (B \<inter> {..<N mod q})"
    by (simp add: sum.If_cases finite_B Int_def lessThan_def)
  have "card {n. n < N \<and> n mod q \<in> B} = card (\<Union>(?A ` B))"
    unfolding preimage_eq ..
  also have "... = (\<Sum>b\<in>B. card (?A b))"
    by (rule card_UN_disjoint[OF finite_B finite_A disjoint])
  also have "... =
      (\<Sum>b\<in>B. N div q + (if b < N mod q then 1 else 0))"
  proof (rule sum.cong)
    show "B = B" by simp
    fix b
    assume b_in: "b \<in> B"
    have b_lt: "b < q"
      using subset b_in by auto
    show "card (?A b) =
        N div q + (if b < N mod q then 1 else 0)"
      by (rule card_modulo_residue_preimage[OF q_pos b_lt])
  qed
  also have "... =
      (\<Sum>b\<in>B. N div q) +
      (\<Sum>b\<in>B. if b < N mod q then 1 else 0)"
    by (simp add: sum.distrib)
  also have "... =
      (N div q) * card B + card (B \<inter> {..<N mod q})"
    using indicator by (simp add: mult.commute)
  finally show ?thesis .
qed

lemma card_modulo_set_preimage_le_envelope:
  assumes q_pos: "0 < q"
    and subset: "B \<subseteq> {..<q}"
  shows "card {n. n < N \<and> n mod q \<in> B} \<le>
    modulo_preimage_card_envelope N q (card B)"
proof -
  have finite_B: "finite B"
    by (rule finite_subset[OF subset]) simp
  have card_inter_le_B:
    "card (B \<inter> {..<N mod q}) \<le> card B"
    by (rule card_mono[OF finite_B]) simp
  have card_inter_le_remainder:
    "card (B \<inter> {..<N mod q}) \<le> N mod q"
  proof -
    have "card (B \<inter> {..<N mod q}) \<le> card {..<N mod q}"
      by (rule card_mono) simp_all
    then show ?thesis by simp
  qed
  have card_inter_le:
    "card (B \<inter> {..<N mod q}) \<le> min (card B) (N mod q)"
    using card_inter_le_B card_inter_le_remainder by simp
  have exact:
    "card {n. n < N \<and> n mod q \<in> B} =
      (N div q) * card B + card (B \<inter> {..<N mod q})"
    by (rule card_modulo_set_preimage[OF q_pos subset])
  show ?thesis
    unfolding modulo_preimage_card_envelope_def
    using exact card_inter_le by simp
qed

setup \<open>Sign.root_path #> Sign.add_path "Modulo_Arithmetic"\<close>

text \<open>The half-turn is an involution on an even-sized cyclic domain. The
second-half rule identifies the representative used after folding.\<close>

lemma half_turn_first_half:
 fixes len idx :: nat
 assumes even:"2 dvd len" and index:"idx<len div 2"
 shows "(idx+len div 2)mod len=idx+len div 2"
proof -
 have shape:"len=2*(len div 2)" using even by simp
 have "idx+len div 2<len" using index shape by linarith
 then show ?thesis by simp
qed

lemma half_turn_involution:
 fixes len idx :: nat
 assumes even:"2 dvd len" and index:"idx<len"
 shows "(((idx+len div 2)mod len)+len div 2)mod len=idx"
proof -
 have shape:"len=2*(len div 2)" using even by simp
 have sum:"idx+len div 2+len div 2=idx+len" using shape by linarith
 show ?thesis using index by(simp add:mod_add_left_eq sum)
qed

lemma second_half_representative:
 fixes len raw :: nat
 assumes even:"2 dvd len" and index:"raw<len" and second:"len div 2\<le>raw"
 shows "((raw mod(len div 2))+len div 2)mod len=raw"
proof -
 have shape:"len=2*(len div 2)" using even by simp
 have half_pos:"0<len div 2" using index shape by linarith
 have split:"raw=len div 2+(raw-len div 2)" using second by simp
 have remainder:"raw-len div 2<len div 2" using index shape second by linarith
 have remainder_eq:"raw mod(len div 2)=raw-len div 2" using split remainder half_pos
  by (metis mod_add_self1 mod_less)
 have shifted:"((raw mod(len div 2))+len div 2)mod len=raw mod(len div 2)+len div 2"
  by (rule Modulo_Arithmetic.half_turn_first_half[OF even]) (use half_pos in simp)
 show ?thesis using shifted remainder_eq second by simp
qed


text \<open>General arithmetic and finite-fiber laws used by concrete clients without protocol assumptions.\<close>


lemma scaled_div_rate_mono:
  fixes c D n q :: nat
  assumes rate: "c * D \<le> n"
    and q_pos: "0 < q"
  shows "c * (D div q) \<le> n div q"
proof (rule less_eq_div_iff_mult_less_eq[OF q_pos, THEN iffD2])
  have "c * (D div q) * q = c * ((D div q) * q)"
    by (simp add: algebra_simps)
  also have "... \<le> c * D"
    by (simp add: mult_le_mono)
  also have "... \<le> n"
    by (rule rate)
  finally show "c * (D div q) * q \<le> n" .
qed
lemma nat_le_add_trans:
  fixes x y a b z :: nat
  assumes first: "x \<le> y + a"
    and second: "z \<le> x + b"
  shows "z \<le> y + (a + b)"
proof -
  have upper: "x + b \<le> (y + a) + b"
    using first by simp
  have middle: "z \<le> (y + a) + b"
    using second upper by (rule order_trans)
  show ?thesis
    using middle by (simp add: add.assoc)
qed

lemma modulo_preimage_card_envelope_mono:
  assumes kl: "k \<le> l"
  shows "modulo_preimage_card_envelope N q k \<le> modulo_preimage_card_envelope N q l"
proof -
  have mult: "(N div q)*k \<le> (N div q)*l" using kl by simp
  have min: "min k (N mod q) \<le> min l (N mod q)" using kl by simp
  show ?thesis unfolding modulo_preimage_card_envelope_def using mult min by linarith
qed

lemma modulo_preimage_card_envelope_full:
  assumes positive: "0 < q"
  shows "modulo_preimage_card_envelope N q q = N"
  unfolding modulo_preimage_card_envelope_def
  using mod_less_divisor[OF positive, of N] div_mult_mod_eq[of N q]
  by simp

text \<open>Independent averaging and dyadic list geometry. The concrete locale
interfaces are connected by proved equalities in their protocol owner.\<close>

lemma nat_averaged_complement_bound:
  fixes a b S K p :: nat and t :: "nat \<Rightarrow> nat"
  assumes positive: "0 < p" and base: "a \<le> b" and space: "b \<le> S"
    and semantic: "a \<le> K + (\<Sum>k\<in>{1..<p}. (S-b) + t k)"
  shows "a \<le> (K + (p-1)*S + (\<Sum>k\<in>{1..<p}. t k)) div p"
proof (rule less_eq_div_iff_mult_less_eq[OF positive, THEN iffD2])
  have sum_eq: "(\<Sum>k\<in>{1..<p}. (S-b) + t k) =
      (p-1)*(S-b) + (\<Sum>k\<in>{1..<p}. t k)"
    by (simp add: sum.distrib mult.commute)
  have upper: "a \<le> K + (p-1)*(S-b) + (\<Sum>k\<in>{1..<p}. t k)"
    using semantic sum_eq by simp
  have scaled: "(p-1)*a \<le> (p-1)*b"
    using base by simp
  have cancel: "(p-1)*b + (p-1)*(S-b) = (p-1)*S"
    using space by (simp add: distrib_left[symmetric])
  have weighted:
      "(p-1)*a + a \<le> (p-1)*b +
        (K + (p-1)*(S-b) + (\<Sum>k\<in>{1..<p}. t k))"
    by (rule add_mono[OF scaled upper])
  have p_eq: "p = (p-1)+1" using positive by arith
  have left_eq: "a*p = (p-1)*a+a"
  proof -
    have "a*p = p*a" by (rule mult.commute)
    also have "... = ((p-1)+1)*a" by (rule arg_cong[OF p_eq])
    also have "... = (p-1)*a+a" by (simp only: distrib_right mult_1_left)
    finally show ?thesis .
  qed
  have right_eq: "(p-1)*b + (K + (p-1)*(S-b) + (\<Sum>k\<in>{1..<p}. t k)) =
      K + (p-1)*S + (\<Sum>k\<in>{1..<p}. t k)"
    using cancel by arith
  show "a*p \<le> K + (p-1)*S + (\<Sum>k\<in>{1..<p}. t k)"
    using weighted left_eq right_eq
    by simp
qed

fun dyadic_layer_lengths :: "nat \<Rightarrow> nat \<Rightarrow> nat list"
  where
    "dyadic_layer_lengths 0 len = []"
  | "dyadic_layer_lengths (Suc n) len = len # dyadic_layer_lengths n (len div 2)"

fun dyadic_layer_indices :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list"
  where
    "dyadic_layer_indices 0 idx len = []"
  | "dyadic_layer_indices (Suc n) idx len =
      idx # dyadic_layer_indices n (idx mod (len div 2)) (len div 2)"

lemma length_dyadic_layer_lengths[simp]:
  "length (dyadic_layer_lengths n len) = n"
  by (induction n arbitrary: len) simp_all

lemma dyadic_layer_lengths_prefix_nth:
  assumes "j < n"
  shows "dyadic_layer_lengths n len ! j = dyadic_layer_lengths (Suc j) len ! j"
  using assms
proof (induction j arbitrary: n len)
  case 0
  then show ?case
    by (cases n) simp_all
next
  case (Suc j)
  then obtain n' where n_eq: "n = Suc n'"
    by (cases n) auto
  have j_bound: "j < n'"
    using Suc.prems unfolding n_eq by simp
  show ?case
    using Suc.IH[OF j_bound, of "len div 2"]
    unfolding n_eq by simp
qed

lemma dyadic_layer_indices_prefix_nth:
  assumes "j < n"
  shows
    "dyadic_layer_indices n idx len ! j =
      dyadic_layer_indices (Suc j) idx len ! j"
  using assms
proof (induction j arbitrary: n idx len)
  case 0
  then show ?case
    by (cases n) simp_all
next
  case (Suc j)
  then obtain n' where n_eq: "n = Suc n'"
    by (cases n) auto
  have j_bound: "j < n'"
    using Suc.prems unfolding n_eq by simp
  show ?case
    using Suc.IH[OF j_bound, of "idx mod (len div 2)" "len div 2"]
    unfolding n_eq by simp
qed

lemma dyadic_layer_lengths_nth_div:
  assumes j_bound: "j < n"
  shows "dyadic_layer_lengths n len ! j = len div 2 ^ j"
  using j_bound
proof (induction n arbitrary: len j)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case
  proof (cases j)
    case 0
    then show ?thesis by simp
  next
    case (Suc k)
    then have k_bound: "k < n"
      using Suc.prems by simp
    have "dyadic_layer_lengths (Suc n) len ! j =
        dyadic_layer_lengths n (len div 2) ! k"
      using Suc by simp
    also have "... = (len div 2) div 2 ^ k"
      by (rule Suc.IH[OF k_bound])
    also have "... = len div 2 ^ j"
      unfolding Suc by (simp add: div_mult2_eq mult.commute)
    finally show ?thesis .
  qed
qed

lemma dyadic_layer_indices_tail_nth:
  "dyadic_layer_indices (Suc j) (q mod (len div 2)) (len div 2) ! j =
    dyadic_layer_indices (Suc j) q len ! j mod
      (dyadic_layer_lengths (Suc j) len ! j div 2)"
  by (induction j arbitrary: q len) simp_all

lemma dyadic_layer_indices_Suc_nth:
  assumes layer_bound: "Suc j < n"
  shows
    "dyadic_layer_indices n q len ! Suc j =
      dyadic_layer_indices n q len ! j mod
        (dyadic_layer_lengths n len ! j div 2)"
proof -
  have idx_Suc:
    "dyadic_layer_indices n q len ! Suc j =
      dyadic_layer_indices (Suc (Suc j)) q len ! Suc j"
    using dyadic_layer_indices_prefix_nth[OF layer_bound, of q len] by simp
  have idx_j:
    "dyadic_layer_indices n q len ! j =
      dyadic_layer_indices (Suc j) q len ! j"
    using dyadic_layer_indices_prefix_nth[of j n q len] layer_bound by simp
  have len_j:
    "dyadic_layer_lengths n len ! j =
      dyadic_layer_lengths (Suc j) len ! j"
    using dyadic_layer_lengths_prefix_nth[of j n len] layer_bound by simp
  show ?thesis
    unfolding idx_Suc idx_j len_j
    using dyadic_layer_indices_tail_nth[of j q len]
    by simp
qed

lemma dyadic_layer_indices_nth_bound:
  assumes query_bound: "query_idx < len"
    and layer_bound: "layer_idx < n"
    and eval_power: "len = 2 ^ N"
    and rounds_bound: "n \<le> N"
  shows
    "dyadic_layer_indices n query_idx len ! layer_idx <
      dyadic_layer_lengths n len ! layer_idx"
  using layer_bound query_bound rounds_bound eval_power
proof (induction layer_idx arbitrary: n query_idx len N)
  case 0
  then show ?case
    by (cases n) simp_all
next
  case (Suc layer_idx)
  then obtain n' where n_eq: "n = Suc n'"
    by (cases n) auto
  have layer_bound': "layer_idx < n'"
    using Suc.prems(1) unfolding n_eq by simp
  have len_even: "2 dvd len"
    using Suc.prems(3,4) n_eq Suc.prems(1)
    by (cases N) simp_all
  have len_half_power:
    "\<exists>N'. len div 2 = 2 ^ N' \<and> n' \<le> N'"
  proof (cases N)
    case 0
    then show ?thesis
      using Suc.prems(3) n_eq by simp
  next
    case (Suc N')
    have "len div 2 = 2 ^ N'"
      using Suc.prems(4) unfolding Suc by simp
    moreover have "n' \<le> N'"
      using Suc.prems(3) unfolding n_eq Suc by simp
    ultimately show ?thesis by blast
  qed
  then obtain N' where len_half_eq: "len div 2 = 2 ^ N'"
    and rounds_bound': "n' \<le> N'"
    by blast
  have query_bound':
    "query_idx mod (len div 2) < len div 2"
    using len_half_eq by simp
  have ih:
    "dyadic_layer_indices n' (query_idx mod (len div 2)) (len div 2) !
        layer_idx <
      dyadic_layer_lengths n' (len div 2) ! layer_idx"
    by (rule Suc.IH[OF layer_bound' query_bound' rounds_bound'
          len_half_eq])
  show ?case
    using ih unfolding n_eq by simp
qed

end
