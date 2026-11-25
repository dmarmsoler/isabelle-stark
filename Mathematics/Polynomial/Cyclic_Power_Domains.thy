(*  Title:      Cyclic_Power_Domains.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Cyclic_Power_Domains
  imports Main
begin

text \<open>Periodicity and pairing of strided power coordinates. These laws use
only multiplication and, for the half-turn, a signed half-period identity.
They do not assert primitive order, distinct points or nonzero shifts.\<close>

lemma power_mod_period:
  fixes a :: "'a::monoid_mult"
  assumes period: "a ^ P = 1"
  shows "a ^ (i mod P) = a ^ i"
  using funpow_mod_eq[where f="(*) a" and n=P and m=i and x=1] period
  by (simp only: funpow_times_power[where f="\<lambda>_. P"]
      funpow_times_power[where f="\<lambda>_. i mod P"]
      funpow_times_power[where f="\<lambda>_. i"] mult_1_right)

lemma shifted_power_periodic:
  fixes a c :: "'a::comm_monoid_mult"
  assumes round: "len * pw = P" and period: "a ^ P = 1"
  shows "(a ^ (i mod len) * c) ^ pw = (a ^ i * c) ^ pw"
proof -
  have mod_exp: "((i mod len) * pw) mod P = (i * pw) mod P"
    using round by (simp add: mult_mod_left)
  have powers: "a ^ ((i mod len) * pw) = a ^ (i * pw)"
  proof -
    have "a ^ ((i mod len) * pw) = a ^ (((i mod len) * pw) mod P)"
      by (rule power_mod_period[OF period, symmetric])
    also have "... = a ^ ((i * pw) mod P)" by (simp only: mod_exp)
    also have "... = a ^ (i * pw)" by (rule power_mod_period[OF period])
    finally show ?thesis .
  qed
  show ?thesis using powers by (simp add: power_mult power_mult_distrib)
qed

lemma shifted_power_half_turn:
  fixes a c :: "'a::comm_ring_1"
  assumes even_len: "2 dvd len" and round: "len * pw = P"
    and period: "a ^ P = 1" and half_period: "a ^ (P div 2) = -1"
  shows "(a ^ ((i + len div 2) mod len) * c) ^ pw = - ((a ^ i * c) ^ pw)"
proof -
  obtain m where len: "len = 2 * m" using even_len by blast
  have half_round: "(len div 2) * pw = P div 2"
    using len round by simp
  have sign: "(a ^ (len div 2)) ^ pw = -1"
    using half_round half_period by (simp flip: power_mult)
  have "(a ^ ((i + len div 2) mod len) * c) ^ pw =
      (a ^ (i + len div 2) * c) ^ pw"
    by (rule shifted_power_periodic[OF round period])
  also have "... = ((a ^ i * c) * a ^ (len div 2)) ^ pw"
    by (simp add: power_add mult_ac)
  also have "... = - ((a ^ i * c) ^ pw)"
    using sign by (simp add: power_mult_distrib)
  finally show ?thesis .
qed

lemma shifted_power_square_reindex:
  fixes a c :: "'a::comm_monoid_mult"
  assumes even_len: "2 dvd len" and round: "len * pw = P"
    and period: "a ^ P = 1"
  shows "((a ^ i * c) ^ pw) ^ 2 =
    (a ^ (i mod (len div 2)) * c) ^ (pw + pw)"
proof -
  obtain m where len: "len = 2 * m" using even_len by blast
  have half_round: "(len div 2) * (pw + pw) = P"
    using round unfolding len by (simp add: algebra_simps)
  have periodic: "(a ^ (i mod (len div 2)) * c) ^ (pw + pw) =
      (a ^ i * c) ^ (pw + pw)"
    by (rule shifted_power_periodic[OF half_round period])
  show ?thesis using periodic by (simp add: power2_eq_square power_add)
qed

text \<open>Dyadic shifted-power domains describe successive squaring independently
of a protocol. Distinctness additionally requires injective generator powers
and a nonzero shift; periodicity alone does not provide it.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Evaluation_Code_List"\<close>

lemma powered_shifted_domain_inj:
  fixes a c :: "'a::idom"
  assumes original: "inj_on (\<lambda>j. a ^ j) {..<N}"
    and shift: "c \<noteq> 0" and positive: "0 < pw" and cap: "len * pw \<le> N"
  shows "inj_on (\<lambda>i. (a ^ i * c) ^ pw) {..<len}"
proof -
  have bound: "k * pw < N" if "k < len" for k
  proof -
    have "k * pw < len * pw" using that positive by simp
    also have "\<dots> \<le> N" by (rule cap)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule inj_onI)
    fix i j assume i: "i \<in> {..<len}" and j: "j \<in> {..<len}"
      and equal: "(a ^ i * c) ^ pw = (a ^ j * c) ^ pw"
    have powers: "a ^ (i * pw) = a ^ (j * pw)"
      using equal shift by (simp add: power_mult power_mult_distrib)
    have "i * pw = j * pw"
      by (rule inj_onD[OF original powers]) (use bound i j in auto)
    then show "i = j" using positive by simp
  qed
qed

setup \<open>Sign.root_path #> Sign.add_path "Cyclic_Power_Domains"\<close>

definition dyadic_power_domain :: "'a::monoid_mult \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list"
where
  "dyadic_power_domain a c M i =
    map (\<lambda>j. (a ^ j * c) ^ (2 ^ i)) [0..<M div 2 ^ i]"

lemma length_dyadic_power_domain:
  "length (dyadic_power_domain a c M i) = M div 2 ^ i"
  unfolding dyadic_power_domain_def by simp

lemma dyadic_power_domain_nth:
  assumes "j < length (dyadic_power_domain a c M i)"
  shows "dyadic_power_domain a c M i ! j = (a ^ j * c) ^ (2 ^ i)"
  using assms unfolding dyadic_power_domain_def by simp

lemma dyadic_power_domain_successor_length:
  "length (dyadic_power_domain a c M (Suc i)) =
    length (dyadic_power_domain a c M i) div 2"
  by (simp add: length_dyadic_power_domain div_mult2_eq[symmetric] mult.commute)

lemma dyadic_power_domain_successor_square:
  assumes next_bound: "j < length (dyadic_power_domain a c M (Suc i))"
    and cur_bound: "j < length (dyadic_power_domain a c M i)"
  shows "dyadic_power_domain a c M (Suc i) ! j =
    (dyadic_power_domain a c M i ! j) ^ 2"
  using dyadic_power_domain_nth[OF next_bound]
    dyadic_power_domain_nth[OF cur_bound]
  by (simp add: power_mult[symmetric] mult.commute)

lemma dyadic_power_domain_length_power:
  assumes size: "M = 2 ^ N" and index: "i \<le> N"
  shows "length (dyadic_power_domain a c M i) = 2 ^ (N - i)"
  unfolding length_dyadic_power_domain size
  by (simp add: exp_div_exp_eq index)

lemma dyadic_power_domain_pos:
  assumes size: "M = 2 ^ N" and index: "i \<le> N"
  shows "0 < length (dyadic_power_domain a c M i)"
  by (simp add: dyadic_power_domain_length_power[OF size index])

lemma dyadic_power_domain_even:
  assumes size: "M = 2 ^ N" and index: "i < N"
  shows "2 dvd length (dyadic_power_domain a c M i)"
proof -
  have current: "i \<le> N" using index by simp
  have diff: "N - i = Suc (N - Suc i)" using index by arith
  show ?thesis
    by (simp add: dyadic_power_domain_length_power[OF size current] diff)
qed

lemma dyadic_power_domain_round_product:
  assumes size: "M = 2 ^ N" and index: "i \<le> N"
  shows "length (dyadic_power_domain a c M i) * 2 ^ i = M"
  using size index
  by (simp add: length_dyadic_power_domain exp_div_exp_eq power_add[symmetric])

lemma dyadic_power_domain_successor_map_square:
  "dyadic_power_domain a c M (Suc i) =
    map (\<lambda>j. (dyadic_power_domain a c M i ! j) ^ 2)
      [0..<length (dyadic_power_domain a c M i) div 2]"
proof -
  let ?xs = "dyadic_power_domain a c M i"
  let ?ys = "dyadic_power_domain a c M (Suc i)"
  have len: "length ?ys = length ?xs div 2"
    by (rule dyadic_power_domain_successor_length)
  have square: "?ys ! j = (?xs ! j) ^ 2" if j: "j < length ?ys" for j
    by (rule dyadic_power_domain_successor_square[OF j]) (use j len in simp)
  show ?thesis by (rule nth_equalityI) (use len square in auto)
qed

lemma distinct_dyadic_power_domain:
  fixes a c :: "'a::idom"
  assumes injective: "inj_on (\<lambda>j. a ^ j) {..<M}" and shift: "c \<noteq> 0"
  shows "distinct (dyadic_power_domain a c M i)"
proof -
  have cap: "(M div 2 ^ i) * 2 ^ i \<le> M"
    using div_mult_mod_eq[of M "2 ^ i"] by arith
  have "inj_on (\<lambda>j. (a ^ j * c) ^ (2 ^ i)) {..<M div 2 ^ i}"
    by (rule Evaluation_Code_List.powered_shifted_domain_inj[OF injective shift _ cap]) simp
  then show ?thesis
    by (simp add: dyadic_power_domain_def distinct_map atLeast0LessThan)
qed

end
