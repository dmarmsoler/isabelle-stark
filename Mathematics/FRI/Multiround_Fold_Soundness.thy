(*  Title:      Multiround_Fold_Soundness.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Multiround_Fold_Soundness
imports "FRI_Mathematics.Paired_Fold_Soundness" "FRI_Mathematics.Finite_Code_Distance"
  "Code_Proximity_Library.Code_Proximity" "Code_Proximity_Library.Indexed_Lists"
begin

text \<open>The chain contains only words, evaluation domains, degree bounds and
supported query indices. Its fold equations are mathematical evidence supplied
by a client; authentication and the timing of that evidence belong to the client.\<close>

definition evaluation_code_distance ::
 "nat \<Rightarrow> 'f::idom list \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> nat"
where "evaluation_code_distance k xs received =
 minimum_code_cost (evaluation_code_words k xs)
   (\<lambda>word. card (code_disagreement_indices {..<length xs} received word))"

lemma evaluation_distance_of_agreement:
 assumes sub: "S \<subseteq> {..<length xs}" and degree: "degree p \<le> k"
   and agree: "\<And>i. i \<in> S \<Longrightarrow> received i = poly p (xs ! i)"
 shows "evaluation_code_distance k xs received + card S \<le> length xs"
proof -
 let ?word = "nth (map (poly p) xs)"
 have code: "?word \<in> evaluation_code_words k xs"
   using degree unfolding evaluation_code_words_def by blast
 have subset: "code_disagreement_indices {..<length xs} received ?word \<subseteq> {..<length xs} - S"
   using sub agree unfolding code_disagreement_indices_def by auto
 have fin: "finite S" using sub finite_subset by blast
 have "evaluation_code_distance k xs received \<le>
     card (code_disagreement_indices {..<length xs} received ?word)"
   unfolding evaluation_code_distance_def by (rule minimum_code_cost_le[OF code])
 also have "... \<le> card ({..<length xs} - S)" by (rule card_mono) (use subset in auto)
 finally show ?thesis using sub fin card_mono[OF _ sub]
   by (simp add: card_Diff_subset)
qed

lemma paired_mod_image_cover:
 fixes Q :: "nat set"
 assumes pos: "0<n"
 shows "(\<lambda>q. q mod (2*n)) ` Q \<subseteq> paired_indices n ((\<lambda>q. q mod n) ` Q)"
proof
 fix r assume "r \<in> (\<lambda>q. q mod (2*n)) ` Q"
 then obtain q where q: "q\<in>Q" and r: "r=q mod (2*n)" by blast
 have rlt: "r < 2*n" using r pos by simp
 have eq: "r mod n = q mod n" unfolding r by (rule mod_mod_cancel) simp
 show "r \<in> paired_indices n ((\<lambda>q. q mod n) ` Q)"
 proof (cases "r<n")
   case True
   then have "r=q mod n" using eq by simp
   then show ?thesis using q unfolding paired_indices_def by blast
 next
   case False
   have small: "r-n<n" using False rlt by arith
   have split: "r=(r-n)+n" using False by arith
   have "r mod n = r-n" using small by (subst split) simp
   then have "r=q mod n+n" using eq split by simp
   then show ?thesis using q unfolding paired_indices_def by blast
 qed
qed

definition paired_chain_evidence ::
 "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> 'f::{field,finite} list) \<Rightarrow>
  (nat \<Rightarrow> 'f list) \<Rightarrow> (nat \<Rightarrow> nat set) \<Rightarrow> 'f list \<Rightarrow> bool"
where "paired_chain_evidence degrees domains words supports challenges \<longleftrightarrow>
 (\<forall>i\<le>length challenges. supports i \<subseteq> {..<length (domains i)}) \<and>
 (\<forall>i<length challenges.
   supports i \<subseteq> paired_indices (length (domains (Suc i))) (supports (Suc i)) \<and>
   2*degrees (Suc i)+1 \<le> degrees i \<and>
   (\<forall>j\<in>supports (Suc i). words (Suc i) ! j =
     paired_fold_value (challenges ! i) (words i) (domains i) (length (domains (Suc i))) j))"

lemma paired_chain_support_agreement:
 assumes evidence: "paired_chain_evidence degrees domains words supports challenges"
   and terminal: "\<exists>p. degree p \<le> degrees (length challenges) \<and>
     (\<forall>j\<in>supports (length challenges).
       words (length challenges) ! j = poly p (domains (length challenges) ! j))"
   and good: "\<And>j. j < length challenges \<Longrightarrow>
     challenges ! j \<notin> paired_fold_bad_challenges (degrees (Suc j)) (domains (Suc j))
       (length (domains (Suc j))) (domains j) (words j) (ts j)"
   and large: "\<And>j. j < length challenges \<Longrightarrow>
     length (domains (Suc j)) \<le> card (supports (Suc j))+ts j"
   and bound: "i \<le> length challenges"
 shows "\<exists>p. degree p \<le> degrees i \<and>
   (\<forall>j\<in>supports i. words i ! j = poly p (domains i ! j))"
proof (rule inc_induct[OF bound])
 show "\<exists>p. degree p \<le> degrees (length challenges) \<and>
   (\<forall>j\<in>supports (length challenges).
     words (length challenges) ! j = poly p (domains (length challenges) ! j))"
   by (rule terminal)
next
 fix j assume ij: "i\<le>j" and active: "j < length challenges"
   and ih: "\<exists>p. degree p \<le> degrees (Suc j) \<and>
     (\<forall>a\<in>supports (Suc j). words (Suc j) ! a = poly p (domains (Suc j) ! a))"
 obtain q where dq: "degree q \<le> degrees (Suc j)"
   and aq: "\<forall>a\<in>supports (Suc j). words (Suc j) ! a = poly q (domains (Suc j) ! a)"
   using ih by blast
 have sub: "supports (Suc j) \<subseteq> {..<length (domains (Suc j))}"
   using evidence active unfolding paired_chain_evidence_def by auto
 have cover: "supports j \<subseteq> paired_indices (length (domains (Suc j))) (supports (Suc j))"
   and degree: "2*degrees (Suc j)+1 \<le> degrees j"
   and eq: "\<And>a. a\<in>supports (Suc j) \<Longrightarrow>
     words (Suc j) ! a = paired_fold_value (challenges ! j) (words j) (domains j)
       (length (domains (Suc j))) a"
   using evidence active unfolding paired_chain_evidence_def by auto
 have fold: "\<And>a. a\<in>supports (Suc j) \<Longrightarrow>
   paired_fold_value (challenges ! j) (words j) (domains j) (length (domains (Suc j))) a =
   poly q (domains (Suc j) ! a)"
   using aq eq by simp
 obtain p where dp: "degree p \<le> 2*degrees (Suc j)+1"
   and ap: "\<forall>a\<in>paired_indices (length (domains (Suc j))) (supports (Suc j)).
     words j ! a = poly p (domains j ! a)"
   by (rule paired_fold_good_propagates[OF good[OF active] sub large[OF active] dq fold])
 have dp': "degree p \<le> degrees j" using dp degree by linarith
 show "\<exists>p. degree p \<le> degrees j \<and>
   (\<forall>a\<in>supports j. words j ! a = poly p (domains j ! a))"
   using dp' ap cover by blast
qed

lemma paired_chain_constant_terminal_agreement:
 assumes evidence: "paired_chain_evidence degrees domains words supports challenges"
   and terminal: "words (length challenges) = replicate (length (domains (length challenges))) final_value"
   and good: "\<And>j. j < length challenges \<Longrightarrow>
     challenges ! j \<notin> paired_fold_bad_challenges (degrees (Suc j)) (domains (Suc j))
       (length (domains (Suc j))) (domains j) (words j) (ts j)"
   and large: "\<And>j. j < length challenges \<Longrightarrow>
     length (domains (Suc j)) \<le> card (supports (Suc j))+ts j"
   and bound: "i \<le> length challenges"
 shows "\<exists>p. degree p \<le> degrees i \<and>
   (\<forall>j\<in>supports i. words i ! j = poly p (domains i ! j))"
proof (rule paired_chain_support_agreement[OF evidence _ good large bound])
 show "\<exists>p. degree p \<le> degrees (length challenges) \<and>
   (\<forall>j\<in>supports (length challenges).
     words (length challenges) ! j = poly p (domains (length challenges) ! j))"
 proof -
   have sub: "supports (length challenges) \<subseteq> {..<length (domains (length challenges))}"
     using evidence unfolding paired_chain_evidence_def by auto
   show ?thesis
     by (intro exI[where x="[:final_value:]"] conjI) (use sub in \<open>auto simp: terminal\<close>)
 qed
qed

lemma paired_chain_distance_bound:
 assumes evidence: "paired_chain_evidence degrees domains words supports challenges"
   and terminal: "words (length challenges) = replicate (length (domains (length challenges))) final_value"
   and good: "\<And>j. j < length challenges \<Longrightarrow>
     challenges ! j \<notin> paired_fold_bad_challenges (degrees (Suc j)) (domains (Suc j))
       (length (domains (Suc j))) (domains j) (words j) (ts j)"
   and large: "\<And>j. j < length challenges \<Longrightarrow>
     length (domains (Suc j)) \<le> card (supports (Suc j))+ts j"
 shows "evaluation_code_distance (degrees 0) (domains 0) (nth (words 0)) +
   card (supports 0) \<le> length (domains 0)"
proof -
 obtain p where degree: "degree p \<le> degrees 0"
   and agree: "\<And>j. j\<in>supports 0 \<Longrightarrow> words 0 ! j = poly p (domains 0 ! j)"
   using paired_chain_constant_terminal_agreement[OF evidence terminal good large, of 0] by auto
 have sub: "supports 0 \<subseteq> {..<length (domains 0)}"
   using evidence unfolding paired_chain_evidence_def by auto
 show ?thesis by (rule evaluation_distance_of_agreement[OF sub degree agree])
qed

text \<open>A client supplies a cardinality envelope for its query projection. This
keeps the exact modulo-fiber arithmetic outside the chain induction and permits
other compression maps. The threshold is a maximum over its per-layer caps.\<close>

lemma paired_chain_residual_card:
 assumes evidence: "paired_chain_evidence degrees domains words supports challenges"
   and terminal: "words (length challenges) = replicate (length (domains (length challenges))) final_value"
   and good: "\<And>j. j < length challenges \<Longrightarrow>
     challenges ! j \<notin> paired_fold_bad_challenges (degrees (Suc j)) (domains (Suc j))
       (length (domains (Suc j))) (domains j) (words j) (ts j)"
   and initial: "supports 0 = Q"
   and fiber: "\<And>j. j < length challenges \<Longrightarrow> card Q \<le> envelope j (card (supports (Suc j)))"
   and mono: "\<And>j a b. j < length challenges \<Longrightarrow> a \<le> b \<Longrightarrow> envelope j a \<le> envelope j b"
   and threshold: "\<And>j. j < length challenges \<Longrightarrow>
     envelope j (length (domains (Suc j)) - Suc (ts j)) \<le> B"
   and far: "r < evaluation_code_distance (degrees 0) (domains 0) (nth (words 0))"
 shows "card Q \<le> max (length (domains 0) - Suc r) B"
proof (rule ccontr)
 assume "\<not> card Q \<le> max (length (domains 0) - Suc r) B"
 then have high: "max (length (domains 0) - Suc r) B < card Q" by arith
 have large: "length (domains (Suc j)) \<le> card (supports (Suc j))+ts j"
   if active: "j < length challenges" for j
 proof (rule ccontr)
   assume "\<not> length (domains (Suc j)) \<le> card (supports (Suc j))+ts j"
   then have small: "card (supports (Suc j)) \<le> length (domains (Suc j)) - Suc (ts j)"
     by arith
   have "card Q \<le> envelope j (card (supports (Suc j)))" by (rule fiber[OF active])
   also have "... \<le> envelope j (length (domains (Suc j)) - Suc (ts j))"
     by (rule mono[OF active small])
   also have "... \<le> B" by (rule threshold[OF active])
   finally show False using high by simp
 qed
 have sum: "evaluation_code_distance (degrees 0) (domains 0) (nth (words 0)) +
     card Q \<le> length (domains 0)"
   using paired_chain_distance_bound[OF evidence terminal good large]
   by (simp only: initial)
 show False using high sum far by arith
qed

text \<open>A pathwise split over explicit polynomials, degrees, domains and query
projections. The client supplies its actual fold degree law and sampled equations
at a good degree transition. Native polynomial root counting proves the residual
agreement cap; no hash state, transcript, authentication or probability model is
part of this theorem. Repeated query indices and an empty query family are allowed.\<close>

lemma polynomial_chain_bad_fold_or_residual:
  fixes polynomials :: "nat \<Rightarrow> 'f::idom poly"
    and folded :: "nat \<Rightarrow> 'c \<Rightarrow> 'f poly"
    and degrees :: "nat \<Rightarrow> nat"
    and domains :: "nat \<Rightarrow> 'f list"
    and sample :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and challenges :: "'c list"
    and query_count :: nat
  assumes start: "degrees 0 < degree (polynomials 0)"
    and terminal:
      "degree (polynomials (length challenges)) \<le> degrees (length challenges)"
    and degree_step:
      "\<And>i. i < length challenges \<Longrightarrow>
        degrees i = 2 * degrees (Suc i) + 1"
    and fold_degree:
      "\<And>i b. i < length challenges \<Longrightarrow>
        degree (folded i b) \<le> degree (polynomials i) div 2"
    and distinct_domains:
      "\<And>i. i < length challenges \<Longrightarrow> distinct (domains (Suc i))"
    and sampled:
      "\<And>i r. i < length challenges \<Longrightarrow>
        degrees i < degree (polynomials i) \<Longrightarrow>
        degree (polynomials (Suc i)) \<le> degrees (Suc i) \<Longrightarrow>
        degrees (Suc i) < degree (folded i (challenges ! i)) \<Longrightarrow>
        r < query_count \<Longrightarrow>
        sample r i < length (domains (Suc i)) \<and>
        poly (folded i (challenges ! i)) (domains (Suc i) ! sample r i) =
          poly (polynomials (Suc i)) (domains (Suc i) ! sample r i)"
  obtains (bad) i where
    "i < length challenges"
    "2 * degrees (Suc i) + 1 < degree (polynomials i)"
    "degree (folded i (challenges ! i)) \<le> degrees (Suc i)"
  | (residual) i where
    "i < length challenges"
    "degrees i < degree (polynomials i)"
    "degree (polynomials (Suc i)) \<le> degrees (Suc i)"
    "degrees (Suc i) < degree (folded i (challenges ! i))"
    "\<forall>r < query_count.
      sample r i \<in> {k. k < length (domains (Suc i)) \<and>
        poly (folded i (challenges ! i)) (domains (Suc i) ! k) =
          poly (polynomials (Suc i)) (domains (Suc i) ! k)}"
    "card {k. k < length (domains (Suc i)) \<and>
        poly (folded i (challenges ! i)) (domains (Suc i) ! k) =
          poly (polynomials (Suc i)) (domains (Suc i) ! k)} \<le>
      degree (polynomials i) div 2"
proof -
  let ?P = "\<lambda>i. degree (polynomials i) \<le> degrees i"
  have initial: "\<not> ?P 0" using start by simp
  obtain i where active: "i < length challenges"
    and high: "\<not> ?P i" and low: "?P (Suc i)"
    using first_true_transition[OF initial terminal] by blast
  have current_high: "degrees i < degree (polynomials i)" using high by simp
  show thesis
  proof (cases "degree (folded i (challenges ! i)) \<le> degrees (Suc i)")
    case True
    have high_step: "2 * degrees (Suc i) + 1 < degree (polynomials i)"
      using high degree_step[OF active] by simp
    show thesis by (rule bad[OF active high_step True])
  next
    case False
    then have folded_high:
        "degrees (Suc i) < degree (folded i (challenges ! i))" by simp
    have agreement:
        "\<forall>r < query_count.
          sample r i \<in> {k. k < length (domains (Suc i)) \<and>
            poly (folded i (challenges ! i)) (domains (Suc i) ! k) =
              poly (polynomials (Suc i)) (domains (Suc i) ! k)}"
      using sampled[OF active current_high low folded_high] by simp
    have cap:
        "card {k. k < length (domains (Suc i)) \<and>
            poly (folded i (challenges ! i)) (domains (Suc i) ! k) =
              poly (polynomials (Suc i)) (domains (Suc i) ! k)} \<le>
          degree (polynomials i) div 2"
      by (rule polynomial_evaluation_residual_agreement_bound[
        OF distinct_domains[OF active] low folded_high fold_degree[OF active]])
    show thesis
      by (rule residual[OF active _ low folded_high agreement cap])
        (use high in simp)
  qed
qed

end
