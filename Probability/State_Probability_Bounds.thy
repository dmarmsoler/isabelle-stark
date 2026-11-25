(*  Title:      State_Probability_Bounds.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory State_Probability_Bounds
imports Native_State_Interface Conditional_Probability Replay_Reduction
begin

text \<open>Native SPMF observation and transport rules. Existing qualified declarations remain stable for protocol and independent clients.\<close>

setup \<open>Sign.root_path #> Sign.add_path "Probability_WP_Bounds"\<close>




setup \<open>Native_Probability_Visibility.restore\<close>


text \<open>Pointwise state growth composes along actual supported executions.
Failure supplies no final state; no losslessness or independence premise is used.\<close>

lemma supported_state_growth_bind:
  fixes V :: "'s \<Rightarrow> nat"
  assumes outcome: "Some (y,t) \<in> set_pmf ((m \<bind> k) s)"
    and head: "\<And>s x u. Some (x,u) \<in> set_pmf (m s) \<Longrightarrow> V u \<le> V s + a"
    and tail: "\<And>x u y t. Some (y,t) \<in> set_pmf (k x u) \<Longrightarrow> V t \<le> V u + b"
  shows "V t \<le> V s + (a+b)"
proof -
  obtain x u where first: "Some (x,u) \<in> set_pmf (m s)"
    and second: "Some (y,t) \<in> set_pmf (k x u)"
    using outcome by (rule set_pmf_bindE)
  show ?thesis using head[OF first] tail[OF second] by arith
qed


lemma wp_le_const_on_support:
  assumes "\<And>out. out\<in>set_pmf (m s) \<Longrightarrow> Q out\<le>C"
  shows "wp m Q s\<le>C"
  using wp_mono_on_support[OF assms] by simp

lemma wp_sum_list_le:
  assumes bounds: "\<And>i. i\<in>set xs \<Longrightarrow> wp m (F i) s\<le>B i"
  shows "wp m (\<lambda>out. sum_list (map (\<lambda>i. F i out) xs)) s\<le>sum_list (map B xs)"
  using bounds by (induction xs) (auto simp: wp_add intro: add_mono)

lemma wp_guarded_sum_list_le:
  assumes bounds: "\<And>i. i\<in>set xs \<Longrightarrow>
    wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
      if P x t then F i x t else 0) s\<le>B i"
  shows "wp m (\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
    if P x t then sum_list (map (\<lambda>i. F i x t) xs) else 0) s\<le>sum_list (map B xs)"
proof -
  have eq: "(\<lambda>out. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
      if P x t then sum_list (map (\<lambda>i. F i x t) xs) else 0) =
    (\<lambda>out. sum_list (map (\<lambda>i. case out of None \<Rightarrow> 0 | Some(x,t) \<Rightarrow>
      if P x t then F i x t else 0) xs))"
    by (rule ext) (auto split: option.splits prod.splits)
  show ?thesis unfolding eq by (rule wp_sum_list_le) (rule bounds, assumption)
qed

lemma wp_bind_result_map:
  "wp (m \<bind> (\<lambda>x. Prob_Monad.return (f x))) Q s =
    wp m (\<lambda>out. case out of None \<Rightarrow> Q None
      | Some (x,t) \<Rightarrow> Q (Some (f x,t))) s"
  unfolding wp_bind
  by (rule arg_cong[where f="\<lambda>R. wp m R s"], rule ext)
     (simp add: wp_return split: option.splits prod.splits)

lemma sm_bind_result_map:
  "(m \<bind> (\<lambda>x. Prob_Monad.return (f x))) s =
    map_pmf (map_option (map_prod f id)) (m s)"
  by (simp add: sm_bind_def return_def map_spmf_conv_bind_spmf split_def map_prod_def)

lemma sm_projection_spmf:
 assumes projection: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
 shows "map_spmf (map_prod f id) (m s) = n s"
 using fun_cong[OF projection, of s]
 by (simp only: sm_bind_result_map)

lemma wp_event_bind_result_map_image:
  "wp_event (m \<bind> (\<lambda>x. Prob_Monad.return (f x))) P s =
    wp_event m (P \<circ> map_option (map_prod f id)) s"
  unfolding wp_event_def sm_bind_result_map
  by (simp add: vimage_def o_def)

lemma wp_event_bind_result_map:
  "wp_event (m \<bind> (\<lambda>x. Prob_Monad.return (f x))) P s =
    wp_event m (\<lambda>out. case out of None \<Rightarrow> P None
      | Some (x,t) \<Rightarrow> P (Some (f x,t))) s"
  unfolding wp_event_bind_result_map_image
  by (rule arg_cong[where f="\<lambda>Q. wp_event m Q s"], rule ext)
     (simp split: option.splits prod.splits)

definition outcome_state_event
  :: "bool \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a \<times> 's) option \<Rightarrow> bool"
where
  "outcome_state_event b E out \<longleftrightarrow>
    (case out of None \<Rightarrow> b | Some (_,t) \<Rightarrow> E t)"

lemma sm_bind_projection:
  assumes projection: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
  shows "m \<bind> (\<lambda>x. k (f x)) = n \<bind> k"
  using arg_cong[OF projection, where f="\<lambda>p. p \<bind> k"]
  by (simp add: sm_bind_assoc)

lemma wp_event_state_bind_return:
  "wp_event (m \<bind> (\<lambda>x. Prob_Monad.return (f x))) (outcome_state_event b E) s =
    wp_event m (outcome_state_event b E) s"
proof -
  have eq: "outcome_state_event b E \<circ> map_option (map_prod f id) = outcome_state_event b E"
    by (rule ext) (simp add: outcome_state_event_def split: option.splits prod.splits)
  show ?thesis by (simp only: wp_event_bind_result_map_image eq)
qed

lemma wp_event_state_projection:
  assumes projection: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
  shows "wp_event n (outcome_state_event b E) s = wp_event m (outcome_state_event b E) s"
  unfolding projection[symmetric] by (rule wp_event_state_bind_return)

lemma sm_projection_compose:
  assumes first: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
    and second: "n \<bind> (\<lambda>y. Prob_Monad.return (g y)) = p"
  shows "m \<bind> (\<lambda>x. Prob_Monad.return (g (f x))) = p"
  using sm_bind_projection[OF first, where k="\<lambda>y. Prob_Monad.return (g y)"] second by simp

lemma wp_event_projection:
  assumes projection: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
  shows "wp_event n P s = wp_event m (P \<circ> map_option (map_prod f id)) s"
  unfolding projection[symmetric] by (rule wp_event_bind_result_map_image)

lemma sm_projection_support:
  assumes projection: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
  shows "set_pmf (n s) =
    image (map_option (map_prod f id)) (set_pmf (m s))"
  unfolding projection[symmetric] sm_bind_result_map by simp

lemma sm_projection_outcome:
  assumes projection: "m \<bind> (\<lambda>x. Prob_Monad.return (f x)) = n"
    and outcome: "Some (x,t)\<in>set_pmf (m s)"
  shows "Some (f x,t)\<in>set_pmf (n s)"
  using imageI[OF outcome, where f="map_option (map_prod f id)"]
  by (simp add: sm_projection_support[OF projection])

lemma wp_event_mono_on_support:
  assumes "\<And>out. out\<in>set_pmf (m s) \<Longrightarrow> P out \<Longrightarrow> Q out"
  shows "wp_event m P s\<le>wp_event m Q s"
  unfolding wp_event_def
  by (rule measure_pmf.finite_measure_mono_AE)
     (use assms in \<open>auto simp: AE_measure_pmf_iff\<close>)

lemma wp_event_union_bound:
  "wp_event m (\<lambda>out. P out \<or> Q out) s \<le> wp_event m P s+wp_event m Q s"
proof -
  have eq: "{out. P out\<or>Q out}={out. P out}\<union>{out. Q out}" by auto
  show ?thesis unfolding wp_event_def eq
    by (rule measure_Un_le) simp_all
qed

lemma wp_event_finite_UN_bound:
  assumes fin: "finite A"
    and bounds: "\<And>a. a\<in>A \<Longrightarrow> wp_event m (P a) s\<le>C a"
  shows "wp_event m (\<lambda>out. \<exists>a\<in>A. P a out) s\<le>(\<Sum>a\<in>A. C a)"
proof -
  have eq: "{out. \<exists>a\<in>A. P a out}=(\<Union>a\<in>A. {out. P a out})" by auto
  have "wp_event m (\<lambda>out. \<exists>a\<in>A. P a out) s \<le> (\<Sum>a\<in>A. wp_event m (P a) s)"
    unfolding wp_event_def eq by (rule measure_UNION_le[OF fin]) simp
  also have "...\<le>(\<Sum>a\<in>A. C a)" by (rule sum_mono) (rule bounds)
  finally show ?thesis .
qed

lemma wp_event_bind_le_const:
  assumes none: "\<not>Q None"
    and tails: "\<And>x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow> wp_event (k x) Q t\<le>C"
    and nonneg: "0\<le>C"
  shows "wp_event (m \<bind> k) Q s\<le>C"
proof -
  have "ennreal (wp_event (m \<bind> k) Q s)\<le>ennreal C"
    unfolding wp_event_expectation wp_bind
    by (rule wp_le_const_on_support)
       (use none tails nonneg in \<open>auto simp: wp_event_expectation[symmetric]
         intro: ennreal_leI split: option.splits prod.splits\<close>)
  then show ?thesis using nonneg by simp
qed
lemma wp_event_success:
  assumes none: "\<not>E None"
  shows "wp_event m E s=Sigma_Algebra.measure (measure_spmf (m s)) {r. E (Some r)}"
proof -
  have eq: "{out. E out}=image Some {r. E (Some r)}"
      proof (rule set_eqI)
    fix out
    show "out\<in>{out. E out} \<longleftrightarrow> out\<in>image Some {r. E (Some r)}"
      using none by (cases out) auto
  qed
  show ?thesis by (simp only: wp_event_def measure_measure_spmf_conv_measure_pmf eq)
qed

lemma wp_event_success_le:
  "Sigma_Algebra.measure (measure_spmf (m s)) {r. E (Some r)}\<le>wp_event m E s"
  unfolding wp_event_def measure_measure_spmf_conv_measure_pmf
  by (rule measure_pmf.finite_measure_mono_AE) auto

lemma wp_of_return_spmf:
  assumes "m s=return_spmf (x,t)"
  shows "wp m F s=F (Some (x,t))"
  using assms by (simp add: wp_def)



lemma wp_event_conditional_bound:
  assumes none: "\<not>E None"
    and transport: "\<And>out. out\<in>set_pmf (m s) \<Longrightarrow> E out \<Longrightarrow> A out"
    and budget: "wp_event m A s\<le>cost"
    and cap: "(\<exists>out\<in>set_pmf (m s). E out) \<Longrightarrow> cost\<le>C"
    and nonneg: "0\<le>C"
  shows "wp_event m E s\<le>C"
proof -
  have budget': "Sigma_Algebra.measure (measure_spmf (m s)) {r. A (Some r)}\<le>cost"
    by (rule order_trans[OF wp_event_success_le budget])
  have "Sigma_Algebra.measure (measure_spmf (m s)) {r. E (Some r)}\<le>C"
    apply (rule spmf_event_conditional_bound[OF nonneg _ budget'])
     apply (auto intro: transport simp: in_set_spmf)[1]
    apply (rule cap)
    by (auto simp: in_set_spmf)
  then show ?thesis by (simp only: wp_event_success[where E=E, OF none])
qed

lemma wp_event_bind_union_bound:
  assumes none: "\<not>E None" "\<not>A None" "\<And>x t. \<not>D x t None"
    and split: "\<And>x t y u. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow>
      Some (y,u)\<in>set_pmf (k x t) \<Longrightarrow>
      E (Some (y,u)) \<Longrightarrow> A (Some (x,t))\<or>D x t (Some (y,u))"
    and head: "wp_event m A s\<le>a"
    and tail: "\<And>x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow>
      \<not>A (Some (x,t)) \<Longrightarrow> wp_event (k x) (D x t) t\<le>b"
    and nonneg: "0\<le>b"
  shows "wp_event (m \<bind> k) E s\<le>a+b"
proof -
  have "Sigma_Algebra.measure (measure_spmf ((m \<bind> k) s)) {r. E (Some r)}\<le>a+b"
    unfolding Prob_Monad.sm_bind_def
    by (rule spmf_event_bind_union_bound[where A="\<lambda>r. A (Some r)"
          and D="\<lambda>(x,t) r. D x t (Some r)"])
       (use assms in \<open>auto simp: wp_event_success[symmetric] in_set_spmf
         split: prod.splits dest: split\<close>)
  then show ?thesis by (simp only: wp_event_success[where E=E, OF none(1)])
qed

lemma supported_round_replay:
  fixes build :: "nat \<Rightarrow> nat \<Rightarrow> 'b list \<Rightarrow> ('r list \<times> 'b list,
    's) state_monad"
    and step :: "nat \<Rightarrow> 'b list \<Rightarrow> ('r \<times> 'b, 's) state_monad"
    and read :: "('b \<times> 'r, 's) state_monad"
    and observe :: "'s \<Rightarrow> 'o" and stream :: "'s \<Rightarrow> 'r list"
    and extends :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes zero: "\<And>i bs. build i 0 bs = return ([],bs)"
    and suc: "\<And>i n bs. build i (Suc n) bs =
      step i bs \<bind> (\<lambda>(r,b).
        build (Suc i) n (bs @ [b]) \<bind> (\<lambda>(rs,bs'). return (r # rs,bs')))"
    and refl: "\<And>s. extends s s"
    and trans: "\<And>s t u. extends s t \<Longrightarrow> extends t u \<Longrightarrow> extends s u"
    and build_ext: "\<And>i n bs rs bs' s t.
      i + n \<le> L \<Longrightarrow> Some ((rs,bs'),t) \<in> set_pmf ((build i n bs) s)
      \<Longrightarrow> extends s t"
    and round: "\<And>i bs r b s t v v' b' r' rest.
      i < L \<Longrightarrow> Some ((r,b),t) \<in> set_pmf ((step i bs) s)
      \<Longrightarrow> extends t v
      \<Longrightarrow> observe v = observe s \<Longrightarrow> stream v = r # rest
      \<Longrightarrow> Some ((b',r'),v') \<in> set_pmf (read v)
      \<Longrightarrow> b' = b \<and> r' = r \<and> observe v' = observe t \<and>
        stream v' = rest \<and> extends v v'"
    and bound: "i + n \<le> L"
    and builder: "Some ((roots,bs'),sent) \<in> set_pmf ((build i n bs) s)"
    and extension: "extends sent v" and observed: "observe v = observe s"
    and prefix: "stream v = roots @ rest"
    and verifier: "Some (pairs,v') \<in> set_pmf ((ntimes read n) v)"
  shows "\<exists>challenges. bs' = bs @ challenges \<and> pairs = zip challenges roots \<and>
    observe v' = observe sent \<and> stream v' = rest \<and> extends v v'"
  using bound builder extension observed prefix verifier
proof (induction n arbitrary: i bs roots bs' sent s v v' pairs rest)
  case 0
  then show ?case by (auto simp: zero Prob_Monad.return_def in_set_spmf[symmetric] intro: refl)
next
  case (Suc n)
  from Suc.prems(2) obtain r b t rs tail where
    head: "Some ((r,b),t) \<in> set_pmf ((step i bs) s)"
    and suffix: "Some ((rs,tail),sent) \<in>
      set_pmf ((build (Suc i) n (bs @ [b])) t)"
    and roots: "roots = r # rs" and result: "bs' = tail"
    unfolding suc unfolding in_set_spmf[symmetric] Prob_Monad.sm_bind_def
    by (auto simp: Prob_Monad.sm_bind_def Prob_Monad.return_def set_bind_spmf split: prod.splits)
  from Suc.prems(6) obtain b' r' mid ps where
    read_head: "Some ((b',r'),mid) \<in> set_pmf (read v)"
    and read_tail: "Some (ps,v') \<in> set_pmf ((ntimes read n) mid)"
    and pairs: "pairs = (b',r') # ps"
    unfolding in_set_spmf[symmetric] Prob_Monad.sm_bind_def
    by (auto simp: Prob_Monad.sm_bind_def Prob_Monad.return_def set_bind_spmf split: prod.splits)
  have index: "i < L" and tail_bound: "Suc i + n \<le> L"
    using Suc.prems(1) by simp_all
  have tail_ext: "extends t sent" by (rule build_ext[OF tail_bound suffix])
  have head_ext: "extends t v"
    by (rule trans[OF tail_ext Suc.prems(3)])
  have head_sync: "b' = b \<and> r' = r \<and> observe mid = observe t \<and>
      stream mid = rs @ rest \<and> extends v mid"
    by (rule round[OF index head head_ext Suc.prems(4) _ read_head])
      (use Suc.prems(5) roots in simp)
  have extension_mid: "extends sent mid"
    by (rule trans[OF Suc.prems(3)]) (use head_sync in simp)
  have tail_sync: "\<exists>cs. tail = (bs @ [b]) @ cs \<and> ps = zip cs rs \<and>
      observe v' = observe sent \<and> stream v' = rest \<and> extends mid v'"
    by (rule Suc.IH[OF tail_bound suffix extension_mid _ _ read_tail])
      (use head_sync in simp_all)
  from tail_sync obtain cs where tail: "tail = (bs @ [b]) @ cs"
    and ps: "ps = zip cs rs" and final: "observe v' = observe sent"
    and stream: "stream v' = rest" and ext: "extends mid v'" by blast
  have ext': "extends v v'"
    by (rule trans[OF _ ext]) (use head_sync in simp)
  show ?case
    by (rule exI[of _ "b # cs"])
      (use roots result pairs head_sync tail ps final stream ext' in simp)
qed

lemma supported_round_invariant:
  fixes build :: "nat \<Rightarrow> nat \<Rightarrow> 'b list \<Rightarrow>
      ('r list \<times> 'b list,'s) state_monad"
    and step :: "nat \<Rightarrow> 'b list \<Rightarrow> ('r \<times> 'b,'s) state_monad"
    and R :: "'r list \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bool"
  assumes zero: "\<And>i bs. build i 0 bs = return ([],bs)"
    and suc: "\<And>i n bs. build i (Suc n) bs =
      step i bs \<bind> (\<lambda>(r,b).
        build (Suc i) n (bs @ [b]) \<bind> (\<lambda>(rs,bs'). return (r # rs,bs')))"
    and empty: "\<And>s. R [] s s"
    and append: "\<And>xs ys s mid t. R xs s mid \<Longrightarrow> R ys mid t
      \<Longrightarrow> R (xs @ ys) s t"
    and one: "\<And>i bs r b s t. i < L \<Longrightarrow>
      Some ((r,b),t) \<in> set_pmf ((step i bs) s) \<Longrightarrow> R [r] s t"
    and bound: "i + n \<le> L"
    and outcome: "Some ((roots,bs'),t) \<in> set_pmf ((build i n bs) s)"
  shows "length roots = n \<and> R roots s t"
  using bound outcome
proof (induction n arbitrary: i bs roots bs' s t)
  case 0
  then show ?case by (auto simp: zero Prob_Monad.return_def in_set_spmf[symmetric] intro: empty)
next
  case (Suc n)
  from Suc.prems(2) obtain r b mid rs tail where
    head: "Some ((r,b),mid) \<in> set_pmf ((step i bs) s)"
    and suffix: "Some ((rs,tail),t) \<in>
      set_pmf ((build (Suc i) n (bs @ [b])) mid)"
    and roots: "roots = r # rs"
    unfolding suc in_set_spmf[symmetric] Prob_Monad.sm_bind_def
    by (auto simp: Prob_Monad.sm_bind_def Prob_Monad.return_def set_bind_spmf split: prod.splits)
  have index: "i < L" and tail_bound: "Suc i + n \<le> L"
    using Suc.prems(1) by simp_all
  have head_R: "R [r] s mid" by (rule one[OF index head])
  have tail_R: "length rs = n \<and> R rs mid t"
    by (rule Suc.IH[OF tail_bound suffix])
  have "R ([r] @ rs) s t" by (rule append[OF head_R conjunct2[OF tail_R]])
  then show ?case using roots tail_R by simp
qed

lemma native_event_ledger_bound:
  assumes cover: "\<And>x. x\<in>set_pmf (m s) \<Longrightarrow> E x \<Longrightarrow>
      \<exists>(A,c)\<in>set ledger. A x"
    and bounds: "\<And>A c. (A,c)\<in>set ledger \<Longrightarrow>
      wp_event m A s\<le>c"
  shows "wp_event m E s\<le>sum_list (map snd ledger)"
  unfolding wp_event_def
  by (rule Replay_Reduction.experiment_ledger_bound[OF cover bounds[unfolded wp_event_def]])

lemma native_event_list_bound:
  assumes cover: "\<And>out. out\<in>set_pmf (m s) \<Longrightarrow> E out \<Longrightarrow> \<exists>A\<in>set Es. A out"
  shows "wp_event m E s\<le>sum_list (map (\<lambda>A. wp_event m A s) Es)"
proof -
  have "wp_event m E s\<le>
      sum_list (map snd (map (\<lambda>A. (A,wp_event m A s)) Es))"
    by (rule native_event_ledger_bound) (use cover in auto)
  then show ?thesis by (simp add: o_def)
qed







lemma wp_ext:
  assumes "\<And>F s. wp m F s = wp n F s"
  shows "m=n"
  by (rule ext, rule pmf_nn_integral_ext) (use assms in \<open>simp add: wp_def\<close>)



lemma pmf_nn_integral_le_const:
  assumes "\<And>x. x\<in>set_pmf d \<Longrightarrow> F x\<le>c"
  shows "nn_integral (measure_pmf d) F\<le>c"
proof -
  have "nn_integral (measure_pmf d) F\<le>nn_integral (measure_pmf d) (\<lambda>_. c)"
    by (rule nn_integral_mono_AE) (use assms in \<open>auto simp: AE_measure_pmf_iff\<close>)
  then show ?thesis by simp
qed

lemma lift_bind_apply:
  "(sm_bind (Prob_Monad.lift d) k) s=bind_pmf(d s)(\<lambda>x. k x s)"
  by(simp add: Prob_Monad.sm_bind_def Prob_Monad.lift_def bind_spmf_def spmf_of_pmf_def
    bind_map_pmf bind_return_pmf bind_assoc_pmf split_def)

lemma integrable_event_family:
  "integrable (measure_pmf d) (\<lambda>x. wp_event(k x) E s)"
  by(rule measure_pmf.integrable_const_bound[where B=1]) auto

lemma wp_event_lift_bind:
  "wp_event(sm_bind (Prob_Monad.lift d) k) E s =
    measure_pmf.expectation (d s) (\<lambda>x. wp_event(k x) E s)"
proof -
  have "ennreal(wp_event(sm_bind (Prob_Monad.lift d) k) E s) =
    nn_integral (measure_pmf(d s)) (\<lambda>x. ennreal(wp_event(k x) E s))"
    by(simp add:wp_event_expectation wp_bind wp_lift)
  then have "wp_event(sm_bind (Prob_Monad.lift d) k) E s =
      enn2real(nn_integral (measure_pmf(d s)) (\<lambda>x. ennreal(wp_event(k x) E s)))"
      by (metis enn2real_ennreal wp_event_nonneg)
  also have "... = measure_pmf.expectation (d s) (\<lambda>x. wp_event(k x) E s)"
    by (rule enn2real_nn_integral_eq_integral) auto
  finally show ?thesis .
qed



text \<open>Native state computations may return event lists without changing their
representation. Erasure is equality of whole computations, including failure.
Support composition is separate from potential bounds, whose failure score is
zero. Protocol histories and potential admissibility remain client obligations.\<close>

lemma logged_bind_erase:
  "(L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys)))) \<bind>
      (\<lambda>(y,es). return y) =
    (L \<bind> (\<lambda>(x,xs). return x)) \<bind> (\<lambda>x. K x \<bind> (\<lambda>(y,ys). return y))"
  by (simp add: sm_bind_assoc split_def)

lemma logged_bind_outcome:
  assumes out: "Some ((z,es),t) \<in> set_pmf
    ((L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys)))) s)"
  obtains x xs u ys where
    "Some ((x,xs),u) \<in> set_pmf (L s)"
    "Some ((z,ys),t) \<in> set_pmf ((K x) u)" "es=xs@ys"
  using out by (auto elim!: set_pmf_bindE)

lemma logged_bind_trace:
  assumes head: "\<And>s x es t. Some ((x,es),t) \<in> set_pmf (L s) \<Longrightarrow>
      R s es t \<and> length es \<le> q"
    and tail: "\<And>x s y es t. Some ((y,es),t) \<in> set_pmf ((K x) s) \<Longrightarrow>
      R s es t \<and> length es \<le> r"
    and append: "\<And>s xs u ys t. R s xs u \<Longrightarrow> R u ys t \<Longrightarrow> R s (xs@ys) t"
    and out: "Some ((z,es),t) \<in> set_pmf
      ((L \<bind> (\<lambda>(x,xs). K x \<bind> (\<lambda>(y,ys). return (y,xs@ys)))) s)"
  shows "R s es t \<and> length es \<le> q+r"
proof -
  obtain x xs u ys where first: "Some ((x,xs),u) \<in> set_pmf (L s)"
    and second: "Some ((z,ys),t) \<in> set_pmf ((K x) u)" and es: "es=xs@ys"
    by (rule logged_bind_outcome[OF out])
  show ?thesis using head[OF first] tail[OF second]
    by (auto simp: es intro: append)
qed

lemma logged_potential_bind:
  fixes L :: "('a \<times> 'e list,'s) state_monad"
    and K :: "'a \<Rightarrow> ('b \<times> 'e list,'s) state_monad"
    and V :: "nat \<Rightarrow> 'e list \<Rightarrow> 's \<Rightarrow> ennreal"
  assumes head: "\<And>n hist s. wp L
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> V n (hist@es) t) s
      \<le> V (q+n) hist s"
    and tail: "\<And>x n hist s. wp (K x)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> V n (hist@es) t) s
      \<le> V (r+n) hist s"
  shows "wp (sm_bind L (\<lambda>(x,xs). sm_bind (K x) (\<lambda>(y,ys). return (y,xs@ys))))
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> V n (hist@es) t) s
      \<le> V (q+r+n) hist s"
proof -
  have cont: "wp (sm_bind (K x) (\<lambda>(y,ys). return (y,xs@ys)))
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> V n (hist@es) t) u
      \<le> V (r+n) (hist@xs) u" for x xs u
  proof -
    have mapped: "wp (sm_bind (K x) (\<lambda>(y,ys). return (y,xs@ys)))
        (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> V n (hist@es) t) u =
      wp (K x) (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,ys),t) \<Rightarrow>
        V n ((hist@xs)@ys) t) u"
      unfolding split_def wp_bind_result_map
      by (rule arg_cong[where f="\<lambda>Q. wp (K x) Q u"], rule ext)
        (auto split: option.splits prod.splits)
    show ?thesis unfolding mapped by (rule tail)
  qed
  have "wp (sm_bind L (\<lambda>(x,xs). sm_bind (K x) (\<lambda>(y,ys). return (y,xs@ys))))
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> V n (hist@es) t) s
      \<le> wp L (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,xs),t) \<Rightarrow>
        V (r+n) (hist@xs) t) s"
    unfolding wp_bind
    by (rule wp_mono_on_support) (use cont in \<open>auto split: option.splits prod.splits\<close>)
  also have "\<dots> \<le> V (q+(r+n)) hist s" by (rule head)
  finally show ?thesis by (simp add: add.assoc)
qed

lemma observed_logged_potential_bind:
  fixes observe :: "'s \<Rightarrow> 'c" and P :: "nat \<Rightarrow> 'e list \<Rightarrow> 'c \<Rightarrow> ennreal"
  assumes head: "\<And>n hist s. wp L
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((x,es),t) \<Rightarrow> P n (hist@es) (observe t)) s
      \<le> P (q+n) hist (observe s)"
    and tail: "\<And>x n hist s. wp (K x)
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> P n (hist@es) (observe t)) s
      \<le> P (r+n) hist (observe s)"
  shows "wp (sm_bind L (\<lambda>(x,xs). sm_bind (K x) (\<lambda>(y,ys). return (y,xs@ys))))
      (\<lambda>out. case out of None \<Rightarrow> 0 | Some ((y,es),t) \<Rightarrow> P n (hist@es) (observe t)) s
      \<le> P (q+r+n) hist (observe s)"
  by (rule logged_potential_bind[where V="\<lambda>n hist s. P n hist (observe s)",
      OF head tail])


text \<open>An asserted size limit transports a bounded program cost under any fixed
result-type interpretation. The rejected branch requires its actual failure
cost. Interpretations supply their own monotonicity and exact prefix cost;
no logging, query or range budgets are identified.\<close>

lemma guarded_list_program_cost:
  fixes cost :: "nat \<Rightarrow> ('a,'s) state_monad \<Rightarrow> bool"
    and charges :: "nat list"
  assumes failure: "cost (sum_list charges + overhead * limit) throw"
    and weaken: "\<And>q r m. q \<le> r \<Longrightarrow> cost q m \<Longrightarrow> cost r m"
    and prefix: "n \<le> limit \<Longrightarrow> cost (sum_list (take n charges) + overhead * n) m"
  shows "cost (sum_list charges + overhead * limit)
    (assert (n \<le> limit) \<bind> (\<lambda>_. m))"
proof (cases "n \<le> limit")
  case True
  have take_le: "sum_list (take n charges) \<le> sum_list charges"
    using sum_list_append[of "take n charges" "drop n charges"] by simp
  have le: "sum_list (take n charges) + overhead * n \<le>
      sum_list charges + overhead * limit"
    using True take_le by (auto intro: add_mono mult_left_mono)
  have "cost (sum_list charges + overhead * limit) m"
    by (rule weaken[OF le prefix[OF True]])
  then show ?thesis using True by (simp add: assert_def)
next
  case False
  then show ?thesis using failure by (simp add: assert_def)
qed

text \<open>Generic success-event and support rules are independent of any protocol locale. The head-event rule retains its failure implication; the product rule explicitly rejects failure.\<close>

lemma wp_event_union_bound4:
  fixes A B C D :: "('x \<times> 's) option \<Rightarrow> bool"
  shows
    "wp_event m (\<lambda>out. A out \<or> B out \<or> C out \<or> D out) s \<le>
      wp_event m A s + wp_event m B s + wp_event m C s + wp_event m D s"
proof -
  have "wp_event m (\<lambda>out. A out \<or> B out \<or> C out \<or> D out) s \<le>
      wp_event m A s + wp_event m (\<lambda>out. B out \<or> C out \<or> D out) s"
    by (rule wp_event_union_bound)
  also have "... \<le> wp_event m A s +
      (wp_event m B s + wp_event m (\<lambda>out. C out \<or> D out) s)"
    by (rule add_left_mono) (rule wp_event_union_bound)
  also have "... \<le> wp_event m A s +
      (wp_event m B s + (wp_event m C s + wp_event m D s))"
    by (intro add_left_mono) (rule wp_event_union_bound)
  finally show ?thesis by (simp add: add.assoc)
qed
lemma wp_event_pos_imp_exists_support:
  assumes "0<wp_event m P s"
  obtains out where "out\<in>set_pmf (m s)" "P out"
proof -
  have "wp_event m P s\<noteq>0" using assms by linarith
  then obtain out where "out\<in>set_pmf (m s)" "P out"
    using wp_event_zero_iff[of m P s] by blast
  then show ?thesis by (rule that)
qed
lemma wp_event_bind_bound_by_head_event:
  assumes m_bound: "wp_event m P s\<le>C"
    and none_imp: "Q None \<Longrightarrow> P None"
    and cont_imp: "\<And>x t out. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow>
      out\<in>set_pmf (k x t) \<Longrightarrow> Q out \<Longrightarrow> P (Some (x,t))"
  shows "wp_event (m \<bind> k) Q s\<le>C"
proof -
  have "ennreal (wp_event (m \<bind> k) Q s)\<le>ennreal (wp_event m P s)"
    unfolding wp_event_expectation wp_bind
    by (rule wp_mono_on_support)
       (use none_imp cont_imp in
         \<open>auto simp: wp_zero_iff intro!: wp_le_const_on_support split: option.splits prod.splits\<close>)
  then have "wp_event (m \<bind> k) Q s\<le>wp_event m P s" by simp
  then show ?thesis using m_bound by (rule order_trans)
qed
lemma wp_event_bind_bound_by_head_and_cont:
  assumes none: "\<not>Q None"
    and cont_zero: "\<And>x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow>
      \<not>P (Some (x,t)) \<Longrightarrow> wp_event (k x) Q t=0"
    and cont_bound: "\<And>x t. Some (x,t)\<in>set_pmf (m s) \<Longrightarrow>
      P (Some (x,t)) \<Longrightarrow> wp_event (k x) Q t\<le>D"
    and nonneg: "0\<le>D"
  shows "wp_event (m \<bind> k) Q s\<le>wp_event m P s*D"
proof -
  have bound: "ennreal (wp_event (m \<bind> k) Q s)\<le>
      wp m (\<lambda>out. (if P out then 1 else 0)*ennreal D) s"
    unfolding wp_event_expectation wp_bind
    by (rule wp_mono_on_support)
       (use none cont_zero cont_bound in
         \<open>auto simp: wp_event_expectation[symmetric] intro: ennreal_leI
           split: option.splits prod.splits if_splits\<close>)
  have eq: "wp m (\<lambda>out. (if P out then 1 else 0)*ennreal D) s =
      ennreal (wp_event m P s*D)"
    by (simp add: nonneg mult.commute wp_scale wp_event_expectation[symmetric] ennreal_mult)
  have pos: "0\<le>wp_event m P s*D"
    by (intro mult_nonneg_nonneg wp_event_nonneg nonneg)
  show ?thesis using bound unfolding eq by (simp add: pos)
qed
lemma set_pmf_bindI:
  assumes head: "Some (x,t)\<in>set_pmf (m s)" and tail: "out\<in>set_pmf (k x t)"
  shows "out\<in>set_pmf ((m \<bind> k) s)"
  using head tail by (auto simp: Prob_Monad.sm_bind_def bind_spmf_def
    split: option.splits prod.splits intro!: bexI[where x="Some (x,t)"])
lemma wp_event_mono:
  assumes "\<And>out. P out \<Longrightarrow> Q out"
  shows "wp_event m P s\<le>wp_event m Q s"
  by (rule Probability_WP_Bounds.wp_event_mono_on_support) (use assms in auto)

text \<open>Repeated projections preserve whole computations. Cached successful steps debit credit; fresh steps use their proved event cap, without independent-trial or losslessness assumptions.\<close>

lemma ntimes_projection:
  fixes annotated :: "('x, 's) state_monad"
    and actual :: "('y, 's) state_monad"
  assumes one_step:
    "annotated \<bind> (\<lambda>x. return (project x)) = actual"
  shows
    "ntimes annotated n \<bind> (\<lambda>xs. return (map project xs)) =
      ntimes actual n"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have tail: "ntimes annotated n \<bind> (\<lambda>xs. return (x # map project xs)) =
      ntimes actual n \<bind> (\<lambda>ys. return (x # ys))" for x
    using sm_bind_projection[OF Suc.IH, where k="\<lambda>ys. return (x # ys)"] by simp
  have head: "annotated \<bind> (\<lambda>x. ntimes actual n \<bind> (\<lambda>ys. return (project x # ys))) =
      actual \<bind> (\<lambda>x. ntimes actual n \<bind> (\<lambda>ys. return (x # ys)))"
    by (rule sm_bind_projection[OF one_step])
  show ?case by (simp only: ntimes.simps sm_bind_assoc sm_bind_return_left list.map tail head)
qed
lemma ntimes_projection_cont:
  fixes annotated :: "('x, 's) state_monad"
    and actual :: "('y, 's) state_monad"
  assumes one_step:
    "annotated \<bind> (\<lambda>x. return (project x)) = actual"
  shows
    "ntimes annotated n \<bind>
        (\<lambda>xs. k (map project xs)) =
      ntimes actual n \<bind> k"
  by (rule sm_bind_projection[OF ntimes_projection[OF one_step]])

lemma prob_power_nat_diff_antitone:
  fixes p :: real
  assumes p_le: "p \<le> 1"
    and ab: "a \<le> b"
    and p_nonneg: "0 \<le> p"
  shows "p ^ (n - a) \<le> p ^ (n - b)"
proof -
  have diff: "n - b \<le> n - a"
    using ab by simp
  show ?thesis
    by (rule power_decreasing[OF diff]) (simp_all add: p_le p_nonneg)
qed
lemma prob_mult_power_nat_diff_le:
  fixes p :: real
  assumes p_le: "p \<le> 1"
  shows "p * p ^ (n - k) \<le> p ^ (Suc n - k)"
proof (cases "k \<le> n")
  case True
  have diff: "Suc n - k = Suc (n - k)"
    using True by simp
  show ?thesis
    unfolding diff power_Suc
    by (simp add: mult.commute)
next
  case False
  have n_le: "n \<le> k"
    using False by simp
  have sn_le: "Suc n \<le> k"
    using False by simp
  show ?thesis
    using p_le n_le sn_le by simp
qed
lemma cached_fresh_credit_step:
  fixes p :: real and c b n :: nat
  assumes p0: "0 \<le> p" and p1: "p \<le> 1"
    and none: "\<not> Q None"
    and zero: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      \<not> H (Some (x,t)) \<Longrightarrow> wp_event (k x) Q t = 0"
    and tail: "\<And>x t. Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      H (Some (x,t)) \<Longrightarrow> wp_event (k x) Q t \<le> p ^ (n - (credit t + b))"
    and fresh_credit: "\<And>x t. \<not> cached \<Longrightarrow> Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      H (Some (x,t)) \<Longrightarrow> credit t \<le> c"
    and cached_credit: "\<And>x t. cached \<Longrightarrow> Some (x,t) \<in> set_pmf (m s) \<Longrightarrow>
      H (Some (x,t)) \<Longrightarrow> Suc (credit t) \<le> c"
    and head: "\<not> cached \<Longrightarrow> wp_event m H s \<le> p"
  shows "wp_event (sm_bind m k) Q s \<le> p ^ (Suc n - (c + b))"
proof (cases cached)
  case fresh: False
  let ?D = "p ^ (n - (c+b))"
  have cont: "wp_event (k x) Q t \<le> ?D"
    if out: "Some (x,t) \<in> set_pmf (m s)" and hit: "H (Some (x,t))" for x t
  proof -
    have le: "credit t + b \<le> c+b" using fresh_credit[OF fresh out hit] by simp
    show ?thesis
      by (rule order_trans[OF tail[OF out hit]
        prob_power_nat_diff_antitone[OF p1 le p0]])
  qed
  have "wp_event (sm_bind m k) Q s \<le> wp_event m H s * ?D"
    by (rule wp_event_bind_bound_by_head_and_cont[OF none zero cont]) (auto intro: zero_le_power[OF p0])
  also have "... \<le> p * ?D"
    by (rule mult_right_mono[OF head[OF fresh]]) (simp add: p0)
  also have "... \<le> p ^ (Suc n - (c+b))"
    by (rule prob_mult_power_nat_diff_le[OF p1])
  finally show ?thesis .
next
  case cached: True
  show ?thesis
  proof (cases c)
    case 0
    show ?thesis
    proof (rule wp_event_bind_le_const[where m=m and k=k and Q=Q and s=s, OF none])
      fix x t
      assume out: "Some (x,t) \<in> set_pmf (m s)"
      have nohit: "\<not> H (Some (x,t))"
        using cached_credit[OF cached out] 0 by auto
      show "wp_event (k x) Q t \<le> p ^ (Suc n - (c+b))"
        using zero[OF out nohit] by (simp add: p0)
    qed (simp add: p0)
  next
    case (Suc d)
    have bound: "wp_event (sm_bind m k) Q s \<le> p ^ (n - (d+b))"
    proof (rule wp_event_bind_le_const[where m=m and k=k and Q=Q and s=s, OF none])
      fix x t
      assume out: "Some (x,t) \<in> set_pmf (m s)"
      show "wp_event (k x) Q t \<le> p ^ (n - (d+b))"
      proof (cases "H (Some (x,t))")
        case False then show ?thesis using zero[OF out] by (simp add: p0)
      next
        case hit: True
        have le: "credit t + b \<le> d+b"
          using cached_credit[OF cached out hit] Suc by simp
        show ?thesis
          by (rule order_trans[OF tail[OF out hit]
            prob_power_nat_diff_antitone[OF p1 le p0]])
      qed
    qed (simp add: p0)
    show ?thesis using bound by (simp add: Suc)
  qed
qed


setup \<open>Sign.root_path #> Sign.add_path "State_Probability_Bounds"\<close>

end
