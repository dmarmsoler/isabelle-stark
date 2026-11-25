(*  Title:      Constraint_Composition_Algebra.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Constraint_Composition_Algebra
imports "Polynomial_Products.Polynomial_Root_Products"
begin

text \<open>Common-denominator identities, residual root bounds and linear-combination
fibers over ordinary polynomial and field operations. No protocol or oracle
representation is required.\<close>

lemma distinct_subset_complement_length:
 assumes "distinct xs" "distinct ys" "set ys \<subseteq> set xs"
 shows "length (filter (\<lambda>x. x \<notin> set ys) xs) = length xs - length ys"
proof -
 have "card (set xs - set ys) = card (set xs) - card (set ys)"
   by (rule card_Diff_subset) (use assms in auto)
 moreover have "set (filter (\<lambda>x. x \<notin> set ys) xs) = set xs - set ys" by auto
 ultimately show ?thesis using assms
   by (simp add: distinct_card [symmetric])
qed

lemma root_product_subset_factor:
 fixes xs ys :: "'a::idom list"
 assumes "distinct xs" "distinct ys" "set ys \<subseteq> set xs"
 shows "poly_root_product xs =
   poly_root_product ys * poly_root_product (filter (\<lambda>x. x \<notin> set ys) xs)"
proof -
 have distinct: "distinct (ys @ filter (\<lambda>x. x \<notin> set ys) xs)"
   using assms by auto
 have sets: "set (ys @ filter (\<lambda>x. x \<notin> set ys) xs) = set xs"
   using assms by auto
 have multisets: "mset xs = mset (ys @ filter (\<lambda>x. x \<notin> set ys) xs)"
   using assms(1) distinct sets by (metis set_eq_iff_mset_eq_distinct)
 have "poly_root_product xs =
   poly_root_product (ys @ filter (\<lambda>x. x \<notin> set ys) xs)"
   proof -
   have mapped: "mset (map (\<lambda>r. [:-r,1:]) xs) =
     mset (map (\<lambda>r. [:-r,1:]) (ys @ filter (\<lambda>x. x \<notin> set ys) xs))"
     by (simp only: mset_map multisets)
   show ?thesis unfolding poly_root_product_def
     using arg_cong[OF mapped, where f=prod_mset]
     by (simp only: prod_mset_prod_list)
 qed
 then show ?thesis by (simp add: poly_root_product_append)
qed

lemma root_product_complement_degree:
 fixes xs ys :: "'a::idom list"
 assumes "distinct xs" "distinct ys" "set ys \<subseteq> set xs"
 shows "degree (poly_root_product (filter (\<lambda>x. x \<notin> set ys) xs)) =
   length xs - length ys"
 by (simp add: distinct_subset_complement_length[OF assms])

lemma weighted_term_degree_le:
 fixes p q :: "'a::idom poly" and a :: 'a
 assumes dp: "degree p \<le> d" and dq: "degree q \<le> n-r"
   and roots: "r\<le>n" and quotient: "d-r\<le>D"
 shows "degree ([:a:]*p*q) \<le> D+n"
proof -
 have weighted: "degree ([:a:]*p*q) \<le> d+(n-r)"
 proof -
  have "degree ([:a:]*p*q) \<le> degree ([:a:]*p)+degree q"
    by (rule degree_mult_le)
  also have "\<dots> \<le> degree [:a:]+degree p+degree q"
    using degree_mult_le[of "[:a:]" p] by linarith
  also have "\<dots> \<le> d+(n-r)" using dp dq by simp
  finally show ?thesis .
 qed
 show ?thesis using weighted roots quotient by linarith
qed

lemma quotient_degree_le:
 fixes N D q :: "'a::idom poly"
 assumes nz: "D\<noteq>0" and deg: "degree N\<le>b+degree D" and eq: "N=D*q"
 shows "degree q\<le>b"
proof (cases "q=0")
 case True then show ?thesis by simp
next
 case False
 have "degree (D*q)=degree D+degree q"
   by (rule degree_mult_eq[OF nz False])
 then show ?thesis using deg unfolding eq by linarith
qed


lemma polynomial_index_roots_card:
 fixes p :: "'a::idom poly"
 assumes nz: "p\<noteq>0" and inj: "inj_on x I"
   and roots: "\<And>i. i\<in>I \<Longrightarrow> poly p (x i)=0"
 shows "card I\<le>degree p"
proof -
 have subset: "x`I \<subseteq> {z. poly p z=0}" using roots by auto
 have "card I=card(x`I)" by (simp add: card_image inj)
 also have "\<dots>\<le>card{z. poly p z=0}"
   by (rule card_mono[OF poly_roots_finite[OF nz] subset])
 also have "\<dots>\<le>degree p" by (rule card_poly_roots_bound[OF nz])
 finally show ?thesis .
qed

lemma indexed_polynomial_identity:
 fixes p q :: "'a::idom poly"
 assumes inj: "inj_on x I" and dp: "degree p<card I" and dq: "degree q<card I"
   and eq: "\<And>i. i\<in>I \<Longrightarrow> poly p (x i)=poly q (x i)"
 shows "p=q"
proof (rule poly_eqI_degree[where A="x`I"])
 show "\<And>y. y\<in>x`I \<Longrightarrow> poly p y=poly q y" using eq by auto
 show "degree p<card(x`I)" "degree q<card(x`I)"
   using dp dq by (simp_all add: card_image inj)
qed

lemma denominator_identity_from_samples:
 fixes N D q :: "'a::idom poly"
 assumes inj: "inj_on x I" and dn: "degree N<card I" and dp: "degree(D*q)<card I"
   and denominator: "\<And>i. i\<in>I \<Longrightarrow> poly D (x i)*observe i=poly N (x i)"
   and observation: "\<And>i. i\<in>I \<Longrightarrow> poly q (x i)=observe i"
 shows "N=D*q"
 by (rule indexed_polynomial_identity[OF inj dn dp])
    (use denominator observation in simp)

lemma weighted_common_denominator_eval:
 fixes D :: "'a::field poly"
 assumes factor: "\<And>a i. (a,i)\<in>set ws \<Longrightarrow> D=den i*cofactor i"
   and nz: "\<And>a i. (a,i)\<in>set ws \<Longrightarrow> poly (den i) x\<noteq>0"
 shows "poly D x * sum_list(map (\<lambda>(a,i). a*(poly (num i) x/poly (den i) x)) ws) =
   poly (sum_list(map (\<lambda>(a,i). [:a:]*num i*cofactor i) ws)) x"
proof -
 have term_eval: "poly D x * (a*(poly (num i) x/poly (den i) x)) =
   poly ([:a:]*num i*cofactor i) x" if "(a,i)\<in>set ws" for a i
   using factor[OF that] nz[OF that] by (simp add: field_simps)
 have terms: "map (\<lambda>(a,i). poly D x*(a*(poly (num i) x/poly (den i) x))) ws =
   map (\<lambda>(a,i). poly ([:a:]*num i*cofactor i) x) ws"
   by (intro map_cong refl) (use term_eval in auto)
 have evaluation: "poly (sum_list(map (\<lambda>(a,i). [:a:]*num i*cofactor i) ws)) x =
   sum_list(map (\<lambda>(a,i). poly ([:a:]*num i*cofactor i) x) ws)"
   using poly_sum_list[of "map (\<lambda>(a,i). [:a:]*num i*cofactor i) ws" x]
   by (simp add: case_prod_unfold o_def)
 show ?thesis unfolding evaluation
   using arg_cong[OF terms, where f=sum_list]
   by (simp only: case_prod_unfold sum_list_const_mult)
qed

lemma nonzero_linear_equation_unique:
 fixes c b x y :: "'a::field"
 assumes nz: "c\<noteq>0" and first: "c*x+b=0" and second: "c*y+b=0"
 shows "x=y"
proof -
 have "c*x+b=c*y+b" using first second by simp
 then have "c*x=c*y" by simp
 then show ?thesis using nz by simp
qed

lemma linear_combination_prefix_unique:
 fixes c a b :: "nat \<Rightarrow> 'a::field"
 assumes index: "i<n" and nz: "c i\<noteq>0"
   and after: "\<And>j. i<j \<Longrightarrow> j<n \<Longrightarrow> c j=0"
   and prefix: "\<And>j. j<i \<Longrightarrow> a j=b j"
   and first: "(\<Sum>j<n. a j*c j)=0"
   and second: "(\<Sum>j<n. b j*c j)=0"
 shows "a i=b i"
proof -
 have outside: "a j*c j=b j*c j" if "j\<in>{..<n}-{i}" for j
 proof (cases "j<i")
  case True then show ?thesis using prefix by simp
 next
  case False
  then have "i<j" "j<n" using that by auto
  then show ?thesis using after by simp
 qed
 have rest: "(\<Sum>j\<in>{..<n}-{i}. a j*c j)=(\<Sum>j\<in>{..<n}-{i}. b j*c j)"
   by (intro sum.cong refl outside)
 have split_first: "c i*a i+(\<Sum>j\<in>{..<n}-{i}. a j*c j)=0"
   using first index by (simp add: sum.remove mult.commute)
 have split_second: "c i*b i+(\<Sum>j\<in>{..<n}-{i}. a j*c j)=0"
   using second index rest by (simp add: sum.remove mult.commute)
 show ?thesis
   by (rule nonzero_linear_equation_unique[OF nz split_first split_second])
qed

lemma prefix_fiber_card_le_one:
 assumes unique: "\<And>as bs. as\<in>S \<Longrightarrow> bs\<in>S \<Longrightarrow> take i as=take i bs \<Longrightarrow> as!i=bs!i"
 shows "card {y. \<exists>as\<in>S. take i as=prefix \<and> y=as!i}\<le>1"
proof (cases "{y. \<exists>as\<in>S. take i as=prefix \<and> y=as!i}={}")
 case True
 show ?thesis by (subst True) simp
next
 case False
 then obtain y where y: "y\<in>{y. \<exists>as\<in>S. take i as=prefix \<and> y=as!i}" by blast
 from y obtain as0 where as0: "as0\<in>S" "take i as0=prefix" "y=as0!i" by auto
 have subset: "{z. \<exists>as\<in>S. take i as=prefix \<and> z=as!i}\<subseteq>{y}"
 proof
  fix z assume "z\<in>{z. \<exists>as\<in>S. take i as=prefix \<and> z=as!i}"
  then obtain as where as: "as\<in>S" "take i as=prefix" "z=as!i" by auto
  have "as!i=as0!i" by (rule unique[OF as(1) as0(1)]) (simp add: as(2) as0(2))
  then show "z\<in>{y}" using as(3) as0(3) by simp
 qed
 show ?thesis by (rule order_trans[OF card_mono[of "{y}" _] _])
   (use subset in simp_all)
qed

lemma root_product_complement_nonzero:
 fixes xs ys :: "'a::idom list"
 assumes "r\<in>set ys"
 shows "poly(poly_root_product(filter(\<lambda>x. x\<notin>set ys) xs)) r\<noteq>0"
 using assms by simp

lemma root_product_complement_vanishes:
 fixes xs ys :: "'a::idom list"
 assumes "r\<in>set xs" "r\<notin>set ys"
 shows "poly(poly_root_product(filter(\<lambda>x. x\<notin>set ys) xs)) r=0"
 using assms by simp

lemma weighted_guarded_root_eval:
 fixes num cofactor :: "'i \<Rightarrow> 'a::idom poly"
 assumes kill: "\<And>a i. (a,i)\<in>set ws \<Longrightarrow> \<not>active i \<Longrightarrow> poly(cofactor i) x=0"
 shows "poly(sum_list(map(\<lambda>(a,i). [:a:]*num i*cofactor i) ws)) x =
   sum_list(map(\<lambda>(a,i). if active i then a*poly(num i) x*poly(cofactor i) x else 0) ws)"
proof -
 have evaluation: "poly(sum_list(map(\<lambda>(a,i). [:a:]*num i*cofactor i) ws)) x =
   sum_list(map(\<lambda>(a,i). a*poly(num i) x*poly(cofactor i) x) ws)"
   using poly_sum_list[of "map(\<lambda>(a,i). [:a:]*num i*cofactor i) ws" x]
   by (simp add: case_prod_unfold o_def mult.assoc)
 have term_eval: "a*poly(num i) x*poly(cofactor i) x =
   (if active i then a*poly(num i) x*poly(cofactor i) x else 0)" if "(a,i)\<in>set ws" for a i
   using kill[OF that] by (cases "active i") simp_all
 show ?thesis unfolding evaluation
   by (intro arg_cong[where f=sum_list] map_cong refl) (use term_eval in auto)
qed

end
