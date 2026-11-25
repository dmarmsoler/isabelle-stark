(*  Title:      Stark_Execution_Generator_192.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Stark_Execution_Generator_192
  imports "Stark_Examples.Prime_Field_192" "Pratt_Certificate.Pratt_Certificate"
begin

section \<open>A separately certified executable generator\<close>

lemma execution_192_factorization:
  "field_cardinality_192 - 1 =
    2^128 * 3^2 * 5 * 29 * 47 * 61 * 63541 * 43659821"
  by (simp add: field_cardinality_192_def certificate_prime_192_def)

lemma execution_192_factor_primes:
  "prime (2::nat)" "prime (3::nat)" "prime (5::nat)" "prime (29::nat)"
  "prime (47::nat)" "prime (61::nat)" "prime (63541::nat)" "prime (43659821::nat)"
  by (pratt (silent))+

lemma execution_192_prime_divisors:
  assumes "prime q" "q dvd field_cardinality_192 - 1"
  shows "q \<in> {2,3,5,29,47,61,63541,43659821}"
proof -
  have "q dvd 2 \<or> q dvd 3 \<or> q dvd 5 \<or> q dvd 29 \<or> q dvd 47 \<or>
      q dvd 61 \<or> q dvd 63541 \<or> q dvd 43659821"
    using assms(2) unfolding execution_192_factorization
    by (simp only: prime_dvd_mult_iff[OF assms(1)]
        prime_dvd_power_iff[OF assms(1)]; blast)
  then show ?thesis using assms(1) execution_192_factor_primes
    by (blast dest: primes_dvd_imp_eq)
qed

text \<open>Reuse the kernel arithmetic replay transitions for base 23. ML computes
  hints only; the resulting equations are reconstructed from the original
  modular-exponentiation equations and checked for oracle dependencies.\<close>

ML \<open>
structure Stark_Execution_Generator_Replay =
struct
  open Prime_192_Replay_Arithmetic;
  (* Cache proved arithmetic facts, not evaluation results trusted as theorems.
     The key includes both operands so each stored equation has the right lhs. *)
  val products = Unsynchronized.ref (Symtab.empty : (int * thm list) Symtab.table);
  fun cached_mulmod x y =
    let val key = Int.toString x ^ ":" ^ Int.toString y
    in
      case Symtab.lookup (!products) key of
        SOME facts => facts
      | NONE =>
          let val facts = mulmod "generator23" x y
              val _ = products := Symtab.update (key,facts) (!products)
          in facts end
    end;
  fun step (x,y,e) =
    let
      val ctxt = Proof_Context.init_global @{theory};
      val (x',square_facts) = cached_mulmod x x;
      val even = e mod 2 = 0;
      val (y',acc_facts) = if even then (y,[]) else cached_mulmod x y;
      val rule = if even then @{thm eval_mod_exp_aux(3)} else @{thm eval_mod_exp_aux(4)};
      val unfold = Conv.rewr_conv (mk_meta_eq rule) (Thm.cterm_of ctxt (state (x,y,e)));
      val y_conv = if even then Conv.all_conv else arithmetic_conv acc_facts;
      val arguments = Conv.fun_conv (Conv.combination_conv
        (Conv.arg_conv y_conv) (arithmetic_conv square_facts)) (Thm.rhs_of unfold);
      val canonical = Conv.arg_conv
        (if e div 2=1 then Conv.rewr_conv (mk_meta_eq @{thm numeral_One}) else Conv.all_conv)
        (Thm.rhs_of arguments);
      val result = Thm.transitive unfold (Thm.transitive arguments canonical);
      val next = (x',y',e div 2);
      val _ = if e >= 2 andalso Thm.term_of (Thm.rhs_of result) aconv state next
        then () else error "Generator replay transition mismatch";
    in (next,result) end;
  fun replay exponent =
    let
      val ctxt = Proof_Context.init_global @{theory};
      val initial = (23,1,exponent);
      val target = list_comb (Prime_192_Replay.mod_exp_const,
        map numeral [23,exponent,p]);
      val unfold = Conv.rewr_conv (mk_meta_eq @{thm mod_exp_code})
        (Thm.cterm_of ctxt target);
      fun loop (s as (_,_,e)) chain =
        if e < 2 then
          let val (r,last) = Prime_192_Replay.terminal "generator23" s
          in (r, Thm.transitive chain last) end
        else
          let val (next,transition) = step s
          in loop next (Thm.transitive chain transition) end;
      val (r,chain) = loop initial (Thm.reflexive (Thm.cterm_of ctxt (state initial)));
      val outer = Conv.arg1_conv (Conv.rewr_conv chain) (Thm.rhs_of unfold);
      val bound = prove (less (numeral r) (numeral p));
      val reduce = Conv.rewr_conv (mk_meta_eq (@{thm mod_less} OF [bound]))
        (Thm.rhs_of outer);
      val result = Thm.transitive unfold (Thm.transitive outer reduce);
      val _ = if Thm.term_of (Thm.lhs_of result) aconv target andalso
        Thm.term_of (Thm.rhs_of result) aconv numeral r then ()
        else error "Generator certificate endpoint mismatch";
      val _ = inspect "generator23" result;
    in result end;
end;
\<close>

local_setup \<open>fn lthy =>
  let
    val p = Prime_192_Replay_Arithmetic.p;
    val facts = map (fn q => Stark_Execution_Generator_Replay.replay ((p-1) div q))
      [2,3,5,29,47,61,63541,43659821];
  in snd (Local_Theory.note ((Binding.name "execution_192_power_residues", []), facts) lthy) end\<close>

local_setup \<open>fn lthy =>
  let
    open Prime_192_Replay_Arithmetic;
    val expression = @{term "\<lambda>q::nat. (3531942672373065915328229302366199208109272268385770536961-1) div q"};
    val facts = map (fn q => prove
      (eq (Term.betapply (expression,numeral q)) (numeral ((p-1) div q))))
      [2,3,5,29,47,61,63541,43659821];
  in snd (Local_Theory.note ((Binding.name "execution_192_exponents", []), facts) lthy) end\<close>

lemma execution_192_power_checks:
  assumes "q \<in> {2,3,5,29,47,61,63541,43659821}"
  shows "\<not> [23^((field_cardinality_192-1) div q) = 1] (mod field_cardinality_192)"
proof -
  have cases: "q=2 \<or> q=3 \<or> q=5 \<or> q=29 \<or> q=47 \<or> q=61 \<or> q=63541 \<or> q=43659821"
    using assms by auto
  from cases show ?thesis
    by (elim disjE; hypsubst;
        simp only: cong_def mod_exp_def[symmetric];
        simp only: field_cardinality_192_def certificate_prime_192_def
          execution_192_exponents execution_192_power_residues;
        simp)
qed

lemma execution_order_criterion:
  fixes a n N :: nat
  assumes power: "[a^N=1] (mod n)"
    and checks: "\<And>q. prime q \<Longrightarrow> q dvd N \<Longrightarrow> \<not> [a^(N div q)=1] (mod n)"
  shows "ord n a=N"
proof -
  let ?d = "ord n a"
  have divides: "?d dvd N" using power by (simp only: ord_divides)
  obtain r where r: "N=?d*r" using divides by (auto simp: dvd_def)
  have "r=1"
  proof (rule ccontr)
    assume "r\<noteq>1"
    then obtain q where q: "prime q" "q dvd r" using prime_factor_nat by blast
    have qN: "q dvd N" using q r by auto
    have d: "?d dvd N div q" unfolding r using q(2) by auto
    have "[a^(N div q)=1] (mod n)" using d by (simp only: ord_divides)
    then show False using checks[OF q(1) qN] by blast
  qed
  then show ?thesis using r by simp
qed

lemma execution_192_full_power:
  "[23^(field_cardinality_192-1)=1] (mod field_cardinality_192)"
proof -
  let ?p = field_cardinality_192
  have exponent: "?p-1 = ((?p-1) div 2)*2"
    by (simp add: field_cardinality_192_def certificate_prime_192_def)
  have half: "mod_exp 23 ((?p-1) div 2) ?p = ?p-1"
    by (simp only: field_cardinality_192_def certificate_prime_192_def
        execution_192_exponents execution_192_power_residues; simp)
  have predecessor: "?p-1 = 3531942672373065915328229302366199208109272268385770536960"
    by (simp add: field_cardinality_192_def certificate_prime_192_def)
  have square: "(?p-1)^2 mod ?p = 1"
    by (simp only: predecessor;
      simp only: field_cardinality_192_def certificate_prime_192_def
        power2_eq_square predecessor_square_facts)
  have full: "mod_exp 23 (?p-1) ?p = 1"
    by (subst exponent, subst mod_exp_double) (simp only: half square)
  have unit: "1 mod ?p = 1"
    by (simp add: field_cardinality_192_def certificate_prime_192_def)
  show ?thesis by (simp only: cong_def full[unfolded mod_exp_def] unit)
qed

definition execution_generator_192 :: field_192
  where "execution_generator_192 = 23"

lemma execution_generator_192_order:
  "exact_order execution_generator_192 (field_cardinality_192-1)"
proof -
  have order: "ord field_cardinality_192 23 = field_cardinality_192-1"
    by (rule execution_order_criterion[OF execution_192_full_power])
      (use execution_192_prime_divisors execution_192_power_checks in blast)
  have positive: "0 < ord field_cardinality_192 23"
    by (simp only: order; simp add: field_cardinality_192_def certificate_prime_192_def)
  have coprime: "coprime field_cardinality_192 23"
    using positive by (simp only: ord_gt_0_iff)
  have root: "residue_primroot CARD(field_index_192) 23"
    using order coprime field_cardinality_192_prime
    by (simp add: residue_primroot_def totient_prime prime_gt_0_nat)
  show ?thesis
    using stark_mod_ring_primitive_root_order[OF root]
    by (simp add: execution_generator_192_def of_int_of_int_mod_ring[symmetric])
qed

ML \<open>List.app (Prime_192_Replay_Arithmetic.inspect "execution generator")
  @{thms execution_192_factorization execution_192_factor_primes
    execution_192_power_residues execution_generator_192_order};\<close>

end
