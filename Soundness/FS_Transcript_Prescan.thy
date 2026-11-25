(*  Title:      FS_Transcript_Prescan.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory FS_Transcript_Prescan
  imports
  "Stark.FS_Private_Randomness_Normalization"
begin

context soundness
begin

lemma fs_shadow_const:
  "wp (shadow_absorb xs cursor) (\<lambda>_. c) s=c"
  by (induction xs arbitrary: cursor s) (simp_all add: wp_bind wp_hash wp_return nn_integral_const)

lemma fs_hash_swap:
  fixes x y :: "'f protocol_hash_input"
  assumes "x\<noteq>y"
  shows "wp (hash x \<bind> (\<lambda>a. hash y \<bind> (\<lambda>b. return (a,b)))) F s =
    wp (hash y \<bind> (\<lambda>b. hash x \<bind> (\<lambda>a. return (a,b)))) F s"
proof -
  have updates: "fmupd y b (fmupd x a (HashMap s)) =
    fmupd x a (fmupd y b (HashMap s))" for a b
    using assms by (simp add: fmupd_reorder_neq)
  show ?thesis
    apply (simp add: wpsimps hash_dist_def assms updates eq_commute)
    apply (rule pmf_nn_integral_swap)
    done
qed

lemma fs_hash_swap_bind:
  fixes x y :: "'f protocol_hash_input"
    and k :: "'f \<Rightarrow> 'f \<Rightarrow> ('a,'f protocol_channel) state_monad"
  assumes "x\<noteq>y"
  shows "(hash x \<bind> (\<lambda>a. hash y \<bind> (\<lambda>b. k a b))) =
    (hash y \<bind> (\<lambda>b. hash x \<bind> (\<lambda>a. k a b)))"
proof -
  have pair: "(hash x \<bind> (\<lambda>a. hash y \<bind> (\<lambda>b. return (a,b)))) =
    (hash y \<bind> (\<lambda>b. hash x \<bind> (\<lambda>a. return (a,b))))"
    by (rule wp_ext) (rule fs_hash_swap[OF assms])
  show ?thesis
    using arg_cong[OF pair, of "\<lambda>m. m \<bind> (\<lambda>(a,b). k a b)"]
    by (simp add: sm_bind_assoc)
qed

lemma fs_shadow_transport:
  fixes f :: "'f protocol_channel \<Rightarrow> 'f protocol_channel"
  assumes hm: "\<And>s. HashMap (f s)=HashMap s"
    and upd: "\<And>s k y. f (s\<lparr>HashMap:=fmupd k y (HashMap s)\<rparr>) =
      (f s)\<lparr>HashMap:=fmupd k y (HashMap (f s))\<rparr>"
  shows "wp (shadow_absorb xs cursor) F (f s) =
    wp (shadow_absorb xs cursor)
      (\<lambda>out. case out of None \<Rightarrow> F None | Some (x,t) \<Rightarrow> F (Some(x,f t))) s"
  by (induction xs arbitrary: cursor s F)
    (simp_all add: wp_bind wp_hash wp_return hash_dist_def hm upd[unfolded hm, symmetric])

lemma fs_absorb_read_known:
  assumes "PTranscript s=x#xs"
    "fmlookup (HashMap s) (TranscriptAbsorb (PState s) x)=Some cursor"
  shows "wp protocol_absorb_read F s=F (Some(x,s\<lparr>PState:=cursor,PTranscript:=xs\<rparr>))"
  unfolding protocol_absorb_read_def
  by (simp add: wp_bind wp_get wp_modify wp_return assert_def assms hash_known_wp)

end

end
