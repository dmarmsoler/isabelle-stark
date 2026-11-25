(*  Title:      Soundness_FRI_Weighted_Query_Routing.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Soundness_FRI_Weighted_Query_Routing
  imports
  "Stark.Soundness_FRI_Weighted_Semantic_Recovery"
begin

lemma length_cons_decompose:
  assumes "length (x # xs) = length ys"
  obtains y zs where "ys = y # zs" "length xs = length zs"
  using assms by (cases ys) auto

context soundness
begin

lemma clean_merkle_path_unique:
  assumes clean: "\<not> hash_map_output_collision s"
    and first: "merkle_path_bound rt len idx v path s"
    and second: "merkle_path_bound rt len idx v' path' s"
    and same_length: "length path = length path'"
  shows "path = path'"
  using first second same_length
proof (induction path arbitrary: path' rt len idx)
  case Nil
  then show ?case by simp
next
  case (Cons sibling path)
  obtain sibling' rest where path': "path' = sibling' # rest"
    and lengths: "length path = length rest"
    by (rule length_cons_decompose[OF Cons.prems(3)])
  show ?case
  proof (cases "idx < len div 2")
    case True
    obtain child child' where
      a: "merkle_path_bound child (len div 2) idx v path s"
      and b: "merkle_path_bound child' (len div 2) idx v' rest s"
      and l: "fmlookup (HashMap s) (MerkleNode child sibling) = Some rt"
      and r: "fmlookup (HashMap s) (MerkleNode child' sibling') = Some rt"
      using Cons.prems(1,2) True path' by auto
    have nodes: "MerkleNode child sibling = MerkleNode child' sibling'"
      by (rule hash_map_lookup_key_unique_if_no_output_collision[OF clean l r])
    have paths: "path = rest"
      by (rule Cons.IH[OF a _ lengths]) (use b nodes in simp)
    show ?thesis using nodes paths path' by simp
  next
    case False
    obtain child child' where
      a: "merkle_path_bound child (len div 2) (idx-len div 2) v path s"
      and b: "merkle_path_bound child' (len div 2) (idx-len div 2) v' rest s"
      and l: "fmlookup (HashMap s) (MerkleNode sibling child) = Some rt"
      and r: "fmlookup (HashMap s) (MerkleNode sibling' child') = Some rt"
      using Cons.prems(1,2) False path' by auto
    have nodes: "MerkleNode sibling child = MerkleNode sibling' child'"
      by (rule hash_map_lookup_key_unique_if_no_output_collision[OF clean l r])
    have paths: "path = rest"
      by (rule Cons.IH[OF a _ lengths]) (use b nodes in simp)
    show ?thesis using nodes paths path' by simp
  qed
qed

lemma clean_authenticated_opening_unique:
  assumes clean: "\<not> hash_map_output_collision s"
    and a: "authenticated_opening_in s u"
    and b: "authenticated_opening_in s v"
    and roots: "opening_root u = opening_root v"
    and lens: "opening_length u = opening_length v"
    and idx: "opening_index u = opening_index v"
  shows "u = v"
proof -
  have left: "merkle_path_bound (opening_root u) (opening_length u)
    (opening_index u) (opening_value u) (opening_path u) s"
    using a unfolding authenticated_opening_in_def by simp
  have right: "merkle_path_bound (opening_root u) (opening_length u)
    (opening_index u) (opening_value v) (opening_path v) s"
    using b roots lens idx unfolding authenticated_opening_in_def by simp
  have lengths: "length (opening_path u) = length (opening_path v)"
    using a b lens unfolding authenticated_opening_in_def by simp
  have value_eq: "opening_value u = opening_value v"
    by (rule merkle_path_bound_unique_value_if_clean[OF clean left right lengths])
  have paths: "opening_path u = opening_path v"
    by (rule clean_merkle_path_unique[OF clean left right lengths])
  show ?thesis using roots lens idx value_eq paths
    by (cases u; cases v) simp
qed

lemma clean_fri_layer_chunk_unique:
  assumes clean: "\<not> hash_map_output_collision s"
    and a: "fri_layer_chunk_authenticated rt len idx chunk s"
    and b: "fri_layer_chunk_authenticated rt len idx chunk' s"
  shows "chunk = chunk'"
proof -
  obtain xp pp xn pn yp qp yn qn where
    ca: "fri_layer_opening_chunk len xp pp xn pn chunk"
    and cb: "fri_layer_opening_chunk len yp qp yn qn chunk'"
    and ap: "authenticated_opening_in s
      \<lparr>opening_root=rt, opening_length=len, opening_index=idx,
        opening_value=xp, opening_path=pp\<rparr>"
    and bp: "authenticated_opening_in s
      \<lparr>opening_root=rt, opening_length=len, opening_index=idx,
        opening_value=yp, opening_path=qp\<rparr>"
    and an: "authenticated_opening_in s
      \<lparr>opening_root=rt, opening_length=len, opening_index=fri_sibling_index len idx,
        opening_value=xn, opening_path=pn\<rparr>"
    and bn: "authenticated_opening_in s
      \<lparr>opening_root=rt, opening_length=len, opening_index=fri_sibling_index len idx,
        opening_value=yn, opening_path=qn\<rparr>"
    using a b unfolding fri_layer_chunk_authenticated_def by blast
  have pos: "xp=yp \<and> pp=qp"
    using clean_authenticated_opening_unique[OF clean ap bp] by simp
  have neg: "xn=yn \<and> pn=qn"
    using clean_authenticated_opening_unique[OF clean an bn] by simp
  show ?thesis using ca cb pos neg unfolding fri_layer_opening_chunk_def by simp
qed

lemma clean_fri_chunks_unique:
  assumes clean: "\<not> hash_map_output_collision s"
    and a: "fri_mfold_chunks_authenticated bfs len idx chunks s"
    and b: "fri_mfold_chunks_authenticated bfs len idx chunks' s"
  shows "chunks = chunks'"
proof (rule nth_equalityI)
  show "length chunks = length chunks'"
    using a b unfolding fri_mfold_chunks_authenticated_def by simp
next
  fix i
  assume i: "i < length chunks"
  show "chunks ! i = chunks' ! i"
    by (rule clean_fri_layer_chunk_unique[OF clean])
      (use a b i in \<open>auto simp: fri_mfold_chunks_authenticated_def\<close>)
qed

lemma clean_ordered_partial_openings_unique:
  assumes clean: "\<not> hash_map_output_collision s"
    and a: "partial_authenticated_table rt len us s"
    and b: "partial_authenticated_table rt len vs s"
    and indices: "map opening_index us = map opening_index vs"
  shows "us = vs"
proof (rule nth_equalityI)
  show lengths: "length us = length vs"
    using arg_cong[OF indices, of length] by simp
next
  fix i
  assume i: "i < length us"
  have lengths: "length us = length vs"
    using arg_cong[OF indices, of length] by simp
  have ui: "us!i \<in> set us" and vi: "vs!i \<in> set vs"
    using i lengths by auto
  have au: "authenticated_opening_in s (us!i)"
    and av: "authenticated_opening_in s (vs!i)"
    and roots: "opening_root (us!i) = opening_root (vs!i)"
    and lens: "opening_length (us!i) = opening_length (vs!i)"
    using a b ui vi unfolding partial_authenticated_table_def by auto
  have index: "opening_index (us!i) = opening_index (vs!i)"
    using arg_cong[OF indices, of "\<lambda>xs. xs!i"] i lengths by simp
  show "us!i = vs!i"
    by (rule clean_authenticated_opening_unique[OF clean au av roots lens index])
qed

end

context soundness
begin

definition serial_round_authenticated ::
  "'f \<Rightarrow> nat \<Rightarrow> ('f\<times>'f) list \<Rightarrow> ('f\<times>'f) list \<Rightarrow> 'f list \<Rightarrow> 'f protocol_channel \<Rightarrow> bool" where
  "serial_round_authenticated rt idx ffs cfs chunk s \<longleftrightarrow>
    (\<exists>ops ts cs. map opening_index ops = powers_scaled idx \<and>
      partial_authenticated_table rt (scale*clength) ops s \<and>
      fri_mfold_chunks_authenticated ffs (clength*scale) idx ts s \<and>
      fri_mfold_chunks_authenticated cfs (clength*scale) idx cs s \<and>
      chunk = serial_openings ops @ List.concat ts @ List.concat cs)"

lemma serial_round_authenticated_mono:
  assumes auth: "serial_round_authenticated rt idx ffs cfs chunk s" and ext: "s\<le>t"
  shows "serial_round_authenticated rt idx ffs cfs chunk t"
  using auth partial_authenticated_table_mono[OF _ ext]
    fri_mfold_chunks_authenticated_mono[OF _ ext]
  unfolding serial_round_authenticated_def by blast

lemma serial_round_authenticated_unique:
  assumes clean: "\<not> hash_map_output_collision s"
    and a: "serial_round_authenticated rt idx ffs cfs a s"
    and b: "serial_round_authenticated rt idx ffs cfs b s"
  shows "a=b"
proof -
  obtain ops ts cs ops' ts' cs' where
    inds: "map opening_index ops = map opening_index ops'"
    and pa: "partial_authenticated_table rt (scale*clength) ops s"
    and pb: "partial_authenticated_table rt (scale*clength) ops' s"
    and ta: "fri_mfold_chunks_authenticated ffs (clength*scale) idx ts s"
    and tb: "fri_mfold_chunks_authenticated ffs (clength*scale) idx ts' s"
    and ca: "fri_mfold_chunks_authenticated cfs (clength*scale) idx cs s"
    and cb: "fri_mfold_chunks_authenticated cfs (clength*scale) idx cs' s"
    and aa: "a = serial_openings ops @ List.concat ts @ List.concat cs"
    and bb: "b = serial_openings ops' @ List.concat ts' @ List.concat cs'"
    using a b unfolding serial_round_authenticated_def by metis
  have "ops=ops'" by (rule clean_ordered_partial_openings_unique[OF clean pa pb inds])
  moreover have "ts=ts'" by (rule clean_fri_chunks_unique[OF clean ta tb])
  moreover have "cs=cs'" by (rule clean_fri_chunks_unique[OF clean ca cb])
  ultimately show ?thesis using aa bb by simp
qed

lemma serial_round_ro_successor_unique:
  assumes clean: "\<not> hash_map_output_collision u"
    and a: "serial_round_authenticated rt idx ffs cfs a u"
    and b: "serial_round_authenticated rt idx ffs cfs b u"
    and ca: "ro_absorb_lookup_chain u start a next"
    and cb: "ro_absorb_lookup_chain u start b next'"
  shows "a=b" and "next=next'"
proof -
  show eq: "a=b" by (rule serial_round_authenticated_unique[OF clean a b])
  show "next=next'"
    using ro_absorb_lookup_chain_functional[OF ca] cb eq by simp
qed

lemma serial_ro_round:
  fixes s t :: "'f protocol_channel"
  assumes power: "clength*scale=2^N"
    and traces: "length ffs\<le>N" and comps: "length cfs\<le>N"
    and outcome: "Some ((),t) \<in> set_pmf
      ((ro_verifier_query_round_program rt ffs fv alphas cfs cv) s)"
  obtains raw chunk where
    "fmlookup (HashMap t) (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    "serial_round_authenticated rt (index (to_nat raw)) ffs cfs chunk t"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s\<le>t"
    "PQueryCounter t = Suc (PQueryCounter s)"
proof -
  obtain raw idx vs s0 s1 qc ts tc cs cc fi fn fp s2 ci cn cp where
    raw: "Some (raw,s0) \<in> set_pmf (receive_query_index_challenge s)"
    and idx: "idx=index(to_nat raw)"
    and lookup: "fmlookup (HashMap t) (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    and query: "Some (vs,s1) \<in> set_pmf ((mmap (ro_check_decommit_on_query rt idx)) s0)"
    and tshape: "fri_layers_transcript (length ffs) (clength*scale) ts tc"
    and ttr: "PTranscript s1 = tc @ PTranscript s2"
    and cshape: "fri_layers_transcript (length cfs) (clength*scale) cs cc"
    and ctr: "PTranscript s2 = cc @ PTranscript t"
    and fulltr: "PTranscript s = (qc @ tc @ cc) @ PTranscript t"
    and tlen: "length ts = length ffs"
    and ta: "\<forall>j<length ffs. fri_layer_chunk_authenticated (snd (ffs!j))
      (fri_layer_lengths (length ffs) (clength*scale)!j)
      (fri_layer_indices (length ffs) idx (clength*scale)!j) (ts!j) t"
    and clen: "length cs = length cfs"
    and ca: "\<forall>j<length cfs. fri_layer_chunk_authenticated (snd (cfs!j))
      (fri_layer_lengths (length cfs) (clength*scale)!j)
      (fri_layer_indices (length cfs) idx (clength*scale)!j) (cs!j) t"
    and trun: "Some ((fi,fv,fn,fp),s2) \<in> set_pmf
      ((mfold (idx,hd vs,clength*scale,1) (ro_receive_query_commits ffs)) s1)"
    and crun: "Some ((ci,cv,cn,cp),t) \<in> set_pmf
      ((mfold (idx,cp_eval alphas vs (h^idx*shift),clength*scale,1)
        (ro_receive_query_commits cfs)) s2)"
    by (rule ro_verifier_query_round_program_authenticated_consumed_fri_chunks[OF power traces comps outcome]) blast
  have idxin: "idx\<in>query_sample_space"
    using index_less_query_sample_space idx unfolding query_sample_space_def by simp
  have bounds: "\<And>i. i\<in>set(powers_scaled idx) \<Longrightarrow> i<scale*clength"
    using query_sample_space_powers_scaled_bound[OF idxin] by (simp add: mult.commute)
  obtain ops where vals: "map opening_value ops=vs"
    and inds: "map opening_index ops=powers_scaled idx"
    and auth: "partial_authenticated_table rt (scale*clength) ops s1"
    and qtr: "PTranscript s0=serial_openings ops @ PTranscript s1"
    using serial_ro_openings[OF query[unfolded ro_check_decommit_on_query_def] bounds] by blast
  have s12: "s1\<le>s2"
    using mfold_ro_fri_layer_opening_steps_outcome_extends_counter[
      OF trun[unfolded ro_receive_query_commits_def]] by simp
  have s2t: "s2\<le>t"
    using mfold_ro_fri_layer_opening_steps_outcome_extends_counter[
      OF crun[unfolded ro_receive_query_commits_def]] by simp
  have autht: "partial_authenticated_table rt (scale*clength) ops t"
    by (rule partial_authenticated_table_mono[OF auth hash_ext_trans[OF s12 s2t]])
  have rawtr: "PTranscript s0=PTranscript s"
    using receive_query_index_challenge_outcome[OF raw] by simp
  have qc: "qc=serial_openings ops" using fulltr qtr ttr ctr rawtr by simp
  have tc: "tc=List.concat ts" and cc: "cc=List.concat cs"
    using tshape cshape unfolding fri_layers_transcript_def by auto
  let ?chunk = "qc@tc@cc"
  have whole: "serial_round_authenticated rt (index(to_nat raw)) ffs cfs ?chunk t"
    unfolding serial_round_authenticated_def
    by (rule exI[of _ ops], rule exI[of _ ts], rule exI[of _ cs])
      (use inds autht ta ca tlen clen in
        \<open>simp add: fri_mfold_chunks_authenticated_def idx qc tc cc\<close>)
  obtain chunk' where tr': "PTranscript s=chunk'@PTranscript t"
    and chain': "ro_absorb_lookup_chain t (PState s) chunk' (PState t)"
    and ext: "s\<le>t" and counter: "PQueryCounter t=Suc(PQueryCounter s)"
    using ro_verifier_query_round_program_outcome_with_lookup_chain[OF outcome] by blast
  have same: "?chunk=chunk'" using fulltr tr' by simp
  have chain: "ro_absorb_lookup_chain t (PState s) ?chunk (PState t)"
    using chain' same by simp
  show ?thesis by (rule that[OF lookup whole fulltr chain ext counter])
qed

lemma serial_fri_roots_cong:
  assumes roots: "map snd ffs = map snd ffs'"
  shows "fri_mfold_chunks_authenticated ffs len idx chunks s =
    fri_mfold_chunks_authenticated ffs' len idx chunks s"
proof -
  have lengths: "length ffs = length ffs'"
    using arg_cong[OF roots, of length] by simp
  have nths: "\<And>j. j<length ffs \<Longrightarrow> snd(ffs!j)=snd(ffs'!j)"
    using arg_cong[OF roots, of "\<lambda>xs. xs!_"] lengths by (metis nth_map)
  show ?thesis unfolding fri_mfold_chunks_authenticated_def using lengths nths by auto
qed

lemma serial_round_roots_cong:
  assumes "map snd ffs = map snd ffs'" "map snd cfs = map snd cfs'"
  shows "serial_round_authenticated rt idx ffs cfs chunk s =
    serial_round_authenticated rt idx ffs' cfs' chunk s"
proof -
  note T = serial_fri_roots_cong[OF assms(1)]
  note C = serial_fri_roots_cong[OF assms(2)]
  show ?thesis unfolding serial_round_authenticated_def by (simp add: T C)
qed

end

context soundness
begin

definition pair_route_fiber where
  "pair_route_fiber S rt ffs cfs start u next =
    {raw\<in>S. \<exists>chunk. serial_round_authenticated rt (index (to_nat raw)) ffs cfs chunk u \<and>
      ro_absorb_lookup_chain u start chunk next}"

lemma pair_route_fibers_disjoint:
  assumes clean: "\<not> hash_map_output_collision u" and distinct: "v\<noteq>w"
  shows "pair_route_fiber S rt ffs cfs start u v \<inter>
    pair_route_fiber S rt ffs cfs start u w = {}"
  using serial_round_ro_successor_unique(2)[OF clean] distinct
  unfolding pair_route_fiber_def by blast

lemma pair_route_from_success:
  fixes s t :: "'f protocol_channel"
  assumes power: "clength*scale=2^N"
    and traces: "length ffs\<le>N" and comps: "length cfs\<le>N"
    and out: "Some ((),t) \<in> set_pmf
      ((ro_verifier_query_round_program rt ffs fv alphas cfs cv) s)"
  obtains raw where
    "fmlookup (HashMap t) (QueryIndexChallenge (PQueryCounter s) (PState s)) = Some raw"
    "raw \<in> pair_route_fiber UNIV rt ffs cfs (PState s) t (PState t)"
    "PQueryCounter t = Suc (PQueryCounter s)"
  by (rule serial_ro_round[OF power traces comps out])
    (auto simp: pair_route_fiber_def intro: that)

end

context soundness
begin

definition causal_route_roots where
  "causal_route_roots rt ffs cfs = insert rt (set (map snd ffs) \<union> set (map snd cfs))"

definition causal_route_targets where
  "causal_route_targets rt ffs cfs M v =
    weighted_semantic_interval_targets M \<union> causal_route_roots rt ffs cfs \<union> {v}"

lemma causal_opening_pullback:
  assumes ext: "s \<le> u" and auth: "authenticated_opening_in u op"
    and nt: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {opening_root op} s) s u"
  shows "authenticated_opening_in s op"
  using auth merkle_path_bound_pullback_or_prefix_target_hit[OF ext] nt
  unfolding authenticated_opening_in_def by blast

lemma causal_partial_pullback:
  assumes ext: "s \<le> u" and auth: "partial_authenticated_table rt len ops u"
    and nt: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {rt} s) s u"
  shows "partial_authenticated_table rt len ops s"
  using auth causal_opening_pullback[OF ext] nt
  unfolding partial_authenticated_table_def
  by fast

lemma causal_layer_pullback:
  assumes ext: "s \<le> u" and auth: "fri_layer_chunk_authenticated rt len idx chunk u"
    and nt: "\<not> hash_map_new_output_hit (merkle_prefix_path_targets {rt} s) s u"
  shows "fri_layer_chunk_authenticated rt len idx chunk s"
  using auth causal_opening_pullback[OF ext] nt
  unfolding fri_layer_chunk_authenticated_def
  by force

lemma causal_layers_pullback:
  assumes ext: "s \<le> u" and auth: "fri_mfold_chunks_authenticated bfs len idx chunks u"
    and nt: "\<And>rt. rt \<in> set (map snd bfs) \<Longrightarrow>
      \<not> hash_map_new_output_hit (merkle_prefix_path_targets {rt} s) s u"
  shows "fri_mfold_chunks_authenticated bfs len idx chunks s"
  using auth causal_layer_pullback[OF ext] nt
  unfolding fri_mfold_chunks_authenticated_def by auto

lemma causal_serial_pullback:
  assumes ext: "s \<le> u" and auth: "serial_round_authenticated rt idx ffs cfs chunk u"
    and nt: "\<And>root. root \<in> causal_route_roots rt ffs cfs \<Longrightarrow>
      \<not> hash_map_new_output_hit (merkle_prefix_path_targets {root} s) s u"
  shows "serial_round_authenticated rt idx ffs cfs chunk s"
  using auth causal_partial_pullback[OF ext] causal_layers_pullback[OF ext] nt
  unfolding serial_round_authenticated_def causal_route_roots_def by blast

lemma causal_route_query_update:
  "pair_route_fiber S rt ffs cfs start
     (channel_for_hash_map (fmupd (QueryIndexChallenge j v) raw M)) next =
   pair_route_fiber S rt ffs cfs start (channel_for_hash_map M) next"
  unfolding pair_route_fiber_def serial_round_authenticated_def
    partial_authenticated_table_def fri_mfold_chunks_authenticated_def
    fri_layer_chunk_authenticated_def by simp

lemma causal_route_mono:
  assumes ext: "s \<le> u"
  shows "pair_route_fiber S rt ffs cfs start s v \<subseteq>
    pair_route_fiber S rt ffs cfs start u v"
  using serial_round_authenticated_mono[OF _ ext]
    ro_absorb_lookup_chain_mono[OF _ ext]
  unfolding pair_route_fiber_def by blast

lemma causal_route_interval_pullback:
  assumes ext: "channel_for_hash_map M \<le> u"
    and nt: "\<not> hash_map_new_output_hit (causal_route_targets rt ffs cfs M v)
      (channel_for_hash_map M) u"
  shows "pair_route_fiber S rt ffs cfs start u v =
    pair_route_fiber S rt ffs cfs start (channel_for_hash_map M) v"
proof (rule subset_antisym)
  let ?s = "channel_for_hash_map M"
  let ?T = "causal_route_targets rt ffs cfs M v"
  have inputs: "transcript_absorb_input_values (HashMap ?s) \<subseteq> ?T"
    unfolding causal_route_targets_def weighted_semantic_interval_targets_def channel_for_hash_map_def by auto
  have target: "v \<in> ?T" unfolding causal_route_targets_def by simp
  have roots: "\<And>root. root \<in> causal_route_roots rt ffs cfs \<Longrightarrow>
    \<not> hash_map_new_output_hit (merkle_prefix_path_targets {root} ?s) ?s u"
    using nt unfolding causal_route_targets_def weighted_semantic_interval_targets_def
      merkle_prefix_path_targets_def hash_map_new_output_hit_def by blast
  show "pair_route_fiber S rt ffs cfs start u v \<subseteq> pair_route_fiber S rt ffs cfs start ?s v"
    using causal_serial_pullback[OF ext _ roots]
      weighted_semantic_absorb_interval_pullback[OF ext inputs nt _ target]
    unfolding pair_route_fiber_def by blast
  show "pair_route_fiber S rt ffs cfs start ?s v \<subseteq> pair_route_fiber S rt ffs cfs start u v"
    by (rule causal_route_mono[OF ext])
qed

end

context soundness
begin

lemma causal_wp_add:
  "wp m (\<lambda>out. X out + Y out) s = wp m X s + wp m Y s"
  by (rule wp_add)

lemma causal_wp_const:
  "wp m (\<lambda>_. c) s = c"
  by simp

end

end
