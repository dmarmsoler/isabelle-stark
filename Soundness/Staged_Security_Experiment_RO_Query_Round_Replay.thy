(*  Title:      Staged_Security_Experiment_RO_Query_Round_Replay.thy
    Author:     Diego Marmsoler
    Maintainer: Diego Marmsoler
    License:    BSD-3-Clause
*)

theory Staged_Security_Experiment_RO_Query_Round_Replay
  imports
  "Stark.Staged_Security_Experiment_RO_Checked" "Stark.Staged_Security_Experiment_RO_Query_Synchronization"
begin

context soundness
begin

lemma protocol_absorb_read_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (y, t) \<in> set_pmf (protocol_absorb_read s)"
  obtains xs where
    "PTranscript s = y # xs"
    "PTranscript t = xs"
    "ro_absorb_lookup_chain t (PState s) [y] (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  have transcript_nonempty: "PTranscript s \<noteq> []"
    using outcome
    unfolding protocol_absorb_read_def assert_def
    by (auto simp: throw_no_outcome elim!: set_pmf_bindE)
  then obtain x xs where transcript_s: "PTranscript s = x # xs"
    by (cases "PTranscript s") auto
  let ?base = "s\<lparr>PTranscript := []\<rparr>"
  have start_eq: "?base\<lparr>PTranscript := x # xs\<rparr> = s"
    using transcript_s by simp
  have outcome':
    "Some (y, t) \<in>
      set_pmf
        (protocol_absorb_read
          (?base\<lparr>PTranscript := x # xs\<rparr>))"
    using outcome start_eq by simp
  from protocol_absorb_read_cons_outcome[OF outcome']
  obtain h u where
    y_eq: "y = x"
    and hash_out:
      "Some (h, u) \<in>
        set_pmf
          ((hash (TranscriptAbsorb (PState ?base) x))
            (?base\<lparr>PTranscript := x # xs\<rparr>))"
    and t_eq: "t = u\<lparr>PState := h, PTranscript := xs\<rparr>"
    and state_u: "PState u = PState ?base"
    and transcript_u: "PTranscript u = x # xs"
    and ext_start_u: "?base\<lparr>PTranscript := x # xs\<rparr> \<le> u"
    .
  have ext_s_u: "s \<le> u"
    using ext_start_u start_eq by simp
  have ext_u_t: "u \<le> t"
    unfolding t_eq less_eq_hash_ext_def less_eq_fmap_def by simp
  have ext_s_t: "s \<le> t"
    by (rule hash_ext_trans[OF ext_s_u ext_u_t])
  have lookup_u:
    "fmlookup (HashMap u)
      (TranscriptAbsorb (PState s) y) = Some h"
    using protocol_merkle.hash_outcome(2)[OF hash_out] y_eq start_eq by simp
  have lookup_t:
    "fmlookup (HashMap t)
      (TranscriptAbsorb (PState s) y) = Some h"
    by (rule hash_extension_lookup[OF lookup_u ext_u_t])
  have chain:
    "ro_absorb_lookup_chain t (PState s) [y] (PState t)"
    using lookup_t t_eq by simp
  have counter_u: "PQueryCounter u = PQueryCounter s"
    using protocol_hash_channel_preserves(6)[OF hash_out] start_eq by simp
  have counter_t: "PQueryCounter t = PQueryCounter s"
    using counter_u t_eq by simp
  have transcript_t: "PTranscript t = xs"
    using t_eq by simp
  show ?thesis
    by (rule that[of xs])
      (use transcript_s y_eq transcript_t chain ext_s_t counter_t in simp_all)
qed

lemma ntimes_protocol_absorb_read_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (ys, t) \<in>
      set_pmf ((ntimes protocol_absorb_read n) s)"
  obtains rest where
    "length ys = n"
    "PTranscript s = ys @ rest"
    "PTranscript t = rest"
    "ro_absorb_lookup_chain t (PState s) ys (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  have result:
    "\<exists>rest.
      length ys = n \<and>
      PTranscript s = ys @ rest \<and>
      PTranscript t = rest \<and>
      ro_absorb_lookup_chain t (PState s) ys (PState t) \<and>
      s \<le> t \<and>
      PQueryCounter t = PQueryCounter s"
    using outcome
  proof (induction n arbitrary: s ys t)
    case 0
    then have ys_eq: "ys = []" and t_eq: "t = s"
      by simp_all
    show ?case
      by (intro exI[of _ "PTranscript t"] conjI)
        (use ys_eq t_eq in \<open>simp_all add: hash_ext_refl\<close>)
  next
    case (Suc n)
    from Suc.prems obtain y s1 ys_tail where
      head:
        "Some (y, s1) \<in>
          set_pmf (protocol_absorb_read s)"
      and tail:
        "Some (ys_tail, t) \<in>
          set_pmf ((ntimes protocol_absorb_read n) s1)"
      and ys_eq: "ys = y # ys_tail"
      by (auto elim!: set_pmf_bindE)
    from protocol_absorb_read_outcome_with_lookup_chain[OF head]
    obtain rest1 where
      transcript_s: "PTranscript s = y # rest1"
      and transcript_s1: "PTranscript s1 = rest1"
      and head_chain_s1:
        "ro_absorb_lookup_chain s1 (PState s) [y] (PState s1)"
      and ext_s_s1: "s \<le> s1"
      and counter_s1: "PQueryCounter s1 = PQueryCounter s"
      .
    from Suc.IH[OF tail]
    obtain rest where
      length_tail: "length ys_tail = n"
      and transcript_tail: "PTranscript s1 = ys_tail @ rest"
      and transcript_t: "PTranscript t = rest"
      and tail_chain:
        "ro_absorb_lookup_chain t (PState s1) ys_tail (PState t)"
      and ext_s1_t: "s1 \<le> t"
      and counter_t: "PQueryCounter t = PQueryCounter s1"
      by blast
    have composed:
      "ro_absorb_lookup_chain t (PState s) ([y] @ ys_tail) (PState t) \<and> s \<le> t"
      by (rule ro_absorb_lookup_chain_compose)
        (use head_chain_s1 ext_s_s1 tail_chain ext_s1_t in auto)
    show ?case
      by (intro exI[of _ rest] conjI)
        (use length_tail transcript_s transcript_s1 transcript_tail transcript_t
          composed counter_s1 counter_t ys_eq in simp_all)
  qed
  then show thesis using that by blast
qed

lemma protocol_absorb_read_path_evidence:
  fixes s u t :: "'f protocol_channel"
  assumes read_value: "Some (v,u) \<in> set_pmf (protocol_absorb_read s)"
    and path: "Some (path,t) \<in> set_pmf ((ntimes protocol_absorb_read n) u)"
  shows "length path = n"
    and "PTranscript s = (v # path) @ PTranscript t"
    and "ro_absorb_lookup_chain t (PState s) (v # path) (PState t)"
    and "s \<le> t"
    and "PQueryCounter t = PQueryCounter s"
proof -
  have head:
    "PTranscript s = v # PTranscript u \<and>
      ro_absorb_lookup_chain u (PState s) [v] (PState u) \<and>
      s \<le> u \<and> PQueryCounter u = PQueryCounter s"
    using protocol_absorb_read_outcome_with_lookup_chain[OF read_value] by blast
  have tail:
    "length path = n \<and> PTranscript u = path @ PTranscript t \<and>
      ro_absorb_lookup_chain t (PState u) path (PState t) \<and>
      u \<le> t \<and> PQueryCounter t = PQueryCounter u"
    using ntimes_protocol_absorb_read_outcome_with_lookup_chain[OF path] by blast
  have composed:
    "ro_absorb_lookup_chain t (PState s) ([v] @ path) (PState t) \<and> s \<le> t"
    by (rule ro_absorb_lookup_chain_compose) (use head tail in auto)
  show "length path = n"
    and "PTranscript s = (v # path) @ PTranscript t"
    and "ro_absorb_lookup_chain t (PState s) (v # path) (PState t)"
    and "s \<le> t"
    and "PQueryCounter t = PQueryCounter s"
    using head tail composed by simp_all
qed

lemma ro_query_decommitment_step_successE:
  fixes s t :: "'f protocol_channel"
  assumes outcome: "Some (v,t) \<in> set_pmf ((ro_query_decommitment_step rt i) s)"
  obtains path s1 s2 where
    "Some (v,s1) \<in> set_pmf (protocol_absorb_read s)"
    "Some (path,s2) \<in>
      set_pmf ((ntimes protocol_absorb_read (floor_log (scale*clength))) s1)"
    "Some (rt,t) \<in>
      set_pmf ((check_authentication_path (scale*clength) i v path) s2)"
  using outcome unfolding ro_query_decommitment_step_def assert_def
  by (auto simp: Let_def elim!: set_pmf_bindE split: if_splits)

lemma ro_query_decommitment_step_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (qh, t) \<in>
      set_pmf ((ro_query_decommitment_step fr i) s)"
  obtains path chunk where
    "length path = floor_log (scale * clength)"
    "chunk = [qh] @ path"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  from ro_query_decommitment_step_successE[OF outcome]
  obtain path s1 s2 where
    read_value: "Some (qh,s1) \<in> set_pmf (protocol_absorb_read s)"
    and read_path: "Some (path,s2) \<in> set_pmf
      ((ntimes protocol_absorb_read (floor_log (scale * clength))) s1)"
    and check: "Some (fr,t) \<in> set_pmf
      ((check_authentication_path (scale * clength) i qh path) s2)" .
  note reads = protocol_absorb_read_path_evidence[OF read_value read_path]
  have ext_check: "s2 \<le> t"
    by (rule check_authentication_path_hash_extends[OF check])
  note frame = check_authentication_path_preserves_channel[OF check]
  have chain:
    "ro_absorb_lookup_chain t (PState s) (qh # path) (PState t)"
    using ro_absorb_lookup_chain_mono[OF reads(3) ext_check] frame(1) by simp
  have ext: "s \<le> t"
    by (rule hash_ext_trans[OF reads(4) ext_check])
  show thesis
    by (rule that[of path "[qh] @ path"])
      (use reads chain ext frame in simp_all)
qed

lemma mmap_ro_query_decommitment_steps_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (leaves, t) \<in>
      set_pmf ((mmap (map (ro_query_decommitment_step fr) idxs)) s)"
  obtains paths chunk where
    "length leaves = length idxs"
    "length paths = length idxs"
    "chunk = List.concat (map (\<lambda>(leaf, path). [leaf] @ path) (zip leaves paths))"
    "\<forall>path \<in> set paths. length path = floor_log (scale * clength)"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  have result:
    "\<exists>paths chunk.
      length leaves = length idxs \<and>
      length paths = length idxs \<and>
      chunk = List.concat (map (\<lambda>(leaf, path). [leaf] @ path) (zip leaves paths)) \<and>
      (\<forall>path \<in> set paths. length path = floor_log (scale * clength)) \<and>
      PTranscript s = chunk @ PTranscript t \<and>
      ro_absorb_lookup_chain t (PState s) chunk (PState t) \<and>
      s \<le> t \<and>
      PQueryCounter t = PQueryCounter s"
    using outcome
  proof (induction idxs arbitrary: s leaves t)
    case Nil
    then show ?case
      by (intro exI[of _ "[]"] conjI)
        (simp_all add: hash_ext_refl)
  next
    case (Cons i idxs)
    from Cons.prems obtain leaf leaves' s1 where
      head:
        "Some (leaf, s1) \<in>
          set_pmf ((ro_query_decommitment_step fr i) s)"
      and tail:
        "Some (leaves', t) \<in>
          set_pmf ((mmap (map (ro_query_decommitment_step fr) idxs)) s1)"
      and leaves_eq: "leaves = leaf # leaves'"
      by (auto elim!: set_pmf_bindE)
    from ro_query_decommitment_step_outcome_with_lookup_chain[OF head]
    obtain path head_chunk where
      path_len: "length path = floor_log (scale * clength)"
      and head_chunk_eq: "head_chunk = [leaf] @ path"
      and transcript_s: "PTranscript s = head_chunk @ PTranscript s1"
      and head_chain_s1:
        "ro_absorb_lookup_chain s1 (PState s) head_chunk (PState s1)"
      and ext_s_s1: "s \<le> s1"
      and counter_s1: "PQueryCounter s1 = PQueryCounter s"
      .
    from Cons.IH[OF tail]
    obtain paths tail_chunk where
      len_leaves': "length leaves' = length idxs"
      and len_paths: "length paths = length idxs"
      and tail_chunk_eq:
        "tail_chunk =
          List.concat (map (\<lambda>(leaf, path). [leaf] @ path) (zip leaves' paths))"
      and paths_len:
        "\<forall>path \<in> set paths. length path = floor_log (scale * clength)"
      and transcript_s1: "PTranscript s1 = tail_chunk @ PTranscript t"
      and tail_chain:
        "ro_absorb_lookup_chain t (PState s1) tail_chunk (PState t)"
      and ext_s1_t: "s1 \<le> t"
      and counter_t: "PQueryCounter t = PQueryCounter s1"
      by blast
    let ?paths = "path # paths"
    let ?chunk = "head_chunk @ tail_chunk"
    have composed:
      "ro_absorb_lookup_chain t (PState s) ?chunk (PState t) \<and> s \<le> t"
      by (rule ro_absorb_lookup_chain_compose)
        (use head_chain_s1 ext_s_s1 tail_chain ext_s1_t in auto)
    show ?case
      by (intro exI[of _ ?paths] exI[of _ ?chunk] conjI)
        (use leaves_eq path_len head_chunk_eq len_leaves' len_paths tail_chunk_eq
          paths_len transcript_s transcript_s1 composed counter_t counter_s1 in simp_all)
  qed
  then show thesis using that by blast
qed

lemma ro_check_decommit_on_query_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (leaves, t) \<in>
      set_pmf ((mmap (ro_check_decommit_on_query fr idx)) s)"
  obtains paths chunk where
    "query_decommitment_transcript idx leaves paths chunk"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  have map_eq:
    "ro_check_decommit_on_query fr idx =
      map (ro_query_decommitment_step fr) (powers_scaled idx)"
    unfolding ro_check_decommit_on_query_def by simp
  from mmap_ro_query_decommitment_steps_outcome_with_lookup_chain
      [OF outcome[unfolded map_eq]]
  obtain paths chunk where
    len_leaves: "length leaves = length (powers_scaled idx)"
    and len_paths: "length paths = length (powers_scaled idx)"
    and chunk_eq:
      "chunk = List.concat
        (map (\<lambda>(leaf, path). [leaf] @ path) (zip leaves paths))"
    and paths_len:
      "\<forall>path \<in> set paths. length path = floor_log (scale * clength)"
    and transcript: "PTranscript s = chunk @ PTranscript t"
    and chain:
      "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    and ext: "s \<le> t"
    and counter: "PQueryCounter t = PQueryCounter s"
    .
  have qtr: "query_decommitment_transcript idx leaves paths chunk"
    using len_leaves len_paths chunk_eq paths_len
    unfolding query_decommitment_transcript_def
    by (simp add: mult.commute case_prod_unfold)
  show ?thesis
    by (rule that[OF qtr transcript chain ext counter])
qed

lemma ro_fri_layer_opening_step_successE:
  fixes s t :: "'f protocol_channel"
  assumes outcome: "Some (out,t) \<in> set_pmf
    ((ro_fri_layer_opening_step (b,rt) (idx,x,len,pw)) s)"
  obtains xp s1 xp_path s2 xn s3 xn_path s4 where
    "Some (xp,s1) \<in> set_pmf (protocol_absorb_read s)"
    "Some (xp_path,s2) \<in> set_pmf
      ((ntimes protocol_absorb_read (floor_log len)) s1)"
    "Some (xn,s3) \<in> set_pmf (protocol_absorb_read s2)"
    "Some (xn_path,s4) \<in> set_pmf
      ((ntimes protocol_absorb_read (floor_log len)) s3)"
    "Some (out,t) \<in> set_pmf
      ((fri_layer_opening_finish b rt idx x len pw xp xp_path xn xn_path) s4)"
  using outcome unfolding ro_fri_layer_opening_step_def
  by (auto elim!: set_pmf_bindE)

lemma fri_layer_opening_finish_frame:
  fixes s t :: "'f protocol_channel"
  assumes outcome: "Some (out,t) \<in> set_pmf
    ((fri_layer_opening_finish b rt idx x len pw xp xp_path xn xn_path) s)"
  shows "xp = x"
    and "out = (idx mod (len div 2),
      fri_fold_value b xp xn (fri_fold_denominator ((h ^ idx) * shift) pw),
      len div 2, pw + pw)"
    and "s \<le> t"
    and "PState t = PState s"
    and "PTranscript t = PTranscript s"
    and "PQueryCounter t = PQueryCounter s"
proof -
  from fri_layer_opening_finish_successE[OF outcome] obtain u where
    xp_eq: "xp = x"
    and out: "out = (idx mod (len div 2),
      fri_fold_value b xp xn (fri_fold_denominator ((h ^ idx) * shift) pw),
      len div 2, pw + pw)"
    and first: "Some (rt,u) \<in> set_pmf
      ((check_authentication_path len idx xp xp_path) s)"
    and second: "Some (rt,t) \<in> set_pmf
      ((check_authentication_path len ((idx + len div 2) mod len) xn xn_path) u)"
    by blast
  have ext: "s \<le> t"
    by (rule hash_ext_trans[OF check_authentication_path_hash_extends[OF first]
          check_authentication_path_hash_extends[OF second]])
  show "xp = x"
    and "out = (idx mod (len div 2),
      fri_fold_value b xp xn (fri_fold_denominator ((h ^ idx) * shift) pw),
      len div 2, pw + pw)"
    and "s \<le> t"
    and "PState t = PState s"
    and "PTranscript t = PTranscript s"
    and "PQueryCounter t = PQueryCounter s"
    using xp_eq out ext check_authentication_path_preserves_channel[OF first]
      check_authentication_path_preserves_channel[OF second] by auto
qed

lemma ro_fri_layer_opening_step_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf ((ro_fri_layer_opening_step (b, f) (i, x, len, pw)) s)"
  obtains xp xp_path xn xn_path folded chunk where
    "out = (i mod (len div 2), folded, len div 2, pw + pw)"
    "xp = x"
    "folded = fri_fold_value b xp xn
      (fri_fold_denominator ((h ^ i) * shift) pw)"    "fri_layer_opening_chunk len xp xp_path xn xn_path chunk"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  from ro_fri_layer_opening_step_successE[OF outcome]
  obtain xp s1 xp_path s2 xn s3 xn_path s4 where
    read_xp: "Some (xp,s1) \<in> set_pmf (protocol_absorb_read s)"
    and read_xp_path: "Some (xp_path,s2) \<in> set_pmf
      ((ntimes protocol_absorb_read (floor_log len)) s1)"
    and read_xn: "Some (xn,s3) \<in> set_pmf (protocol_absorb_read s2)"
    and read_xn_path: "Some (xn_path,s4) \<in> set_pmf
      ((ntimes protocol_absorb_read (floor_log len)) s3)"
    and finish: "Some (out,t) \<in> set_pmf
      ((fri_layer_opening_finish b f i x len pw xp xp_path xn xn_path) s4)" .
  note first = protocol_absorb_read_path_evidence[OF read_xp read_xp_path]
  note second = protocol_absorb_read_path_evidence[OF read_xn read_xn_path]
  note frame = fri_layer_opening_finish_frame[OF finish]
  have reads:
    "ro_absorb_lookup_chain s4 (PState s)
      ((xp # xp_path) @ (xn # xn_path)) (PState s4) \<and> s \<le> s4"
    by (rule ro_absorb_lookup_chain_compose) (use first second in auto)
  let ?chunk = "[xp] @ xp_path @ [xn] @ xn_path"
  have chain: "ro_absorb_lookup_chain t (PState s) ?chunk (PState t)"
    using ro_absorb_lookup_chain_mono[OF conjunct1[OF reads] frame(3)] frame(4)
    by simp
  have ext: "s \<le> t"
    by (rule hash_ext_trans[OF conjunct2[OF reads] frame(3)])
  have chunk: "fri_layer_opening_chunk len xp xp_path xn xn_path ?chunk"
    using first(1) second(1) unfolding fri_layer_opening_chunk_def by simp
  have transcript: "PTranscript s = ?chunk @ PTranscript t"
    using first(2) second(2) frame(5) by simp
  have counter: "PQueryCounter t = PQueryCounter s"
    using first(5) second(5) frame(6) by simp
  show thesis
    by (rule that)
      (use frame(1,2) chunk transcript chain ext counter in auto)
qed

lemma ro_fri_layer_opening_step_outcome_extends_counter:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf ((ro_fri_layer_opening_step bf st) s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
proof -
  obtain b f where bf_eq: "bf = (b, f)"
    by (cases bf)
  obtain i x len pw where st_eq: "st = (i, x, len, pw)"
    by (cases st)
  from ro_fri_layer_opening_step_outcome_with_lookup_chain
      [OF outcome[unfolded bf_eq st_eq]]
  show ?thesis
    by blast
qed

lemma mfold_ro_fri_layer_opening_steps_outcome_with_lookup_chain_exists:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf
        ((mfold (i, x, len, pw) (map ro_fri_layer_opening_step bfs)) s)"
  shows
    "\<exists>layer_chunks chunk.
      fri_layers_transcript (length bfs) len layer_chunks chunk \<and>
      PTranscript s = chunk @ PTranscript t \<and>
      ro_absorb_lookup_chain t (PState s) chunk (PState t) \<and>
      s \<le> t \<and>
      PQueryCounter t = PQueryCounter s"
  using outcome
proof (induction bfs arbitrary: i x len pw s out t)
  case Nil
  then show ?case
    by (intro exI[of _ "[]"])
      (simp add: fri_layers_transcript_def hash_ext_refl)
next
  case (Cons bf bfs)
  obtain b f where bf_eq: "bf = (b, f)"
    by (cases bf)
  from Cons.prems obtain out1 s1 where
    head:
      "Some (out1, s1) \<in>
        set_pmf
          ((ro_fri_layer_opening_step bf (i, x, len, pw)) s)"
    and tail:
      "Some (out, t) \<in>
        set_pmf
          ((mfold out1 (map ro_fri_layer_opening_step bfs)) s1)"
    by (auto elim!: set_pmf_bindE)
  from ro_fri_layer_opening_step_outcome_with_lookup_chain
      [OF head[unfolded bf_eq]]
  obtain xp xp_path xn xn_path folded head_chunk where
    out1_eq:
      "out1 = (i mod (len div 2), folded, len div 2, pw + pw)"
    and xp_eq: "xp = x"
    and folded_eq:
      "folded = fri_fold_value b xp xn
        (fri_fold_denominator ((h ^ i) * shift) pw)"
    and head_shape:
      "fri_layer_opening_chunk len xp xp_path xn xn_path head_chunk"
    and head_transcript:
      "PTranscript s = head_chunk @ PTranscript s1"
    and head_chain:
      "ro_absorb_lookup_chain s1 (PState s) head_chunk (PState s1)"
    and head_ext: "s \<le> s1"
    and head_counter: "PQueryCounter s1 = PQueryCounter s"
    .
  from Cons.IH[OF tail[unfolded out1_eq]] obtain layer_chunks tail_chunk where
    tail_layers:
      "fri_layers_transcript (length bfs) (len div 2) layer_chunks tail_chunk"
    and tail_transcript:
      "PTranscript s1 = tail_chunk @ PTranscript t"
    and tail_chain:
      "ro_absorb_lookup_chain t (PState s1) tail_chunk (PState t)"
    and tail_ext: "s1 \<le> t"
    and tail_counter: "PQueryCounter t = PQueryCounter s1"
    by blast
  let ?chunks = "head_chunk # layer_chunks"
  let ?chunk = "head_chunk @ tail_chunk"
  have layers:
    "fri_layers_transcript (length (bf # bfs)) len ?chunks ?chunk"
    using head_shape tail_layers
    unfolding fri_layers_transcript_def
    by auto
  have composed:
    "ro_absorb_lookup_chain t (PState s) ?chunk (PState t) \<and> s \<le> t"
    by (rule ro_absorb_lookup_chain_compose)
      (use head_chain head_ext tail_chain tail_ext in auto)
  show ?case
    by (intro exI[of _ ?chunks] exI[of _ ?chunk])
      (use layers composed head_transcript tail_transcript head_counter tail_counter in auto)
qed

lemma mfold_ro_fri_layer_opening_steps_outcome_extends_counter:
  fixes st :: "nat \<times> 'f \<times> nat \<times> nat"
    and s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf
        ((mfold st (map ro_fri_layer_opening_step fl)) s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
proof -
  obtain i x len pw where st_eq: "st = (i, x, len, pw)"
    by (cases st) auto
  show ?thesis
    using mfold_ro_fri_layer_opening_steps_outcome_with_lookup_chain_exists
      [OF outcome[unfolded st_eq]]
    by blast
qed

lemma ro_receive_query_commits_outcome_extends_counter:
  fixes st :: "nat \<times> 'f \<times> nat \<times> nat"
    and s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf ((mfold st (ro_receive_query_commits fl)) s)"
  shows "s \<le> t \<and> PQueryCounter t = PQueryCounter s"
  using outcome
  unfolding ro_receive_query_commits_def
  by (rule mfold_ro_fri_layer_opening_steps_outcome_extends_counter)

lemma mfold_ro_fri_layer_opening_steps_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf
        ((mfold (i, x, len, pw) (map ro_fri_layer_opening_step bfs)) s)"
  obtains layer_chunks chunk where
    "fri_layers_transcript (length bfs) len layer_chunks chunk"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
proof -
  from mfold_ro_fri_layer_opening_steps_outcome_with_lookup_chain_exists
      [OF outcome]
  obtain layer_chunks chunk where
    layers: "fri_layers_transcript (length bfs) len layer_chunks chunk"
    and transcript: "PTranscript s = chunk @ PTranscript t"
    and chain: "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    and ext: "s \<le> t"
    and counter: "PQueryCounter t = PQueryCounter s"
    by blast
  show ?thesis
    by (rule that[OF layers transcript chain ext counter])
qed

lemma ro_receive_query_commits_layers_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some (out, t) \<in>
      set_pmf ((mfold (i, x, len, pw) (ro_receive_query_commits bfs)) s)"
  obtains layer_chunks chunk where
    "fri_layers_transcript (length bfs) len layer_chunks chunk"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = PQueryCounter s"
  using outcome
  unfolding ro_receive_query_commits_def
  by (rule mfold_ro_fri_layer_opening_steps_outcome_with_lookup_chain)

end

setup \<open>Sign.root_path #> Sign.add_path "Soundness_FRI_RO_Actual_Query_Accepted_Evidence"\<close>

context soundness
begin

lemma ro_verifier_query_round_program_final_checks:
  assumes outcome:
    "Some ((), t) \<in>
      set_pmf
        ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
  obtains raw idx fv s0 s1 f_i f_len f_pow s2 c_i c_len c_pow s4
  where
    "Some (raw, s0) \<in> set_pmf (receive_query_index_challenge s)"
    "idx = index (to_nat raw)"
    "Some (fv, s1) \<in>
      set_pmf ((mmap (ro_check_decommit_on_query fr idx)) s0)"
    "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
      set_pmf
        ((mfold (idx, hd fv, clength * scale, 1)
            (ro_receive_query_commits f_fl)) s1)"
    "Some ((c_i, final, c_len, c_pow), s4) \<in>
      set_pmf
        ((mfold (idx, cp_eval as fv (h ^ idx * shift),
              clength * scale, 1)
            (ro_receive_query_commits fl)) s2)"
    "t = s4"
proof -
  from outcome obtain raw s0 fv s1 f_out s2 s3 c_out s4 where
    raw:
      "Some (raw, s0) \<in>
        set_pmf (receive_query_index_challenge s)"
    and query_decommit:
      "Some (fv, s1) \<in>
        set_pmf
          ((mmap
              (ro_check_decommit_on_query fr (index (to_nat raw)))) s0)"
    and trace_fri:
      "Some (f_out, s2) \<in>
        set_pmf
          ((mfold
              (index (to_nat raw), hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl)) s1)"
    and assert_trace:
      "Some ((), s3) \<in>
        set_pmf
          ((assert (case f_out of (_, f_x, _, _) \<Rightarrow> f_x = f_final)) s2)"
    and comp_fri:
      "Some (c_out, s4) \<in>
        set_pmf
          ((mfold
              (index (to_nat raw),
                cp_eval as fv (h ^ index (to_nat raw) * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl)) s3)"
    and assert_comp:
      "Some ((), t) \<in>
        set_pmf
          ((assert (case c_out of (_, x, _, _) \<Rightarrow> x = final)) s4)"
    unfolding ro_verifier_query_round_program_def
    by (auto simp: Let_def split: prod.splits elim!: set_pmf_bindE)
  obtain f_i f_x f_len f_pow where f_out_eq:
    "f_out = (f_i, f_x, f_len, f_pow)"
    by (cases f_out) auto
  have f_x_eq: "f_x = f_final"
    using assert_trace unfolding assert_def f_out_eq
    by (cases "f_x = f_final") (auto simp: throw_no_outcome)
  have s3_eq: "s3 = s2"
    using assert_trace unfolding assert_def f_out_eq f_x_eq by simp
  obtain c_i c_x c_len c_pow where c_out_eq:
    "c_out = (c_i, c_x, c_len, c_pow)"
    by (cases c_out) auto
  have c_x_eq: "c_x = final"
    using assert_comp unfolding assert_def c_out_eq
    by (cases "c_x = final") (auto simp: throw_no_outcome)
  have t_eq: "t = s4"
    using assert_comp unfolding assert_def c_out_eq c_x_eq by simp
  have trace_fri':
    "Some ((f_i, f_final, f_len, f_pow), s2) \<in>
      set_pmf
        ((mfold
            (index (to_nat raw), hd fv, clength * scale, 1)
            (ro_receive_query_commits f_fl)) s1)"
    using trace_fri f_out_eq f_x_eq by simp
  have comp_fri':
    "Some ((c_i, final, c_len, c_pow), s4) \<in>
      set_pmf
        ((mfold
            (index (to_nat raw),
              cp_eval as fv (h ^ index (to_nat raw) * shift),
              clength * scale, 1)
            (ro_receive_query_commits fl)) s2)"
    using comp_fri c_out_eq c_x_eq s3_eq by simp
  show ?thesis
    by (rule that[OF raw refl query_decommit trace_fri' comp_fri' t_eq])
qed

end

setup \<open>Sign.root_path #> Sign.add_path "Staged_Security_Experiment_RO_Query_Round_Replay"\<close>

context soundness
begin

lemma ro_verifier_query_round_program_outcome_with_lookup_chain:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some ((), t) \<in>
      set_pmf
        ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
  obtains raw s1 chunk where
    "Some (raw, s1) \<in> set_pmf (receive_query_index_challenge s)"
    "PState s1 = PState s"
    "PTranscript s1 = PTranscript s"
    "s \<le> s1"
    "PQueryCounter s1 = Suc (PQueryCounter s)"
    "verifier_query_round_chunk (index (to_nat raw)) (map snd f_fl) (map snd fl) chunk"
    "PTranscript s = chunk @ PTranscript t"
    "ro_absorb_lookup_chain t (PState s) chunk (PState t)"
    "s \<le> t"
    "PQueryCounter t = Suc (PQueryCounter s)"
proof -
  obtain raw fv s1 s2 f_i f_len f_pow s3 i len pw where
    challenge:
      "Some (raw, s1) \<in> set_pmf (receive_query_index_challenge s)"
    and decommit:
      "Some (fv, s2) \<in>
        set_pmf
          ((mmap (ro_check_decommit_on_query fr (index (to_nat raw)))) s1)"
    and trace_fri:
      "Some ((f_i, f_final, f_len, f_pow), s3) \<in>
        set_pmf
          ((mfold (index (to_nat raw), hd fv, clength * scale, 1)
              (ro_receive_query_commits f_fl)) s2)"
    and composition_fri:
      "Some ((i, final, len, pw), t) \<in>
        set_pmf
          ((mfold
              (index (to_nat raw),
                cp_eval as fv (h ^ index (to_nat raw) * shift),
                clength * scale, 1)
              (ro_receive_query_commits fl)) s3)"
    by (rule ro_verifier_query_round_program_final_checks[OF outcome]) auto
  have challenge_ext: "s \<le> s1"
    and challenge_state: "PState s1 = PState s"
    and challenge_transcript: "PTranscript s1 = PTranscript s"
    using receive_query_index_challenge_outcome[OF challenge]
    by simp_all
  have challenge_counter: "PQueryCounter s1 = Suc (PQueryCounter s)"
    using receive_query_index_challenge_counter_outcome[OF challenge]
    by simp
  from ro_check_decommit_on_query_outcome_with_lookup_chain[OF decommit]
  obtain paths query_chunk where
    query_shape:
      "query_decommitment_transcript (index (to_nat raw)) fv paths query_chunk"
    and query_transcript:
      "PTranscript s1 = query_chunk @ PTranscript s2"
    and query_chain:
      "ro_absorb_lookup_chain s2 (PState s1) query_chunk (PState s2)"
    and query_ext: "s1 \<le> s2"
    and query_counter: "PQueryCounter s2 = PQueryCounter s1"
    .
  from ro_receive_query_commits_layers_outcome_with_lookup_chain[OF trace_fri]
  obtain trace_layer_chunks trace_chunk where
    trace_layers:
      "fri_layers_transcript (length f_fl) (clength * scale)
        trace_layer_chunks trace_chunk"
    and trace_transcript:
      "PTranscript s2 = trace_chunk @ PTranscript s3"
    and trace_chain:
      "ro_absorb_lookup_chain s3 (PState s2) trace_chunk (PState s3)"
    and trace_ext: "s2 \<le> s3"
    and trace_counter: "PQueryCounter s3 = PQueryCounter s2"
    .
  from ro_receive_query_commits_layers_outcome_with_lookup_chain[OF composition_fri]
  obtain composition_layer_chunks composition_chunk where
    composition_layers:
      "fri_layers_transcript (length fl) (clength * scale)
        composition_layer_chunks composition_chunk"
    and composition_transcript:
      "PTranscript s3 = composition_chunk @ PTranscript t"
    and composition_chain:
      "ro_absorb_lookup_chain t (PState s3) composition_chunk (PState t)"
    and composition_ext: "s3 \<le> t"
    and composition_counter: "PQueryCounter t = PQueryCounter s3"
    .
  let ?chunk = "query_chunk @ trace_chunk @ composition_chunk"
  have chunk_shape:
    "verifier_query_round_chunk (index (to_nat raw)) (map snd f_fl) (map snd fl) ?chunk"
    unfolding verifier_query_round_chunk_def
    apply (rule exI[where x=query_chunk])
    apply (rule exI[where x=trace_chunk])
    apply (rule exI[where x=composition_chunk])
    apply (rule exI[where x=fv])
    apply (rule exI[where x=paths])
    apply (rule exI[where x=trace_layer_chunks])
    apply (rule exI[where x=composition_layer_chunks])
    using query_shape trace_layers composition_layers
    by simp
  have trace_ext_s2_t: "s2 \<le> t"
    by (rule hash_ext_trans[OF trace_ext composition_ext])
  have query_ext_s1_t: "s1 \<le> t"
    by (rule hash_ext_trans[OF query_ext trace_ext_s2_t])
  have ext: "s \<le> t"
    by (rule hash_ext_trans[OF challenge_ext query_ext_s1_t])
  have query_chain_t:
    "ro_absorb_lookup_chain t (PState s) query_chunk (PState s2)"
  proof -
    have "ro_absorb_lookup_chain t (PState s1) query_chunk (PState s2)"
      by (rule ro_absorb_lookup_chain_mono[OF query_chain trace_ext_s2_t])
    then show ?thesis
      using challenge_state by simp
  qed
  have trace_chain_t:
    "ro_absorb_lookup_chain t (PState s2) trace_chunk (PState s3)"
    by (rule ro_absorb_lookup_chain_mono[OF trace_chain composition_ext])
  have composition_chain_t:
    "ro_absorb_lookup_chain t (PState s3) composition_chunk (PState t)"
    using composition_chain by simp
  have query_trace_chain:
    "ro_absorb_lookup_chain t (PState s) (query_chunk @ trace_chunk)
      (PState s3)"
    by (rule ro_absorb_lookup_chain_append[OF query_chain_t trace_chain_t])
  have chain:
    "ro_absorb_lookup_chain t (PState s) ?chunk (PState t)"
    using ro_absorb_lookup_chain_append[OF query_trace_chain composition_chain_t]
    by simp
  have transcript: "PTranscript s = ?chunk @ PTranscript t"
    using challenge_transcript query_transcript trace_transcript
      composition_transcript
    by simp
  have counter: "PQueryCounter t = Suc (PQueryCounter s)"
    using challenge_counter query_counter trace_counter composition_counter
    by simp
  show ?thesis
    by (rule that[OF challenge challenge_state challenge_transcript
          challenge_ext challenge_counter chunk_shape transcript chain ext counter])
qed

lemma ro_verifier_query_round_program_outcome_extends_counter:
  fixes s t :: "'f protocol_channel"
  assumes outcome:
    "Some ((), t) \<in>
      set_pmf
        ((ro_verifier_query_round_program fr f_fl f_final as fl final) s)"
  shows "s \<le> t \<and> PQueryCounter t = Suc (PQueryCounter s)"
  using ro_verifier_query_round_program_outcome_with_lookup_chain[OF outcome]
  by blast

lemma ro_absorb_lookup_chain_nonempty_final_in_output_values:
  assumes chain: "ro_absorb_lookup_chain s start xs final"
    and nonempty: "xs \<noteq> []"
  shows "final \<in> hash_map_output_values s"
proof -
  obtain ys y where xs_eq: "xs = ys @ [y]"
    using nonempty by (cases xs rule: rev_cases) auto
  from ro_absorb_lookup_chain_snoc[OF chain[unfolded xs_eq]]
  obtain mid where
    "fmlookup (HashMap s) (TranscriptAbsorb mid y) = Some final"
    by blast
  then show ?thesis
    unfolding hash_map_output_values_def by blast
qed

lemma hash_map_lookup_key_unique_if_no_output_collision:
  assumes clean: "\<not> hash_map_output_collision s"
    and left: "fmlookup (HashMap s) x = Some z"
    and right: "fmlookup (HashMap s) y = Some z"
  shows "x = y"
proof (rule ccontr)
  assume "x \<noteq> y"
  then have "hash_map_output_collision s"
    unfolding hash_map_output_collision_def
    using left right by blast
  then show False
    using clean by contradiction
qed

lemma ro_absorb_lookup_chain_injective_if_clean_and_no_initial_target:
  assumes clean: "\<not> hash_map_output_collision s"
    and no_initial_target: "start \<notin> hash_map_output_values s"
    and left: "ro_absorb_lookup_chain s start xs final"
    and right: "ro_absorb_lookup_chain s start ys final"
  shows "xs = ys"
  using left right
proof (induction xs arbitrary: ys final rule: rev_induct)
  case Nil
  have final_eq: "final = start"
    using Nil.prems(1) by simp
  have ys_empty: "ys = []"
  proof (rule ccontr)
    assume ys_nonempty: "ys \<noteq> []"
    have target: "start \<in> hash_map_output_values s"
      by (rule ro_absorb_lookup_chain_nonempty_final_in_output_values[
            OF Nil.prems(2)[unfolded final_eq] ys_nonempty])
    show False
      by (metis no_initial_target target)
  qed
  show ?case
    using ys_empty by simp
next
  case (snoc x xs)
  have ys_nonempty: "ys \<noteq> []"
  proof
    assume ys_empty: "ys = []"
    have final_eq: "final = start"
      using snoc.prems(2) ys_empty by simp
    have left_nonempty: "xs @ [x] \<noteq> []"
      by simp
    have target: "start \<in> hash_map_output_values s"
      by (rule ro_absorb_lookup_chain_nonempty_final_in_output_values[
            OF snoc.prems(1)[unfolded final_eq] left_nonempty])
    show False
      by (metis no_initial_target target)
  qed
  obtain ys' y where ys_eq: "ys = ys' @ [y]"
    using ys_nonempty by (cases ys rule: rev_cases) auto
  from ro_absorb_lookup_chain_snoc[OF snoc.prems(1)]
  obtain mid_left where
    prefix_left: "ro_absorb_lookup_chain s start xs mid_left"
    and lookup_left:
      "fmlookup (HashMap s) (TranscriptAbsorb mid_left x) = Some final"
    by blast
  from ro_absorb_lookup_chain_snoc[
      OF snoc.prems(2)[unfolded ys_eq]]
  obtain mid_right where
    prefix_right: "ro_absorb_lookup_chain s start ys' mid_right"
    and lookup_right:
      "fmlookup (HashMap s) (TranscriptAbsorb mid_right y) = Some final"
    by blast
  have key_eq:
    "TranscriptAbsorb mid_left x = TranscriptAbsorb mid_right y"
    by (rule hash_map_lookup_key_unique_if_no_output_collision[
          OF clean lookup_left lookup_right])
  have mid_eq: "mid_left = mid_right"
    and x_eq: "x = y"
    using key_eq by simp_all
  have prefix_eq: "xs = ys'"
    by (rule snoc.IH[OF prefix_left])
      (use prefix_right mid_eq in simp)
  show ?case
    unfolding ys_eq
    using prefix_eq x_eq by simp
qed

lemma ro_absorb_lookup_chain_functional:
  assumes left: "ro_absorb_lookup_chain s start xs final_left"
    and right: "ro_absorb_lookup_chain s start xs final_right"
  shows "final_left = final_right"
  using left right
proof (induction xs arbitrary: start)
  case Nil
  then show ?case
    by simp
next
  case (Cons x xs)
  then obtain next_left next_right where
    lookup_left:
      "fmlookup (HashMap s) (TranscriptAbsorb start x) = Some next_left"
    and tail_left:
      "ro_absorb_lookup_chain s next_left xs final_left"
    and lookup_right:
      "fmlookup (HashMap s) (TranscriptAbsorb start x) = Some next_right"
    and tail_right:
      "ro_absorb_lookup_chain s next_right xs final_right"
    by auto
  have next_eq: "next_left = next_right"
    using lookup_left lookup_right by simp
  have tail_right':
    "ro_absorb_lookup_chain s next_left xs final_right"
    using tail_right next_eq by simp
  show ?case
    by (rule Cons.IH[OF tail_left tail_right'])
qed

lemma ro_absorb_lookup_chain_same_final_state:
  assumes builder_chain:
    "ro_absorb_lookup_chain sent start xs builder_final"
    and verifier_chain:
      "ro_absorb_lookup_chain final_state start xs verifier_final"
    and ext: "sent \<le> final_state"
  shows "builder_final = verifier_final"
proof -
  have builder_chain_final:
    "ro_absorb_lookup_chain final_state start xs builder_final"
    by (rule ro_absorb_lookup_chain_mono[OF builder_chain ext])
  show ?thesis
    by (rule ro_absorb_lookup_chain_functional
        [OF builder_chain_final verifier_chain])
qed

lemma ro_verifier_query_round_supplied_head_replay:
  fixes builder sent head_final verifier_state verifier_final :: "'f protocol_channel"
  assumes builder_chain:
      "ro_absorb_lookup_chain sent (PState builder) chunk (PState head_final)"
    and recorded:
      "fmlookup (HashMap sent)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
    and chunk_shape:
      "verifier_query_round_chunk (index (to_nat raw))
        (map snd f_fl) (map snd fl) chunk"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq: "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix: "PTranscript verifier_state = chunk @ rest"
    and verifier_out:
      "Some ((),verifier_final) \<in> set_pmf
        ((ro_verifier_query_round_program fr f_fl f_final as fl final) verifier_state)"
  shows "PState verifier_final = PState head_final \<and>
    PTranscript verifier_final = rest \<and> verifier_state \<le> verifier_final \<and>
    PQueryCounter verifier_final = Suc (PQueryCounter builder) \<and>
    fmlookup (HashMap verifier_final)
      (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
proof -
  from ro_verifier_query_round_program_outcome_with_lookup_chain[OF verifier_out]
  obtain vraw vs1 vchunk where
    verifier_challenge:
      "Some (vraw,vs1) \<in> set_pmf (receive_query_index_challenge verifier_state)"
    and verifier_chunk_shape:
      "verifier_query_round_chunk (index (to_nat vraw))
        (map snd f_fl) (map snd fl) vchunk"
    and verifier_transcript:
      "PTranscript verifier_state = vchunk @ PTranscript verifier_final"
    and verifier_chain:
      "ro_absorb_lookup_chain verifier_final (PState verifier_state) vchunk
        (PState verifier_final)"
    and verifier_ext: "verifier_state \<le> verifier_final"
    and verifier_counter:
      "PQueryCounter verifier_final = Suc (PQueryCounter verifier_state)"
    by metis
  have raw_eq: "vraw = raw"
    using receive_query_index_challenge_matches_extended_recorded_lookup[
      OF recorded sent_ext state_eq counter_eq verifier_challenge] by simp
  have chunk_len:
    "length chunk = verifier_query_round_transcript_length (index (to_nat raw))
      (map snd f_fl) (map snd fl)"
    by (rule verifier_query_round_chunk_length[OF chunk_shape])
  have vchunk_len:
    "length vchunk = verifier_query_round_transcript_length (index (to_nat vraw))
      (map snd f_fl) (map snd fl)"
    by (rule verifier_query_round_chunk_length[OF verifier_chunk_shape])
  have len_eq: "length vchunk = length chunk"
    using chunk_len vchunk_len raw_eq by simp
  have vchunk_take: "vchunk = take (length vchunk) (PTranscript verifier_state)"
    using verifier_transcript by simp
  have chunk_take: "chunk = take (length chunk) (PTranscript verifier_state)"
    using transcript_prefix by simp
  have chunk_eq: "vchunk = chunk" using vchunk_take chunk_take len_eq by simp
  have tail_transcript: "PTranscript verifier_final = rest"
    using verifier_transcript transcript_prefix chunk_eq by simp
  have sent_ext_final: "sent \<le> verifier_final"
    by (rule hash_ext_trans[OF sent_ext verifier_ext])
  have verifier_chain_builder:
    "ro_absorb_lookup_chain verifier_final (PState builder) chunk (PState verifier_final)"
    using verifier_chain state_eq chunk_eq by simp
  have state_sync: "PState head_final = PState verifier_final"
    by (rule ro_absorb_lookup_chain_same_final_state[
      OF builder_chain verifier_chain_builder sent_ext_final])
  have recorded_final:
    "fmlookup (HashMap verifier_final)
      (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
    by (rule hash_extension_lookup[OF recorded sent_ext_final])
  show ?thesis
    using state_sync tail_transcript verifier_ext verifier_counter counter_eq recorded_final by simp
qed

lemma ro_checked_staged_query_program_Suc_verifier_round_syncE:
  fixes builder sent verifier_state verifier_state' :: "'f protocol_channel"
    and rest :: "'f list"
  assumes controlled: "staged_adversary_controlled budgets A"
    and bound: "i + Suc n \<le> length (query_opening_budgets budgets)"
    and builder_out:
      "Some (chunks, sent) \<in>
        set_pmf
          ((ro_checked_staged_query_program A trace_roots composition_roots
              i (Suc n)) builder)"
    and sent_ext: "sent \<le> verifier_state"
    and state_eq: "PState verifier_state = PState builder"
    and counter_eq: "PQueryCounter verifier_state = PQueryCounter builder"
    and transcript_prefix:
      "PTranscript verifier_state = List.concat chunks @ rest"
    and trace_roots_eq: "trace_roots = map snd f_fl"
    and composition_roots_eq: "composition_roots = map snd fl"
    and verifier_out:
      "Some ((), verifier_state') \<in>
        set_pmf
          ((ro_verifier_query_round_program fr f_fl f_final as fl final)
            verifier_state)"
  obtains raw chunk chunks' s1 s2 s3 where
    "Some (raw, s1) \<in> set_pmf (receive_query_index_challenge builder)"
    "Some (chunk, s2) \<in> set_pmf ((query_opening_stage A i raw) s1)"
    "verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk"
    "Some ((), s3) \<in> set_pmf ((ro_record_staged_messages chunk) s2)"
    "Some (chunks', sent) \<in>
      set_pmf
        ((ro_checked_staged_query_program A trace_roots composition_roots
            (Suc i) n) s3)"
    "chunks = chunk # chunks'"
    "PState verifier_state' = PState s3"
    "PTranscript verifier_state' = List.concat chunks' @ rest"
    "verifier_state \<le> verifier_state'"
    "PQueryCounter verifier_state' = Suc (PQueryCounter builder)"
    "ro_absorb_lookup_chain sent (PState builder) chunk (PState s3)"
proof -
  obtain raw chunk chunks' s1 s2 s3 where
    challenge: "Some (raw,s1) \<in> set_pmf (receive_query_index_challenge builder)"
    and stage: "Some (chunk,s2) \<in> set_pmf ((query_opening_stage A i raw) s1)"
    and chunk_shape:
      "verifier_query_round_chunk (index (to_nat raw)) trace_roots composition_roots chunk"
    and record_out: "Some ((),s3) \<in> set_pmf ((ro_record_staged_messages chunk) s2)"
    and tail: "Some (chunks',sent) \<in> set_pmf
      ((ro_checked_staged_query_program A trace_roots composition_roots (Suc i) n) s3)"
    and chunks_eq: "chunks = chunk # chunks'"
    and head_chain: "ro_absorb_lookup_chain sent (PState builder) chunk (PState s3)"
    and recorded:
      "fmlookup (HashMap sent)
        (QueryIndexChallenge (PQueryCounter builder) (PState builder)) = Some raw"
    by (rule ro_checked_staged_query_program_Suc_synchronizationE[
      OF controlled bound builder_out]) auto
  have shape:
    "verifier_query_round_chunk (index (to_nat raw)) (map snd f_fl) (map snd fl) chunk"
    using chunk_shape trace_roots_eq composition_roots_eq by simp
  have prefix:
    "PTranscript verifier_state = chunk @ (List.concat chunks' @ rest)"
    using transcript_prefix chunks_eq by simp
  note replay = ro_verifier_query_round_supplied_head_replay[
    OF head_chain recorded shape sent_ext state_eq counter_eq prefix verifier_out]
  show ?thesis
    by (rule that[OF challenge stage chunk_shape record_out tail chunks_eq])
      (use replay head_chain  in auto)
qed

end

end
