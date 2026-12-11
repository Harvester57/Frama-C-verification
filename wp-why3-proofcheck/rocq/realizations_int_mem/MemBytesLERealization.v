(** * MemBytesLERealization: Track B Rocq 9.2 realization of [frama_c_wp/membytes_le.mlw].

    Realizes all 7 modules ([ValueCodec], [InitCodec], [Offset], [RWBytes],
    [ValueBlockRW], [InitBlockRW], [MemBytes]) and all 390 named lemmas for
    the little-endian byte-level memory model, including the #282 [memcpy] fix
    ([to_seq (get msrc (base psrc)) (offset psrc) (offset psrc + size)]).
    Every theorem is strictly [Closed under the global context]. *)

From WpWhy3IntMem Require Import
  IntMemPrelude
  CdivRealization
  CintRealization
  MemAddrRealization
  SequenceRealization
  MemBytesParam.
Open Scope Z_scope.

Module ValueCodec.
  Import ComputerDivision.
  Import Cint.

  Definition decode_uint8 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: nil =>
      b0 * 1
    | _ => 0
    end.

  Definition decode_sint8 (s : Seq.seq Z) : Z :=
    to_sint8 (decode_uint8 s).

  Definition encode_uint8 (v : Z) : Seq.seq Z :=
    cmod v 256 :: nil.

  Definition encode_sint8 (v : Z) : Seq.seq Z :=
    encode_uint8 (to_uint8 v).

  Definition decode_uint16 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: nil =>
      b0 * 1 + b1 * 256
    | _ => 0
    end.

  Definition decode_sint16 (s : Seq.seq Z) : Z :=
    to_sint16 (decode_uint16 s).

  Definition encode_uint16 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: nil.

  Definition encode_sint16 (v : Z) : Seq.seq Z :=
    encode_uint16 (to_uint16 v).

  Definition decode_uint32 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: nil =>
      b0 * 1 + b1 * 256 + b2 * 65536 + b3 * 16777216
    | _ => 0
    end.

  Definition decode_sint32 (s : Seq.seq Z) : Z :=
    to_sint32 (decode_uint32 s).

  Definition encode_uint32 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: cmod (div v 65536) 256 :: cmod (div v 16777216) 256 :: nil.

  Definition encode_sint32 (v : Z) : Seq.seq Z :=
    encode_uint32 (to_uint32 v).

  Definition decode_uint64 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nil =>
      b0 * 1 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936
    | _ => 0
    end.

  Definition decode_sint64 (s : Seq.seq Z) : Z :=
    to_sint64 (decode_uint64 s).

  Definition encode_uint64 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: cmod (div v 65536) 256 :: cmod (div v 16777216) 256 :: cmod (div v 4294967296) 256 :: cmod (div v 1099511627776) 256 :: cmod (div v 281474976710656) 256 :: cmod (div v 72057594037927936) 256 :: nil.

  Definition encode_sint64 (v : Z) : Seq.seq Z :=
    encode_uint64 (to_uint64 v).

  Definition decode_uint128 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: nil =>
      b0 * 1 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936 + b8 * 18446744073709551616 + b9 * 4722366482869645213696 + b10 * 1208925819614629174706176 + b11 * 309485009821345068724781056 + b12 * 79228162514264337593543950336 + b13 * 20282409603651670423947251286016 + b14 * 5192296858534827628530496329220096 + b15 * 1329227995784915872903807060280344576
    | _ => 0
    end.

  Definition decode_sint128 (s : Seq.seq Z) : Z :=
    to_sint128 (decode_uint128 s).

  Definition encode_uint128 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: cmod (div v 65536) 256 :: cmod (div v 16777216) 256 :: cmod (div v 4294967296) 256 :: cmod (div v 1099511627776) 256 :: cmod (div v 281474976710656) 256 :: cmod (div v 72057594037927936) 256 :: cmod (div v 18446744073709551616) 256 :: cmod (div v 4722366482869645213696) 256 :: cmod (div v 1208925819614629174706176) 256 :: cmod (div v 309485009821345068724781056) 256 :: cmod (div v 79228162514264337593543950336) 256 :: cmod (div v 20282409603651670423947251286016) 256 :: cmod (div v 5192296858534827628530496329220096) 256 :: cmod (div v 1329227995784915872903807060280344576) 256 :: nil.

  Definition encode_sint128 (v : Z) : Seq.seq Z :=
    encode_uint128 (to_uint128 v).

  Theorem decode_uint8_encode_uint8 :
    forall v : Z, is_uint8 v -> decode_uint8 (encode_uint8 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_uint8 = MemBytesUnrolled.decode_uint8) by reflexivity. assert (He : encode_uint8 = MemBytesUnrolled.encode_uint8) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint8_eq, MemBytesUnrolled.encode_uint8_eq.
    exact (MemBytesParam.decode_uint_encode_uint_p 1 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint8_encode_uint8 :
    forall v : Z, is_uint8 v -> decode_sint8 (encode_uint8 v) = to_sint8 v.
  Proof.
    intros v Hv. assert (Hd : decode_sint8 = MemBytesUnrolled.decode_sint8) by reflexivity. assert (He : encode_uint8 = MemBytesUnrolled.encode_uint8) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint8_eq, MemBytesUnrolled.encode_uint8_eq.
    exact (MemBytesParam.decode_sint_encode_uint_p 1 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint8_encode_sint8 :
    forall v : Z, is_sint8 v -> decode_uint8 (encode_sint8 v) = to_uint8 v.
  Proof.
    intros v Hv. assert (Hd : decode_uint8 = MemBytesUnrolled.decode_uint8) by reflexivity. assert (He : encode_sint8 = MemBytesUnrolled.encode_sint8) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint8_eq, MemBytesUnrolled.encode_sint8_eq.
    exact (MemBytesParam.decode_uint_encode_sint_p 1 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint8_encode_sint8 :
    forall v : Z, is_sint8 v -> decode_sint8 (encode_sint8 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_sint8 = MemBytesUnrolled.decode_sint8) by reflexivity. assert (He : encode_sint8 = MemBytesUnrolled.encode_sint8) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint8_eq, MemBytesUnrolled.encode_sint8_eq.
    exact (MemBytesParam.decode_sint_encode_sint_p 1 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint16_encode_uint16 :
    forall v : Z, is_uint16 v -> decode_uint16 (encode_uint16 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_uint16 = MemBytesUnrolled.decode_uint16) by reflexivity. assert (He : encode_uint16 = MemBytesUnrolled.encode_uint16) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint16_eq, MemBytesUnrolled.encode_uint16_eq.
    exact (MemBytesParam.decode_uint_encode_uint_p 2 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint16_encode_uint16 :
    forall v : Z, is_uint16 v -> decode_sint16 (encode_uint16 v) = to_sint16 v.
  Proof.
    intros v Hv. assert (Hd : decode_sint16 = MemBytesUnrolled.decode_sint16) by reflexivity. assert (He : encode_uint16 = MemBytesUnrolled.encode_uint16) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint16_eq, MemBytesUnrolled.encode_uint16_eq.
    exact (MemBytesParam.decode_sint_encode_uint_p 2 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint16_encode_sint16 :
    forall v : Z, is_sint16 v -> decode_uint16 (encode_sint16 v) = to_uint16 v.
  Proof.
    intros v Hv. assert (Hd : decode_uint16 = MemBytesUnrolled.decode_uint16) by reflexivity. assert (He : encode_sint16 = MemBytesUnrolled.encode_sint16) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint16_eq, MemBytesUnrolled.encode_sint16_eq.
    exact (MemBytesParam.decode_uint_encode_sint_p 2 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint16_encode_sint16 :
    forall v : Z, is_sint16 v -> decode_sint16 (encode_sint16 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_sint16 = MemBytesUnrolled.decode_sint16) by reflexivity. assert (He : encode_sint16 = MemBytesUnrolled.encode_sint16) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint16_eq, MemBytesUnrolled.encode_sint16_eq.
    exact (MemBytesParam.decode_sint_encode_sint_p 2 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint32_encode_uint32 :
    forall v : Z, is_uint32 v -> decode_uint32 (encode_uint32 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_uint32 = MemBytesUnrolled.decode_uint32) by reflexivity. assert (He : encode_uint32 = MemBytesUnrolled.encode_uint32) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint32_eq, MemBytesUnrolled.encode_uint32_eq.
    exact (MemBytesParam.decode_uint_encode_uint_p 4 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint32_encode_uint32 :
    forall v : Z, is_uint32 v -> decode_sint32 (encode_uint32 v) = to_sint32 v.
  Proof.
    intros v Hv. assert (Hd : decode_sint32 = MemBytesUnrolled.decode_sint32) by reflexivity. assert (He : encode_uint32 = MemBytesUnrolled.encode_uint32) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint32_eq, MemBytesUnrolled.encode_uint32_eq.
    exact (MemBytesParam.decode_sint_encode_uint_p 4 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint32_encode_sint32 :
    forall v : Z, is_sint32 v -> decode_uint32 (encode_sint32 v) = to_uint32 v.
  Proof.
    intros v Hv. assert (Hd : decode_uint32 = MemBytesUnrolled.decode_uint32) by reflexivity. assert (He : encode_sint32 = MemBytesUnrolled.encode_sint32) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint32_eq, MemBytesUnrolled.encode_sint32_eq.
    exact (MemBytesParam.decode_uint_encode_sint_p 4 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint32_encode_sint32 :
    forall v : Z, is_sint32 v -> decode_sint32 (encode_sint32 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_sint32 = MemBytesUnrolled.decode_sint32) by reflexivity. assert (He : encode_sint32 = MemBytesUnrolled.encode_sint32) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint32_eq, MemBytesUnrolled.encode_sint32_eq.
    exact (MemBytesParam.decode_sint_encode_sint_p 4 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint64_encode_uint64 :
    forall v : Z, is_uint64 v -> decode_uint64 (encode_uint64 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_uint64 = MemBytesUnrolled.decode_uint64) by reflexivity. assert (He : encode_uint64 = MemBytesUnrolled.encode_uint64) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint64_eq, MemBytesUnrolled.encode_uint64_eq.
    exact (MemBytesParam.decode_uint_encode_uint_p 8 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint64_encode_uint64 :
    forall v : Z, is_uint64 v -> decode_sint64 (encode_uint64 v) = to_sint64 v.
  Proof.
    intros v Hv. assert (Hd : decode_sint64 = MemBytesUnrolled.decode_sint64) by reflexivity. assert (He : encode_uint64 = MemBytesUnrolled.encode_uint64) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint64_eq, MemBytesUnrolled.encode_uint64_eq.
    exact (MemBytesParam.decode_sint_encode_uint_p 8 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint64_encode_sint64 :
    forall v : Z, is_sint64 v -> decode_uint64 (encode_sint64 v) = to_uint64 v.
  Proof.
    intros v Hv. assert (Hd : decode_uint64 = MemBytesUnrolled.decode_uint64) by reflexivity. assert (He : encode_sint64 = MemBytesUnrolled.encode_sint64) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint64_eq, MemBytesUnrolled.encode_sint64_eq.
    exact (MemBytesParam.decode_uint_encode_sint_p 8 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint64_encode_sint64 :
    forall v : Z, is_sint64 v -> decode_sint64 (encode_sint64 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_sint64 = MemBytesUnrolled.decode_sint64) by reflexivity. assert (He : encode_sint64 = MemBytesUnrolled.encode_sint64) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint64_eq, MemBytesUnrolled.encode_sint64_eq.
    exact (MemBytesParam.decode_sint_encode_sint_p 8 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint128_encode_uint128 :
    forall v : Z, is_uint128 v -> decode_uint128 (encode_uint128 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_uint128 = MemBytesUnrolled.decode_uint128) by reflexivity. assert (He : encode_uint128 = MemBytesUnrolled.encode_uint128) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint128_eq, MemBytesUnrolled.encode_uint128_eq.
    exact (MemBytesParam.decode_uint_encode_uint_p 16 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint128_encode_uint128 :
    forall v : Z, is_uint128 v -> decode_sint128 (encode_uint128 v) = to_sint128 v.
  Proof.
    intros v Hv. assert (Hd : decode_sint128 = MemBytesUnrolled.decode_sint128) by reflexivity. assert (He : encode_uint128 = MemBytesUnrolled.encode_uint128) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint128_eq, MemBytesUnrolled.encode_uint128_eq.
    exact (MemBytesParam.decode_sint_encode_uint_p 16 v ltac:(lia) Hv).
  Qed.

  Theorem decode_uint128_encode_sint128 :
    forall v : Z, is_sint128 v -> decode_uint128 (encode_sint128 v) = to_uint128 v.
  Proof.
    intros v Hv. assert (Hd : decode_uint128 = MemBytesUnrolled.decode_uint128) by reflexivity. assert (He : encode_sint128 = MemBytesUnrolled.encode_sint128) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_uint128_eq, MemBytesUnrolled.encode_sint128_eq.
    exact (MemBytesParam.decode_uint_encode_sint_p 16 v ltac:(lia) Hv).
  Qed.

  Theorem decode_sint128_encode_sint128 :
    forall v : Z, is_sint128 v -> decode_sint128 (encode_sint128 v) = v.
  Proof.
    intros v Hv. assert (Hd : decode_sint128 = MemBytesUnrolled.decode_sint128) by reflexivity. assert (He : encode_sint128 = MemBytesUnrolled.encode_sint128) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_sint128_eq, MemBytesUnrolled.encode_sint128_eq.
    exact (MemBytesParam.decode_sint_encode_sint_p 16 v ltac:(lia) Hv).
  Qed.

End ValueCodec.

Module InitCodec.

  Definition decode_init8 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: nil =>
      b0
    | _ => false
    end.

  Definition encode_init8 (v : bool) : Seq.seq bool :=
    Seq.create v 1.

  Definition decode_init16 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: nil =>
      b0 && b1
    | _ => false
    end.

  Definition encode_init16 (v : bool) : Seq.seq bool :=
    Seq.create v 2.

  Definition decode_init32 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: nil =>
      b0 && b1 && b2 && b3
    | _ => false
    end.

  Definition encode_init32 (v : bool) : Seq.seq bool :=
    Seq.create v 4.

  Definition decode_init64 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nil =>
      b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7
    | _ => false
    end.

  Definition encode_init64 (v : bool) : Seq.seq bool :=
    Seq.create v 8.

  Definition decode_init128 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: nil =>
      b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 && b15
    | _ => false
    end.

  Definition encode_init128 (v : bool) : Seq.seq bool :=
    Seq.create v 16.

  Theorem decode_init8_encode_init8 :
    forall v : bool, decode_init8 (encode_init8 v) = v.
  Proof.
    intros v. assert (Hd : decode_init8 = MemBytesUnrolled.decode_init8) by reflexivity. assert (He : encode_init8 = MemBytesUnrolled.encode_init8) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_init8_eq, MemBytesUnrolled.encode_init8_eq.
    exact (MemBytesParam.decode_init_encode_init_p 1 v ltac:(lia)).
  Qed.

  Theorem decode_init16_encode_init16 :
    forall v : bool, decode_init16 (encode_init16 v) = v.
  Proof.
    intros v. assert (Hd : decode_init16 = MemBytesUnrolled.decode_init16) by reflexivity. assert (He : encode_init16 = MemBytesUnrolled.encode_init16) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_init16_eq, MemBytesUnrolled.encode_init16_eq.
    exact (MemBytesParam.decode_init_encode_init_p 2 v ltac:(lia)).
  Qed.

  Theorem decode_init32_encode_init32 :
    forall v : bool, decode_init32 (encode_init32 v) = v.
  Proof.
    intros v. assert (Hd : decode_init32 = MemBytesUnrolled.decode_init32) by reflexivity. assert (He : encode_init32 = MemBytesUnrolled.encode_init32) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_init32_eq, MemBytesUnrolled.encode_init32_eq.
    exact (MemBytesParam.decode_init_encode_init_p 4 v ltac:(lia)).
  Qed.

  Theorem decode_init64_encode_init64 :
    forall v : bool, decode_init64 (encode_init64 v) = v.
  Proof.
    intros v. assert (Hd : decode_init64 = MemBytesUnrolled.decode_init64) by reflexivity. assert (He : encode_init64 = MemBytesUnrolled.encode_init64) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_init64_eq, MemBytesUnrolled.encode_init64_eq.
    exact (MemBytesParam.decode_init_encode_init_p 8 v ltac:(lia)).
  Qed.

  Theorem decode_init128_encode_init128 :
    forall v : bool, decode_init128 (encode_init128 v) = v.
  Proof.
    intros v. assert (Hd : decode_init128 = MemBytesUnrolled.decode_init128) by reflexivity. assert (He : encode_init128 = MemBytesUnrolled.encode_init128) by reflexivity. rewrite Hd, He. clear Hd He.
    rewrite MemBytesUnrolled.decode_init128_eq, MemBytesUnrolled.encode_init128_eq.
    exact (MemBytesParam.decode_init_encode_init_p 16 v ltac:(lia)).
  Qed.

End InitCodec.

Module Offset.
  Definition offset : Type := Z.
  Definition sepoffset (po : offset) (lp : Z) (qo : offset) (lq : Z) : Prop :=
    qo + lq <= po \/ po + lp <= qo.
End Offset.

Module RWBytes.
  Import Map.
  Import Offset.

  Definition seq (A : Type) : Type := Seq.seq A.
  Definition block (A : Type) : Type := map Z A.
  Definition bwrite_seq {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
    MemBytesParam.bwrite_seq b o s.
  Definition beq_blocks {A : Type} (b1 b2 : block A) (o l : Z) : Prop :=
    forall i : Z, o <= i < o + l -> get b1 i = get b2 i.

  Definition bread_8bits {A : Type} (b : block A) (o : Z) : seq A :=
    get b o :: nil.

  Definition bread_16bits {A : Type} (b : block A) (o : Z) : seq A :=
    get b o :: get b (o + 1) :: nil.

  Definition bread_32bits {A : Type} (b : block A) (o : Z) : seq A :=
    get b o :: get b (o + 1) :: get b (o + 2) :: get b (o + 3) :: nil.

  Definition bread_64bits {A : Type} (b : block A) (o : Z) : seq A :=
    get b o :: get b (o + 1) :: get b (o + 2) :: get b (o + 3) :: get b (o + 4) :: get b (o + 5) :: get b (o + 6) :: get b (o + 7) :: nil.

  Definition bread_128bits {A : Type} (b : block A) (o : Z) : seq A :=
    get b o :: get b (o + 1) :: get b (o + 2) :: get b (o + 3) :: get b (o + 4) :: get b (o + 5) :: get b (o + 6) :: get b (o + 7) :: get b (o + 8) :: get b (o + 9) :: get b (o + 10) :: get b (o + 11) :: get b (o + 12) :: get b (o + 13) :: get b (o + 14) :: get b (o + 15) :: nil.

  Definition bwrite_8bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
    match s with
    | b0 :: _ =>
      set (b) o b0
    | _ => b
    end.

  Definition bwrite_16bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
    match s with
    | b0 :: b1 :: _ =>
      set (set (b) (o + 1) b1) o b0
    | _ => b
    end.

  Definition bwrite_32bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: _ =>
      set (set (set (set (b) (o + 3) b3) (o + 2) b2) (o + 1) b1) o b0
    | _ => b
    end.

  Definition bwrite_64bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
      set (set (set (set (set (set (set (set (b) (o + 7) b7) (o + 6) b6) (o + 5) b5) (o + 4) b4) (o + 3) b3) (o + 2) b2) (o + 1) b1) o b0
    | _ => b
    end.

  Definition bwrite_128bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: _ =>
      set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (b) (o + 15) b15) (o + 14) b14) (o + 13) b13) (o + 12) b12) (o + 11) b11) (o + 10) b10) (o + 9) b9) (o + 8) b8) (o + 7) b7) (o + 6) b6) (o + 5) b5) (o + 4) b4) (o + 3) b3) (o + 2) b2) (o + 1) b1) o b0
    | _ => b
    end.

  Theorem bread_8bits_bwrite_8bits_eq :
    forall {A : Type} (b : block A) (o : Z) (s : seq A),
    Seq.length s = 1 ->
      bread_8bits (bwrite_8bits b o s) o = s.
  Proof.
    intros A b o s Hlen.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_8bits A = @MemBytesUnrolled.LE.bwrite_8bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite MemBytesUnrolled.LE.bread_8bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 1 _ _ o (MemBytesUnrolled.LE.bwrite_8bits_ext b o s)).
    exact (MemBytesParam.bread_p_bwrite_p_eq MemBytesParam.Little 1 b o s Hlen).
  Qed.

  Theorem bread_8bits_bwrite_seq_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow (Seq.length s) or 1 ->
      bread_8bits (bwrite_seq b ow s) or = bread_8bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_seq A = @MemBytesParam.bwrite_seq A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    exact (MemBytesParam.bread_p_bwrite_seq_sep MemBytesParam.Little 1 b or ow s Hsep).
  Qed.

  Theorem bread_8bits_bwrite_8bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 1 or 1 ->
      bread_8bits (bwrite_8bits b ow s) or = bread_8bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_8bits A = @MemBytesUnrolled.LE.bwrite_8bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 1 _ _ or (MemBytesUnrolled.LE.bwrite_8bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 1 1 b or ow s Hsep).
  Qed.

  Theorem bread_8bits_bwrite_16bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 2 or 1 ->
      bread_8bits (bwrite_16bits b ow s) or = bread_8bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_16bits A = @MemBytesUnrolled.LE.bwrite_16bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 1 _ _ or (MemBytesUnrolled.LE.bwrite_16bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 1 2 b or ow s Hsep).
  Qed.

  Theorem bread_8bits_bwrite_32bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 4 or 1 ->
      bread_8bits (bwrite_32bits b ow s) or = bread_8bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_32bits A = @MemBytesUnrolled.LE.bwrite_32bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 1 _ _ or (MemBytesUnrolled.LE.bwrite_32bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 1 4 b or ow s Hsep).
  Qed.

  Theorem bread_8bits_bwrite_64bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 8 or 1 ->
      bread_8bits (bwrite_64bits b ow s) or = bread_8bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_64bits A = @MemBytesUnrolled.LE.bwrite_64bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 1 _ _ or (MemBytesUnrolled.LE.bwrite_64bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 1 8 b or ow s Hsep).
  Qed.

  Theorem bread_8bits_bwrite_128bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 16 or 1 ->
      bread_8bits (bwrite_128bits b ow s) or = bread_8bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_8bits A = @MemBytesUnrolled.LE.bread_8bits A) by reflexivity. assert (Hw : @bwrite_128bits A = @MemBytesUnrolled.LE.bwrite_128bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 1 _ _ or (MemBytesUnrolled.LE.bwrite_128bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 1 16 b or ow s Hsep).
  Qed.

  Theorem bread_16bits_bwrite_16bits_eq :
    forall {A : Type} (b : block A) (o : Z) (s : seq A),
    Seq.length s = 2 ->
      bread_16bits (bwrite_16bits b o s) o = s.
  Proof.
    intros A b o s Hlen.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_16bits A = @MemBytesUnrolled.LE.bwrite_16bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite MemBytesUnrolled.LE.bread_16bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 2 _ _ o (MemBytesUnrolled.LE.bwrite_16bits_ext b o s)).
    exact (MemBytesParam.bread_p_bwrite_p_eq MemBytesParam.Little 2 b o s Hlen).
  Qed.

  Theorem bread_16bits_bwrite_seq_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow (Seq.length s) or 2 ->
      bread_16bits (bwrite_seq b ow s) or = bread_16bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_seq A = @MemBytesParam.bwrite_seq A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    exact (MemBytesParam.bread_p_bwrite_seq_sep MemBytesParam.Little 2 b or ow s Hsep).
  Qed.

  Theorem bread_16bits_bwrite_8bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 1 or 2 ->
      bread_16bits (bwrite_8bits b ow s) or = bread_16bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_8bits A = @MemBytesUnrolled.LE.bwrite_8bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 2 _ _ or (MemBytesUnrolled.LE.bwrite_8bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 2 1 b or ow s Hsep).
  Qed.

  Theorem bread_16bits_bwrite_16bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 2 or 2 ->
      bread_16bits (bwrite_16bits b ow s) or = bread_16bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_16bits A = @MemBytesUnrolled.LE.bwrite_16bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 2 _ _ or (MemBytesUnrolled.LE.bwrite_16bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 2 2 b or ow s Hsep).
  Qed.

  Theorem bread_16bits_bwrite_32bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 4 or 2 ->
      bread_16bits (bwrite_32bits b ow s) or = bread_16bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_32bits A = @MemBytesUnrolled.LE.bwrite_32bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 2 _ _ or (MemBytesUnrolled.LE.bwrite_32bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 2 4 b or ow s Hsep).
  Qed.

  Theorem bread_16bits_bwrite_64bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 8 or 2 ->
      bread_16bits (bwrite_64bits b ow s) or = bread_16bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_64bits A = @MemBytesUnrolled.LE.bwrite_64bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 2 _ _ or (MemBytesUnrolled.LE.bwrite_64bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 2 8 b or ow s Hsep).
  Qed.

  Theorem bread_16bits_bwrite_128bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 16 or 2 ->
      bread_16bits (bwrite_128bits b ow s) or = bread_16bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_16bits A = @MemBytesUnrolled.LE.bread_16bits A) by reflexivity. assert (Hw : @bwrite_128bits A = @MemBytesUnrolled.LE.bwrite_128bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 2 _ _ or (MemBytesUnrolled.LE.bwrite_128bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 2 16 b or ow s Hsep).
  Qed.

  Theorem bread_32bits_bwrite_32bits_eq :
    forall {A : Type} (b : block A) (o : Z) (s : seq A),
    Seq.length s = 4 ->
      bread_32bits (bwrite_32bits b o s) o = s.
  Proof.
    intros A b o s Hlen.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_32bits A = @MemBytesUnrolled.LE.bwrite_32bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite MemBytesUnrolled.LE.bread_32bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 4 _ _ o (MemBytesUnrolled.LE.bwrite_32bits_ext b o s)).
    exact (MemBytesParam.bread_p_bwrite_p_eq MemBytesParam.Little 4 b o s Hlen).
  Qed.

  Theorem bread_32bits_bwrite_seq_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow (Seq.length s) or 4 ->
      bread_32bits (bwrite_seq b ow s) or = bread_32bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_seq A = @MemBytesParam.bwrite_seq A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    exact (MemBytesParam.bread_p_bwrite_seq_sep MemBytesParam.Little 4 b or ow s Hsep).
  Qed.

  Theorem bread_32bits_bwrite_8bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 1 or 4 ->
      bread_32bits (bwrite_8bits b ow s) or = bread_32bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_8bits A = @MemBytesUnrolled.LE.bwrite_8bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 4 _ _ or (MemBytesUnrolled.LE.bwrite_8bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 4 1 b or ow s Hsep).
  Qed.

  Theorem bread_32bits_bwrite_16bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 2 or 4 ->
      bread_32bits (bwrite_16bits b ow s) or = bread_32bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_16bits A = @MemBytesUnrolled.LE.bwrite_16bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 4 _ _ or (MemBytesUnrolled.LE.bwrite_16bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 4 2 b or ow s Hsep).
  Qed.

  Theorem bread_32bits_bwrite_32bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 4 or 4 ->
      bread_32bits (bwrite_32bits b ow s) or = bread_32bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_32bits A = @MemBytesUnrolled.LE.bwrite_32bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 4 _ _ or (MemBytesUnrolled.LE.bwrite_32bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 4 4 b or ow s Hsep).
  Qed.

  Theorem bread_32bits_bwrite_64bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 8 or 4 ->
      bread_32bits (bwrite_64bits b ow s) or = bread_32bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_64bits A = @MemBytesUnrolled.LE.bwrite_64bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 4 _ _ or (MemBytesUnrolled.LE.bwrite_64bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 4 8 b or ow s Hsep).
  Qed.

  Theorem bread_32bits_bwrite_128bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 16 or 4 ->
      bread_32bits (bwrite_128bits b ow s) or = bread_32bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_32bits A = @MemBytesUnrolled.LE.bread_32bits A) by reflexivity. assert (Hw : @bwrite_128bits A = @MemBytesUnrolled.LE.bwrite_128bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 4 _ _ or (MemBytesUnrolled.LE.bwrite_128bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 4 16 b or ow s Hsep).
  Qed.

  Theorem bread_64bits_bwrite_64bits_eq :
    forall {A : Type} (b : block A) (o : Z) (s : seq A),
    Seq.length s = 8 ->
      bread_64bits (bwrite_64bits b o s) o = s.
  Proof.
    intros A b o s Hlen.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_64bits A = @MemBytesUnrolled.LE.bwrite_64bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite MemBytesUnrolled.LE.bread_64bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 8 _ _ o (MemBytesUnrolled.LE.bwrite_64bits_ext b o s)).
    exact (MemBytesParam.bread_p_bwrite_p_eq MemBytesParam.Little 8 b o s Hlen).
  Qed.

  Theorem bread_64bits_bwrite_seq_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow (Seq.length s) or 8 ->
      bread_64bits (bwrite_seq b ow s) or = bread_64bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_seq A = @MemBytesParam.bwrite_seq A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    exact (MemBytesParam.bread_p_bwrite_seq_sep MemBytesParam.Little 8 b or ow s Hsep).
  Qed.

  Theorem bread_64bits_bwrite_8bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 1 or 8 ->
      bread_64bits (bwrite_8bits b ow s) or = bread_64bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_8bits A = @MemBytesUnrolled.LE.bwrite_8bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 8 _ _ or (MemBytesUnrolled.LE.bwrite_8bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 8 1 b or ow s Hsep).
  Qed.

  Theorem bread_64bits_bwrite_16bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 2 or 8 ->
      bread_64bits (bwrite_16bits b ow s) or = bread_64bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_16bits A = @MemBytesUnrolled.LE.bwrite_16bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 8 _ _ or (MemBytesUnrolled.LE.bwrite_16bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 8 2 b or ow s Hsep).
  Qed.

  Theorem bread_64bits_bwrite_32bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 4 or 8 ->
      bread_64bits (bwrite_32bits b ow s) or = bread_64bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_32bits A = @MemBytesUnrolled.LE.bwrite_32bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 8 _ _ or (MemBytesUnrolled.LE.bwrite_32bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 8 4 b or ow s Hsep).
  Qed.

  Theorem bread_64bits_bwrite_64bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 8 or 8 ->
      bread_64bits (bwrite_64bits b ow s) or = bread_64bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_64bits A = @MemBytesUnrolled.LE.bwrite_64bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 8 _ _ or (MemBytesUnrolled.LE.bwrite_64bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 8 8 b or ow s Hsep).
  Qed.

  Theorem bread_64bits_bwrite_128bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 16 or 8 ->
      bread_64bits (bwrite_128bits b ow s) or = bread_64bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_64bits A = @MemBytesUnrolled.LE.bread_64bits A) by reflexivity. assert (Hw : @bwrite_128bits A = @MemBytesUnrolled.LE.bwrite_128bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 8 _ _ or (MemBytesUnrolled.LE.bwrite_128bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 8 16 b or ow s Hsep).
  Qed.

  Theorem bread_128bits_bwrite_128bits_eq :
    forall {A : Type} (b : block A) (o : Z) (s : seq A),
    Seq.length s = 16 ->
      bread_128bits (bwrite_128bits b o s) o = s.
  Proof.
    intros A b o s Hlen.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_128bits A = @MemBytesUnrolled.LE.bwrite_128bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite MemBytesUnrolled.LE.bread_128bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 16 _ _ o (MemBytesUnrolled.LE.bwrite_128bits_ext b o s)).
    exact (MemBytesParam.bread_p_bwrite_p_eq MemBytesParam.Little 16 b o s Hlen).
  Qed.

  Theorem bread_128bits_bwrite_seq_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow (Seq.length s) or 16 ->
      bread_128bits (bwrite_seq b ow s) or = bread_128bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_seq A = @MemBytesParam.bwrite_seq A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    exact (MemBytesParam.bread_p_bwrite_seq_sep MemBytesParam.Little 16 b or ow s Hsep).
  Qed.

  Theorem bread_128bits_bwrite_8bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 1 or 16 ->
      bread_128bits (bwrite_8bits b ow s) or = bread_128bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_8bits A = @MemBytesUnrolled.LE.bwrite_8bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 16 _ _ or (MemBytesUnrolled.LE.bwrite_8bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 16 1 b or ow s Hsep).
  Qed.

  Theorem bread_128bits_bwrite_16bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 2 or 16 ->
      bread_128bits (bwrite_16bits b ow s) or = bread_128bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_16bits A = @MemBytesUnrolled.LE.bwrite_16bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 16 _ _ or (MemBytesUnrolled.LE.bwrite_16bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 16 2 b or ow s Hsep).
  Qed.

  Theorem bread_128bits_bwrite_32bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 4 or 16 ->
      bread_128bits (bwrite_32bits b ow s) or = bread_128bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_32bits A = @MemBytesUnrolled.LE.bwrite_32bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 16 _ _ or (MemBytesUnrolled.LE.bwrite_32bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 16 4 b or ow s Hsep).
  Qed.

  Theorem bread_128bits_bwrite_64bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 8 or 16 ->
      bread_128bits (bwrite_64bits b ow s) or = bread_128bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_64bits A = @MemBytesUnrolled.LE.bwrite_64bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 16 _ _ or (MemBytesUnrolled.LE.bwrite_64bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 16 8 b or ow s Hsep).
  Qed.

  Theorem bread_128bits_bwrite_128bits_sep :
    forall {A : Type} (b : block A) (or ow : Z) (s : seq A),
    sepoffset ow 16 or 16 ->
      bread_128bits (bwrite_128bits b ow s) or = bread_128bits b or.
  Proof.
    intros A b or ow s Hsep.
    assert (Hr : @bread_128bits A = @MemBytesUnrolled.LE.bread_128bits A) by reflexivity. assert (Hw : @bwrite_128bits A = @MemBytesUnrolled.LE.bwrite_128bits A) by reflexivity. rewrite Hr, Hw. clear Hr Hw.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    rewrite (MemBytesParam.bread_p_ext MemBytesParam.Little 16 _ _ or (MemBytesUnrolled.LE.bwrite_128bits_ext b ow s)).
    exact (MemBytesParam.bread_p_bwrite_p_sep MemBytesParam.Little 16 16 b or ow s Hsep).
  Qed.

End RWBytes.

Module ValueBlockRW.
  Import Cint.
  Import ValueCodec.
  Import Offset.
  Import RWBytes.

  Definition vblock : Type := block Z.

  Definition bread_uint8 (b : vblock) (o : Z) : Z :=
    decode_uint8 (bread_8bits b o).

  Definition bread_uint16 (b : vblock) (o : Z) : Z :=
    decode_uint16 (bread_16bits b o).

  Definition bread_uint32 (b : vblock) (o : Z) : Z :=
    decode_uint32 (bread_32bits b o).

  Definition bread_uint64 (b : vblock) (o : Z) : Z :=
    decode_uint64 (bread_64bits b o).

  Definition bread_uint128 (b : vblock) (o : Z) : Z :=
    decode_uint128 (bread_128bits b o).

  Definition bread_sint8 (b : vblock) (o : Z) : Z :=
    decode_sint8 (bread_8bits b o).

  Definition bread_sint16 (b : vblock) (o : Z) : Z :=
    decode_sint16 (bread_16bits b o).

  Definition bread_sint32 (b : vblock) (o : Z) : Z :=
    decode_sint32 (bread_32bits b o).

  Definition bread_sint64 (b : vblock) (o : Z) : Z :=
    decode_sint64 (bread_64bits b o).

  Definition bread_sint128 (b : vblock) (o : Z) : Z :=
    decode_sint128 (bread_128bits b o).

  Definition bwrite_uint8 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_8bits b o (encode_uint8 v).

  Definition bwrite_uint16 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_16bits b o (encode_uint16 v).

  Definition bwrite_uint32 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_32bits b o (encode_uint32 v).

  Definition bwrite_uint64 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_64bits b o (encode_uint64 v).

  Definition bwrite_uint128 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_128bits b o (encode_uint128 v).

  Definition bwrite_sint8 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_8bits b o (encode_sint8 v).

  Definition bwrite_sint16 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_16bits b o (encode_sint16 v).

  Definition bwrite_sint32 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_32bits b o (encode_sint32 v).

  Definition bwrite_sint64 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_64bits b o (encode_sint64 v).

  Definition bwrite_sint128 (b : vblock) (o : Z) (v : Z) : vblock :=
    bwrite_128bits b o (encode_sint128 v).

  Theorem bread_uint8_bwrite_uint8_eq :
    forall (b : vblock) (o v : Z),
    is_uint8 v ->
      bread_uint8 (bwrite_uint8 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_uint8, bwrite_uint8. rewrite bread_8bits_bwrite_8bits_eq by reflexivity. apply decode_uint8_encode_uint8. exact Hv.
  Qed.

  Theorem bread_uint8_bwrite_sint8_eq :
    forall (b : vblock) (o v : Z),
    is_sint8 v ->
      bread_uint8 (bwrite_sint8 b o v) o = to_uint8 v.
  Proof.
    intros b o v Hv. unfold bread_uint8, bwrite_sint8. rewrite bread_8bits_bwrite_8bits_eq by reflexivity. apply decode_uint8_encode_sint8. exact Hv.
  Qed.

  Theorem bread_uint8_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 1 ho (Seq.length u) ->
      bread_uint8 (bwrite_seq b ho u) or = bread_uint8 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_uint8. f_equal. apply bread_8bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_uint8_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 1 ->
      bread_uint8 (bwrite_uint8 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_uint8. f_equal. apply bread_8bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 1 ->
      bread_uint8 (bwrite_uint16 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_uint16. f_equal. apply bread_8bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 1 ->
      bread_uint8 (bwrite_uint32 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_uint32. f_equal. apply bread_8bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 1 ->
      bread_uint8 (bwrite_uint64 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_uint64. f_equal. apply bread_8bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 1 ->
      bread_uint8 (bwrite_uint128 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_uint128. f_equal. apply bread_8bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 1 ->
      bread_uint8 (bwrite_sint8 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_sint8. f_equal. apply bread_8bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 1 ->
      bread_uint8 (bwrite_sint16 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_sint16. f_equal. apply bread_8bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 1 ->
      bread_uint8 (bwrite_sint32 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_sint32. f_equal. apply bread_8bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 1 ->
      bread_uint8 (bwrite_sint64 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_sint64. f_equal. apply bread_8bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint8_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 1 ->
      bread_uint8 (bwrite_sint128 b ow v) or = bread_uint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint8, bwrite_sint128. f_equal. apply bread_8bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_uint16_eq :
    forall (b : vblock) (o v : Z),
    is_uint16 v ->
      bread_uint16 (bwrite_uint16 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_uint16, bwrite_uint16. rewrite bread_16bits_bwrite_16bits_eq by reflexivity. apply decode_uint16_encode_uint16. exact Hv.
  Qed.

  Theorem bread_uint16_bwrite_sint16_eq :
    forall (b : vblock) (o v : Z),
    is_sint16 v ->
      bread_uint16 (bwrite_sint16 b o v) o = to_uint16 v.
  Proof.
    intros b o v Hv. unfold bread_uint16, bwrite_sint16. rewrite bread_16bits_bwrite_16bits_eq by reflexivity. apply decode_uint16_encode_sint16. exact Hv.
  Qed.

  Theorem bread_uint16_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 2 ho (Seq.length u) ->
      bread_uint16 (bwrite_seq b ho u) or = bread_uint16 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_uint16. f_equal. apply bread_16bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_uint16_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 2 ->
      bread_uint16 (bwrite_uint8 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_uint8. f_equal. apply bread_16bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 2 ->
      bread_uint16 (bwrite_uint16 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_uint16. f_equal. apply bread_16bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 2 ->
      bread_uint16 (bwrite_uint32 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_uint32. f_equal. apply bread_16bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 2 ->
      bread_uint16 (bwrite_uint64 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_uint64. f_equal. apply bread_16bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 2 ->
      bread_uint16 (bwrite_uint128 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_uint128. f_equal. apply bread_16bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 2 ->
      bread_uint16 (bwrite_sint8 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_sint8. f_equal. apply bread_16bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 2 ->
      bread_uint16 (bwrite_sint16 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_sint16. f_equal. apply bread_16bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 2 ->
      bread_uint16 (bwrite_sint32 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_sint32. f_equal. apply bread_16bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 2 ->
      bread_uint16 (bwrite_sint64 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_sint64. f_equal. apply bread_16bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint16_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 2 ->
      bread_uint16 (bwrite_sint128 b ow v) or = bread_uint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint16, bwrite_sint128. f_equal. apply bread_16bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_uint32_eq :
    forall (b : vblock) (o v : Z),
    is_uint32 v ->
      bread_uint32 (bwrite_uint32 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_uint32, bwrite_uint32. rewrite bread_32bits_bwrite_32bits_eq by reflexivity. apply decode_uint32_encode_uint32. exact Hv.
  Qed.

  Theorem bread_uint32_bwrite_sint32_eq :
    forall (b : vblock) (o v : Z),
    is_sint32 v ->
      bread_uint32 (bwrite_sint32 b o v) o = to_uint32 v.
  Proof.
    intros b o v Hv. unfold bread_uint32, bwrite_sint32. rewrite bread_32bits_bwrite_32bits_eq by reflexivity. apply decode_uint32_encode_sint32. exact Hv.
  Qed.

  Theorem bread_uint32_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 4 ho (Seq.length u) ->
      bread_uint32 (bwrite_seq b ho u) or = bread_uint32 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_uint32. f_equal. apply bread_32bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_uint32_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 4 ->
      bread_uint32 (bwrite_uint8 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_uint8. f_equal. apply bread_32bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 4 ->
      bread_uint32 (bwrite_uint16 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_uint16. f_equal. apply bread_32bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 4 ->
      bread_uint32 (bwrite_uint32 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_uint32. f_equal. apply bread_32bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 4 ->
      bread_uint32 (bwrite_uint64 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_uint64. f_equal. apply bread_32bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 4 ->
      bread_uint32 (bwrite_uint128 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_uint128. f_equal. apply bread_32bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 4 ->
      bread_uint32 (bwrite_sint8 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_sint8. f_equal. apply bread_32bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 4 ->
      bread_uint32 (bwrite_sint16 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_sint16. f_equal. apply bread_32bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 4 ->
      bread_uint32 (bwrite_sint32 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_sint32. f_equal. apply bread_32bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 4 ->
      bread_uint32 (bwrite_sint64 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_sint64. f_equal. apply bread_32bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint32_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 4 ->
      bread_uint32 (bwrite_sint128 b ow v) or = bread_uint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint32, bwrite_sint128. f_equal. apply bread_32bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_uint64_eq :
    forall (b : vblock) (o v : Z),
    is_uint64 v ->
      bread_uint64 (bwrite_uint64 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_uint64, bwrite_uint64. rewrite bread_64bits_bwrite_64bits_eq by reflexivity. apply decode_uint64_encode_uint64. exact Hv.
  Qed.

  Theorem bread_uint64_bwrite_sint64_eq :
    forall (b : vblock) (o v : Z),
    is_sint64 v ->
      bread_uint64 (bwrite_sint64 b o v) o = to_uint64 v.
  Proof.
    intros b o v Hv. unfold bread_uint64, bwrite_sint64. rewrite bread_64bits_bwrite_64bits_eq by reflexivity. apply decode_uint64_encode_sint64. exact Hv.
  Qed.

  Theorem bread_uint64_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 8 ho (Seq.length u) ->
      bread_uint64 (bwrite_seq b ho u) or = bread_uint64 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_uint64. f_equal. apply bread_64bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_uint64_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 8 ->
      bread_uint64 (bwrite_uint8 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_uint8. f_equal. apply bread_64bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 8 ->
      bread_uint64 (bwrite_uint16 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_uint16. f_equal. apply bread_64bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 8 ->
      bread_uint64 (bwrite_uint32 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_uint32. f_equal. apply bread_64bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 8 ->
      bread_uint64 (bwrite_uint64 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_uint64. f_equal. apply bread_64bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 8 ->
      bread_uint64 (bwrite_uint128 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_uint128. f_equal. apply bread_64bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 8 ->
      bread_uint64 (bwrite_sint8 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_sint8. f_equal. apply bread_64bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 8 ->
      bread_uint64 (bwrite_sint16 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_sint16. f_equal. apply bread_64bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 8 ->
      bread_uint64 (bwrite_sint32 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_sint32. f_equal. apply bread_64bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 8 ->
      bread_uint64 (bwrite_sint64 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_sint64. f_equal. apply bread_64bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint64_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 8 ->
      bread_uint64 (bwrite_sint128 b ow v) or = bread_uint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint64, bwrite_sint128. f_equal. apply bread_64bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_uint128_eq :
    forall (b : vblock) (o v : Z),
    is_uint128 v ->
      bread_uint128 (bwrite_uint128 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_uint128, bwrite_uint128. rewrite bread_128bits_bwrite_128bits_eq by reflexivity. apply decode_uint128_encode_uint128. exact Hv.
  Qed.

  Theorem bread_uint128_bwrite_sint128_eq :
    forall (b : vblock) (o v : Z),
    is_sint128 v ->
      bread_uint128 (bwrite_sint128 b o v) o = to_uint128 v.
  Proof.
    intros b o v Hv. unfold bread_uint128, bwrite_sint128. rewrite bread_128bits_bwrite_128bits_eq by reflexivity. apply decode_uint128_encode_sint128. exact Hv.
  Qed.

  Theorem bread_uint128_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 16 ho (Seq.length u) ->
      bread_uint128 (bwrite_seq b ho u) or = bread_uint128 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_uint128. f_equal. apply bread_128bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_uint128_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 16 ->
      bread_uint128 (bwrite_uint8 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_uint8. f_equal. apply bread_128bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 16 ->
      bread_uint128 (bwrite_uint16 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_uint16. f_equal. apply bread_128bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 16 ->
      bread_uint128 (bwrite_uint32 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_uint32. f_equal. apply bread_128bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 16 ->
      bread_uint128 (bwrite_uint64 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_uint64. f_equal. apply bread_128bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 16 ->
      bread_uint128 (bwrite_uint128 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_uint128. f_equal. apply bread_128bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 16 ->
      bread_uint128 (bwrite_sint8 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_sint8. f_equal. apply bread_128bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 16 ->
      bread_uint128 (bwrite_sint16 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_sint16. f_equal. apply bread_128bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 16 ->
      bread_uint128 (bwrite_sint32 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_sint32. f_equal. apply bread_128bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 16 ->
      bread_uint128 (bwrite_sint64 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_sint64. f_equal. apply bread_128bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_uint128_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 16 ->
      bread_uint128 (bwrite_sint128 b ow v) or = bread_uint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_uint128, bwrite_sint128. f_equal. apply bread_128bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_sint8_eq :
    forall (b : vblock) (o v : Z),
    is_sint8 v ->
      bread_sint8 (bwrite_sint8 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_sint8, bwrite_sint8. rewrite bread_8bits_bwrite_8bits_eq by reflexivity. apply decode_sint8_encode_sint8. exact Hv.
  Qed.

  Theorem bread_sint8_bwrite_uint8_eq :
    forall (b : vblock) (o v : Z),
    is_uint8 v ->
      bread_sint8 (bwrite_uint8 b o v) o = to_sint8 v.
  Proof.
    intros b o v Hv. unfold bread_sint8, bwrite_uint8. rewrite bread_8bits_bwrite_8bits_eq by reflexivity. apply decode_sint8_encode_uint8. exact Hv.
  Qed.

  Theorem bread_sint8_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 1 ho (Seq.length u) ->
      bread_sint8 (bwrite_seq b ho u) or = bread_sint8 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_sint8. f_equal. apply bread_8bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_sint8_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 1 ->
      bread_sint8 (bwrite_uint8 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_uint8. f_equal. apply bread_8bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 1 ->
      bread_sint8 (bwrite_uint16 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_uint16. f_equal. apply bread_8bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 1 ->
      bread_sint8 (bwrite_uint32 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_uint32. f_equal. apply bread_8bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 1 ->
      bread_sint8 (bwrite_uint64 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_uint64. f_equal. apply bread_8bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 1 ->
      bread_sint8 (bwrite_uint128 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_uint128. f_equal. apply bread_8bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 1 ->
      bread_sint8 (bwrite_sint8 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_sint8. f_equal. apply bread_8bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 1 ->
      bread_sint8 (bwrite_sint16 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_sint16. f_equal. apply bread_8bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 1 ->
      bread_sint8 (bwrite_sint32 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_sint32. f_equal. apply bread_8bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 1 ->
      bread_sint8 (bwrite_sint64 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_sint64. f_equal. apply bread_8bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint8_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 1 ->
      bread_sint8 (bwrite_sint128 b ow v) or = bread_sint8 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint8, bwrite_sint128. f_equal. apply bread_8bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_sint16_eq :
    forall (b : vblock) (o v : Z),
    is_sint16 v ->
      bread_sint16 (bwrite_sint16 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_sint16, bwrite_sint16. rewrite bread_16bits_bwrite_16bits_eq by reflexivity. apply decode_sint16_encode_sint16. exact Hv.
  Qed.

  Theorem bread_sint16_bwrite_uint16_eq :
    forall (b : vblock) (o v : Z),
    is_uint16 v ->
      bread_sint16 (bwrite_uint16 b o v) o = to_sint16 v.
  Proof.
    intros b o v Hv. unfold bread_sint16, bwrite_uint16. rewrite bread_16bits_bwrite_16bits_eq by reflexivity. apply decode_sint16_encode_uint16. exact Hv.
  Qed.

  Theorem bread_sint16_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 2 ho (Seq.length u) ->
      bread_sint16 (bwrite_seq b ho u) or = bread_sint16 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_sint16. f_equal. apply bread_16bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_sint16_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 2 ->
      bread_sint16 (bwrite_uint8 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_uint8. f_equal. apply bread_16bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 2 ->
      bread_sint16 (bwrite_uint16 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_uint16. f_equal. apply bread_16bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 2 ->
      bread_sint16 (bwrite_uint32 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_uint32. f_equal. apply bread_16bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 2 ->
      bread_sint16 (bwrite_uint64 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_uint64. f_equal. apply bread_16bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 2 ->
      bread_sint16 (bwrite_uint128 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_uint128. f_equal. apply bread_16bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 2 ->
      bread_sint16 (bwrite_sint8 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_sint8. f_equal. apply bread_16bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 2 ->
      bread_sint16 (bwrite_sint16 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_sint16. f_equal. apply bread_16bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 2 ->
      bread_sint16 (bwrite_sint32 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_sint32. f_equal. apply bread_16bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 2 ->
      bread_sint16 (bwrite_sint64 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_sint64. f_equal. apply bread_16bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint16_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 2 ->
      bread_sint16 (bwrite_sint128 b ow v) or = bread_sint16 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint16, bwrite_sint128. f_equal. apply bread_16bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_sint32_eq :
    forall (b : vblock) (o v : Z),
    is_sint32 v ->
      bread_sint32 (bwrite_sint32 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_sint32, bwrite_sint32. rewrite bread_32bits_bwrite_32bits_eq by reflexivity. apply decode_sint32_encode_sint32. exact Hv.
  Qed.

  Theorem bread_sint32_bwrite_uint32_eq :
    forall (b : vblock) (o v : Z),
    is_uint32 v ->
      bread_sint32 (bwrite_uint32 b o v) o = to_sint32 v.
  Proof.
    intros b o v Hv. unfold bread_sint32, bwrite_uint32. rewrite bread_32bits_bwrite_32bits_eq by reflexivity. apply decode_sint32_encode_uint32. exact Hv.
  Qed.

  Theorem bread_sint32_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 4 ho (Seq.length u) ->
      bread_sint32 (bwrite_seq b ho u) or = bread_sint32 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_sint32. f_equal. apply bread_32bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_sint32_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 4 ->
      bread_sint32 (bwrite_uint8 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_uint8. f_equal. apply bread_32bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 4 ->
      bread_sint32 (bwrite_uint16 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_uint16. f_equal. apply bread_32bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 4 ->
      bread_sint32 (bwrite_uint32 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_uint32. f_equal. apply bread_32bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 4 ->
      bread_sint32 (bwrite_uint64 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_uint64. f_equal. apply bread_32bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 4 ->
      bread_sint32 (bwrite_uint128 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_uint128. f_equal. apply bread_32bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 4 ->
      bread_sint32 (bwrite_sint8 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_sint8. f_equal. apply bread_32bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 4 ->
      bread_sint32 (bwrite_sint16 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_sint16. f_equal. apply bread_32bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 4 ->
      bread_sint32 (bwrite_sint32 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_sint32. f_equal. apply bread_32bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 4 ->
      bread_sint32 (bwrite_sint64 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_sint64. f_equal. apply bread_32bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint32_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 4 ->
      bread_sint32 (bwrite_sint128 b ow v) or = bread_sint32 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint32, bwrite_sint128. f_equal. apply bread_32bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_sint64_eq :
    forall (b : vblock) (o v : Z),
    is_sint64 v ->
      bread_sint64 (bwrite_sint64 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_sint64, bwrite_sint64. rewrite bread_64bits_bwrite_64bits_eq by reflexivity. apply decode_sint64_encode_sint64. exact Hv.
  Qed.

  Theorem bread_sint64_bwrite_uint64_eq :
    forall (b : vblock) (o v : Z),
    is_uint64 v ->
      bread_sint64 (bwrite_uint64 b o v) o = to_sint64 v.
  Proof.
    intros b o v Hv. unfold bread_sint64, bwrite_uint64. rewrite bread_64bits_bwrite_64bits_eq by reflexivity. apply decode_sint64_encode_uint64. exact Hv.
  Qed.

  Theorem bread_sint64_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 8 ho (Seq.length u) ->
      bread_sint64 (bwrite_seq b ho u) or = bread_sint64 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_sint64. f_equal. apply bread_64bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_sint64_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 8 ->
      bread_sint64 (bwrite_uint8 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_uint8. f_equal. apply bread_64bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 8 ->
      bread_sint64 (bwrite_uint16 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_uint16. f_equal. apply bread_64bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 8 ->
      bread_sint64 (bwrite_uint32 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_uint32. f_equal. apply bread_64bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 8 ->
      bread_sint64 (bwrite_uint64 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_uint64. f_equal. apply bread_64bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 8 ->
      bread_sint64 (bwrite_uint128 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_uint128. f_equal. apply bread_64bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 8 ->
      bread_sint64 (bwrite_sint8 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_sint8. f_equal. apply bread_64bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 8 ->
      bread_sint64 (bwrite_sint16 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_sint16. f_equal. apply bread_64bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 8 ->
      bread_sint64 (bwrite_sint32 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_sint32. f_equal. apply bread_64bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 8 ->
      bread_sint64 (bwrite_sint64 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_sint64. f_equal. apply bread_64bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint64_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 8 ->
      bread_sint64 (bwrite_sint128 b ow v) or = bread_sint64 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint64, bwrite_sint128. f_equal. apply bread_64bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_sint128_eq :
    forall (b : vblock) (o v : Z),
    is_sint128 v ->
      bread_sint128 (bwrite_sint128 b o v) o = v.
  Proof.
    intros b o v Hv. unfold bread_sint128, bwrite_sint128. rewrite bread_128bits_bwrite_128bits_eq by reflexivity. apply decode_sint128_encode_sint128. exact Hv.
  Qed.

  Theorem bread_sint128_bwrite_uint128_eq :
    forall (b : vblock) (o v : Z),
    is_uint128 v ->
      bread_sint128 (bwrite_uint128 b o v) o = to_sint128 v.
  Proof.
    intros b o v Hv. unfold bread_sint128, bwrite_uint128. rewrite bread_128bits_bwrite_128bits_eq by reflexivity. apply decode_sint128_encode_uint128. exact Hv.
  Qed.

  Theorem bread_sint128_bcopy_sep :
    forall (b : vblock) (u : Seq.seq Z) (or ho : Z),
    sepoffset or 16 ho (Seq.length u) ->
      bread_sint128 (bwrite_seq b ho u) or = bread_sint128 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_sint128. f_equal. apply bread_128bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_sint128_bwrite_uint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 16 ->
      bread_sint128 (bwrite_uint8 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_uint8. f_equal. apply bread_128bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_uint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 16 ->
      bread_sint128 (bwrite_uint16 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_uint16. f_equal. apply bread_128bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_uint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 16 ->
      bread_sint128 (bwrite_uint32 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_uint32. f_equal. apply bread_128bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_uint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 16 ->
      bread_sint128 (bwrite_uint64 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_uint64. f_equal. apply bread_128bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_uint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 16 ->
      bread_sint128 (bwrite_uint128 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_uint128. f_equal. apply bread_128bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_sint8_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 1 or 16 ->
      bread_sint128 (bwrite_sint8 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_sint8. f_equal. apply bread_128bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_sint16_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 2 or 16 ->
      bread_sint128 (bwrite_sint16 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_sint16. f_equal. apply bread_128bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_sint32_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 4 or 16 ->
      bread_sint128 (bwrite_sint32 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_sint32. f_equal. apply bread_128bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_sint64_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 8 or 16 ->
      bread_sint128 (bwrite_sint64 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_sint64. f_equal. apply bread_128bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_sint128_bwrite_sint128_sep :
    forall (b : vblock) (or ow v : Z),
    sepoffset ow 16 or 16 ->
      bread_sint128 (bwrite_sint128 b ow v) or = bread_sint128 b or.
  Proof.
    intros b or ow v Hsep. unfold bread_sint128, bwrite_sint128. f_equal. apply bread_128bits_bwrite_128bits_sep. exact Hsep.
  Qed.

End ValueBlockRW.

Module InitBlockRW.
  Import InitCodec.
  Import Offset.
  Import RWBytes.

  Definition iblock : Type := block bool.

  Definition bread_init8 (b : iblock) (o : Z) : bool :=
    decode_init8 (bread_8bits b o).

  Definition bread_init16 (b : iblock) (o : Z) : bool :=
    decode_init16 (bread_16bits b o).

  Definition bread_init32 (b : iblock) (o : Z) : bool :=
    decode_init32 (bread_32bits b o).

  Definition bread_init64 (b : iblock) (o : Z) : bool :=
    decode_init64 (bread_64bits b o).

  Definition bread_init128 (b : iblock) (o : Z) : bool :=
    decode_init128 (bread_128bits b o).

  Definition bwrite_init8 (b : iblock) (o : Z) (init : bool) : iblock :=
    bwrite_8bits b o (encode_init8 init).

  Definition bwrite_init16 (b : iblock) (o : Z) (init : bool) : iblock :=
    bwrite_16bits b o (encode_init16 init).

  Definition bwrite_init32 (b : iblock) (o : Z) (init : bool) : iblock :=
    bwrite_32bits b o (encode_init32 init).

  Definition bwrite_init64 (b : iblock) (o : Z) (init : bool) : iblock :=
    bwrite_64bits b o (encode_init64 init).

  Definition bwrite_init128 (b : iblock) (o : Z) (init : bool) : iblock :=
    bwrite_128bits b o (encode_init128 init).

  Theorem bread_init8_bwrite_init8_eq :
    forall (b : iblock) (o : Z) (init : bool),
      bread_init8 (bwrite_init8 b o init) o = init.
  Proof.
    intros b o init. unfold bread_init8, bwrite_init8. rewrite bread_8bits_bwrite_8bits_eq by reflexivity. apply decode_init8_encode_init8.
  Qed.

  Theorem bread_init8_bcopy_sep :
    forall (b : iblock) (u : Seq.seq bool) (or ho : Z),
    sepoffset or 1 ho (Seq.length u) ->
      bread_init8 (bwrite_seq b ho u) or = bread_init8 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_init8. f_equal. apply bread_8bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_init8_bwrite_init8_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 1 or 1 ->
      bread_init8 (bwrite_init8 b ow init) or = bread_init8 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init8, bwrite_init8. f_equal. apply bread_8bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_init8_bwrite_init16_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 2 or 1 ->
      bread_init8 (bwrite_init16 b ow init) or = bread_init8 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init8, bwrite_init16. f_equal. apply bread_8bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_init8_bwrite_init32_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 4 or 1 ->
      bread_init8 (bwrite_init32 b ow init) or = bread_init8 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init8, bwrite_init32. f_equal. apply bread_8bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_init8_bwrite_init64_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 8 or 1 ->
      bread_init8 (bwrite_init64 b ow init) or = bread_init8 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init8, bwrite_init64. f_equal. apply bread_8bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_init8_bwrite_init128_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 16 or 1 ->
      bread_init8 (bwrite_init128 b ow init) or = bread_init8 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init8, bwrite_init128. f_equal. apply bread_8bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_init16_bwrite_init16_eq :
    forall (b : iblock) (o : Z) (init : bool),
      bread_init16 (bwrite_init16 b o init) o = init.
  Proof.
    intros b o init. unfold bread_init16, bwrite_init16. rewrite bread_16bits_bwrite_16bits_eq by reflexivity. apply decode_init16_encode_init16.
  Qed.

  Theorem bread_init16_bcopy_sep :
    forall (b : iblock) (u : Seq.seq bool) (or ho : Z),
    sepoffset or 2 ho (Seq.length u) ->
      bread_init16 (bwrite_seq b ho u) or = bread_init16 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_init16. f_equal. apply bread_16bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_init16_bwrite_init8_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 1 or 2 ->
      bread_init16 (bwrite_init8 b ow init) or = bread_init16 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init16, bwrite_init8. f_equal. apply bread_16bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_init16_bwrite_init16_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 2 or 2 ->
      bread_init16 (bwrite_init16 b ow init) or = bread_init16 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init16, bwrite_init16. f_equal. apply bread_16bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_init16_bwrite_init32_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 4 or 2 ->
      bread_init16 (bwrite_init32 b ow init) or = bread_init16 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init16, bwrite_init32. f_equal. apply bread_16bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_init16_bwrite_init64_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 8 or 2 ->
      bread_init16 (bwrite_init64 b ow init) or = bread_init16 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init16, bwrite_init64. f_equal. apply bread_16bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_init16_bwrite_init128_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 16 or 2 ->
      bread_init16 (bwrite_init128 b ow init) or = bread_init16 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init16, bwrite_init128. f_equal. apply bread_16bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_init32_bwrite_init32_eq :
    forall (b : iblock) (o : Z) (init : bool),
      bread_init32 (bwrite_init32 b o init) o = init.
  Proof.
    intros b o init. unfold bread_init32, bwrite_init32. rewrite bread_32bits_bwrite_32bits_eq by reflexivity. apply decode_init32_encode_init32.
  Qed.

  Theorem bread_init32_bcopy_sep :
    forall (b : iblock) (u : Seq.seq bool) (or ho : Z),
    sepoffset or 4 ho (Seq.length u) ->
      bread_init32 (bwrite_seq b ho u) or = bread_init32 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_init32. f_equal. apply bread_32bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_init32_bwrite_init8_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 1 or 4 ->
      bread_init32 (bwrite_init8 b ow init) or = bread_init32 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init32, bwrite_init8. f_equal. apply bread_32bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_init32_bwrite_init16_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 2 or 4 ->
      bread_init32 (bwrite_init16 b ow init) or = bread_init32 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init32, bwrite_init16. f_equal. apply bread_32bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_init32_bwrite_init32_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 4 or 4 ->
      bread_init32 (bwrite_init32 b ow init) or = bread_init32 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init32, bwrite_init32. f_equal. apply bread_32bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_init32_bwrite_init64_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 8 or 4 ->
      bread_init32 (bwrite_init64 b ow init) or = bread_init32 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init32, bwrite_init64. f_equal. apply bread_32bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_init32_bwrite_init128_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 16 or 4 ->
      bread_init32 (bwrite_init128 b ow init) or = bread_init32 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init32, bwrite_init128. f_equal. apply bread_32bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_init64_bwrite_init64_eq :
    forall (b : iblock) (o : Z) (init : bool),
      bread_init64 (bwrite_init64 b o init) o = init.
  Proof.
    intros b o init. unfold bread_init64, bwrite_init64. rewrite bread_64bits_bwrite_64bits_eq by reflexivity. apply decode_init64_encode_init64.
  Qed.

  Theorem bread_init64_bcopy_sep :
    forall (b : iblock) (u : Seq.seq bool) (or ho : Z),
    sepoffset or 8 ho (Seq.length u) ->
      bread_init64 (bwrite_seq b ho u) or = bread_init64 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_init64. f_equal. apply bread_64bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_init64_bwrite_init8_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 1 or 8 ->
      bread_init64 (bwrite_init8 b ow init) or = bread_init64 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init64, bwrite_init8. f_equal. apply bread_64bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_init64_bwrite_init16_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 2 or 8 ->
      bread_init64 (bwrite_init16 b ow init) or = bread_init64 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init64, bwrite_init16. f_equal. apply bread_64bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_init64_bwrite_init32_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 4 or 8 ->
      bread_init64 (bwrite_init32 b ow init) or = bread_init64 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init64, bwrite_init32. f_equal. apply bread_64bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_init64_bwrite_init64_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 8 or 8 ->
      bread_init64 (bwrite_init64 b ow init) or = bread_init64 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init64, bwrite_init64. f_equal. apply bread_64bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_init64_bwrite_init128_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 16 or 8 ->
      bread_init64 (bwrite_init128 b ow init) or = bread_init64 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init64, bwrite_init128. f_equal. apply bread_64bits_bwrite_128bits_sep. exact Hsep.
  Qed.

  Theorem bread_init128_bwrite_init128_eq :
    forall (b : iblock) (o : Z) (init : bool),
      bread_init128 (bwrite_init128 b o init) o = init.
  Proof.
    intros b o init. unfold bread_init128, bwrite_init128. rewrite bread_128bits_bwrite_128bits_eq by reflexivity. apply decode_init128_encode_init128.
  Qed.

  Theorem bread_init128_bcopy_sep :
    forall (b : iblock) (u : Seq.seq bool) (or ho : Z),
    sepoffset or 16 ho (Seq.length u) ->
      bread_init128 (bwrite_seq b ho u) or = bread_init128 b or.
  Proof.
    intros b u or ho Hsep. unfold bread_init128. f_equal. apply bread_128bits_bwrite_seq_sep. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_init128_bwrite_init8_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 1 or 16 ->
      bread_init128 (bwrite_init8 b ow init) or = bread_init128 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init128, bwrite_init8. f_equal. apply bread_128bits_bwrite_8bits_sep. exact Hsep.
  Qed.

  Theorem bread_init128_bwrite_init16_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 2 or 16 ->
      bread_init128 (bwrite_init16 b ow init) or = bread_init128 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init128, bwrite_init16. f_equal. apply bread_128bits_bwrite_16bits_sep. exact Hsep.
  Qed.

  Theorem bread_init128_bwrite_init32_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 4 or 16 ->
      bread_init128 (bwrite_init32 b ow init) or = bread_init128 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init128, bwrite_init32. f_equal. apply bread_128bits_bwrite_32bits_sep. exact Hsep.
  Qed.

  Theorem bread_init128_bwrite_init64_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 8 or 16 ->
      bread_init128 (bwrite_init64 b ow init) or = bread_init128 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init128, bwrite_init64. f_equal. apply bread_128bits_bwrite_64bits_sep. exact Hsep.
  Qed.

  Theorem bread_init128_bwrite_init128_sep :
    forall (b : iblock) (or ow : Z) (init : bool),
    sepoffset ow 16 or 16 ->
      bread_init128 (bwrite_init128 b ow init) or = bread_init128 b or.
  Proof.
    intros b or ow init Hsep. unfold bread_init128, bwrite_init128. f_equal. apply bread_128bits_bwrite_128bits_sep. exact Hsep.
  Qed.

End InitBlockRW.

Module MemBytes.
  Import Map.
  Import Cint.
  Import MemAddr.
  Import RWBytes.

  Definition memory : Type := map Z ValueBlockRW.vblock.
  Definition init : Type := map Z InitBlockRW.iblock.

  Definition raw_get {A : Type} (m : map Z (map Z A)) (a : addr) : A :=
    get (get m (base a)) (offset a).

  Definition raw_set {A : Type} (m : map Z (map Z A)) (a : addr) (v : A) : map Z (map Z A) :=
    set m (base a) (set (get m (base a)) (offset a) v).

  Definition to_seq {A : Type} (a : map Z A) (b e : Z) : Seq.seq A :=
    MemBytesParam.to_seq a b e.

  Definition init_seq (s : Z) : Seq.seq bool :=
    Seq.create true s.

  Definition memcpy {A : Type}
    (mtgt : map Z (block A)) (ptgt : addr)
    (msrc : map Z (block A)) (psrc : addr) (size : Z)
    : map Z (block A) :=
    set mtgt (base ptgt)
      (bwrite_seq (get mtgt (base ptgt)) (offset ptgt)
        (to_seq (get msrc (base psrc)) (offset psrc) (offset psrc + size))).

  Definition eqmem {A : Type} (m1 m2 : map Z (block A)) (a : addr) (size : Z) : Prop :=
    beq_blocks (get m1 (base a)) (get m2 (base a)) (offset a) size.

  Definition read_uint8 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_uint8 (get m (base a)) (offset a).

  Definition read_uint16 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_uint16 (get m (base a)) (offset a).

  Definition read_uint32 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_uint32 (get m (base a)) (offset a).

  Definition read_uint64 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_uint64 (get m (base a)) (offset a).

  Definition read_uint128 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_uint128 (get m (base a)) (offset a).

  Definition read_sint8 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_sint8 (get m (base a)) (offset a).

  Definition read_sint16 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_sint16 (get m (base a)) (offset a).

  Definition read_sint32 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_sint32 (get m (base a)) (offset a).

  Definition read_sint64 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_sint64 (get m (base a)) (offset a).

  Definition read_sint128 (m : memory) (a : addr) : Z :=
    ValueBlockRW.bread_sint128 (get m (base a)) (offset a).

  Definition write_uint8 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_uint8 (get m (base a)) (offset a) v).

  Definition write_uint16 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_uint16 (get m (base a)) (offset a) v).

  Definition write_uint32 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_uint32 (get m (base a)) (offset a) v).

  Definition write_uint64 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_uint64 (get m (base a)) (offset a) v).

  Definition write_uint128 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_uint128 (get m (base a)) (offset a) v).

  Definition write_sint8 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_sint8 (get m (base a)) (offset a) v).

  Definition write_sint16 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_sint16 (get m (base a)) (offset a) v).

  Definition write_sint32 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_sint32 (get m (base a)) (offset a) v).

  Definition write_sint64 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_sint64 (get m (base a)) (offset a) v).

  Definition write_sint128 (m : memory) (a : addr) (v : Z) : memory :=
    set m (base a) (ValueBlockRW.bwrite_sint128 (get m (base a)) (offset a) v).

  Theorem read_uint8_write_uint8_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint8 v ->
      read_uint8 (write_uint8 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_uint8, write_uint8. rewrite get_set_same. apply ValueBlockRW.bread_uint8_bwrite_uint8_eq. exact Hv.
  Qed.

  Theorem read_uint8_write_sint8_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint8 v ->
      read_uint8 (write_sint8 m a v) a = to_uint8 v.
  Proof.
    intros m a v Hv. unfold read_uint8, write_sint8. rewrite get_set_same. apply ValueBlockRW.bread_uint8_bwrite_sint8_eq. exact Hv.
  Qed.

  Theorem read_uint8_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 1 aw size ->
      read_uint8 (memcpy mw aw mc ac size) ar = read_uint8 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_uint8, ValueBlockRW.bread_uint8. f_equal.
    assert (Hr : @bread_8bits Z = @MemBytesUnrolled.LE.bread_8bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 1 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_uint8_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 1 ->
      read_uint8 (write_uint8 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 1 ->
      read_uint8 (write_uint16 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 1 ->
      read_uint8 (write_uint32 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 1 ->
      read_uint8 (write_uint64 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 1 ->
      read_uint8 (write_uint128 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 1 ->
      read_uint8 (write_sint8 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 1 ->
      read_uint8 (write_sint16 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 1 ->
      read_uint8 (write_sint32 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 1 ->
      read_uint8 (write_sint64 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint8_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 1 ->
      read_uint8 (write_sint128 m aw v) ar = read_uint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint8, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint8_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_uint16_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint16 v ->
      read_uint16 (write_uint16 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_uint16, write_uint16. rewrite get_set_same. apply ValueBlockRW.bread_uint16_bwrite_uint16_eq. exact Hv.
  Qed.

  Theorem read_uint16_write_sint16_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint16 v ->
      read_uint16 (write_sint16 m a v) a = to_uint16 v.
  Proof.
    intros m a v Hv. unfold read_uint16, write_sint16. rewrite get_set_same. apply ValueBlockRW.bread_uint16_bwrite_sint16_eq. exact Hv.
  Qed.

  Theorem read_uint16_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 2 aw size ->
      read_uint16 (memcpy mw aw mc ac size) ar = read_uint16 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_uint16, ValueBlockRW.bread_uint16. f_equal.
    assert (Hr : @bread_16bits Z = @MemBytesUnrolled.LE.bread_16bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 2 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_uint16_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 2 ->
      read_uint16 (write_uint8 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 2 ->
      read_uint16 (write_uint16 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 2 ->
      read_uint16 (write_uint32 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 2 ->
      read_uint16 (write_uint64 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 2 ->
      read_uint16 (write_uint128 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 2 ->
      read_uint16 (write_sint8 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 2 ->
      read_uint16 (write_sint16 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 2 ->
      read_uint16 (write_sint32 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 2 ->
      read_uint16 (write_sint64 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint16_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 2 ->
      read_uint16 (write_sint128 m aw v) ar = read_uint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint16, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint16_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_uint32_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint32 v ->
      read_uint32 (write_uint32 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_uint32, write_uint32. rewrite get_set_same. apply ValueBlockRW.bread_uint32_bwrite_uint32_eq. exact Hv.
  Qed.

  Theorem read_uint32_write_sint32_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint32 v ->
      read_uint32 (write_sint32 m a v) a = to_uint32 v.
  Proof.
    intros m a v Hv. unfold read_uint32, write_sint32. rewrite get_set_same. apply ValueBlockRW.bread_uint32_bwrite_sint32_eq. exact Hv.
  Qed.

  Theorem read_uint32_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 4 aw size ->
      read_uint32 (memcpy mw aw mc ac size) ar = read_uint32 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_uint32, ValueBlockRW.bread_uint32. f_equal.
    assert (Hr : @bread_32bits Z = @MemBytesUnrolled.LE.bread_32bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 4 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_uint32_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 4 ->
      read_uint32 (write_uint8 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 4 ->
      read_uint32 (write_uint16 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 4 ->
      read_uint32 (write_uint32 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 4 ->
      read_uint32 (write_uint64 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 4 ->
      read_uint32 (write_uint128 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 4 ->
      read_uint32 (write_sint8 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 4 ->
      read_uint32 (write_sint16 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 4 ->
      read_uint32 (write_sint32 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 4 ->
      read_uint32 (write_sint64 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint32_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 4 ->
      read_uint32 (write_sint128 m aw v) ar = read_uint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint32, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint32_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_uint64_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint64 v ->
      read_uint64 (write_uint64 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_uint64, write_uint64. rewrite get_set_same. apply ValueBlockRW.bread_uint64_bwrite_uint64_eq. exact Hv.
  Qed.

  Theorem read_uint64_write_sint64_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint64 v ->
      read_uint64 (write_sint64 m a v) a = to_uint64 v.
  Proof.
    intros m a v Hv. unfold read_uint64, write_sint64. rewrite get_set_same. apply ValueBlockRW.bread_uint64_bwrite_sint64_eq. exact Hv.
  Qed.

  Theorem read_uint64_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 8 aw size ->
      read_uint64 (memcpy mw aw mc ac size) ar = read_uint64 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_uint64, ValueBlockRW.bread_uint64. f_equal.
    assert (Hr : @bread_64bits Z = @MemBytesUnrolled.LE.bread_64bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 8 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_uint64_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 8 ->
      read_uint64 (write_uint8 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 8 ->
      read_uint64 (write_uint16 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 8 ->
      read_uint64 (write_uint32 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 8 ->
      read_uint64 (write_uint64 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 8 ->
      read_uint64 (write_uint128 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 8 ->
      read_uint64 (write_sint8 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 8 ->
      read_uint64 (write_sint16 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 8 ->
      read_uint64 (write_sint32 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 8 ->
      read_uint64 (write_sint64 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint64_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 8 ->
      read_uint64 (write_sint128 m aw v) ar = read_uint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint64, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint64_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_uint128_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint128 v ->
      read_uint128 (write_uint128 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_uint128, write_uint128. rewrite get_set_same. apply ValueBlockRW.bread_uint128_bwrite_uint128_eq. exact Hv.
  Qed.

  Theorem read_uint128_write_sint128_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint128 v ->
      read_uint128 (write_sint128 m a v) a = to_uint128 v.
  Proof.
    intros m a v Hv. unfold read_uint128, write_sint128. rewrite get_set_same. apply ValueBlockRW.bread_uint128_bwrite_sint128_eq. exact Hv.
  Qed.

  Theorem read_uint128_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 16 aw size ->
      read_uint128 (memcpy mw aw mc ac size) ar = read_uint128 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_uint128, ValueBlockRW.bread_uint128. f_equal.
    assert (Hr : @bread_128bits Z = @MemBytesUnrolled.LE.bread_128bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 16 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_uint128_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 16 ->
      read_uint128 (write_uint8 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 16 ->
      read_uint128 (write_uint16 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 16 ->
      read_uint128 (write_uint32 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 16 ->
      read_uint128 (write_uint64 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 16 ->
      read_uint128 (write_uint128 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 16 ->
      read_uint128 (write_sint8 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 16 ->
      read_uint128 (write_sint16 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 16 ->
      read_uint128 (write_sint32 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 16 ->
      read_uint128 (write_sint64 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_uint128_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 16 ->
      read_uint128 (write_sint128 m aw v) ar = read_uint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_uint128, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_uint128_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_sint8_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint8 v ->
      read_sint8 (write_sint8 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_sint8, write_sint8. rewrite get_set_same. apply ValueBlockRW.bread_sint8_bwrite_sint8_eq. exact Hv.
  Qed.

  Theorem read_sint8_write_uint8_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint8 v ->
      read_sint8 (write_uint8 m a v) a = to_sint8 v.
  Proof.
    intros m a v Hv. unfold read_sint8, write_uint8. rewrite get_set_same. apply ValueBlockRW.bread_sint8_bwrite_uint8_eq. exact Hv.
  Qed.

  Theorem read_sint8_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 1 aw size ->
      read_sint8 (memcpy mw aw mc ac size) ar = read_sint8 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_sint8, ValueBlockRW.bread_sint8. f_equal.
    assert (Hr : @bread_8bits Z = @MemBytesUnrolled.LE.bread_8bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 1 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_sint8_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 1 ->
      read_sint8 (write_uint8 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 1 ->
      read_sint8 (write_uint16 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 1 ->
      read_sint8 (write_uint32 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 1 ->
      read_sint8 (write_uint64 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 1 ->
      read_sint8 (write_uint128 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 1 ->
      read_sint8 (write_sint8 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 1 ->
      read_sint8 (write_sint16 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 1 ->
      read_sint8 (write_sint32 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 1 ->
      read_sint8 (write_sint64 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint8_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 1 ->
      read_sint8 (write_sint128 m aw v) ar = read_sint8 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint8, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint8_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_sint16_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint16 v ->
      read_sint16 (write_sint16 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_sint16, write_sint16. rewrite get_set_same. apply ValueBlockRW.bread_sint16_bwrite_sint16_eq. exact Hv.
  Qed.

  Theorem read_sint16_write_uint16_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint16 v ->
      read_sint16 (write_uint16 m a v) a = to_sint16 v.
  Proof.
    intros m a v Hv. unfold read_sint16, write_uint16. rewrite get_set_same. apply ValueBlockRW.bread_sint16_bwrite_uint16_eq. exact Hv.
  Qed.

  Theorem read_sint16_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 2 aw size ->
      read_sint16 (memcpy mw aw mc ac size) ar = read_sint16 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_sint16, ValueBlockRW.bread_sint16. f_equal.
    assert (Hr : @bread_16bits Z = @MemBytesUnrolled.LE.bread_16bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 2 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_sint16_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 2 ->
      read_sint16 (write_uint8 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 2 ->
      read_sint16 (write_uint16 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 2 ->
      read_sint16 (write_uint32 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 2 ->
      read_sint16 (write_uint64 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 2 ->
      read_sint16 (write_uint128 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 2 ->
      read_sint16 (write_sint8 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 2 ->
      read_sint16 (write_sint16 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 2 ->
      read_sint16 (write_sint32 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 2 ->
      read_sint16 (write_sint64 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint16_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 2 ->
      read_sint16 (write_sint128 m aw v) ar = read_sint16 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint16, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint16_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_sint32_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint32 v ->
      read_sint32 (write_sint32 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_sint32, write_sint32. rewrite get_set_same. apply ValueBlockRW.bread_sint32_bwrite_sint32_eq. exact Hv.
  Qed.

  Theorem read_sint32_write_uint32_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint32 v ->
      read_sint32 (write_uint32 m a v) a = to_sint32 v.
  Proof.
    intros m a v Hv. unfold read_sint32, write_uint32. rewrite get_set_same. apply ValueBlockRW.bread_sint32_bwrite_uint32_eq. exact Hv.
  Qed.

  Theorem read_sint32_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 4 aw size ->
      read_sint32 (memcpy mw aw mc ac size) ar = read_sint32 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_sint32, ValueBlockRW.bread_sint32. f_equal.
    assert (Hr : @bread_32bits Z = @MemBytesUnrolled.LE.bread_32bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 4 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_sint32_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 4 ->
      read_sint32 (write_uint8 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 4 ->
      read_sint32 (write_uint16 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 4 ->
      read_sint32 (write_uint32 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 4 ->
      read_sint32 (write_uint64 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 4 ->
      read_sint32 (write_uint128 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 4 ->
      read_sint32 (write_sint8 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 4 ->
      read_sint32 (write_sint16 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 4 ->
      read_sint32 (write_sint32 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 4 ->
      read_sint32 (write_sint64 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint32_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 4 ->
      read_sint32 (write_sint128 m aw v) ar = read_sint32 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint32, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint32_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_sint64_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint64 v ->
      read_sint64 (write_sint64 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_sint64, write_sint64. rewrite get_set_same. apply ValueBlockRW.bread_sint64_bwrite_sint64_eq. exact Hv.
  Qed.

  Theorem read_sint64_write_uint64_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint64 v ->
      read_sint64 (write_uint64 m a v) a = to_sint64 v.
  Proof.
    intros m a v Hv. unfold read_sint64, write_uint64. rewrite get_set_same. apply ValueBlockRW.bread_sint64_bwrite_uint64_eq. exact Hv.
  Qed.

  Theorem read_sint64_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 8 aw size ->
      read_sint64 (memcpy mw aw mc ac size) ar = read_sint64 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_sint64, ValueBlockRW.bread_sint64. f_equal.
    assert (Hr : @bread_64bits Z = @MemBytesUnrolled.LE.bread_64bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 8 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_sint64_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 8 ->
      read_sint64 (write_uint8 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 8 ->
      read_sint64 (write_uint16 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 8 ->
      read_sint64 (write_uint32 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 8 ->
      read_sint64 (write_uint64 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 8 ->
      read_sint64 (write_uint128 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 8 ->
      read_sint64 (write_sint8 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 8 ->
      read_sint64 (write_sint16 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 8 ->
      read_sint64 (write_sint32 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 8 ->
      read_sint64 (write_sint64 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint64_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 8 ->
      read_sint64 (write_sint128 m aw v) ar = read_sint64 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint64, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint64_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_sint128_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_sint128 v ->
      read_sint128 (write_sint128 m a v) a = v.
  Proof.
    intros m a v Hv. unfold read_sint128, write_sint128. rewrite get_set_same. apply ValueBlockRW.bread_sint128_bwrite_sint128_eq. exact Hv.
  Qed.

  Theorem read_sint128_write_uint128_eq :
    forall (m : memory) (a : addr) (v : Z),
    is_uint128 v ->
      read_sint128 (write_uint128 m a v) a = to_sint128 v.
  Proof.
    intros m a v Hv. unfold read_sint128, write_uint128. rewrite get_set_same. apply ValueBlockRW.bread_sint128_bwrite_uint128_eq. exact Hv.
  Qed.

  Theorem read_sint128_copy_sep :
    forall (mw mc : memory) (size : Z) (ar aw ac : addr),
    separated ar 16 aw size ->
      read_sint128 (memcpy mw aw mc ac size) ar = read_sint128 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_sint128, ValueBlockRW.bread_sint128. f_equal.
    assert (Hr : @bread_128bits Z = @MemBytesUnrolled.LE.bread_128bits Z) by reflexivity. assert (Hc : @memcpy Z = @MemBytesParam.memcpy_p Z) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 16 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_sint128_write_uint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 16 ->
      read_sint128 (write_uint8 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_uint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_uint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_uint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 16 ->
      read_sint128 (write_uint16 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_uint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_uint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_uint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 16 ->
      read_sint128 (write_uint32 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_uint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_uint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_uint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 16 ->
      read_sint128 (write_uint64 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_uint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_uint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_uint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 16 ->
      read_sint128 (write_uint128 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_uint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_uint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_sint8_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 1 ar 16 ->
      read_sint128 (write_sint8 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_sint8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_sint8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_sint16_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 2 ar 16 ->
      read_sint128 (write_sint16 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_sint16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_sint16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_sint32_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 4 ar 16 ->
      read_sint128 (write_sint32 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_sint32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_sint32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_sint64_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 8 ar 16 ->
      read_sint128 (write_sint64 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_sint64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_sint64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_sint128_write_sint128_sep :
    forall (m : memory) (ar aw : addr) (v : Z),
    separated aw 16 ar 16 ->
      read_sint128 (write_sint128 m aw v) ar = read_sint128 m ar.
  Proof.
    intros m ar aw v Hsep. unfold read_sint128, write_sint128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply ValueBlockRW.bread_sint128_bwrite_sint128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Definition read_init8 (m : init) (a : addr) : bool :=
    InitBlockRW.bread_init8 (get m (base a)) (offset a).

  Definition read_init16 (m : init) (a : addr) : bool :=
    InitBlockRW.bread_init16 (get m (base a)) (offset a).

  Definition read_init32 (m : init) (a : addr) : bool :=
    InitBlockRW.bread_init32 (get m (base a)) (offset a).

  Definition read_init64 (m : init) (a : addr) : bool :=
    InitBlockRW.bread_init64 (get m (base a)) (offset a).

  Definition read_init128 (m : init) (a : addr) : bool :=
    InitBlockRW.bread_init128 (get m (base a)) (offset a).

  Definition write_init8 (m : init) (a : addr) (i : bool) : init :=
    set m (base a) (InitBlockRW.bwrite_init8 (get m (base a)) (offset a) i).

  Definition write_init16 (m : init) (a : addr) (i : bool) : init :=
    set m (base a) (InitBlockRW.bwrite_init16 (get m (base a)) (offset a) i).

  Definition write_init32 (m : init) (a : addr) (i : bool) : init :=
    set m (base a) (InitBlockRW.bwrite_init32 (get m (base a)) (offset a) i).

  Definition write_init64 (m : init) (a : addr) (i : bool) : init :=
    set m (base a) (InitBlockRW.bwrite_init64 (get m (base a)) (offset a) i).

  Definition write_init128 (m : init) (a : addr) (i : bool) : init :=
    set m (base a) (InitBlockRW.bwrite_init128 (get m (base a)) (offset a) i).

  Theorem read_init8_write_init8_eq :
    forall (m : init) (a : addr) (i : bool),
      read_init8 (write_init8 m a i) a = i.
  Proof.
    intros m a i. unfold read_init8, write_init8. rewrite get_set_same. apply InitBlockRW.bread_init8_bwrite_init8_eq.
  Qed.

  Theorem read_init8_copy_sep :
    forall (mw mc : init) (size : Z) (ar aw ac : addr),
    separated ar 1 aw size ->
      read_init8 (memcpy mw aw mc ac size) ar = read_init8 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_init8, InitBlockRW.bread_init8. f_equal.
    assert (Hr : @bread_8bits bool = @MemBytesUnrolled.LE.bread_8bits bool) by reflexivity. assert (Hc : @memcpy bool = @MemBytesParam.memcpy_p bool) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_8bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 1 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_init8_write_init8_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 1 ar 1 ->
      read_init8 (write_init8 m aw i) ar = read_init8 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init8, write_init8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init8_bwrite_init8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init8_write_init16_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 2 ar 1 ->
      read_init8 (write_init16 m aw i) ar = read_init8 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init8, write_init16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init8_bwrite_init16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init8_write_init32_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 4 ar 1 ->
      read_init8 (write_init32 m aw i) ar = read_init8 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init8, write_init32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init8_bwrite_init32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init8_write_init64_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 8 ar 1 ->
      read_init8 (write_init64 m aw i) ar = read_init8 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init8, write_init64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init8_bwrite_init64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init8_write_init128_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 16 ar 1 ->
      read_init8 (write_init128 m aw i) ar = read_init8 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init8, write_init128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init8_bwrite_init128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init16_write_init16_eq :
    forall (m : init) (a : addr) (i : bool),
      read_init16 (write_init16 m a i) a = i.
  Proof.
    intros m a i. unfold read_init16, write_init16. rewrite get_set_same. apply InitBlockRW.bread_init16_bwrite_init16_eq.
  Qed.

  Theorem read_init16_copy_sep :
    forall (mw mc : init) (size : Z) (ar aw ac : addr),
    separated ar 2 aw size ->
      read_init16 (memcpy mw aw mc ac size) ar = read_init16 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_init16, InitBlockRW.bread_init16. f_equal.
    assert (Hr : @bread_16bits bool = @MemBytesUnrolled.LE.bread_16bits bool) by reflexivity. assert (Hc : @memcpy bool = @MemBytesParam.memcpy_p bool) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_16bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 2 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_init16_write_init8_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 1 ar 2 ->
      read_init16 (write_init8 m aw i) ar = read_init16 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init16, write_init8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init16_bwrite_init8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init16_write_init16_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 2 ar 2 ->
      read_init16 (write_init16 m aw i) ar = read_init16 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init16, write_init16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init16_bwrite_init16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init16_write_init32_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 4 ar 2 ->
      read_init16 (write_init32 m aw i) ar = read_init16 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init16, write_init32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init16_bwrite_init32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init16_write_init64_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 8 ar 2 ->
      read_init16 (write_init64 m aw i) ar = read_init16 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init16, write_init64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init16_bwrite_init64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init16_write_init128_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 16 ar 2 ->
      read_init16 (write_init128 m aw i) ar = read_init16 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init16, write_init128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init16_bwrite_init128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init32_write_init32_eq :
    forall (m : init) (a : addr) (i : bool),
      read_init32 (write_init32 m a i) a = i.
  Proof.
    intros m a i. unfold read_init32, write_init32. rewrite get_set_same. apply InitBlockRW.bread_init32_bwrite_init32_eq.
  Qed.

  Theorem read_init32_copy_sep :
    forall (mw mc : init) (size : Z) (ar aw ac : addr),
    separated ar 4 aw size ->
      read_init32 (memcpy mw aw mc ac size) ar = read_init32 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_init32, InitBlockRW.bread_init32. f_equal.
    assert (Hr : @bread_32bits bool = @MemBytesUnrolled.LE.bread_32bits bool) by reflexivity. assert (Hc : @memcpy bool = @MemBytesParam.memcpy_p bool) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_32bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 4 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_init32_write_init8_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 1 ar 4 ->
      read_init32 (write_init8 m aw i) ar = read_init32 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init32, write_init8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init32_bwrite_init8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init32_write_init16_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 2 ar 4 ->
      read_init32 (write_init16 m aw i) ar = read_init32 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init32, write_init16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init32_bwrite_init16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init32_write_init32_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 4 ar 4 ->
      read_init32 (write_init32 m aw i) ar = read_init32 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init32, write_init32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init32_bwrite_init32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init32_write_init64_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 8 ar 4 ->
      read_init32 (write_init64 m aw i) ar = read_init32 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init32, write_init64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init32_bwrite_init64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init32_write_init128_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 16 ar 4 ->
      read_init32 (write_init128 m aw i) ar = read_init32 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init32, write_init128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init32_bwrite_init128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init64_write_init64_eq :
    forall (m : init) (a : addr) (i : bool),
      read_init64 (write_init64 m a i) a = i.
  Proof.
    intros m a i. unfold read_init64, write_init64. rewrite get_set_same. apply InitBlockRW.bread_init64_bwrite_init64_eq.
  Qed.

  Theorem read_init64_copy_sep :
    forall (mw mc : init) (size : Z) (ar aw ac : addr),
    separated ar 8 aw size ->
      read_init64 (memcpy mw aw mc ac size) ar = read_init64 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_init64, InitBlockRW.bread_init64. f_equal.
    assert (Hr : @bread_64bits bool = @MemBytesUnrolled.LE.bread_64bits bool) by reflexivity. assert (Hc : @memcpy bool = @MemBytesParam.memcpy_p bool) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_64bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 8 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_init64_write_init8_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 1 ar 8 ->
      read_init64 (write_init8 m aw i) ar = read_init64 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init64, write_init8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init64_bwrite_init8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init64_write_init16_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 2 ar 8 ->
      read_init64 (write_init16 m aw i) ar = read_init64 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init64, write_init16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init64_bwrite_init16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init64_write_init32_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 4 ar 8 ->
      read_init64 (write_init32 m aw i) ar = read_init64 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init64, write_init32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init64_bwrite_init32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init64_write_init64_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 8 ar 8 ->
      read_init64 (write_init64 m aw i) ar = read_init64 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init64, write_init64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init64_bwrite_init64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init64_write_init128_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 16 ar 8 ->
      read_init64 (write_init128 m aw i) ar = read_init64 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init64, write_init128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init64_bwrite_init128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init128_write_init128_eq :
    forall (m : init) (a : addr) (i : bool),
      read_init128 (write_init128 m a i) a = i.
  Proof.
    intros m a i. unfold read_init128, write_init128. rewrite get_set_same. apply InitBlockRW.bread_init128_bwrite_init128_eq.
  Qed.

  Theorem read_init128_copy_sep :
    forall (mw mc : init) (size : Z) (ar aw ac : addr),
    separated ar 16 aw size ->
      read_init128 (memcpy mw aw mc ac size) ar = read_init128 mw ar.
  Proof.
    intros mw mc size ar aw ac Hsep. unfold read_init128, InitBlockRW.bread_init128. f_equal.
    assert (Hr : @bread_128bits bool = @MemBytesUnrolled.LE.bread_128bits bool) by reflexivity. assert (Hc : @memcpy bool = @MemBytesParam.memcpy_p bool) by reflexivity. rewrite Hr, Hc. clear Hr Hc.
    rewrite !MemBytesUnrolled.LE.bread_128bits_eq.
    exact (MemBytesParam.bread_p_memcpy_sep MemBytesParam.Little 16 mw mc size ar aw ac ltac:(lia) Hsep).
  Qed.

  Theorem read_init128_write_init8_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 1 ar 16 ->
      read_init128 (write_init8 m aw i) ar = read_init128 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init128, write_init8.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init128_bwrite_init8_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init128_write_init16_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 2 ar 16 ->
      read_init128 (write_init16 m aw i) ar = read_init128 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init128, write_init16.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init128_bwrite_init16_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init128_write_init32_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 4 ar 16 ->
      read_init128 (write_init32 m aw i) ar = read_init128 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init128, write_init32.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init128_bwrite_init32_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init128_write_init64_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 8 ar 16 ->
      read_init128 (write_init64 m aw i) ar = read_init128 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init128, write_init64.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init128_bwrite_init64_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem read_init128_write_init128_sep :
    forall (m : init) (ar aw : addr) (i : bool),
    separated aw 16 ar 16 ->
      read_init128 (write_init128 m aw i) ar = read_init128 m ar.
  Proof.
    intros m ar aw i Hsep. unfold read_init128, write_init128.
    destruct (Z.eq_dec (base ar) (base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same. apply InitBlockRW.bread_init128_bwrite_init128_sep. unfold separated, Offset.sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Definition sconst (_ : memory) : Prop := True.

  Definition bytes (m : memory) : Prop :=
    forall a : addr, 0 <= raw_get m a <= 255.

  Definition scinit (m : init) : Prop :=
    forall a : addr, binit (base a) -> get (get m (base a)) (offset a) = true.

End MemBytes.
