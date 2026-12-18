# Specification digest: `cil-clight-bridge`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/cil-clight-bridge.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `cil-clight-bridge/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The CIL side is a stage-defined AST. `cil_expr` has 17 constructors: int, long, float32 and float64
  constants, variable, temporary, dereference, address-of, unary and binary operation, cast, field access,
  sizeof, alignof, conditional, bitfield access and a side-effect-hazard marker
  (`cil-clight-bridge/rocq/CilBridgeTypes.v:341-358`).
- [C2] CIL lvalues (`cil_lval`) are a variable, a dereference, a field of an lvalue or a bitfield of an lvalue;
  there is no array-index lvalue (`cil-clight-bridge/rocq/CilBridgeTypes.v:360-364`).
- [C3] CIL statements (`cil_stmt`) are skip, assignment to an lvalue, assignment to a temporary, call with an
  optional result temporary, volatile load into a temporary, volatile store, sequence, if, loop with body and
  increment, switch over a list of (optional key, statement) pairs, break, continue, return with an optional
  expression, asm, goto and a GNU-extension marker (`cil-clight-bridge/rocq/CilBridgeTypes.v:403-419`).
- [C4] Types (`btype`) are void, integer (size, signedness, volatile), long (signedness, volatile), float (size,
  volatile), pointer, array with a `Z` length, struct and union by `Z` id, and function (argument list, result).
  The only qualifier is a volatile flag and function types carry no variadic flag
  (`cil-clight-bridge/rocq/CilBridgeTypes.v:117-126`). Integer sizes are 8, 16, 32 bits and bool; float sizes
  are 32 and 64 bits (`cil-clight-bridge/rocq/CilBridgeTypes.v:93-101`).
- [C5] Unary operators are boolean not, bitwise not, negation and float absolute value; the binary operators
  are add, sub, mul, div, mod, and, or, xor, shl, shr, eq, ne, lt, gt, le and ge, shared by both sides
  (`cil-clight-bridge/rocq/CilBridgeTypes.v:283-305`).
- [C6] The Clight side is a mirror AST that the file labels "exact 1-to-1 with Clight.v": `clight_expr` has the
  first 14 expression constructors of `cil_expr` (no conditional, bitfield or hazard) and `clight_stmt` has the
  statement constructors of `cil_stmt` except the GNU-extension marker, with one difference: the left side of
  `KSAssign` is a `clight_expr`, where `CSAssign` takes a `cil_lval`
  (`cil-clight-bridge/rocq/CilBridgeTypes.v:422-474`, `cil-clight-bridge/rocq/CilBridgeTypes.v:403-419`).
- [C7] A CIL program holds a machdep, composites, globals, functions and a main id; a Clight program holds a
  CompCert target configuration, composites, globals, functions and a main id. Functions hold id, return type,
  parameters, locals and body, and Clight functions also hold `kf_temps`
  (`cil-clight-bridge/rocq/CilBridgeTypes.v:518-549`). Composites are `comp_desc` records (id, struct flag, packed
  flag, sizeof, alignof, fields with id, type, offset and bitfield flag)
  (`cil-clight-bridge/rocq/CilBridgeTypes.v:263-277`).
- [C8] Both mirrors are embedded into CompCert Clight syntax, imported from `compcert.cfrontend`
  (`cil-clight-bridge/rocq/ClightEmbedding.v:9`): `to_clight_expr` maps each mirror constructor to the Clight
  constructor of the same role (`Econst_int` through `Ealignof`), and `cil_to_clight_expr` does the same for the
  14 shared CIL constructors (`cil-clight-bridge/rocq/ClightEmbedding.v:57-92`).
- [C9] The CIL model has no semantics of its own: CIL terms get a meaning only as the Clight terms that
  `cil_to_clight_expr` and `cil_to_clight_stmt` build, executed by CompCert's `ClightBigstep.exec_stmt`
  (`cil-clight-bridge/rocq/ClightEmbedding.v:128-157`, `cil-clight-bridge/rocq/ValidatorSoundness.v:1115`).
- [C10] The embedding sends `CECond`, `CEBitfield` and `CESideEffectHazard` to the constant `Econst_int Int.zero`
  of their type (`cil-clight-bridge/rocq/ClightEmbedding.v:93-94`), `CSAsm` and `CSGnuExt` to `Sskip` and `CSGoto`
  to `Sgoto` (`cil-clight-bridge/rocq/ClightEmbedding.v:155-156`); on the mirror, `KSAsm` goes to `Sskip`
  (`cil-clight-bridge/rocq/ClightEmbedding.v:124`).
- [C11] Volatile loads and stores on both sides are embedded as `Sbuiltin` calls of `EF_vload` and `EF_vstore`
  with the memory chunk of their type (`cil-clight-bridge/rocq/ClightEmbedding.v:104-110`,
  `cil-clight-bridge/rocq/ClightEmbedding.v:135-141`).
- [C12] Identifiers are `Z`; `pos_of_z` sends every non-positive `Z` to `xH`, so all ids at or below 0 denote the
  Clight identifier 1 (`cil-clight-bridge/rocq/MachdepLockstep.v:21-25`). `to_ctype` sets `attr_alignas` to
  `None` on every type and gives every function type `cc_default`
  (`cil-clight-bridge/rocq/MachdepLockstep.v:55-70`).
- [C13] Three fixed (CIL machdep, CompCert configuration) pairs are modeled: x86_64, aarch64 and riscv64. All three
  configurations read pointer width, endianness and 64-bit alignments from `Archi`, which the file imports from
  `compcert.x86_64`; aarch64 and riscv64 differ from x86_64 only in `cc_char_signed = false`
  (`cil-clight-bridge/rocq/MachdepLockstep.v:10`, `cil-clight-bridge/rocq/MachdepLockstep.v:72-77`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:102-107`, `cil-clight-bridge/rocq/MachdepLockstep.v:127-132`).
- [C14] A second component, CertifiedEva, checks abstract-interpretation certificates over a stage-defined CFG
  whose instructions are skip, set, three branch forms, switch, bounds check, load, store, alloc, pure extern call,
  call, return and return-void, all over Clight-mirror expressions
  (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:27-41`). Its abstract values are bottom, signed and unsigned
  32- and 64-bit intervals, several pointer forms, null, bounded or unconstrained floats and top; an environment
  is an association list in which a missing id reads as top
  (`cil-clight-bridge/rocq/CertifiedEvaDomain.v:75-97`).
- [C15] The multi-TU layer models a translation unit as a CIL program, a Clight program and export and import
  lists of symbol signatures (id, function flag, type, readonly, volatile), and a name as a `list Z`
  (`cil-clight-bridge/rocq/MultiTuIdExtern.v:18-24`, `cil-clight-bridge/rocq/MultiTuIdExtern.v:53-74`).

## 2. Concretisation

- [C16] `validate_expr` rejects `CEBitfield`, `CESideEffectHazard` and `CECond` against any Clight term
  (`cil-clight-bridge/rocq/CilClightValidator.v:127-132`).
- [C17] Int and long constants are accepted iff the types are equal and the values are equal as `Z`; float
  constants iff the types are equal and the bit patterns are equal; a float constant opposite any other
  constructor is rejected (`cil-clight-bridge/rocq/CilClightValidator.v:133-147`).
- [C18] Variables are accepted iff the ids are equal and positive and the types are equal; temporaries iff
  `tm_match tm cid kid` holds (each id maps to the other in the temp map) and the types are equal
  (`cil-clight-bridge/rocq/CilClightValidator.v:148-157`, `cil-clight-bridge/rocq/CilClightValidator.v:54-58`).
- [C19] Dereference, address-of, unary and binary operations with the same operator, and field access with equal
  positive field ids, are accepted iff the result types are equal and the operands are accepted recursively; a
  cast is accepted iff the target types are equal and the operands are accepted, and a cast on one side only is
  rejected (`cil-clight-bridge/rocq/CilClightValidator.v:158-182`).
- [C20] `sizeof` and `alignof` are accepted iff argument and result types are equal, and every other pair of
  constructors is rejected (`cil-clight-bridge/rocq/CilClightValidator.v:183-188`). Type equality is `btype_eqb`,
  structural equality including volatile flags (`cil-clight-bridge/rocq/CilClightValidator.v:108-114`).
- [C21] Every accepting case of `validate_expr` pairs the same constructor with equal types, operators, variable
  ids and field ids, so the embeddings of an accepted pair differ at most in temporary ids, which the temp map
  relates (`cil-clight-bridge/rocq/CilClightValidator.v:124-189`, `cil-clight-bridge/rocq/ClightEmbedding.v:57-92`).
- [C22] `temp_env_rel tm le_cil le_cl` holds iff every pair of `tm` has positive ids and, for every `tm_match`
  pair, the two temp environments hold the same entry (both absent or both the same value)
  (`cil-clight-bridge/rocq/ValidatorSoundness.v:20-27`).
- [C23] Expression concretisation (`validate_expr_eval_sound`): if `validate_expr tm ce ke = VOk tt` and
  `temp_env_rel tm le_cil le_cl`, every value of `cil_to_clight_expr ce` under `le_cil` is a value of
  `to_clight_expr ke` under `le_cl`, and likewise every lvalue location, in the same global environment, local
  environment and memory (`cil-clight-bridge/rocq/ValidatorSoundness.v:477-485`).
- [C24] Statements: asm on either side, a GNU-extension marker on the CIL side and goto on either side are
  rejected, and skip pairs with skip (`cil-clight-bridge/rocq/CilClightValidator.v:214-221`).
- [C25] A CIL assignment pairs with a Clight assignment iff neither lvalue type is volatile and the lvalues and
  right-hand sides are accepted; the temp map is returned unchanged
  (`cil-clight-bridge/rocq/CilClightValidator.v:222-227`).
- [C26] A CIL assignment also pairs with `KSSeq (KSSet kid sub) (KSAssign lhs' rhs')`, which the file calls
  SimplExpr temporary-binding flattening, iff neither side is volatile, `kid > 0`, `kid` is not bound on the
  Clight side of the map, no temporary equal to `kid` or non-positive occurs in `sub` or `lhs'`, the CIL lvalue
  is accepted against `lhs'`, and the CIL right-hand side is accepted against `rhs'` with `kid` replaced by `sub`;
  `kid` is not added to the returned map
  (`cil-clight-bridge/rocq/CilClightValidator.v:228-239`, `cil-clight-bridge/rocq/CilClightValidator.v:78-87`).
- [C27] The replacement `inline_clight_temp` does not descend under `KEAddrof` and replaces a temporary only when
  its type equals the type of `sub` (`cil-clight-bridge/rocq/CilClightValidator.v:89-102`).
- [C28] A temp assignment pairs with `KSSet` iff the right-hand sides are accepted and `tm_bind` succeeds: both
  ids positive and either both unbound (the pair is added) or already paired with each other
  (`cil-clight-bridge/rocq/CilClightValidator.v:242-243`, `cil-clight-bridge/rocq/CilClightValidator.v:66-76`).
- [C29] A call pairs with a call iff the callee expressions and the argument lists (same length) are accepted
  and the result temporaries are both absent or bind by `tm_bind`, which checks ids only
  (`cil-clight-bridge/rocq/CilClightValidator.v:244-251`, `cil-clight-bridge/rocq/CilClightValidator.v:191-198`).
- [C30] Volatile loads and stores pair only with their mirror, with `btype_eqb`-equal types and accepted
  operands, a load binding its result temporaries; a volatile constructor opposite any other is rejected
  (`cil-clight-bridge/rocq/CilClightValidator.v:252-265`).
- [C31] Sequences thread the map; an if accepts both branches from the incoming map and returns the branches'
  map when both agree and the incoming map otherwise; loops and switches accept their bodies from the incoming map
  and return it; switch keys must agree position by position
  (`cil-clight-bridge/rocq/CilClightValidator.v:266-291`).
- [C32] Break, continue and return without value pair with themselves; returns with values pair if the
  expressions are accepted; `CSReturn (Some e1)` also pairs with `KSSeq (KSSet kid sub) (KSReturn (Some e2))`
  when `kid > 0`, `kid` is unbound on the Clight side of the map and `sub` contains no temporary equal to `kid`
  or non-positive (no volatile check, no left side), with `sub` inlined into `e2`; any other pair is rejected
  (`cil-clight-bridge/rocq/CilClightValidator.v:292-307`).
- [C33] Statement concretisation (`validate_stmt_core_sound`): from `validate_stmt_core tm cs ks = VOk tm'`,
  `no_hoisted_set cs ks`, `temp_env_rel tm le_cil le_cl` and a terminating big-step execution of
  `cil_to_clight_stmt cs` from `le_cil` and `m` with trace `tr`, final memory `m'` and outcome `out`, there is
  `le_cl'` such that `to_clight_stmt ks` executes from `le_cl` and `m` with the same `tr`, `m'` and `out`;
  `temp_env_rel tm` holds at the end, and `temp_env_rel tm'` also when `out = Out_normal`
  (`cil-clight-bridge/rocq/ValidatorSoundness.v:1111-1119`).
- [C34] `no_hoisted_set` is `False` on exactly the two flattening shapes of [C26] and [C32] and recurses through
  sequence, if, loop and switch; it is `True` on switch case lists of different lengths and on every other pair
  (`cil-clight-bridge/rocq/ValidatorSoundness.v:616-631`).
- [C35] The flattening shapes are covered alone by `validate_simpl_expr_assign_sound` and
  `validate_simpl_expr_return_sound`, which add the premise that `sub` evaluates on the Clight side and require
  the validator to return the incoming map (`cil-clight-bridge/rocq/ValidatorSoundness.v:633-641`,
  `cil-clight-bridge/rocq/ValidatorSoundness.v:682-690`).
- [C36] Function bodies are compared after normalization: `norm_cil_body` reassociates sequences, replaces a set
  of a temporary followed by a return of that temporary with a return of the expression, and drops a trailing
  void return; `norm_clight_body` applies the flip-negated-break, reassociation, short-circuit, loop and
  post-increment passes (`cil-clight-bridge/rocq/CilClightNormalize.v:202-213`,
  `cil-clight-bridge/rocq/CilClightNormalize.v:108-126`).
- [C37] Function concretisation (`validate_function_body_sound`): from `validate_function cf kf = VOk tt`,
  `no_hoisted_set` on the two normalized bodies, `temp_env_rel nil le_cil le_cl`, a terminating execution of the
  embedded original CIL body and a result value `vres` of its outcome at the CIL return type, there are `le_cl'`
  and `out'` such that the original Clight body executes with the same trace and memory and `out'` yields the
  same `vres` at the Clight return type (`cil-clight-bridge/rocq/ValidatorSoundness.v:1126-1134`).
- [C38] CertifiedEva concretisation `gamma_val`: bottom has no value and top every value; intervals constrain the
  signed or unsigned reading of a `Vint` or `Vlong`; `AVPtr` requires a pointer into the block that `mb` assigns
  to the base id, with matching size; `AVNull` is `Vlong Int64.zero`; `AVPtrOpt` is that null or a bounded aligned
  pointer; float values require `Vsingle` or `Vfloat` (`cil-clight-bridge/rocq/CertifiedEvaDomain.v:1277-1310`).
- [C39] `gamma_env` constrains only ids `> 0` whose abstract value is not top: such an id must be bound in the
  temp environment to a value in `gamma_val` (`cil-clight-bridge/rocq/CertifiedEvaDomain.v:1312-1319`).
- [C40] The CFG semantics `cfg_step` has transitions for skip, set (through Clight execution of `KSSet`), the
  three branch forms, switch, bounds check (unconditional), load (requiring a defined loaded value), store and
  pure extern call (temps and memory unchanged), and none for alloc, call, return and return-void
  (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:419-475`); CertifiedEva statements quantify over `cfg_reachable`
  from the entry state (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:477-485`).

## 3. Well-formedness

- [C41] A temp map is well formed when every pair has positive ids (`temp_map_wf`), and `tm_bind` refuses
  non-positive ids (`cil-clight-bridge/rocq/ValidatorSoundness.v:20-21`,
  `cil-clight-bridge/rocq/CilClightValidator.v:66-68`).
- [C42] `check_machdep` requires the CIL pointer size to be 8 or 4 as `cc_ptr64` says, equal endianness and
  char signedness, short 2/2, int 4/4, long size and alignment equal to the pointer size, long long 8 aligned to
  `cc_align_int64`, float 4/4, double 8 aligned to `cc_align_float64`, and pointer alignment equal to the pointer
  size (`cil-clight-bridge/rocq/MachdepLockstep.v:194-220`).
- [C43] `check_composite_env_list ce1 ce2` requires no duplicate ids in `ce1`, equal lengths, and position by
  position: neither composite packed, equal positive ids, the same struct/union kind, equal sizeof and alignof,
  and fields compared position by position (no bitfield on either side, equal positive ids, equal offsets, equal
  types) (`cil-clight-bridge/rocq/MachdepLockstep.v:279-338`).
- [C44] A checker against a CompCert `Ctypes.composite_env` (`check_composite_env`, using `Ctypes.field_offset`)
  and a completeness variant exist (`cil-clight-bridge/rocq/MachdepLockstep.v:348-408`), but the exported
  `api_check_composite_env` is `check_composite_env_list` between two `comp_desc` lists
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:47-49`).
- [C45] `validate_program` runs `check_machdep`, `check_composite_env_list`, the global list check and the
  function list check, both position by position, and requires equal positive main ids
  (`cil-clight-bridge/rocq/CilClightValidator.v:343-382`).
- [C46] `validate_function` requires equal positive ids, equal return types, parameter and local lists equal
  position by position (equal positive ids, equal types), and the normalized bodies accepted from the empty temp
  map; `kf_temps` is not read (`cil-clight-bridge/rocq/CilClightValidator.v:318-327`,
  `cil-clight-bridge/rocq/CilClightValidator.v:351-362`).
- [C47] `validate_global` requires equal positive ids, equal volatile and readonly flags, equal types and equal
  initializer lists (`cil-clight-bridge/rocq/CilClightValidator.v:329-341`).
- [C48] `validate_multi_tu` rejects an empty TU list; requires every TU to share the first TU's machdep, target
  configuration and main id and to pass `validate_program`; checks each export against its TU; checks composite
  compatibility across TUs; rejects duplicate export ids; and requires every import to equal the export with its
  id when one exists, and otherwise the whitelist entry with its id
  (`cil-clight-bridge/rocq/MultiTuLink.v:127-194`).
- [C49] Exports are checked against the CIL program only, and cross-TU composite compatibility compares CIL
  composites only and skips ids absent from the other TU (`cil-clight-bridge/rocq/MultiTuLink.v:47-72`,
  `cil-clight-bridge/rocq/MultiTuLink.v:95-125`).
- [C50] `check_id_bijection` requires non-empty names, positive ids and no repeated name or id;
  `check_tu_id_agreement` requires each binding of a TU table to be in the global table by name and by id;
  `check_tu_ids_covered` requires every export, import, function, global, main and composite id of both programs
  of each TU to be bound in the global tables (`cil-clight-bridge/rocq/MultiTuIdExtern.v:115-218`).
- [C51] An extern-spec entry is accepted iff `es_audited` is true, its name is non-empty, its id positive, it is a
  non-readonly non-volatile function whose type passes `extern_fn_type_ok`, and its name and id agree with the
  global table; ids must be unique; `es_effect` is not read
  (`cil-clight-bridge/rocq/MultiTuIdExtern.v:281-322`).
- [C52] CertifiedEva node checks require an invariant at the entry and at every successor, above the transferred
  state (`check_edge`); load and store require a supported element type, a UB-free address expression of
  non-volatile pointer type and alignment (stores also a stored value within the element range and slot
  preservation); alloc checks only a positive id, positive size and alignment and a size bound; a pure extern
  call checks only that its arguments are UB-free; a call needs a callee summary; return-void is accepted
  (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:62-69`, `cil-clight-bridge/rocq/CertifiedEvaChecker.v:253-301`,
  `cil-clight-bridge/rocq/CertifiedEvaChecker.v:312-315`).
- [C53] `abs_expr_ub_free` returns `false` for every expression shape its listed cases do not cover
  (`cil-clight-bridge/rocq/CertifiedEvaDomain.v:1138-1150`, `cil-clight-bridge/rocq/CertifiedEvaDomain.v:1270`).

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C54] `api_x86_64_cil_machdep` (a constant): `api_check_machdep_x86_64` states that `api_check_machdep` accepts
  it with `api_x86_64_compcert_cfg`; exact equation, no premise
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:19-20`, `cil-clight-bridge/rocq/CilClightBridgeApi.v:160-161`,
  `cil-clight-bridge/rocq/Extract.v:347`).
- [C55] `api_x86_64_compcert_cfg` (a constant): the same theorem, plus `check_machdep_char_signed_agree` and
  `check_machdep_ikind_signedness_agree`: for any `md` that `check_machdep` accepts against this configuration,
  plain char maps to a signed 8-bit Ctypes integer and every integer kind's Ctypes signedness is
  `cil_ikind_signed md k`; exact equations (`cil-clight-bridge/rocq/MachdepLockstep.v:471-486`,
  `cil-clight-bridge/rocq/Extract.v:53-54`).
- [C56] `api_aarch64_cil_machdep` (a constant): `api_check_machdep_aarch64`, acceptance of the aarch64 pair;
  exact equation, no premise (`cil-clight-bridge/rocq/CilClightBridgeApi.v:166-167`,
  `cil-clight-bridge/rocq/Extract.v:348`).
- [C57] `api_aarch64_compcert_cfg` (a constant): the same theorem, plus `check_machdep_aarch64_char_unsigned_agree`
  and `check_machdep_aarch64_ikind_signedness_agree` (premise: `check_machdep md` accepts against it) and the
  equation rejecting the x86_64 machdep against it (`cil-clight-bridge/rocq/MachdepLockstep.v:897-901`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:923-925`, `cil-clight-bridge/rocq/MachdepLockstep.v:983-984`).
- [C58] `api_riscv64_cil_machdep` (a constant): `api_check_machdep_riscv64`; exact equation, no premise
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:172-173`, `cil-clight-bridge/rocq/Extract.v:349`).
- [C59] `api_riscv64_compcert_cfg` (a constant): the same theorem and the riscv64 counterparts of [C57]
  (`cil-clight-bridge/rocq/MachdepLockstep.v:910-914`, `cil-clight-bridge/rocq/MachdepLockstep.v:933-935`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:989-990`).
- [C60] `api_error_code`: returns `bridge_error_code e`; no audited theorem; shape none
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:37-38`).
- [C61] `api_error_detail`: returns `bridge_error_detail e`; no audited theorem; shape none
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:40-41`).
- [C62] `api_check_machdep`: the agreement theorems of [C55], [C57] and [C59] take its acceptance as premise, and
  rejection equations exist for an unsigned-char and a 32-bit machdep against x86_64 and for a big-endian machdep
  against aarch64 and riscv64; shape well-formedness only (`cil-clight-bridge/rocq/MachdepLockstep.v:656-677`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:995-1004`, `cil-clight-bridge/rocq/Extract.v:58-59`).
- [C63] `api_check_composite_env`: its audited statements are rejections: a packed composite and a bitfield field
  give `VErr`, and `check_composite_env_list_rejects_extra_right` concludes a disjunction whose third disjunct,
  `exists e, ... = VErr e`, contains the other two; the layout-agreement theorems take the unexported
  `check_composite_env` as premise instead ([C64]); shape well-formedness only
  (`cil-clight-bridge/rocq/MachdepLockstep.v:682-694`, `cil-clight-bridge/rocq/MachdepLockstep.v:725-729`).
- [C64] `api_cil_sizeof`: `check_composite_env_sizeof_agree` states
  `cil_sizeof_type md ce t = Ctypes.sizeof cce (to_ctype t)` under the premises
  `check_machdep md x86_64_linux_compcert_cfg = VOk tt`, `check_composite_env ce cce = VOk tt` and
  `btype_composites_closed ce t`; exact equation; aarch64 and riscv64 variants have the same shape
  (`cil-clight-bridge/rocq/MachdepLockstep.v:532-536`, `cil-clight-bridge/rocq/MachdepLockstep.v:943-947`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:963-967`).
- [C65] `api_cil_alignof`: `check_composite_env_alignof_agree` and its two variants, the same premises and shape
  for `Ctypes.alignof` (`cil-clight-bridge/rocq/MachdepLockstep.v:571-575`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:953-957`, `cil-clight-bridge/rocq/MachdepLockstep.v:973-977`).
- [C66] `api_validate_type`: `api_validate_type_sound` and `validate_type_eq`: acceptance implies `t1 = t2`, and
  `validate_type_refl` accepts every `validate_type t t`; exact equation, no premise
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:186-187`, `cil-clight-bridge/rocq/CilClightValidator.v:388-389`,
  `cil-clight-bridge/rocq/CilClightValidator.v:406-407`).
- [C67] `api_validate_lval`: `validate_lval_eval_sound`: under `temp_env_rel`, every lvalue evaluation of the
  embedded CIL lvalue is an lvalue evaluation of the Clight term to the same location; inclusion of evaluations
  (forward), no further premise (`cil-clight-bridge/rocq/ValidatorSoundness.v:582-586`,
  `cil-clight-bridge/rocq/Extract.v:110`).
- [C68] `api_validate_expr`: `validate_expr_eval_sound` ([C23]), `validate_expr_typeof` (acceptance implies equal
  types) and `c99_expr_ub_free_sound`, whose premise `c99_expr_ub_free` on the CIL side yields a Clight value
  different from `Vundef`; inclusion of evaluations (`cil-clight-bridge/rocq/CilClightValidator.v:412-414`,
  `cil-clight-bridge/rocq/ValidatorSoundness.v:1355-1360`, `cil-clight-bridge/rocq/Extract.v:109`).
- [C69] `api_validate_stmt`: it is `validate_stmt`, which runs `validate_stmt_core` after `norm_reassoc_cil` and
  `norm_reassoc_clight`; the audited statement `validate_stmt_core_sound` ([C33]) is about `validate_stmt_core`,
  and no theorem of the Rocq sources states a property of `validate_stmt` itself
  (`cil-clight-bridge/rocq/CilClightValidator.v:310-312`, `cil-clight-bridge/rocq/Extract.v:113`).
- [C70] `api_validate_global`: `validate_global_eq`: acceptance implies `g1 = g2`; exact equation, no premise
  (`cil-clight-bridge/rocq/CilClightValidator.v:451-452`, `cil-clight-bridge/rocq/Extract.v:101`).
- [C71] `api_validate_function`: `validate_function_body_sound` ([C37]); premises beyond acceptance:
  `no_hoisted_set` on the normalized bodies, `temp_env_rel nil` and a terminating CIL execution; shape: forward
  simulation of terminating runs with the result value preserved
  (`cil-clight-bridge/rocq/ValidatorSoundness.v:1126-1134`, `cil-clight-bridge/rocq/Extract.v:114`).
- [C72] `api_validate_program`: `api_validate_program_checks_machdep` (acceptance implies `check_machdep`
  acceptance) and `full_stack_ub_freedom_handoff`: from acceptance,
  `In (cf, kf) (combine (cp_functions cp) (kp_functions kp))`, `no_hoisted_set` on the normalized bodies,
  `temp_env_rel nil` and `c99_stmt_ub_free` of `cf_body cf`, some terminating execution of
  `to_clight_stmt (kf_body kf)` exists; existence only (`cil-clight-bridge/rocq/CilClightBridgeApi.v:192-194`,
  `cil-clight-bridge/rocq/ValidatorSoundness.v:1387-1394`).
- [C73] `api_validate_multi_tu`: `validate_multi_tu_checks_each_tu` (each TU passes `validate_program`),
  `validate_multi_tu_no_dup_exports` (exports with equal ids are equal), `validate_multi_tu_resolves_imports`
  (each import is an export of some TU or in the whitelist), and, under the extra premise `nlist_tu_align`,
  `validate_multi_tu_compcert_link_list_sound` (CompCert `link_list` succeeds on the programs and on their
  composite lists, each program is in `Linking.linkorder` with the linked program, and each composite list is
  included in the linked one) and `validate_multi_tu_whole_program_ub_freedom` (link success plus the existence statement
  of [C72] per function) (`cil-clight-bridge/rocq/MultiTuLink.v:364-367`,
  `cil-clight-bridge/rocq/MultiTuLink.v:378-383`, `cil-clight-bridge/rocq/MultiTuLink.v:398-403`,
  `cil-clight-bridge/rocq/MultiTuLink.v:1112-1120`, `cil-clight-bridge/rocq/MultiTuLink.v:1134-1150`).
- [C74] `api_check_id_bijection`: `check_id_bijection_injective` (equal ids imply equal names) and
  `check_id_bijection_functional` (equal names imply equal ids) within the accepted table; exact, no premise
  (`cil-clight-bridge/rocq/MultiTuIdExtern.v:386-390`, `cil-clight-bridge/rocq/MultiTuIdExtern.v:407-411`).
- [C75] `api_check_tu_id_agreement`: `check_tu_id_agreement_sound`: if the global table passes
  `check_id_bijection` and two TU tables pass agreement, their bindings are in the global table and names agree
  iff ids agree across the two tables (`cil-clight-bridge/rocq/MultiTuIdExtern.v:448-456`).
- [C76] `api_check_tu_ids_covered`: `check_tu_ids_covered_sound`: every export, import, function, global, main and
  composite id of a listed TU has a binding in the global tables; membership only, no premise
  (`cil-clight-bridge/rocq/MultiTuIdExtern.v:507-519`).
- [C77] `api_validate_extern_spec_table`: `validate_extern_spec_table_sound`: the returned whitelist is
  `map es_sig specs`, every entry has `es_audited = true` and the properties of [C51], and entries with equal ids
  are equal; exact, no premise (`cil-clight-bridge/rocq/MultiTuIdExtern.v:619-632`).
- [C78] `api_validate_multi_tu_checked`: `api_validate_multi_tu_checked_checks_each_tu` (each TU passes
  `validate_program`) and `validate_multi_tu_checked_sound`, which under `nlist_tu_align` concludes bijective
  global tables, TU tables included in them, every import resolved by an export or by an audited extern entry
  bound in the global table, link success with `linkorder`, and the per-function existence statement of [C72]
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:208-212`, `cil-clight-bridge/rocq/MultiTuLink.v:1180-1219`).
- [C79] `api_norm_cil_body`: `norm_cil_body_sound`: every terminating execution of the embedded original body has
  a counterpart of the normalized body with the same trace and memory and an outcome with the same result values
  at `ret_ty`; forward, no premise (`cil-clight-bridge/rocq/CilClightNormalize.v:1413-1420`).
- [C80] `api_norm_clight_body`: `norm_clight_body_sound`: every terminating execution of the normalized Clight
  body gives one of the original with the same trace, memory and outcome; backward direction only, no premise
  (`cil-clight-bridge/rocq/CilClightNormalize.v:1396-1399`).
- [C81] `api_abs_eval_expr`: `abs_eval_expr_sound`: `gamma_val (abs_eval_expr ae expr) v` for every Clight value
  `v` of the expression; over-approximation, under the premises that every block size is at most `u64_max`,
  `gamma_env mb bs ae le` and `abs_expr_ub_free ae expr = true`
  (`cil-clight-bridge/rocq/CertifiedEvaExprSound.v:619-624`).
- [C82] `api_abs_expr_ub_free`: the audited statements read for this digest use it only as a premise ([C81]) and
  as a guard of the node checks, not in a conclusion; shape none on its own
  (`cil-clight-bridge/rocq/CertifiedEvaExprSound.v:622`, `cil-clight-bridge/rocq/CertifiedEvaChecker.v:255`).
- [C83] `api_check_cfg_fixpoint`: `check_cfg_fixpoint_inductive`: under `mb_injective`, acceptance, `gamma_env` of
  the entry environment for `le0` and `mem_bounds_ok` for `m0`, every state that `cfg_step` reaches from the entry
  has an invariant whose `gamma_env` holds, and keeps `mem_bounds_ok`; over-approximation of reachable states
  (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:1088-1094`).
- [C84] `api_check_cfg_fixpoint_ext`: `check_cfg_fixpoint_ext_inductive`, `check_cfg_fixpoint_no_bounds_alarm`,
  `check_cfg_fixpoint_load_safe`, `check_cfg_fixpoint_store_safe` and `check_cfg_fixpoint_switch_safe`, with the
  extra premises that slot types are supported and `mem_slots_ok` holds at entry: at reachable states bounds checks
  see in-bounds pointers, loads and stores have `Mem.valid_access` and succeed, and switch arguments convert
  (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:781`, `cil-clight-bridge/rocq/CertifiedEvaChecker.v:1103-1114`, `cil-clight-bridge/rocq/CertifiedEvaChecker.v:1139-1152`,
  `cil-clight-bridge/rocq/CertifiedEvaChecker.v:1169-1183`, `cil-clight-bridge/rocq/CertifiedEvaChecker.v:1233-1244`).
- [C85] `api_check_cfg_module`: `check_cfg_module_sound`: each entry passes `check_cfg_fixpoint_ext` with some
  callee list, its parameter requirements and its return-summary check; a restatement of the per-entry checks,
  with no semantic conclusion (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:1202-1208`).
- [C86] `api_check_cfg_fixpoint_flow`: `check_cfg_fixpoint_flow_sound`: under `mb_injective`, acceptance,
  `gamma_env` and `gamma_flow_slots` at entry and `mem_bounds_ok`, every reachable state has an invariant
  (environment and flow slots) that holds, plus the bounds, load, store and switch facts of [C84];
  over-approximation (`cil-clight-bridge/rocq/CertifiedEvaFlowChecker.v:1117-1154`).
- [C87] `api_check_cfg_module_flow`: `check_cfg_module_flow_sound`: per entry, the parameter requirements, the
  return summary, slot preservation when claimed, and the flow fixpoint check with some list of summaries hold; a
  restatement (`cil-clight-bridge/rocq/CertifiedEvaFlowChecker.v:1258-1266`).
- [C88] `api_check_cfg_fixpoint_rel`: `check_cfg_fixpoint_rel_sound`: the shape of [C86] with `gamma_rel_state`
  (environment, flow slots, relational bundle and list state) as entry premise and invariant
  (`cil-clight-bridge/rocq/CertifiedEvaRelCheckerSound.v:1099-1134`,
  `cil-clight-bridge/rocq/CertifiedEvaRelCheckerSound.v:27-32`).
- [C89] `api_check_cfg_module_rel`: `check_cfg_module_rel_sound` and `api_check_cfg_module_rel_checks_each`: each
  entry passes `check_cfg_fixpoint_rel` with some list of summaries, and the summary checks are stated only for
  entries with `rcs_callable = true`; a restatement
  (`cil-clight-bridge/rocq/CertifiedEvaRelCheckerSound.v:1300-1314`,
  `cil-clight-bridge/rocq/CilClightBridgeApi.v:225-230`).
- [C90] `api_collect_addr_taken_stmt`: `api_collect_addr_taken_stmt_sound`: an id absent from the result does not
  satisfy `stmt_has_addrof_var`, a syntactic predicate defined by the same recursion as the collector; exact
  syntactic characterisation, no premise (`cil-clight-bridge/rocq/CilClightBridgeApi.v:237-239`,
  `cil-clight-bridge/rocq/CertifiedEvaLower.v:192-204`).
- [C91] `api_lower_clight_function`: `api_lower_clight_function_entry` (success gives entry pc 0 and the given
  entry environment), `lower_clight_function_pure` (every node's expressions are pure) and
  `lower_and_check_clight_safety`, whose premises include success, `check_cfg_fixpoint_rel` acceptance,
  `machdep_ok_lp64`, `check_composite_env` against the global environment's composites, `lc_pure_externs = nil`,
  `lc_verified_callees = nil`, `stmt_no_ptr_mem_store mem_vars (kf_body kf) = true` (a restriction on the
  program itself), the entry concretisations and a terminating Clight execution of `kf_body`; its
  conclusion places the end state among CFG-reachable states and gives load, store and switch facts at reachable
  states (`cil-clight-bridge/rocq/CilClightBridgeApi.v:244-246`,
  `cil-clight-bridge/rocq/CertifiedEvaLowerStmtSound.v:432-433`,
  `cil-clight-bridge/rocq/CertifiedEvaLowerStmtSound.v:1357-1367`,
  `cil-clight-bridge/rocq/CertifiedEvaLowerStmtSound.v:1314-1331`); the premise list is at
  `cil-clight-bridge/rocq/CertifiedEvaLowerStmtSound.v:1360-1366`.

## 5. Fidelity to upstream

- [C92] Upstream `typ` carries an attribute list (`tattr`) besides its node; the model keeps a volatile flag
  only, and the exporter reads only volatility from the attributes
  (`upstream:src/kernel/services/ast_data/cil_types.ml:295-301`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:66`).
- [C93] Upstream integer kinds include `IInt128` and `IUInt128`; `cil_ikind` stops at `CKULongLong` and the
  exporter fails on the two 128-bit kinds (`upstream:src/kernel/services/ast_data/cil_types.ml:96-97`,
  `cil-clight-bridge/rocq/CilBridgeTypes.v:103-115`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:62-63`).
- [C94] Upstream float kinds include `FLongDouble`; the model has 32- and 64-bit floats only and the exporter
  fails on long double (`upstream:src/kernel/services/ast_data/cil_types.ml:106-111`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:80`).
- [C95] Upstream `TArray` has an optional length expression and `TFun` a variadic flag; the model has a `Z` array
  length and no variadic flag, and the exporter fails on non-constant or absent lengths and on variadic function
  types (`upstream:src/kernel/services/ast_data/cil_types.ml:321-334`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:85-95`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:103-104`).
- [C96] Upstream `TNamed`, `TEnum` and `TBuiltin_va_list` have no model counterpart: the exporter unrolls
  typedefs, maps an enum type to the integer type of its kind, and fails on `va_list`
  (`upstream:src/kernel/services/ast_data/cil_types.ml:336`, `upstream:src/kernel/services/ast_data/cil_types.ml:354`,
  `upstream:src/kernel/services/ast_data/cil_types.ml:361`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:101-109`).
- [C97] Upstream separates integer addition, pointer-plus-integer and the three subtraction forms; the model has
  one add and one sub, and the exporter maps `PlusPI` to add and `MinusPI` and `MinusPP` to sub
  (`upstream:src/kernel/services/ast_data/cil_types.ml:46-50`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:122-123`).
- [C98] Upstream `LAnd` and `LOr`, which the upstream comment says are present only under
  `Kernel.LogicalOperators`, are exported as "and" and "or", which the glue parses as the bitwise `BAnd` and `BOr`
  (`upstream:src/kernel/services/ast_data/cil_types.ml:69-75`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:127`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:305`).
- [C99] Upstream distinguishes `Lval` from `StartOf`; the exporter emits both as the same lvalue term, and the
  glue drops a cast from an array type to a pointer to its element type
  (`upstream:src/kernel/services/ast_data/cil_types.ml:776`, `upstream:src/kernel/services/ast_data/cil_types.ml:809`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:200`, `cil-clight-bridge/fc_certc/cil_clight_validator.ml:350`).
- [C100] Upstream offsets include `Index`; the model has no index lvalue, and the exporter rewrites an index into
  a dereference of a pointer addition (`upstream:src/kernel/services/ast_data/cil_types.ml:908-920`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:156-168`).
- [C101] Upstream constants include `CChr` and `CEnum`, and expressions `SizeOfE` and `AlignOfE`; the exporter
  emits a char as an int constant of its code, an enum constant as its value expression, and `SizeOfE` and
  `AlignOfE` as `sizeof` and `alignof` of the operand's type
  (`upstream:src/kernel/services/ast_data/cil_types.ml:820-841`,
  `upstream:src/kernel/services/ast_data/cil_types.ml:782-791`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:196-199`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:216-221`).
- [C102] Upstream statements carry labels and include `Block` with locals, `UnspecifiedSequence`, `Throw`,
  `TryCatch`, `TryFinally` and `TryExcept`; the model has none of these: the exporter flattens blocks, maps
  exception statements to the GNU-extension marker, and maps an unspecified sequence to a hazard when it finds a
  conflict and to its statements in order otherwise (`upstream:src/kernel/services/ast_data/cil_types.ml:1113-1151`,
  `upstream:src/kernel/services/ast_data/cil_types.ml:1210-1263`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:398-405`).

- [C103] Upstream instructions include `Local_init`, `Skip` and `Code_annot`, which have no model instruction of
  their own: the exporter emits `Local_init` with an assignment initializer as assignments (one per scalar
  sub-initializer) and with a constructor initializer as a call, and drops `Skip` and `Code_annot` instructions;
  the model keeps a skip statement (`upstream:src/kernel/services/ast_data/cil_types.ml:1317`,
  `upstream:src/kernel/services/ast_data/cil_types.ml:1344-1346`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:242-247`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:274-278`, `cil-clight-bridge/rocq/CilBridgeTypes.v:403-404`).
- [C104] An upstream `Loop` is exported with a skip increment, and a `Goto` whose target is a return with a
  synthetic label is exported as that return; other gotos are exported as goto, which the validator rejects
  (`upstream:src/kernel/services/ast_data/cil_types.ml:1199-1208`,
  `cil-clight-bridge/fc_certc/export_cil_sexp.ml:354-359`, `cil-clight-bridge/fc_certc/export_cil_sexp.ml:396-397`).
- [C105] Upstream `Call` stores its result in any lvalue; the glue adds a fresh temporary and a following
  assignment when the result is not a temporary, and turns reads of volatile variables, dereferences and fields
  into volatile loads into fresh temporaries (`upstream:src/kernel/services/ast_data/cil_types.ml:1308`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:316-322`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:425-432`).
- [C106] Upstream distinguishes `long` from `long long`; `cil_ikind_to_btype` maps `long long` to `BTlong`, and
  `long` to `BTlong` when `md_sizeof_long` is 8 and to a 32-bit `BTint` otherwise, and `cil_sizeof_type` gives
  every `BTlong` the size `md_sizeof_longlong`, while `check_machdep` separately requires `md_sizeof_long` to
  equal the pointer size (`upstream:src/kernel/services/ast_data/cil_types.ml:83-97`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:152-168`, `cil-clight-bridge/rocq/MachdepLockstep.v:245`,
  `cil-clight-bridge/rocq/MachdepLockstep.v:206-208`).

## 6. Limits of what is proved

- [C107] Acceptance implies the syntactic correspondence of [C21] and, through the theorems, a forward simulation
  of terminating big-step executions; the audited `ValidatorSoundness` and `MultiTuLink` statements conclude
  `ClightBigstep.exec_stmt` facts about terminating runs, and a search of the Rocq files for `execinf`, `forever`,
  `program_behaves` and `Smallstep` found no match, so no statement covers diverging runs or program behaviours
  (`cil-clight-bridge/rocq/Extract.v:109-135`, `cil-clight-bridge/rocq/ValidatorSoundness.v:1115-1117`).
- [C108] The statements fix one function-entry relation `fe`, global environment `ge` and local environment `e`
  for both sides; none relates the CIL program's globals or functions to a Clight global environment or covers
  function calls between bodies (`cil-clight-bridge/rocq/ValidatorSoundness.v:1111-1117`,
  `cil-clight-bridge/rocq/ValidatorSoundness.v:1387-1394`).
- [C109] The function- and program-level statements require `no_hoisted_set` on the normalized bodies, which is
  `False` whenever a flattening pair accepted by [C26] or [C32] occurs where it recurses; for such functions those
  statements have an unsatisfiable premise (`cil-clight-bridge/rocq/ValidatorSoundness.v:1128`,
  `cil-clight-bridge/rocq/ValidatorSoundness.v:618-619`, `cil-clight-bridge/rocq/CilClightValidator.v:228-239`).
- [C110] `temp_env_rel nil` holds for any two environments (`temp_env_rel_nil`, a Lemma), so the function-level
  premise constrains nothing at entry (`cil-clight-bridge/rocq/ValidatorSoundness.v:32-38`).
- [C111] `c99_stmt_ub_free` is defined as the existence of a terminating execution of the embedded CIL statement;
  `full_stack_ub_freedom_handoff` and the multi-TU statements built on it conclude only that some terminating
  execution of the Clight body exists, with no trace, memory or result stated
  (`cil-clight-bridge/rocq/ValidatorSoundness.v:1380-1394`, `cil-clight-bridge/rocq/MultiTuLink.v:1141-1150`).
- [C112] The constructs that the embedding maps to `Econst_int 0`, `Sskip` or `Sgoto` ([C10]) have embedded
  meanings that are not their C meanings; the statements say something sound about them only because the
  validator rejects them (`cil-clight-bridge/rocq/ClightEmbedding.v:93-94`,
  `cil-clight-bridge/rocq/CilClightValidator.v:127-132`, `cil-clight-bridge/rocq/CilClightValidator.v:214-219`).
- [C113] Functions and globals are paired by position (`combine` in the program statement); before validating, the
  glue puts the Clight functions (matched by name), globals and composites (matched by id) in the CIL order and
  appends the unmatched Clight ones, replaces each matched Clight function's locals with
  `align_vars (cf_vars cf) vs`, and leaves CIL temporaries and `__retres` out of `cf_vars`
  (`cil-clight-bridge/rocq/ValidatorSoundness.v:1389`, `cil-clight-bridge/fc_certc/cil_clight_validator.ml:2639-2694`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:2653-2658`).
- [C114] The Clight side reaches the checker through the glue's parser of a Clight source text, and identifiers
  on both sides are `Z` values that the glue interns by name
  (`cil-clight-bridge/fc_certc/cil_clight_validator.ml:2605`, `cil-clight-bridge/fc_certc/cil_clight_validator.ml:54`).
- [C115] When the exported CIL contains a side-effect hazard, the glue's verdict is
  `api_validate_expr [] hz (KEConstInt ...)`, which [C16] rejects, in place of program validation
  (`cil-clight-bridge/fc_certc/cil_clight_validator.ml:466-468`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:2938-2941`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:2867-2870`).
- [C116] The glue builds every extern-spec entry with `es_audited = true` from its own catalogue, for names that
  no TU exports, so the Rocq check on `es_audited` holds by construction; `es_effect` is not checked ([C51])
  (`cil-clight-bridge/fc_certc/cil_clight_validator.ml:2855-2861`, `cil-clight-bridge/rocq/MultiTuIdExtern.v:284-285`).
- [C117] `nlist_tu_align`, the caller-supplied premise of the link statements, relates each CompCert
  `Clight.program` to one TU through `clight_prog_matches_tus`, which for an internal function definition requires
  only an exported function symbol with that id, and says nothing about the function body or about `tu_clight`
  (`cil-clight-bridge/rocq/MultiTuLink.v:463-483`, `cil-clight-bridge/rocq/MultiTuLink.v:1036-1048`).
- [C118] CertifiedEva statements concern `cfg_step`, which has no transition for alloc, call, return or
  return-void ([C40]), so a state at such a node has no successor unless another node shares its pc; the glue's
  CFG chains `CIAlloc` nodes for stack locals from the entry pc before the body, and emits `CICall` nodes for
  verified callees (`cil-clight-bridge/rocq/CertifiedEvaChecker.v:419-475`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:1931-1976`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:1167-1168`).
- [C119] `lower_and_check_clight_safety` covers the Rocq lowering with no callees and no pure externs, under which
  every call fails to lower (`cil-clight-bridge/rocq/CertifiedEvaLowerStmtSound.v:1361-1371`,
  `cil-clight-bridge/rocq/CertifiedEvaLower.v:768-786`); the glue now lowers `kfn_norm` (whose body is
  `api_norm_clight_body (kf_body kfn)`) via Rocq-extracted `api_lower_clight_function` and collects address-taken
  locals via `api_collect_addr_taken_stmt` with `putchar` in `pure_extern_ids` and `verified_callee_ids`, prepends
  OCaml `CIAlloc` prologue nodes via `build_prologue`, and passes the resulting CFG to `api_check_cfg_fixpoint_rel`
  (`cil-clight-bridge/fc_certc/cil_clight_validator.ml:1825-1855`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:1876-1928`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:1958`); `api_lower_clight_function` is also exercised by the
  OCaml smoke test in `stage.toml` (`cil-clight-bridge/rocq/stage.toml:438-446`) and its `.mli` signature is checked
  by the Python tests (`cil-clight-bridge/tests/test_cil_clight_bridge.py:171`).
- [C120] CertifiedEva analyses Clight-mirror expressions and CFGs only, and the glue's overall status is computed
  from program or multi-TU validation alone, with CertifiedEva results reported beside it
  (`cil-clight-bridge/rocq/CilClightBridgeApi.v:116-117`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:2896-2906`,
  `cil-clight-bridge/fc_certc/cil_clight_validator.ml:2947-2957`).
- [C121] Extraction realizes `positive`, `Z` and `N` as `Zarith_shim.z` and `nat` and `comparison` as OCaml
  `int`, inlines `Z` arithmetic as `Zarith_shim` functions (`Z.div` and `Z.modulo` as floor division and
  modulo), `Z.of_N` as the identity and `Z.to_pos` and `Z.to_N` as `max 1 x` and `max 0 x`
  (`cil-clight-bridge/rocq/Extract.v:549-569`, `cil-clight-bridge/rocq/Extract.v:586-587`,
  `cil-clight-bridge/rocq/Extract.v:608-610`); the `Print Assumptions` audit covers every `Theorem` of the Rocq
  files, not `Lemma`s, and admits four classical or real-number axioms and two CompCert parameters
  (`cil-clight-bridge/rocq/stage.toml:80-94`, `tools/verify/assumptions.py:93-132`).
