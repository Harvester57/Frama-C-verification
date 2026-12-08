
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list



val mul : int -> int -> int

module Nat :
 sig
  val eqb : int -> int -> bool

  val leb : int -> int -> bool
 end

module Pos :
 sig
  type mask =
  | IsNul
  | IsPos of Zarith_shim.z
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : Zarith_shim.z -> mask

  val sub_mask : Zarith_shim.z -> Zarith_shim.z -> mask

  val sub_mask_carry : Zarith_shim.z -> Zarith_shim.z -> mask

  val iter : ('a1 -> 'a1) -> 'a1 -> Zarith_shim.z -> 'a1

  val compare_cont : int -> Zarith_shim.z -> Zarith_shim.z -> int

  val iter_op : ('a1 -> 'a1 -> 'a1) -> Zarith_shim.z -> 'a1 -> 'a1

  val to_nat : Zarith_shim.z -> int
 end

module Coq_Pos :
 sig
  val pred_N : Zarith_shim.z -> Zarith_shim.z

  val testbit : Zarith_shim.z -> Zarith_shim.z -> bool
 end

module N :
 sig
 end

module Coq_N :
 sig
  val testbit : Zarith_shim.z -> Zarith_shim.z -> bool
 end

module Z :
 sig
  val to_nat : Zarith_shim.z -> int
 end

val nth : int -> 'a1 list -> 'a1 -> 'a1

val rev : 'a1 list -> 'a1 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val max_uint : Zarith_shim.z -> Zarith_shim.z

val max_sint : Zarith_shim.z -> Zarith_shim.z

val to_uintw : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val to_sintw : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val cdiv : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val cmod : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val land0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val lor0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val lxor0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val lnot : Zarith_shim.z -> Zarith_shim.z

val lsl0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val lsr0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

type addr = { base : Zarith_shim.z; offset : Zarith_shim.z }

type malloc = Zarith_shim.z -> Zarith_shim.z

val separatedb : addr -> Zarith_shim.z -> addr -> Zarith_shim.z -> bool

val includedb : addr -> Zarith_shim.z -> addr -> Zarith_shim.z -> bool

val valid_rwb : malloc -> addr -> Zarith_shim.z -> bool

val decode_le : Zarith_shim.z list -> Zarith_shim.z

val encode_le : int -> Zarith_shim.z -> Zarith_shim.z list

type block = Zarith_shim.z -> Zarith_shim.z

val bset : block -> Zarith_shim.z -> Zarith_shim.z -> block

val to_seq_n : block -> Zarith_shim.z -> int -> Zarith_shim.z list

val to_seq : block -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z list

val bwrite_seq : block -> Zarith_shim.z -> Zarith_shim.z list -> block

type memory = Zarith_shim.z -> block

val mset : memory -> Zarith_shim.z -> block -> memory

val memcpy_upstream :
  memory -> addr -> memory -> addr -> Zarith_shim.z -> memory

val memcpy_fixed : memory -> addr -> memory -> addr -> Zarith_shim.z -> memory

val repeat_n : 'a1 list -> int -> 'a1 list

val vrepeat : 'a1 list -> Zarith_shim.z -> 'a1 list

val vnth : 'a1 -> 'a1 list -> Zarith_shim.z -> 'a1

type cell = int

type value =
| VPtr of cell
| VInt of Zarith_shim.z

type pexp =
| EAddr of cell
| ERead of cell
| EDeref of cell
| ERoundTrip of pexp
| EInt of Zarith_shim.z

type stmt =
| SAssign of cell * pexp
| SStore of cell * pexp
| SCopy of cell list * cell list

type state = cell -> value

val upd : state -> cell -> value -> state

val eval : state -> pexp -> value

val copy : state -> state -> cell list -> cell list -> state

val exec_stmt : state -> stmt -> state

val exec : state -> stmt list -> state

type node = int

type sol = { rg : (cell -> node); pt : (node -> node) }

val enode : sol -> pexp -> node option

val oeqb : node -> node option -> bool

val sat_copyb : sol -> cell list -> cell list -> bool

val sat_stmtb : sol -> stmt -> bool

val checkb : sol -> stmt list -> bool

type ufs = { uf_rep : (node -> node); uf_pt : (node -> node option);
             uf_next : node }

val uf_merge : ufs -> node -> node -> ufs

val uf_union : int -> ufs -> node -> node -> ufs

val uf_pointee : ufs -> node -> ufs * node

val uf_enode : int -> ufs -> pexp -> ufs * node option

val uf_stmt : int -> ufs -> stmt -> ufs

val uf_sol : ufs -> sol

val solve_raw : int -> int -> int -> stmt list -> ufs

val solve : int -> stmt list -> sol option

type rgraph = { parents : (int -> int list); depth : (int -> int) }

val incl_search : (int -> int -> bool) -> rgraph -> int -> int -> int -> bool

val prune_upstream : int -> int -> bool

val prune_fixed : int -> int -> bool

val included_upstream : rgraph -> int -> int -> bool

val included_fixed : rgraph -> int -> int -> bool

val separated_r :
  (rgraph -> int -> int -> bool) -> rgraph -> int -> int -> bool

val may_alias : sol -> cell -> cell -> bool

val st_zero : state

val sep_memval_upstream :
  addr -> Zarith_shim.z -> addr -> Zarith_shim.z -> bool

type rinput =
| RIntToPtr
| RField of Zarith_shim.z * Zarith_shim.z
| RIncompleteArray
| RPlain

val region_node_upstream : rinput -> int option

val region_node_fixed : rinput -> int option

type rstep =
| RS
| RI

type robj =
| OInt
| OArray of robj
| OPtr of robj

val obj_of_path_upstream : robj -> rstep list -> robj option

val obj_of_path_fixed : robj -> rstep list -> robj option

val bind_targets_upstream : int -> int list -> int list option

val bind_targets_fixed : int -> int list -> int list option

val api_to_uint : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_to_sint : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_cdiv : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_cmod : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_land : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_lor : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_lxor : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_lnot : Zarith_shim.z -> Zarith_shim.z

val api_lsl : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_lsr : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_bit_test : Zarith_shim.z -> Zarith_shim.z -> bool

val api_separated :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> bool

val api_included :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> bool

val api_sep_memval_upstream :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> bool

val api_valid_rw :
  (Zarith_shim.z * Zarith_shim.z) list -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> bool

val api_decode : Zarith_shim.z list -> Zarith_shim.z

val api_encode : int -> Zarith_shim.z -> Zarith_shim.z list

val api_decode_be : Zarith_shim.z list -> Zarith_shim.z

val mem_of_list :
  ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list -> memory

val api_memcpy_read :
  ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list ->
  ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_memcpy_read_upstream :
  ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list ->
  ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val api_vrepeat : Zarith_shim.z list -> Zarith_shim.z -> Zarith_shim.z list

val api_vnth : Zarith_shim.z list -> Zarith_shim.z -> Zarith_shim.z

val graph_of_list : (int * (int list * int)) list -> rgraph

val api_region_included : (int * (int list * int)) list -> int -> int -> bool

val api_region_included_upstream :
  (int * (int list * int)) list -> int -> int -> bool

val api_region_separated : (int * (int list * int)) list -> int -> int -> bool

val api_region_separated_upstream :
  (int * (int list * int)) list -> int -> int -> bool

val api_exec_target : stmt list -> cell -> cell option

val api_may_alias : int -> stmt list -> cell -> cell -> bool option

val drop_upstream : stmt list -> stmt list

val api_may_alias_upstream : int -> stmt list -> cell -> cell -> bool option

val api_check : int -> stmt list -> bool

val api_region_node : rinput -> int option

val api_region_node_upstream : rinput -> int option

val api_obj_path : robj -> rstep list -> robj option

val api_obj_path_upstream : robj -> rstep list -> robj option

val api_bind_targets : int -> int list -> int list option

val api_bind_targets_upstream : int -> int list -> int list option
