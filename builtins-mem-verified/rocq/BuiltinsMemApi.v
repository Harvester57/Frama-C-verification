(** * BuiltinsMemApi: clean OCaml extraction facade for [BuiltinsMem_core].

    Exposes every verified memory, string, and dynamic-allocation builtin
    plus key auxiliary operations under flat [api_*] names, with a single
    source of truth [api_exported_ops] checked by [verify.sh] against the
    extracted interface [builtins_mem_core_rocq.mli]. *)

From Stdlib Require Import ZArith List Bool.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From ModelVerified Require Import ModelTypes.
From BuiltinsMemVerified Require Import BuiltinsMemTypes.
From BuiltinsMemVerified Require BuiltinsMemory BuiltinsString BuiltinsMalloc.

Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Memory builtins ([builtins_memory.ml])                         *)
(** ========================================================================= *)

Definition api_reduce_to_valid_loc (env : model_env) (dst : addr_bits)
  (size_bits : ival_in) (ak : access_kind) : addr_bits :=
  BuiltinsMemory.reduce_to_valid_loc env dst size_bits ak.

Definition api_char_location (loc : addr_bits) (min_size max_size : Z) : location :=
  BuiltinsMemory.char_location loc min_size max_size.

Definition api_compute_memcpy (env : model_env) (le : bool) (max_bit_size : Z)
  (src dst : addr_bits) (size_bits : ival_in) (st : model) : model * zone * zone :=
  BuiltinsMemory.compute_memcpy env le max_bit_size src dst size_bits st.

Definition api_builtin_memcpy (env : model_env) (le : bool) (max_bit_size : Z)
  (st : model) (dst src size : addr_bytes) : mem_builtin_res :=
  BuiltinsMemory.builtin_memcpy env le max_bit_size st dst src size.

Definition api_builtin_memmove (env : model_env) (le : bool) (max_bit_size : Z)
  (st : model) (dst src size : addr_bytes) : mem_builtin_res :=
  BuiltinsMemory.builtin_memmove env le max_bit_size st dst src size.

Definition api_memset_byte_val (c_val : addr_bytes) : v_or_uninit :=
  BuiltinsMemory.memset_byte_val c_val.

Definition api_compute_memset (env : model_env) (le : bool) (max_bit_size : Z)
  (dst : addr_bits) (byte_v : v_or_uninit) (size_bits : ival_in) (st : model)
  : model * zone * zone :=
  BuiltinsMemory.compute_memset env le max_bit_size dst byte_v size_bits st.

Definition api_builtin_memset (env : model_env) (le : bool) (max_bit_size : Z)
  (st : model) (dst c_val size : addr_bytes) : mem_builtin_res :=
  BuiltinsMemory.builtin_memset env le max_bit_size st dst c_val size.

Definition api_builtin_is_base_aligned (alignof : base_id -> Z)
  (ptr align_val : addr_bytes) : addr_bytes :=
  BuiltinsMemory.builtin_is_base_aligned alignof ptr align_val.

Definition api_builtin_offset (x : addr_bytes) : addr_bytes :=
  BuiltinsMemory.builtin_offset x.

Definition api_builtin_interval_split (lo_v hi_v : addr_bytes) (max_split : Z)
  : option (list addr_bytes) :=
  BuiltinsMemory.builtin_interval_split lo_v hi_v max_split.

Definition api_builtin_ungarble (x : addr_bytes) : addr_bytes :=
  BuiltinsMemory.builtin_ungarble x.

(** ========================================================================= *)
(** Section 2: String builtins ([builtins_string.ml])                         *)
(** ========================================================================= *)

Definition api_read_exact_char (offset from : ival_in) : ival_in * ival_in :=
  BuiltinsString.read_exact_char offset from.

Definition api_check_limit (kind : str_search_kind) (offset from : ival_in)
  (res : str_search_res) : str_search_res :=
  BuiltinsString.check_limit kind offset from res.

Definition api_return_length (kind : str_search_kind) (zero : bool)
  (basemap : list (base_id * str_search_res)) : addr_bytes :=
  BuiltinsString.return_length kind zero basemap.

Definition api_return_pointer (zero : bool)
  (basemap : list (base_id * str_search_res)) : addr_bytes :=
  BuiltinsString.return_pointer zero basemap.

Definition api_return_top (length : bool) (str : addr_bytes) : addr_bytes :=
  BuiltinsString.return_top length str.

Definition api_reduce_by_validity (env : model_env) (size : Z) (cval : addr_bytes)
  : addr_bits * bool :=
  BuiltinsString.reduce_by_validity env size cval.

Definition api_do_search (env : model_env) (le : bool) (search : ival_in)
  (stop_at_0 : bool) (char_bits : Z) (signed length : bool) (st : model)
  (str : addr_bytes) (chr lim : option addr_bytes) : str_builtin_res :=
  BuiltinsString.do_search env le search stop_at_0 char_bits signed length st str chr lim.

Definition api_builtin_strlen (env : model_env) (le char_signed : bool)
  (st : model) (str : addr_bytes) : str_builtin_res :=
  BuiltinsString.builtin_strlen env le char_signed st str.

Definition api_builtin_strnlen (env : model_env) (le char_signed : bool)
  (st : model) (str lim : addr_bytes) : str_builtin_res :=
  BuiltinsString.builtin_strnlen env le char_signed st str lim.

Definition api_builtin_memchr (env : model_env) (le char_signed : bool)
  (st : model) (str chr lim : addr_bytes) : str_builtin_res :=
  BuiltinsString.builtin_memchr env le char_signed st str chr lim.

Definition api_builtin_memchr_off (env : model_env) (le char_signed : bool)
  (st : model) (str chr lim : addr_bytes) : str_builtin_res :=
  BuiltinsString.builtin_memchr_off env le char_signed st str chr lim.

Definition api_builtin_rawmemchr (env : model_env) (le char_signed : bool)
  (st : model) (str chr : addr_bytes) : str_builtin_res :=
  BuiltinsString.builtin_rawmemchr env le char_signed st str chr.

Definition api_builtin_strchr (env : model_env) (le char_signed : bool)
  (st : model) (str chr : addr_bytes) : str_builtin_res :=
  BuiltinsString.builtin_strchr env le char_signed st str chr.

Definition api_builtin_wcslen (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str : addr_bytes)
  : str_builtin_res :=
  BuiltinsString.builtin_wcslen env le wchar_bits wchar_signed st str.

Definition api_builtin_wcschr (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str chr : addr_bytes)
  : str_builtin_res :=
  BuiltinsString.builtin_wcschr env le wchar_bits wchar_signed st str chr.

Definition api_builtin_wmemchr (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str chr lim : addr_bytes)
  : str_builtin_res :=
  BuiltinsString.builtin_wmemchr env le wchar_bits wchar_signed st str chr lim.

Definition api_builtin_wmemchr_off (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str chr lim : addr_bytes)
  : str_builtin_res :=
  BuiltinsString.builtin_wmemchr_off env le wchar_bits wchar_signed st str chr lim.

(** ========================================================================= *)
(** Section 3: Dynamic allocation builtins ([builtins_malloc.ml])             *)
(** ========================================================================= *)

Definition api_heap_model_env (he : heap_env) : model_env :=
  heap_model_env he.

Definition api_extract_size (max_byte_size : Z) (sizev_bytes : addr_bytes) : Z * Z :=
  BuiltinsMalloc.extract_size max_byte_size sizev_bytes.

Definition api_zero_to_max_bytes (max_byte_size : Z) : ival_in :=
  BuiltinsMalloc.zero_to_max_bytes max_byte_size.

Definition api_alloc_size_ok (max_byte_size : Z) (intended_size : addr_bytes)
  : freeable_truth :=
  BuiltinsMalloc.alloc_size_ok max_byte_size intended_size.

Definition api_make_escaping_model (st : model) : model :=
  BuiltinsMalloc.make_escaping_model st.

Definition api_freeable (he : heap_env) (arg : addr_bytes) : freeable_truth :=
  BuiltinsMalloc.freeable he arg.

Definition api_resolve_bases_to_free (he : heap_env) (arg : addr_bytes)
  : BuiltinsMalloc.resolved_free :=
  BuiltinsMalloc.resolve_bases_to_free he arg.

Definition api_free_bases (exact : bool) (bases : list base_id) (st : alloc_state)
  : alloc_state :=
  BuiltinsMalloc.free_bases exact bases st.

Definition api_builtin_malloc (mode : alloc_mode) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_malloc mode stack_id sizev st.

Definition api_builtin_vla_alloc (mode : alloc_mode) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_vla_alloc mode stack_id sizev st.

Definition api_builtin_alloca (mode : alloc_mode) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_alloca mode stack_id sizev st.

Definition api_builtin_calloc (mode : alloc_mode) (stack_id : Z)
  (nmemb sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_calloc mode stack_id nmemb sizev st.

Definition api_builtin_free (arg : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_free arg st.

Definition api_builtin_vla_free (arg : addr_bytes) (st : alloc_state)
  : alloc_builtin_res :=
  BuiltinsMalloc.builtin_vla_free arg st.

Definition api_builtin_free_automatic_bases (stack_id : Z) (st : alloc_state)
  : alloc_state :=
  BuiltinsMalloc.builtin_free_automatic_bases stack_id st.

Definition api_builtin_realloc (le : bool) (mode : alloc_mode) (stack_id : Z)
  (ptr sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_realloc le mode stack_id ptr sizev st.

Definition api_builtin_reallocarray (le : bool) (mode : alloc_mode) (stack_id : Z)
  (ptr nmemb sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  BuiltinsMalloc.builtin_reallocarray le mode stack_id ptr nmemb sizev st.

Definition api_check_if_base_is_leaked (b : base_id) (m : model) : bool :=
  BuiltinsMalloc.check_if_base_is_leaked b m.

Definition api_builtin_check_leak (st : alloc_state) : list base_id * alloc_state :=
  BuiltinsMalloc.builtin_check_leak st.

(** Single source of truth: 12 memory + 17 string + 19 malloc = 48 exported ops. *)
Definition api_exported_ops : Z := 48.
