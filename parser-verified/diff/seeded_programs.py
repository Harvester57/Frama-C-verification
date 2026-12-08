"""Generator of the seeded inputs of Parts C and D for Parser_core (see run_diff.sh).

Part C: ``prog_NN.c`` holds one ACSL assertion ``A`` over C99 + ACSL front-end
constructs in four families:
  - ``hex_escape`` (i % 5 == 0): ACSL hex/octal char escapes (``'\\x041'``,
    ``'\\x41'``, ``'\\101'``), exercising defect D8 (#338) on 3-digit hex escapes;
  - ``unary_plus_sizeof`` (i % 5 == 1): ``sizeof(+c)`` and ``sizeof(c)`` over
    narrow/int variables, exercising defect D11 (#341) on narrow unary ``+``;
  - ``rel_chain`` (i % 5 == 2): ACSL monotone chained relational assertions
    (``a < b <= c``, ``a <= b == c``, ``a > b >= c``);
  - ``c_expr`` (i % 5 in (3, 4)): C99 integer literals (dec/oct/hex) and
    precedence/associativity expressions (``+``, ``-``, ``*``, ``/``, ``%``,
    bitwise ``&``/``^``/``|``, shifts ``<<``/``>>``, ternary ``?:``).

Compiled with ``-DRUN``, each ``prog_NN.c`` evaluates the equivalent UB-free
C99 expression at run time (with a ``volatile`` zero so ASan+UBSan observe the
operations) and prints ``TRUTH 0|1`` then ``DONE``.  The same case is encoded
in ``partc_corpus.txt`` for ``partc_model.ml`` (extracted ``Parser_core_rocq``).

Part D: ``partd_cases.txt`` lists the structured inputs shared between the
in-process Frama-C kernel probe (``diff_probe_upstream.ml``) and the extracted
model side (``diff_probe_extracted.ml``), covering all 11 Parser_core defects
D1..D11 (#331..#341).
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

# Controlled 3-digit hex escapes: C99 evaluates '\x0XY' to 0xXY, while upstream
# logic_lexer chunks into 2-digit bytes: (0x0X << 8) + 0xY.
HEX_DEFECT_CASES: list[tuple[str, int, int]] = [
    ("041", 0x41, (0x04 << 8) + 0x1),
    ("042", 0x42, (0x04 << 8) + 0x2),
    ("04f", 0x4F, (0x04 << 8) + 0xF),
    ("050", 0x50, (0x05 << 8) + 0x0),
    ("061", 0x61, (0x06 << 8) + 0x1),
    ("062", 0x62, (0x06 << 8) + 0x2),
    ("07a", 0x7A, (0x07 << 8) + 0xA),
    ("030", 0x30, (0x03 << 8) + 0x0),
]

HEX_CLEAN_CASES: list[tuple[str, bool, int]] = [
    ("41", False, 0x41),
    ("5a", False, 0x5A),
    ("7a", False, 0x7A),
    ("101", True, 0o101),
    ("060", True, 0o060),
    ("141", True, 0o141),
]


def format_int_lit(rng: random.Random, v: int) -> str:
    """Format a non-negative integer as a dec, oct, or hex C99 literal."""
    assert v >= 0
    choice = rng.randint(0, 2)
    if choice == 1 and v > 0:
        return f"0{v:o}"
    if choice == 2:
        return f"0x{v:x}"
    return str(v)


def make_hex_escape_case(rng: random.Random, idx: int) -> dict[str, Any]:
    """Generate a Part C ACSL char-escape program (5 defect, 3 clean for count=40)."""
    offset = rng.randint(0, 15)
    slot = idx // 5
    if slot < 5:
        digits, c_val, up_val = HEX_DEFECT_CASES[slot % len(HEX_DEFECT_CASES)]
        rhs = up_val + offset
        lit = f"'\\x{digits}'"
        acsl = f"({lit} + {offset}) == {rhs}" if offset > 0 else f"{lit} == {rhs}"
        c_expr = f"((V + (int)(unsigned char){lit}) + (V + {offset})) == (V + {rhs})"
        corpus = f"HEX_ESC {digits} hex {offset} {rhs}"
        truth = (c_val + offset) == rhs
    else:
        digits, is_oct, c_val = HEX_CLEAN_CASES[(slot - 5) % len(HEX_CLEAN_CASES)]
        want_true = (slot % 2) == 1
        rhs = (c_val + offset) if want_true else (c_val + offset + 1)
        lit = f"'\\{digits}'" if is_oct else f"'\\x{digits}'"
        kind = "oct" if is_oct else "hex"
        acsl = f"({lit} + {offset}) == {rhs}" if offset > 0 else f"{lit} == {rhs}"
        c_expr = f"((V + (int)(unsigned char){lit}) + (V + {offset})) == (V + {rhs})"
        corpus = f"HEX_ESC {digits} {kind} {offset} {rhs}"
        truth = (c_val + offset) == rhs
    src = (
        "volatile int V = 0;\n"
        "void f(void)\n"
        "{\n"
        f"  /*@ assert A: {acsl}; */\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void)\n"
        "{\n"
        f"  int r = ({c_expr});\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        "  f();\n"
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "pattern": "hex_escape",
        "assertion": acsl,
        "expected_truth": truth,
        "c_src": src,
        "corpus_rhs": corpus,
    }


def make_unary_plus_case(rng: random.Random, idx: int) -> dict[str, Any]:
    """Generate a Part C sizeof(+c) program (5 defect, 3 clean for count=40)."""
    offset = rng.randint(0, 12)
    slot = idx // 5
    if slot < 5:
        c_decl, ik = rng.choice([("char", "char"), ("signed char", "char"), ("unsigned char", "uchar")])
        has_plus = True
        rhs = 1 + offset
        acsl = f"(sizeof(+c) + {offset}) == {rhs}" if offset > 0 else f"sizeof(+c) == {rhs}"
        c_expr = f"((V + (int)sizeof(+c)) + (V + {offset})) == (V + {rhs})"
        truth = (4 + offset) == rhs
    else:
        if slot == 5:
            c_decl, ik, has_plus, rhs = "char", "char", False, 1 + offset
            acsl = f"(sizeof(c) + {offset}) == {rhs}" if offset > 0 else f"sizeof(c) == {rhs}"
            c_expr = f"((V + (int)sizeof(c)) + (V + {offset})) == (V + {rhs})"
            truth = (1 + offset) == rhs
        elif slot == 6:
            c_decl, ik, has_plus, rhs = "int", "int", True, 4 + offset
            acsl = f"(sizeof(+c) + {offset}) == {rhs}" if offset > 0 else f"sizeof(+c) == {rhs}"
            c_expr = f"((V + (int)sizeof(+c)) + (V + {offset})) == (V + {rhs})"
            truth = (4 + offset) == rhs
        else:
            c_decl, ik, has_plus, rhs = "char", "char", True, 2 + offset
            acsl = f"(sizeof(+c) + {offset}) == {rhs}" if offset > 0 else f"sizeof(+c) == {rhs}"
            c_expr = f"((V + (int)sizeof(+c)) + (V + {offset})) == (V + {rhs})"
            truth = (4 + offset) == rhs
    corpus = f"UPLUS_SIZEOF {ik} {1 if has_plus else 0} {offset} {rhs}"
    src = (
        "volatile int V = 0;\n"
        "void f(void)\n"
        "{\n"
        f"  {c_decl} c = 0;\n"
        "  (void)c;\n"
        f"  /*@ assert A: {acsl}; */\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void)\n"
        "{\n"
        f"  {c_decl} c = 0;\n"
        "  (void)c;\n"
        f"  int r = ({c_expr});\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        "  f();\n"
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "pattern": "unary_plus_sizeof",
        "assertion": acsl,
        "expected_truth": truth,
        "c_src": src,
        "corpus_rhs": corpus,
    }


def eval_rel(op: str, a: int, b: int) -> bool:
    return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "==": a == b}[op]


def make_rel_chain_case(rng: random.Random, idx: int) -> dict[str, Any]:
    """Generate a Part C monotone chained relational ACSL assertion."""
    slot = idx // 5
    want_true = (slot % 2) == 0
    chains = [
        ["<", "<="],
        ["<=", "=="],
        ["<=", "<"],
        [">", ">="],
        [">=", "=="],
        ["<", "<=", "<"],
        ["==", "<="],
        [">", ">=", ">"],
    ]
    ops = chains[slot % len(chains)]
    ascending = any(o in ("<", "<=") for o in ops)
    descending = any(o in (">", ">=") for o in ops)
    vals: list[int] = [rng.randint(1, 20)]
    for op in ops:
        prev = vals[-1]
        if op == "<":
            vals.append(prev + rng.randint(1, 5))
        elif op == "<=":
            vals.append(prev + rng.randint(0, 4))
        elif op == ">":
            vals.append(prev - rng.randint(1, 5))
        elif op == ">=":
            vals.append(prev - rng.randint(0, 4))
        else:
            vals.append(prev)
    if not want_true:
        # Break one relation deterministically while staying monotone syntactically
        if ascending:
            vals[-1] = vals[0] - rng.randint(1, 5)
        elif descending:
            vals[-1] = vals[0] + rng.randint(1, 5)
        else:
            vals[-1] = vals[0] + 1
    truth = all(eval_rel(op, vals[k], vals[k + 1]) for k, op in enumerate(ops))
    parts = [str(vals[0])]
    for op, v in zip(ops, vals[1:], strict=True):
        parts.append(op)
        parts.append(str(v))
    acsl = " ".join(parts)
    c_terms = [f"((V + ({vals[k]})) {op} (V + ({vals[k + 1]})))" for k, op in enumerate(ops)]
    c_expr = " && ".join(c_terms)
    op_tag = {"<": "lt", "<=": "le", ">": "gt", ">=": "ge", "==": "eq"}
    corpus_toks = [str(vals[0])]
    for op, v in zip(ops, vals[1:], strict=True):
        corpus_toks.append(op_tag[op])
        corpus_toks.append(str(v))
    corpus = "REL_CHAIN " + " ".join(corpus_toks)
    src = (
        "volatile int V = 0;\n"
        "void f(void)\n"
        "{\n"
        f"  /*@ assert A: {acsl}; */\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void)\n"
        "{\n"
        f"  int r = ({c_expr});\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        "  f();\n"
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "pattern": "rel_chain",
        "assertion": acsl,
        "expected_truth": truth,
        "c_src": src,
        "corpus_rhs": corpus,
    }


def make_c_expr_case(rng: random.Random, idx: int) -> dict[str, Any]:
    """Generate a Part C C99 integer literal + precedence/associativity case."""
    want_true = (idx % 2) == 0
    template = idx % 8
    a = rng.randint(2, 19)
    b = rng.randint(2, 15)
    c = rng.randint(2, 9)
    d = rng.randint(1, 7)
    s1 = rng.randint(1, 3)
    s2 = rng.randint(1, 2)
    la = format_int_lit(rng, a)
    lb = format_int_lit(rng, b)
    lc = format_int_lit(rng, c)
    ld = format_int_lit(rng, d)

    # All expressions below are strictly UB-free in C99 (positive divisors,
    # non-negative bitwise/shift operands, small shift counts <= 3) and have
    # identical precedence in C99 and ACSL.
    if template == 0:
        # mul over add + sub left-assoc
        toks = [la, "+", lb, "*", lc, "-", ld]
        val = (a + (b * c)) - d
    elif template == 1:
        # div and mod left-assoc with positive operands
        big = a * 5 + 3
        lbig = format_int_lit(rng, big)
        toks = [lbig, "/", lb, "+", lbig, "%", lc]
        val = (big // b) + (big % c)
    elif template == 2:
        # add over shift: a + b << s1  == (a + b) << s1
        toks = [la, "+", lb, "<<", str(s1)]
        val = (a + b) << s1
    elif template == 3:
        # right shift left-assoc: (a * 16 + b) >> s1 >> s2
        big = a * 16 + b
        lbig = format_int_lit(rng, big)
        toks = [lbig, ">>", str(s1), ">>", str(s2)]
        val = (big >> s1) >> s2
    elif template == 4:
        # bitand over bitxor over bitor: a | b ^ c & d
        toks = [la, "|", lb, "^", lc, "&", ld]
        val = a | (b ^ (c & d))
    elif template == 5:
        # parenthesized mul + sub left-assoc
        toks = ["(", la, "+", lb, ")", "*", lc, "-", ld, "-", "1"]
        val = (((a + b) * c) - d) - 1
    elif template == 6:
        # ternary right-assoc with comparison conditions (valid in both C99 and ACSL)
        cond1 = rng.randint(0, 1)
        cond2 = rng.randint(0, 1)
        toks = ["(", str(cond1), "!=", "0", ")", "?", la, ":", "(", str(cond2), "!=", "0", ")", "?", lb, ":", lc]
        val = a if cond1 != 0 else (b if cond2 != 0 else c)
    else:
        # unary minus over mul + add
        toks = ["-", la, "*", lb, "+", lc, "*", ld]
        val = ((-a) * b) + (c * d)

    rhs = val if want_true else (val + rng.choice([1, 2, 3]))
    truth = val == rhs
    lhs_acsl = " ".join(toks)
    acsl = f"({lhs_acsl}) == {rhs}"

    # Build C99 runtime expression with volatile V wrapped around every literal
    c_toks = [f"(V + {t})" if t[0].isdigit() else t for t in toks]
    c_lhs = " ".join(c_toks)
    c_expr = f"({c_lhs}) == (V + ({rhs}))"

    corpus = f"C_EXPR {rhs} " + " ".join(toks)
    src = (
        "volatile int V = 0;\n"
        "void f(void)\n"
        "{\n"
        f"  /*@ assert A: {acsl}; */\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void)\n"
        "{\n"
        f"  int r = ({c_expr});\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        "  f();\n"
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "pattern": "c_expr",
        "assertion": acsl,
        "expected_truth": truth,
        "c_src": src,
        "corpus_rhs": corpus,
    }


def partd_cases(rng: random.Random) -> list[str]:
    """Generate the shared Part D probe inputs covering D1..D11."""
    lines: list[str] = []

    # D1 (#331): Clexer empty annotation comment vs normal annotation/comment
    lines += [
        "CLEX_COMMENT empty_swallow_x 1",
        "CLEX_COMMENT empty_swallow_y 1",
        "CLEX_COMMENT empty_swallow_z 1",
        "CLEX_COMMENT normal_annot_x 0",
        "CLEX_COMMENT normal_c_comment_x 0",
        "CLEX_COMMENT normal_annot_y 0",
    ]

    # D2 (#332): Clexer wide string UTF-8 decoding (ASCII vs 2/3-byte UTF-8)
    lines += [
        "CLEX_UTF8 ascii_e 101",
        "CLEX_UTF8 ascii_AB 65 66",
        "CLEX_UTF8 ascii_hello 104 105",
        "CLEX_UTF8 utf8_eacute 195 169",
        "CLEX_UTF8 utf8_alpha 206 177",
        "CLEX_UTF8 utf8_euro 226 130 172",
        "CLEX_UTF8 utf8_a_eacute 97 195 169",
    ]

    # D2 (#332): Clexer C hex escapes (\x valid, \x overflow, \X uppercase, 64-bit wrap)
    lines += [
        "CLEX_HEX clean_x41 x 41",
        "CLEX_HEX clean_x00 x 00",
        "CLEX_HEX clean_xff x ff",
        "CLEX_HEX clean_x041 x 041",
        "CLEX_HEX overflow_x1ff x 1ff",
        "CLEX_HEX upper_X41 X 41",
        "CLEX_HEX upper_X61 X 61",
        "CLEX_HEX wrap64_41 x 10000000000000041",
        "CLEX_HEX wrap64_00 x 10000000000000000",
    ]

    # D3 (#333): Cparser ISO C99 6.7.5.3p11 int (T) vs int (x)
    lines += [
        "CPARSER_PARAM typedef_T 1",
        "CPARSER_PARAM typedef_U 1",
        "CPARSER_PARAM ident_x 0",
        "CPARSER_PARAM ident_y 0",
    ]

    # D4 (#334): Cparser spec attachment on typedef vs function
    lines += [
        "CPARSER_SPEC fun_decl fun",
        "CPARSER_SPEC typedef_decl typedef",
        "CPARSER_SPEC only_typedef_decl only_typedef",
    ]

    # D5 (#335): Lexerhack push_context / add_type / add_identifier / pop_context
    lines += [
        "LEXERHACK none_inner_type none type",
        "LEXERHACK ident_inner_type ident type",
        "LEXERHACK type_inner_ident type ident",
        "LEXERHACK ident_inner_ident ident ident",
        "LEXERHACK none_inner_ident none ident",
        "LEXERHACK type_inner_type type type",
    ]

    # D6 (#336): Logic_preprocess //@ ... */ premature close injection
    lines += [
        "PP_ONELINE clean_assert assert_1",
        "PP_ONELINE clean_arith assert_2",
        "PP_ONELINE inject_close_x close_x",
        "PP_ONELINE inject_close_y close_y",
    ]

    # D7 (#337): Logic_preprocess _FC_UTF8_ sentinel collision & Char.chr crash
    lines += [
        "PP_SENTINEL clean_ascii clean",
        "PP_SENTINEL sentinel_65 collision",
        "PP_SENTINEL nonascii_digit crash",
    ]

    # D8 (#338): Logic_lexer hex, octal, and UCN escapes
    hex_cases: list[tuple[str, int, str]] = [
        ("narrow_41", 0, "41"),
        ("narrow_7a", 0, "7a"),
        ("narrow_ff", 0, "ff"),
        ("narrow_041", 0, "041"),
        ("narrow_010", 0, "010"),
        ("narrow_04f", 0, "04f"),
        ("wide_41", 1, "41"),
        ("wide_1234", 1, "1234"),
        ("wide_0041", 1, "0041"),
    ]
    # Add a few seeded 2-digit and 3-digit hex cases
    for k in range(6):
        v = rng.randint(0x20, 0x7E)
        hex_cases.append((f"rand2_{k}", 0, f"{v:02x}"))
        hex_cases.append((f"rand3_{k}", 0, f"0{v:02x}"))
    for tag, wide, digits in hex_cases:
        lines.append(f"LOGIC_HEX {tag} {wide} {digits}")

    for tag, digits in [
        ("oct_0", "0"),
        ("oct_77", "77"),
        ("oct_101", "101"),
        ("oct_377", "377"),
        ("oct_400", "400"),
        ("oct_500", "500"),
        ("oct_777", "777"),
    ]:
        lines.append(f"LOGIC_OCT {tag} {digits}")

    for tag, hex4 in [
        ("ucn_0041", "0041"),
        ("ucn_00e9", "00e9"),
        ("ucn_03b1", "03b1"),
        ("ucn_D800", "D800"),
        ("ucn_DFFF", "DFFF"),
    ]:
        lines.append(f"LOGIC_UCN {tag} {hex4}")

    # D9 (#339): Logic_lexer check/admit requires merge & state_stack leak
    lines += [
        "LOGIC_STREAM merge_clause_ok clause_ok",
        "LOGIC_STREAM merge_expr_minus expr_minus",
        "LOGIC_STREAM merge_admit_minus admit_minus",
        "LOGIC_STREAM stack_clean_ternary stack_clean",
        "LOGIC_STREAM stack_leak_check_qmark stack_leak",
    ]

    # D10 (#340): Logic_parser loop assigns/allocates drop
    lines += [
        "LOGIC_LOOP clean_assigns_only assigns_only",
        "LOGIC_LOOP clean_both_same_block same_block",
        "LOGIC_LOOP drop_assigns_by_alloc drop_assigns",
        "LOGIC_LOOP drop_alloc_by_assigns drop_alloc",
    ]

    # D11 (#341): Logic_parser unary '+' erasure & label quote '\3' corruption
    lines += [
        "LOGIC_UPLUS sizeof_c bare",
        "LOGIC_UPLUS sizeof_minus_c minus",
        "LOGIC_UPLUS sizeof_plus_c plus",
        "LOGIC_UPLUS sizeof_plus_plus_c plus_plus",
        "LOGIC_LABEL clean_ok ok",
        "LOGIC_LABEL clean_lbl lbl_1",
        "LOGIC_LABEL quote_its it's",
        "LOGIC_LABEL quote_ab a'b",
    ]

    return lines


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir")
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()
    out = Path(args.outdir)
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)

    meta: list[dict[str, Any]] = []
    corpus: list[str] = []
    for i in range(args.count):
        rem = i % 5
        if rem == 0:
            item = make_hex_escape_case(rng, i)
        elif rem == 1:
            item = make_unary_plus_case(rng, i)
        elif rem == 2:
            item = make_rel_chain_case(rng, i)
        else:
            item = make_c_expr_case(rng, i)
        name = f"prog_{i:02d}"
        (out / f"{name}.c").write_text(item["c_src"], encoding="utf-8", newline="\n")
        corpus.append(f"{name} {item['corpus_rhs']}")
        meta.append(
            {
                "name": name,
                "assertion": item["assertion"],
                "pattern": item["pattern"],
                "expected_truth": item["expected_truth"],
            }
        )

    (out / "partc_corpus.txt").write_text("\n".join(corpus) + "\n", encoding="utf-8", newline="\n")
    (out / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    (out / "partd_cases.txt").write_text("\n".join(partd_cases(rng)) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-C] generated {args.count} programs and the Part D case file (seed {args.seed})")


if __name__ == "__main__":
    main()
