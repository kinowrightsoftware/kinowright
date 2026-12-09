#!/usr/bin/env python3
"""Strip all comments and docstrings from a Python file."""
import argparse
import ast
import io
import re
import sys
import tokenize

CODING_RE = re.compile(r"#.*coding[:=]\s*[-\w.]+")


def remove_docstrings(source: str) -> str:
    tree = ast.parse(source)
    lines = source.splitlines(keepends=True)
    targets = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            body = node.body
            if (
                body
                and isinstance(body[0], ast.Expr)
                and isinstance(body[0].value, ast.Constant)
                and isinstance(body[0].value.value, str)
            ):
                # Need a `pass` if the docstring is the only statement in a block
                needs_pass = len(body) == 1 and not isinstance(node, ast.Module)
                targets.append((body[0], needs_pass))

    # Edit bottom-up so line numbers stay valid
    targets.sort(key=lambda t: t[0].lineno, reverse=True)
    for stmt, needs_pass in targets:
        start, end = stmt.lineno - 1, stmt.end_lineno - 1
        prefix = lines[start].encode()[: stmt.col_offset].decode()
        suffix = lines[end].encode()[stmt.end_col_offset:].decode()
        if prefix.strip() or suffix.strip():  # shares a line with other code; skip
            continue
        lines[start : end + 1] = [prefix + "pass" + suffix] if needs_pass else []

    return "".join(lines)


def remove_comments(source: str, keep_directives: bool = True) -> str:
    lines = source.splitlines(keepends=True)
    comments = [
        tok.start
        for tok in tokenize.generate_tokens(io.StringIO(source).readline)
        if tok.type == tokenize.COMMENT
    ]

    for row, col in sorted(comments, reverse=True):
        line = lines[row - 1]
        text = line[col:].rstrip("\r\n")
        if keep_directives and (
            (row == 1 and text.startswith("#!")) or (row <= 2 and CODING_RE.match(text))
        ):
            continue
        newline = line[len(line.rstrip("\r\n")):]
        code = line[:col].rstrip()
        lines[row - 1] = (code + newline) if code else None

    return "".join(l for l in lines if l is not None)


def strip_source(source: str, keep_directives: bool = True) -> str:
    return remove_comments(remove_docstrings(source), keep_directives)


def main():
    parser = argparse.ArgumentParser(description="Remove all comments and docstrings from a Python file.")
    parser.add_argument("input", help="Python file to process")
    parser.add_argument("-o", "--output", help="Write result to this file (default: stdout)")
    parser.add_argument("-i", "--in-place", action="store_true", help="Overwrite the input file")
    parser.add_argument("--strip-directives", action="store_true",
                        help="Also remove the shebang and encoding lines")
    args = parser.parse_args()

    with open(args.input, "r", encoding="utf-8") as f:
        source = f.read()

    try:
        result = strip_source(source, keep_directives=not args.strip_directives)
    except (SyntaxError, tokenize.TokenError) as e:
        sys.exit(f"Error: could not parse {args.input}: {e}")

    if args.in_place:
        target = args.input
    else:
        target = args.output

    if target:
        with open(target, "w", encoding="utf-8") as f:
            f.write(result)
    else:
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
