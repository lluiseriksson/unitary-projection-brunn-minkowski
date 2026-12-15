"""Strict AST (0, 0, 0) gate for verify/verify_zero_float.py."""

import ast
import sys
from pathlib import Path

FORBIDDEN_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy", "statistics", "random"}


def check_ast(path: str):
    tree = ast.parse(Path(path).read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    forbidden_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_MODULES:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_MODULES:
                forbidden_imports += 1
    print(f"AST({path}) = ({float_lits}, {float_calls}, {forbidden_imports})")
    assert (float_lits, float_calls, forbidden_imports) == (0, 0, 0), (
        f"AST gate failed: ({float_lits}, {float_calls}, {forbidden_imports})"
    )


if __name__ == "__main__":
    target = sys.argv[1] if len(sys.argv) > 1 else "verify/verify_zero_float.py"
    check_ast(target)
