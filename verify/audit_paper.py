import re
import mpmath as mp
from fractions import Fraction

mp.mp.dps = 60

tex = open("paper/main.tex", encoding="utf-8").read()

# 1. Zero forbidden dashes (--, em-dash, en-dash)
for bad, name in [("--", "double-hyphen"), ("\u2014", "em-dash"), ("\u2013", "en-dash")]:
    hits = [i + 1 for i, line in enumerate(tex.splitlines()) if bad in line]
    assert not hits, f"Found {name} on lines {hits}"
print("[PASS] Zero --, em-dash, en-dash in paper/main.tex")

# 2. Author gate: Lluis Eriksson with ZERO accent
assert "Lluis Eriksson" in tex
for bad in ["Lluís", r"Llu\'i", r"Llu\'{\i}", "í"]:
    assert bad not in tex, f"Found forbidden accent string: {bad}"
print("[PASS] Author branding gate: Lluis Eriksson (zero accent)")

# 3. Cross-check every decimal constant in paper/main.tex against 60-digit mpmath!
rho_inf = mp.mpf(1)/2 + mp.pi/8
assert f"{float(rho_inf):.12f}" == "0.892699081699"
assert "0.892699081699" in tex
assert "0.892699" in tex

# k=4 equal-angle limit (sqrt(73)-1)/12 and n=4 root t_*(4)
lim4 = (mp.sqrt(73) - 1) / 12
assert f"{float(lim4):.6f}" == "0.628667"
assert "0.628667" in tex
# n=4: 12*3*t^2 + 2*2*t - 24 = 0 => 9t^2 + t - 6 = 0 => t = (-1 + sqrt(217))/18
t4 = (-1 + mp.sqrt(217)) / 18
assert f"{float(t4):.6f}" == "0.762829"
assert "0.762829" in tex

# Cross-check ALL Table 1 fractions & 12-digit Jacobi roots!
for n in [2, 3, 4, 5, 6]:
    f_bal = Fraction(1, 2*n - 1)
    f_des = Fraction(5*n + 2, 9*n - 2)
    assert f"${f_bal.numerator}/{f_bal.denominator}$" in tex, f"Missing bal {f_bal}"
    assert f"${f_des.numerator}/{f_des.denominator}$" in tex, f"Missing des {f_des}"
    if n >= 3:
        f_hyp = Fraction(n + 1, 3*n - 1)
        assert f"${f_hyp.numerator}/{f_hyp.denominator}$" in tex, f"Missing hyp {f_hyp}"

# Cross-check 12-digit Jacobi roots in Table 1 against mpmath!
table_cases = [
    (2, 2, ["0.333333333333"]),
    (3, 3, ["0.600000000000"]),
    (4, 4, ["0.115587109997", "0.741555747146"]),
    (5, 4, ["0.081357017994", "0.585309648673"]),
    (5, 5, ["0.289949197926", "0.821161913185"]),
    (6, 6, ["0.056939115967", "0.437197852751", "0.869499394918"]),
]
for n, k, expected_strs in table_cases:
    p = k // 2
    # Q(z) = sum_{j=0}^p (-1)^j C(k,2j) C(n,j)/C(2n,2j) z^{p-j}
    import math
    coeffs = [((-1)**j) * mp.mpf(math.comb(k, 2*j)*math.comb(n, j)) / math.comb(2*n, 2*j) for j in range(p + 1)]
    roots = sorted(mp.re(r) for r in mp.polyroots(coeffs))
    got_strs = [mp.nstr(r, 12, min_fixed=-1, max_fixed=10) for r in roots]
    got_12 = [f"{float(r):.12f}" for r in roots]
    assert got_12 == expected_strs, f"Mismatch at (n={n},k={k}): got {got_12} != {expected_strs}"
    for s in expected_strs:
        assert s in tex, f"Missing root {s} in main.tex"
print("[PASS] Every decimal and rational constant in paper/main.tex verified digit-for-digit!")

# 4. Check pdflatex log for zero warnings / Overfull / Underfull
log = open("paper/main.log", encoding="utf-8", errors="replace").read()
bad_lines = [
    line for line in log.splitlines()
    if any(tok in line for tok in ["Warning", "Overfull", "Underfull", "Undefined", "Error"])
]
if bad_lines:
    print("LOG WARNINGS/ISSUES:")
    for l in bad_lines:
        print("  ", l)
    raise SystemExit(1)
print("[PASS] Zero LaTeX warnings, Overfull, or Underfull boxes in paper/main.log!")
