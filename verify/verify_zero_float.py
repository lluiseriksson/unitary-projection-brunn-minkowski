"""Exact rational (zero-float) verification for:
Brunn-Minkowski and Aleksandrov-Fenchel Inequalities for Unitary Projection Valuations.

Pure Python standard library (fractions.Fraction + exact integer arithmetic only).
Zero floating-point literals, zero float() conversions, zero math/numpy/scipy imports.
"""

from fractions import Fraction


def fact(n: int) -> int:
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def dfact(n: int) -> int:
    if n <= 0:
        return 1
    res = 1
    k = n
    while k > 1:
        res *= k
        k -= 2
    return res


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return fact(n) // (fact(k) * fact(n - k))


def arctan_rational_interval(num: int, den: int, terms: int):
    """Exact rational enclosure [lo, hi] for arctan(num/den) with 0 < num < den.
    Uses alternating series with rigorous remainder bound (|y| = num/den < 1).
    """
    assert 0 < num < den, "Require 0 < |y| < 1 for alternating series bound"
    y = Fraction(num, den)
    y2 = y * y
    s = Fraction(0)
    ypow = y
    for m in range(terms):
        term = ypow / (2 * m + 1)
        if m % 2 == 0:
            s += term
        else:
            s -= term
        ypow *= y2
    # Next omitted term has magnitude |ypow| / (2*terms + 1)
    # By alternating series theorem (since 0 < y < 1 and terms decrease monotonically to 0):
    rem = ypow / (2 * terms + 1)
    if terms % 2 == 0:
        # Next term is positive: s < arctan(y) < s + rem
        return (s, s + rem)
    else:
        # Next term is negative: s - rem < arctan(y) < s
        return (s - rem, s)


def pi_interval(terms: int = 16):
    """Rigorous exact rational interval for pi via Machin's formula:
    pi = 16 * arctan(1/5) - 4 * arctan(1/239).
    """
    a_lo, a_hi = arctan_rational_interval(1, 5, terms)
    b_lo, b_hi = arctan_rational_interval(1, 239, terms)
    return (16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo)


def tasaki_matrix(n: int, k: int):
    """Exact normalized Tasaki matrix M_{ij} = (T_k^n)_{ij} * (pi^n / (omega_k * omega_{2n-k}))
    from Bernig-Fu (Annals of Math. 173, 2011, Corollary 5.14).
    """
    kk = k if k <= n else 2 * n - k
    p = kk // 2
    M = [[Fraction(0) for _ in range(p + 1)] for _ in range(p + 1)]
    for i in range(p + 1):
        for j in range(p + 1):
            s = Fraction(0)
            for r in range(max(i, j), p + 1):
                num = (
                    fact(2 * n - 2 * r - kk)
                    * fact(n - r)
                    * fact(kk - 2 * i)
                    * fact(kk - 2 * j)
                    * dfact(2 * n - 2 * r + 1)
                    * dfact(2 * n - 4 * r + 1)
                    * dfact(2 * r - 2 * i - 1)
                    * dfact(2 * r - 2 * j - 1)
                )
                den = (
                    (8**r)
                    * comb(n, 2 * r)
                    * fact(kk - 2 * r)
                    * fact(2 * n - 4 * r)
                    * fact(2 * r - 2 * i)
                    * fact(2 * r - 2 * j)
                    * dfact(2 * n - 2 * r - 2 * i + 1)
                    * dfact(2 * n - 2 * r - 2 * j + 1)
                )
                s += Fraction(num, den)
            M[i][j] = s if (i + j) % 2 == 0 else -s
    return M


def mat_det(A):
    """Exact Fraction determinant via Bareiss / Gaussian elimination."""
    m = len(A)
    B = [[Fraction(A[i][j]) for j in range(m)] for i in range(m)]
    det = Fraction(1)
    for col in range(m):
        piv = None
        for r in range(col, m):
            if B[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            B[col], B[piv] = B[piv], B[col]
            det = -det
        pv = B[col][col]
        det *= pv
        for r in range(col + 1, m):
            factor = B[r][col] / pv
            for c in range(col, m):
                B[r][c] -= factor * B[col][c]
    return det


def mat_inv(A):
    """Exact Fraction matrix inverse via Gauss-Jordan elimination."""
    m = len(A)
    aug = [
        [Fraction(A[i][j]) for j in range(m)]
        + [Fraction(1 if i == j else 0) for j in range(m)]
        for i in range(m)
    ]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix"
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(2 * m):
            aug[col][c] /= pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for c in range(2 * m):
                    aug[r][c] -= factor * aug[col][c]
    return [row[m:] for row in aug]


def ve_mu_coeffs(n: int, k: int, sigmas):
    """Coefficients of mu_{k, q_off + r} (r = 0..p) in V_E (up to common positive scalar)."""
    kk = k if k <= n else 2 * n - k
    p = kk // 2
    M = tasaki_matrix(n, k)
    q_off = 0 if k <= n else k - n
    tau_c = [sum(M[i][j] * sigmas[j] for j in range(p + 1)) for i in range(p + 1)]
    mu_c = [Fraction(0) for _ in range(p + 1)]
    for i in range(p + 1):
        for r in range(i, p + 1):
            mu_c[r] += tau_c[i] * comb(r, i)
    return q_off, mu_c


def poly_eval(coeffs, x: Fraction) -> Fraction:
    """Evaluate polynomial sum coeffs[i] * x^i."""
    res = Fraction(0)
    xp = Fraction(1)
    for c in coeffs:
        res += c * xp
        xp *= x
    return res


def poly_trim(coeffs):
    c = list(coeffs)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def poly_deriv(coeffs):
    if len(coeffs) <= 1:
        return [Fraction(0)]
    return [coeffs[i] * i for i in range(1, len(coeffs))]


def poly_rem(a, b):
    """Exact Fraction polynomial remainder of a divided by b."""
    a = poly_trim(a)
    b = poly_trim(b)
    db = len(b) - 1
    assert not (db == 0 and b[0] == 0)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        da = len(a) - 1
        coeff = a[-1] / b[-1]
        shift = da - db
        for i in range(db + 1):
            a[shift + i] -= coeff * b[i]
        a = poly_trim(a)
    return a


def sturm_root_count(coeffs, a: Fraction, b: Fraction) -> int:
    """Count distinct real roots in (a, b] via exact rational Sturm sequence
    (assuming square-free and no root at a or b).
    """
    p0 = poly_trim(coeffs)
    p1 = poly_trim(poly_deriv(p0))
    seq = [p0, p1]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-x for x in r])
    # Verify square-free (last term is nonzero constant)
    assert len(seq[-1]) == 1 and seq[-1][0] != 0, "Polynomial not square-free"

    def sign_changes(x: Fraction) -> int:
        vals = [poly_eval(p, x) for p in seq]
        assert vals[0] != 0, "Root at endpoint"
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        cnt = 0
        for i in range(len(nz) - 1):
            if nz[i] * nz[i + 1] < 0:
                cnt += 1
        return cnt

    return sign_changes(a) - sign_changes(b)


def wedge_ext(f1, f2, dim: int):
    res = {}
    for m1, v1 in f1.items():
        if v1 == 0:
            continue
        for m2, v2 in f2.items():
            if v2 == 0 or (m1 & m2):
                continue
            inv = 0
            for j in range(dim):
                if (m2 >> j) & 1:
                    inv += bin(m1 >> (j + 1)).count("1")
            m = m1 | m2
            val = v1 * v2 if (inv % 2 == 0) else -(v1 * v2)
            res[m] = res.get(m, Fraction(0)) + val
    return res


def add_ext(f1, f2, scale: Fraction = Fraction(1)):
    res = dict(f1)
    for m, v in f2.items():
        res[m] = res.get(m, Fraction(0)) + scale * v
    return res


def minor2(B, r1: int, r2: int, c1: int, c2: int) -> Fraction:
    return B[r1][c1] * B[r2][c2] - B[r1][c2] * B[r2][c1]


def verify_all():
    print("=== ZERO-FLOAT EXACT RATIONAL VERIFIER (AST 0,0,0) ===")

    # 1. Verify Tasaki matrices positive definiteness and even-degree antidiagonal symmetry (n=2..8)
    tasaki_checked = 0
    for n in range(2, 9):
        for k in range(2, n + 1):
            M = tasaki_matrix(n, k)
            p = k // 2
            # Symmetry
            for i in range(p + 1):
                for j in range(p + 1):
                    assert M[i][j] == M[j][i]
            # Antidiagonal symmetry for even k
            if k % 2 == 0:
                for i in range(p + 1):
                    for j in range(p + 1):
                        assert M[i][j] == M[p - i][p - j]
            # Sylvester criterion for positive definiteness
            for sz in range(1, p + 2):
                sub = [[M[i][j] for j in range(sz)] for i in range(sz)]
                assert mat_det(sub) > 0
            tasaki_checked += 1
    print(f"[PASS] 1. Tasaki matrices SPD & symmetries verified for {tasaki_checked} pairs (2<=k<=n<=8)")

    # 2. Theorem A(i): V_{C^m} Wallis-binomial expansion across all 2<=n<=8, 1<=m<=n-1
    cm_checked = 0
    for n in range(2, 9):
        for m in range(1, n):
            k = 2 * m
            kk = k if k <= n else 2 * n - k
            p = kk // 2
            sig = [Fraction(comb(p, j)) for j in range(p + 1)]
            _, mc = ve_mu_coeffs(n, k, sig)
            for r in range(p + 1):
                got = mc[p - r] / mc[p]
                expected = Fraction(comb(2 * r, r), 4**r)
                assert got == expected, f"Mismatch at n={n}, m={m}, r={r}: {got} != {expected}"
            # Verify c_{2m, m} / c_{2m, m-1} == 2 strictly exceeds degree-2 descent bound on C^{n-m+1}
            d = n - m + 1
            ub = Fraction(2 * (3 * d + 1), 4 * d + 1)
            assert mc[p] / mc[p - 1] == Fraction(2)
            assert Fraction(2) > ub
            cm_checked += 1
    print(f"[PASS] 2. Theorem A(i) Wallis-binomial formula & descent failure verified for {cm_checked} (n,m) pairs")

    # 3. Theorem A(ii): V_{R^k} Inverse-Wallis expansion across all 2<=k<=n<=8
    rk_checked = 0
    for n in range(2, 9):
        for k in range(2, n + 1):
            p = k // 2
            sig = [Fraction(1)] + [Fraction(0)] * p
            _, mc = ve_mu_coeffs(n, k, sig)
            prod = Fraction(1)
            for q in range(p + 1):
                if q >= 1:
                    prod *= Fraction(2 * (n - k + q), 2 * (n - k + q) + 1)
                assert mc[q] / mc[0] == prod
            rk_checked += 1
    print(f"[PASS] 3. Theorem A(ii) Inverse-Wallis formula verified for {rk_checked} isotropic pairs (2<=k<=n<=8)")

    # 4. Theorem C(i): Rigorous Machin rational enclosure of pi and polydisk failure ratio 1/2 + pi/8 < 1
    pi_lo, pi_hi = pi_interval(16)
    assert Fraction(3141592653589793, 10**15) < pi_lo < pi_hi < Fraction(3141592653589794, 10**15)
    ratio_lo = Fraction(1, 2) + pi_lo / 8
    ratio_hi = Fraction(1, 2) + pi_hi / 8
    assert Fraction(892699, 10**6) < ratio_lo < ratio_hi < Fraction(892700, 10**6)
    assert ratio_hi < Fraction(1)
    # Explicit finite-t polydisk witness for n=3, m=2 (k=4): r=(10,1,0), s=(10,0,1)
    # V(r) = (pi^2/3)*100, V(r+s) = (pi^2/3)*801 + (pi^3/6)*440
    # Ratio V(r+s) / (16 * V(r)) = (801 + 220*pi) / 1600
    t_val = 10
    v_ratio_hi = Fraction(8 * t_val * t_val + 1, 16 * t_val * t_val) + Fraction(
        4 * t_val * t_val + 4 * t_val, 32 * t_val * t_val
    ) * pi_hi
    assert v_ratio_hi < Fraction(9326, 10000) < Fraction(1)
    # Exact n=2, m=1 (k=2) bidisk witness D_1, D_2: V(D_1+D_2)/(4*V(D_1)) = 1/2 + pi/8 < 1
    print(f"[PASS] 4. Theorem C(i) Machin pi enclosure & polydisk violation ratio < 0.892700 < 1 (t=10 witness < 0.9326 < 1)")

    # 5. Theorem A(iii) & C(ii) & C(iii): Codimension-2 and Degree-4 exact obstructions
    for n in range(2, 11):
        # Codim-2: k = 2n - 2, check at boundary t* = (5n+2)/(9n-2)
        t_crit = Fraction(5 * n + 2, 9 * n - 2)
        if n <= 8:
            _, mc_crit = ve_mu_coeffs(n, 2 * n - 2, [Fraction(1), t_crit])
            assert mc_crit[1] / mc_crit[0] == Fraction(14, 9)
        # Check strict ordering 1/(2n-1) < (n+1)/(3n-1) < (5n+2)/(9n-2) < 1 for n >= 3
        if n >= 3:
            t_bal = Fraction(1, 2 * n - 1)
            t_hyp = Fraction(n + 1, 3 * n - 1)
            assert Fraction(0) < t_bal < t_hyp < t_crit < Fraction(1)
    # Degree-4 general obstruction (n-2)*s1 + 12*(n-1)*s2 > 6*n for n=4..8
    for n in range(4, 9):
        m = n - 1
        ub = Fraction(2 * (3 * m + 1), 4 * m + 1)
        for s1_num, s2_num in [(2, 1), (1, 0), (3, 1), (5, 2)]:
            s1 = Fraction(s1_num, 2) if s1_num > 2 else Fraction(s1_num)
            s2 = Fraction(s2_num, 4) if s1_num > 2 else Fraction(s2_num)
            _, mc4 = ve_mu_coeffs(n, 4, [Fraction(1), s1, s2])
            lhs_sign = mc4[2] - ub * mc4[1]
            poly_val = (n - 2) * s1 + 12 * (n - 1) * s2 - 6 * n
            assert (lhs_sign > 0) == (poly_val > 0)
            assert (lhs_sign == 0) == (poly_val == 0)
    print("[PASS] 5. Theorem C(ii)-(iii) codim-2 and degree-4 exact Kähler-angle obstructions verified")

    # 6. Theorem D: Exact H_{p,q} second-variation spectrum across n=2..6, k=2..2n-1
    spec_checked = 0
    for n in range(2, 7):
        for k in range(2, 2 * n):
            for alpha in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
                def lam(p_deg, q_deg):
                    return (
                        Fraction(k - 1)
                        - alpha * (p_deg - q_deg) ** 2
                        - Fraction(k - 1 - alpha, 2 * n - 2)
                        * (4 * p_deg * q_deg + 2 * (n - 1) * (p_deg + q_deg))
                    )

                assert lam(1, 0) == 0
                assert lam(0, 1) == 0
                assert lam(1, 1) == Fraction(2 * n * alpha - (n + 1) * (k - 1), n - 1)
                if k >= 3:
                    for tot in range(2, 9):
                        for p_deg in range(tot + 1):
                            q_deg = tot - p_deg
                            assert lam(p_deg, q_deg) < 0
                            spec_checked += 1
    print(f"[PASS] 6. Theorem D H_{{p,q}} spectrum exact negativity verified across {spec_checked} modes (k>=3)")

    # 7. Theorem E: Exact rational exterior-algebra pullback identity p_mu(A) = det(A) * q_mu(A^{-1})
    #    on non-diagonal 5x5 rational SPD matrices (n=3, k=4) AND exact eigenvalue check!
    test_mats = [
        [
            [Fraction(5), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(0)],
            [Fraction(1), Fraction(4), Fraction(1, 3), Fraction(-1), Fraction(1, 2)],
            [Fraction(-1), Fraction(1, 3), Fraction(6), Fraction(1, 4), Fraction(-1, 2)],
            [Fraction(1, 2), Fraction(-1), Fraction(1, 4), Fraction(5), Fraction(1)],
            [Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(1), Fraction(4)],
        ],
        [
            [Fraction(7), Fraction(-1, 2), Fraction(1), Fraction(0), Fraction(1, 3)],
            [Fraction(-1, 2), Fraction(5), Fraction(1), Fraction(1, 2), Fraction(-1, 3)],
            [Fraction(1), Fraction(1), Fraction(4), Fraction(-1, 2), Fraction(1, 4)],
            [Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(6), Fraction(-1)],
            [Fraction(1, 3), Fraction(-1, 3), Fraction(1, 4), Fraction(-1), Fraction(5)],
        ],
    ]
    for A in test_mats:
        # Check SPD by Sylvester
        for sz in range(1, 6):
            assert mat_det([[A[i][j] for j in range(sz)] for i in range(sz)]) > 0
        detA = mat_det(A)
        B = mat_inv(A)
        # Exterior pullback in 5 vars:
        e = [{1 << i: Fraction(1)} for i in range(5)]
        L = [{1 << j: A[i][j] for j in range(5)} for i in range(5)]
        beta = L[0]
        gamma = e[0]
        th0 = add_ext(wedge_ext(e[1], e[2], 5), wedge_ext(e[3], e[4], 5))
        th1 = add_ext(
            add_ext(wedge_ext(L[1], e[2], 5), wedge_ext(L[2], e[1], 5), Fraction(-1)),
            add_ext(wedge_ext(L[3], e[4], 5), wedge_ext(L[4], e[3], 5), Fraction(-1)),
        )
        th2 = add_ext(wedge_ext(L[1], L[2], 5), wedge_ext(L[3], L[4], 5))
        f_B31 = wedge_ext(wedge_ext(beta, th0, 5), th2, 5).get(31, Fraction(0))
        f_B30 = wedge_ext(wedge_ext(beta, th1, 5), th1, 5).get(31, Fraction(0)) / 6
        f_G31 = wedge_ext(wedge_ext(gamma, th1, 5), th2, 5).get(31, Fraction(0)) / 2

        g_B31 = detA * (
            minor2(B, 1, 2, 1, 2)
            + minor2(B, 3, 4, 3, 4)
            + minor2(B, 1, 2, 3, 4)
            + minor2(B, 3, 4, 1, 2)
        )
        g_B30 = detA * (
            minor2(B, 1, 3, 1, 3)
            + minor2(B, 2, 4, 2, 4)
            + minor2(B, 1, 4, 1, 4)
            + minor2(B, 2, 3, 2, 3)
            - 2 * minor2(B, 1, 2, 3, 4)
        ) / 3
        g_G31 = detA * (
            minor2(B, 0, 1, 0, 1)
            + minor2(B, 0, 2, 0, 2)
            + minor2(B, 0, 3, 0, 3)
            + minor2(B, 0, 4, 0, 4)
        ) / 2
        assert f_B31 == g_B31
        assert f_B30 == g_B30
        assert f_G31 == g_G31
    # Also verify exact non-diagonal 7x7 exterior pullback at n=4 (k=6) against unitary (b0, v, H, S) formula!
    A7 = [
        [Fraction(8), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(0), Fraction(-1, 2), Fraction(1, 3)],
        [Fraction(1), Fraction(6), Fraction(1, 2), Fraction(-1), Fraction(1, 3), Fraction(0), Fraction(-1, 2)],
        [Fraction(-1), Fraction(1, 2), Fraction(7), Fraction(1, 4), Fraction(-1, 2), Fraction(1, 3), Fraction(0)],
        [Fraction(1, 2), Fraction(-1), Fraction(1, 4), Fraction(5), Fraction(1), Fraction(-1, 3), Fraction(1, 2)],
        [Fraction(0), Fraction(1, 3), Fraction(-1, 2), Fraction(1), Fraction(6), Fraction(1, 2), Fraction(-1, 4)],
        [Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(-1, 3), Fraction(1, 2), Fraction(7), Fraction(1)],
        [Fraction(1, 3), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(-1, 4), Fraction(1), Fraction(5)],
    ]
    for sz in range(1, 8):
        assert mat_det([[A7[i][j] for j in range(sz)] for i in range(sz)]) > 0
    detA7 = mat_det(A7)
    B7 = mat_inv(A7)
    e7 = [{1 << i: Fraction(1)} for i in range(7)]
    L7 = [{1 << j: A7[i][j] for j in range(7)} for i in range(7)]
    th0_7, th1_7, th2_7 = {}, {}, {}
    for m in range(3):
        x, y = 1 + 2 * m, 2 + 2 * m
        th0_7 = add_ext(th0_7, wedge_ext(e7[x], e7[y], 7))
        th1_7 = add_ext(th1_7, add_ext(wedge_ext(L7[x], e7[y], 7), wedge_ext(L7[y], e7[x], 7), Fraction(-1)))
        th2_7 = add_ext(th2_7, wedge_ext(L7[x], L7[y], 7))
    th2_7_sq = wedge_ext(th2_7, th2_7, 7)
    th1_7_sq = wedge_ext(th1_7, th1_7, 7)
    W_G7 = wedge_ext(wedge_ext(e7[0], th1_7, 7), th2_7_sq, 7).get(127, Fraction(0))
    W_B07 = wedge_ext(wedge_ext(L7[0], th1_7_sq, 7), th2_7, 7).get(127, Fraction(0))
    W_B17 = wedge_ext(wedge_ext(L7[0], th0_7, 7), th2_7_sq, 7).get(127, Fraction(0))
    b0_7 = B7[0][0]
    v_sq7 = sum(B7[0][j] ** 2 for j in range(1, 7))
    trH7 = sum((B7[1 + 2 * i][1 + 2 * i] + B7[2 + 2 * i][2 + 2 * i]) / 2 for i in range(3))
    trH2_7 = Fraction(0)
    normS2_7 = Fraction(0)
    for i in range(3):
        xi, yi = 1 + 2 * i, 2 + 2 * i
        for j in range(3):
            xj, yj = 1 + 2 * j, 2 + 2 * j
            h_re = (B7[xi][xj] + B7[yi][yj]) / 2
            h_im = (B7[yi][xj] - B7[xi][yj]) / 2
            s_re = (B7[xi][xj] - B7[yi][yj]) / 2
            s_im = (B7[xi][yj] + B7[yi][xj]) / 2
            trH2_7 += h_re * h_re + h_im * h_im
            normS2_7 += s_re * s_re + s_im * s_im
    assert W_G7 == 2 * detA7 * (2 * b0_7 * trH7 - v_sq7)
    assert W_B07 == 4 * detA7 * (trH7 * trH7 - trH2_7)
    assert W_B17 == 2 * detA7 * (trH2_7 - normS2_7)
    # Check exact eigenvalues of Hess(q_mu) and C2(I, X) strict negativity for n=3..12 on V_E at t in {0, 1/(2n-1), (n+1)/(3n-1)}
    for n in range(3, 13):
        for t_val, expect_strict in [
            (Fraction(0), True),
            (Fraction(1, 2 * n - 1), True),
            (Fraction(n + 1, 3 * n - 1), False),
        ]:
            c0 = Fraction(2 * n - 1) - t_val
            c1 = Fraction(2 * (n - 1)) * (1 + t_val)
            A1 = 2 * c0 - c1
            A2 = c0
            A3 = 3 * c1 - 2 * c0
            assert A1 == 2 * n * (1 - t_val) and A1 > 0
            assert A3 > 0
            eig1 = 2 * c0 - 3 * c1
            eig2 = 3 * c1 - 4 * c0
            eig3 = -(2 * (n - 1) * c0 + c1)
            assert eig1 < 0
            assert eig3 == -4 * n * (n - 1) and eig3 < 0
            if expect_strict:
                assert eig2 < 0
            else:
                assert eig2 == 0
            # Lineality margin 2*A2 + A3 - A1 = 2*(2*c1 - c0) > 0
            assert 2 * A2 + A3 - A1 == 2 * (2 * c1 - c0) and (2 * c1 - c0) > 0
            # Exact C2(I, X) block coefficients strictly negative (including endpoint t = (n+1)/(3n-1)!)
            assert -(n - 2) * (2 * (n - 3) * c0 + 3 * c1) < 0
            assert -(2 * (n - 3) * (n - 1) * c0 + (n - 3) * c1 + (8 * c0 - 5 * c1)) < 0
            assert -(n - 2) * (2 * (n - 2) * c0 + c1) < 0
            assert -(n - 2) * (n - 1) * (2 * n - 3) * (2 * (n - 1) * c0 + c1) < 0
    print("[PASS] 7. Theorem E exact non-diagonal 5x5 & 7x7 pullback identities det(A)*q(A^-1), eigenvalues & C2(I,X) verified")

    # 8. Theorem F: Jacobi polynomial identity & exact Sturm root count in (0, 1) for all 2<=k<=n<=8
    jacobi_checked = 0
    for n in range(2, 9):
        for k in range(2, n + 1):
            p = k // 2
            M = tasaki_matrix(n, k)
            Minv = mat_inv(M)
            sigs_inv = [Minv[j][0] / Minv[0][0] for j in range(p + 1)]
            sigs_formula = [
                Fraction(comb(k, 2 * j) * comb(n, j), comb(2 * n, 2 * j))
                for j in range(p + 1)
            ]
            assert sigs_inv == sigs_formula
            # Check M * sigs_formula has ONLY entry 0 nonzero (i.e. V_{E*} proportional to mu_k = tau_{k,0})!
            tau_out = [sum(M[i][j] * sigs_formula[j] for j in range(p + 1)) for i in range(p + 1)]
            assert tau_out[0] > 0
            for i in range(1, p + 1):
                assert tau_out[i] == 0
            # Build polynomial P(z) = sum_{j=0}^p (-1)^j sigs[j] z^{p-j} in ascending powers
            poly_asc = [Fraction(0)] * (p + 1)
            for j in range(p + 1):
                poly_asc[p - j] = sigs_formula[j] if j % 2 == 0 else -sigs_formula[j]
            # Verify via exact rational Sturm sequence that ALL p roots are simple and lie strictly in (0, 1)!
            n_roots = sturm_root_count(poly_asc, Fraction(0), Fraction(1))
            assert n_roots == p, f"Expected {p} roots in (0,1), got {n_roots} for n={n}, k={k}"
            jacobi_checked += 1
    print(f"[PASS] 8. Theorem F Jacobi polynomial identity & Sturm root-isolation verified for {jacobi_checked} (n,k) pairs")

    print("ALL ZERO-FLOAT EXACT RATIONAL CHECKS PASSED!")


if __name__ == "__main__":
    verify_all()
