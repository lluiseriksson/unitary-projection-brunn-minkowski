"""50-digit mpmath high-precision verification for:
Brunn-Minkowski and Aleksandrov-Fenchel Inequalities for Unitary Projection Valuations.
"""

import mpmath as mp

mp.mp.dps = 60


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, min(k, n - k) + 1):
        num *= n - i + 1
        den *= i
    return num // den


def run_hp_checks():
    print("=== 60-DIGIT MPMATH HIGH-PRECISION VERIFICATION ===")

    # 1. Universal complex-subspace polydisk violation ratio: 1/2 + pi/8
    rho_inf = mp.mpf(1) / 2 + mp.pi / 8
    print(f"rho_inf = 1/2 + pi/8 = {mp.nstr(rho_inf, 50)}")
    assert mp.mpf("0.89269908169872415480") < rho_inf < mp.mpf("0.89269908169872415481")
    for m in range(1, 7):
        r_m = rho_inf ** (mp.mpf(1) / (2 * m))
        assert r_m < 1
        print(f"  m={m} (k={2*m}): (1/2 + pi/8)^(1/{2*m}) = {mp.nstr(r_m, 15)}")

    # 2. Equal-angle degree-4 obstruction threshold t_*(n) and limit (sqrt(73)-1)/12
    t_lim = (mp.sqrt(73) - 1) / 12
    print(f"k=4 equal-angle limit (sqrt(73)-1)/12 = {mp.nstr(t_lim, 30)}")
    assert mp.mpf("0.6286669787764609") < t_lim < mp.mpf("0.6286669787764610")
    for n in [4, 5, 6, 8, 10]:
        # 12(n-1) t^2 + 2(n-2) t - 6n = 0
        t_star = (-(n - 2) + mp.sqrt((n - 2) ** 2 + 72 * n * (n - 1))) / (12 * (n - 1))
        val = 12 * (n - 1) * t_star**2 + 2 * (n - 2) * t_star - 6 * n
        assert abs(val) < mp.mpf("1e-55")
        assert t_lim < t_star < 1
        print(f"  n={n}: t_*(n) = {mp.nstr(t_star, 15)}")

    # 3. 50-digit Jacobi roots z_j^* = cos^2(theta_j^*) for Euclidean-balanced subspaces E*_{n,k}
    print("\nEuclidean-balanced Jacobi roots z_j^* = cos^2(theta_j^*) in (0, 1):")
    for n in range(2, 7):
        for k in range(2, n + 1):
            p = k // 2
            eps = k - 2 * p
            # Monic polynomial P_{n,k}(z) = sum_{j=0}^p (-1)^j [comb(k,2j)*comb(n,j)/comb(2n,2j)] z^{p-j}
            coeffs_desc = [
                ((-1) ** j) * mp.mpf(comb_int(k, 2 * j) * comb_int(n, j)) / mp.mpf(comb_int(2 * n, 2 * j))
                for j in range(p + 1)
            ]
            roots = mp.polyroots(coeffs_desc, maxsteps=200, extraprec=40)
            for rt in roots:
                assert abs(mp.im(rt)) < mp.mpf("1e-50")
                assert mp.mpf(0) < mp.re(rt) < mp.mpf(1)
            re_roots = sorted([mp.re(rt) for rt in roots])
            # Cross-check against mpmath.jacobi(p, n - k, eps - 1/2, 2*z - 1) == 0
            for z0 in re_roots:
                jval = mp.jacobi(p, n - k, mp.mpf(2 * eps - 1) / 2, 2 * z0 - 1)
                assert abs(jval) < mp.mpf("1e-50"), f"Jacobi residual {jval} at n={n}, k={k}"
            r_str = ", ".join(mp.nstr(r, 12) for r in re_roots)
            print(f"  n={n}, k={k} (p={p}): z* = [{r_str}]")

    # 4. 50-digit verification of Theorem E codim-2 strict Lorentzian signature on n=3 (5x5) and n=4 (7x7)
    def minor2_mp(B, r1, r2, c1, c2):
        return B[r1, c1] * B[r2, c2] - B[r1, c2] * B[r2, c1]

    def q_mu_mp(B, n_dim, c0, c1):
        # B is (2n-1) x (2n-1), basis [0, 1, 2, ..., 2n-2]
        A1 = 2 * c0 - c1
        A2 = c0
        A3 = 3 * c1 - 2 * c0
        t1 = mp.mpf(0)
        for i in range(1, n_dim):
            ii = 2 * i - 1
            ib = 2 * i
            t1 += minor2_mp(B, 0, ii, 0, ii) + minor2_mp(B, 0, ib, 0, ib)
        t2 = mp.mpf(0)
        for i in range(1, n_dim):
            ii = 2 * i - 1
            ib = 2 * i
            for j in range(i + 1, n_dim):
                jj = 2 * j - 1
                jb = 2 * j
                t2 += (
                    minor2_mp(B, ii, jj, ii, jj)
                    + minor2_mp(B, ib, jb, ib, jb)
                    + minor2_mp(B, ii, jb, ii, jb)
                    + minor2_mp(B, ib, jj, ib, jj)
                    - 2 * minor2_mp(B, ii, ib, jj, jb)
                )
        t3 = mp.mpf(0)
        for i in range(1, n_dim):
            ii = 2 * i - 1
            ib = 2 * i
            for j in range(1, n_dim):
                jj = 2 * j - 1
                jb = 2 * j
                t3 += minor2_mp(B, ii, ib, jj, jb)
        return A1 * t1 + A2 * t2 + A3 * t3

    # Verify strict hyperbolicity of P_mu(A) = det(A) * q_mu(A^{-1}) along random complex lines and SPD A for n=3 and n=4
    for n_dim in [3, 4]:
        N = 2 * n_dim - 1
        # Construct deterministic well-conditioned non-diagonal SPD matrix A
        A = mp.matrix(N, N)
        X = mp.matrix(N, N)
        for i in range(N):
            for j in range(N):
                A[i, j] = mp.mpf(N + 2) if i == j else mp.mpf(((i + 2 * j) % 5) - 2) / mp.mpf(7)
                X[i, j] = mp.mpf(((3 * i + j + 1) % 7) - 3) / mp.mpf(5)
        A = (A + A.T) / 2
        X = (X + X.T) / 2
        # Test at t = cos^2(theta) = 0 and t = (n+1)/(3n-1) - 1/100 (strictly inside hyperbolicity cone)
        for t_val in [mp.mpf(0), mp.mpf(n_dim + 1) / (3 * n_dim - 1) - mp.mpf("0.05")]:
            c0 = mp.mpf(2 * n_dim - 1) - t_val
            c1 = mp.mpf(2 * (n_dim - 1)) * (1 + t_val)
            # Check polynomial s -> P_mu(s*A + X) of degree N - 2 has ALL N - 2 roots strictly real!
            deg = N - 2
            # Interpolate via roots of unity or Chebyshev nodes on [-1, 1] shifted to s in {1, 2, ..., deg+1}
            # Use exact Vandermonde to recover polynomial coefficients in 60-digit precision!
            xs = [mp.mpf(j + 1) for j in range(deg + 1)]
            ys = []
            for s in xs:
                M = s * A + X
                ys.append(mp.det(M) * q_mu_mp(M**-1, n_dim, c0, c1))
            V = mp.matrix([[xs[i] ** j for j in range(deg + 1)] for i in range(deg + 1)])
            coeffs_asc = mp.lu_solve(V, mp.matrix(ys))
            coeffs_desc = [coeffs_asc[deg - j] for j in range(deg + 1)]
            rts = mp.polyroots(coeffs_desc, maxsteps=200, extraprec=40)
            for rt in rts:
                assert abs(mp.im(rt)) < mp.mpf("1e-45"), f"Non-real root {rt} at n={n_dim}, t={t_val}"
            # Also check strict Lorentzian condition: if P_mu(X', A, ..., A) == 0, then P_mu(X', X', A, ..., A) < 0!
            # Compute P(A + eps*X) = c_0 + c_1 eps + c_2 eps^2 + ... via scaling:
            # Here coeffs_asc[deg] is P(A), coeffs_asc[deg-1] is deg * P(X, A,...,A), etc.
            lam = coeffs_asc[deg - 1] / (deg * coeffs_asc[deg])
            X_orth = X - lam * A
            # Re-evaluate at s = 1, 2, ..., deg+1 for s*A + X_orth:
            ys2 = [mp.det(s * A + X_orth) * q_mu_mp((s * A + X_orth) ** -1, n_dim, c0, c1) for s in xs]
            c2_asc = mp.lu_solve(V, mp.matrix(ys2))
            assert abs(c2_asc[deg - 1]) < mp.mpf("1e-45")
            assert c2_asc[deg - 2] < mp.mpf("-1e-10"), f"Expected strictly negative 2nd variation, got {c2_asc[deg-2]}"
        print(f"  [PASS] n={n_dim} (k={2*n_dim-2}, {N}x{N} SPD): all {deg} roots strictly real to 1e-45 & strict Lorentzian < 0!")

    print("HP_ALL_PASS")


if __name__ == "__main__":
    run_hp_checks()
