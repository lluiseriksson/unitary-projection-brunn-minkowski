"""Comprehensive pytest suite with adversarial negative controls for:
Brunn-Minkowski and Aleksandrov-Fenchel Inequalities for Unitary Projection Valuations.
"""

from fractions import Fraction
import sys
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import check_ast  # noqa: E402


def test_ast_zero_float_gate():
    check_ast.check_ast(str(ROOT / "verify" / "verify_zero_float.py"))


def test_verify_zero_float_full():
    vzf.verify_all()


def test_adversarial_codim2_above_hyperbolicity_threshold_fails_eig2():
    """Negative control: strictly above cos^2(theta) = (n+1)/(3n-1), eig2 becomes strictly positive."""
    for n in range(3, 10):
        t_above = Fraction(n + 1, 3 * n - 1) + Fraction(1, 1000)
        assert t_above <= Fraction(1)
        c0 = Fraction(2 * n - 1) - t_above
        c1 = Fraction(2 * (n - 1)) * (1 + t_above)
        eig2 = 3 * c1 - 4 * c0
        assert eig2 > 0, f"Expected eig2 > 0 above threshold for n={n}"


def test_adversarial_codim2_above_descent_threshold_violates_deg2():
    """Negative control: above cos^2(theta) = (5n+2)/(9n-2), complex descent violates deg-2 H_{1,1} bound."""
    for n in range(2, 9):
        t_above = Fraction(5 * n + 2, 9 * n - 2) + Fraction(1, 1000)
        assert t_above <= Fraction(1)
        _, mc = vzf.ve_mu_coeffs(n, 2 * n - 2, [Fraction(1), t_above])
        assert mc[1] / mc[0] > Fraction(14, 9)


def test_adversarial_k2_above_aw_threshold_makes_lambda11_positive():
    """Negative control: at k=2, alpha > (n+1)/(2n) makes the H_{1,1} eigenvalue strictly positive."""
    for n in range(2, 10):
        alpha = Fraction(n + 1, 2 * n) + Fraction(1, 1000)
        assert alpha <= Fraction(1)
        lam11 = Fraction(2 * n * alpha - (n + 1), n - 1)
        assert lam11 > 0


def test_adversarial_polydisk_finite_t_crossover():
    """Negative control: at t=1 (equal polydisk radii), V_{C^2} does NOT fail BM, while at t=10 it DOES fail."""
    pi_lo, pi_hi = vzf.pi_interval(14)
    # t = 1: V(r+s)/(16 V(r)) = (9 + 4*pi)/16 > 1
    r_t1_lo = Fraction(9, 16) + Fraction(1, 4) * pi_lo
    assert r_t1_lo > Fraction(1)
    # t = 10: V(r+s)/(16 V(r)) = (801 + 220*pi)/1600 < 1
    r_t10_hi = Fraction(801, 1600) + Fraction(220, 1600) * pi_hi
    assert r_t10_hi < Fraction(1)


def test_adversarial_corrupted_jacobi_root_count():
    """Negative control: perturbing sigma_1^* away from the Jacobi formula breaks V_{E*} ~ mu_k."""
    M = vzf.tasaki_matrix(4, 4)
    sigs_bad = [Fraction(1), Fraction(6, 7) + Fraction(1, 100), Fraction(3, 35)]
    tau_out = [sum(M[i][j] * sigs_bad[j] for j in range(3)) for i in range(3)]
    assert any(tau_out[i] != 0 for i in range(1, 3))


def test_adversarial_complex_subspace_non_descent_degree_4_isotropic_passes():
    """Positive/negative contrast: for k=4, n=4, E = R^4 (s1=s2=0) passes complex descent while C^2 (s1=2, s2=1) fails."""
    _, mc_iso = vzf.ve_mu_coeffs(4, 4, [Fraction(1), Fraction(0), Fraction(0)])
    _, mc_cpx = vzf.ve_mu_coeffs(4, 4, [Fraction(1), Fraction(2), Fraction(1)])
    ub = Fraction(20, 13)
    assert mc_iso[2] / mc_iso[1] < ub
    assert mc_cpx[2] / mc_cpx[1] > ub
