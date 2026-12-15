/-
  UnitaryBM.lean — Pure Init-only Lean 4.36.0 formalization of the exact algebraic
  identities, phase-transition thresholds, spectral inequalities, and codimension-2
  hyperbolicity bounds for unitary projection valuations V_E in C^n.

  Author: Lluis Eriksson
  Dependencies: Lean 4 Init only (zero Mathlib, zero sorry, zero admit, zero native_decide).
-/

namespace UnitaryBM

/-! ### Section 1: Universal Complex-Subspace Descent & Polydisk Violation (Theorem C(i)) -/

/-- For every d = n - m + 1 >= 2, the complex-subspace ratio c_{2m,m}/c_{2m,m-1} = 2
    strictly exceeds the degree-2 H_{1,1} concavity upper bound 2*(3*d+1)/(4*d+1). -/
theorem complex_subspace_descent_strict_failure (n m : Int) (_h1 : 1 ≤ m) (h2 : m < n) :
    let d := n - m + 1
    2 * (4 * d + 1) > 2 * (3 * d + 1) := by
  dsimp only
  omega

/-- Cleared-denominator universal polydisk violation: for any rational upper bound
    p / q > pi with p < 4 * q (in particular 22/7), 1/2 + (p / q)/8 < 1. -/
theorem polydisk_asymptotic_violation (p q : Int) (_hq : 0 < q) (hpi : p < 4 * q) :
    4 * q + p < 8 * q := by
  omega

/-- Concrete rational pi upper bound 22/7 implies 1/2 + (22/7)/8 = 50/56 < 1. -/
theorem polydisk_violation_archimedes : 4 * 7 + 22 < 8 * 7 := by
  omega

/-- Finite-t polydisk counterexample for n = 3, m = 2 (k = 4):
    For every integer t >= 4 and pi < 22/7, V_{C^2}(K_t + L_t) < 16 * V_{C^2}(K_t).
    In cleared denominators: 7 * (8*t^2 + 1) + 11 * (4*t^2 + 4*t) < 7 * 16 * t^2. -/
theorem polydisk_finite_t_n3_m2 (t : Int) (ht : 4 ≤ t) :
    7 * (8 * t * t + 1) + 11 * (4 * t * t + 4 * t) < 7 * 16 * t * t := by
  have hmul1 : (t - 4) * (12 * t + 4) = 12 * (t * t) - 44 * t - 16 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have e : t * (12 * t) = 12 * (t * t) := by rw [Int.mul_left_comm]
    rw [e]
    omega
  have e1 : 8 * t * t = 8 * (t * t) := Int.mul_assoc 8 t t
  have e2 : 4 * t * t = 4 * (t * t) := Int.mul_assoc 4 t t
  have e3 : 7 * 16 * t * t = 112 * (t * t) := Int.mul_assoc (7 * 16) t t
  have hpos1 : 0 ≤ t - 4 := by omega
  have hpos2 : 0 ≤ 12 * t + 4 := by omega
  have hprod : 0 ≤ (t - 4) * (12 * t + 4) := Int.mul_nonneg hpos1 hpos2
  rw [e1, e2, e3]
  omega

/-! ### Section 2: Codimension-2 Exact Threshold Ordering & Descent Equivalence (Theorems C(ii), E) -/

/-- Exact strict ordering of the three codimension-2 critical Kähler thresholds for all n >= 3:
    0 < 1/(2n-1) < (n+1)/(3n-1) < (5n+2)/(9n-2) < 1. -/
theorem codim2_balanced_lt_hyperbolic (n : Int) (hn : 3 ≤ n) :
    1 * (3 * n - 1) < (n + 1) * (2 * n - 1) := by
  have h : (n + 1) * (2 * n - 1) - (3 * n - 1) = 2 * n * (n - 1) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have h1 : n * (2 * n) = 2 * n * n := by rw [← Int.mul_assoc, Int.mul_comm n 2]
    have h2 : 2 * n * (n - 1) = 2 * n * n - 2 * n := by rw [Int.mul_sub, Int.mul_one]
    rw [h1, h2]
    omega
  have hpos : 0 < 2 * n * (n - 1) := Int.mul_pos (by omega) (by omega)
  omega

theorem codim2_hyperbolic_lt_descent (n : Int) (hn : 3 ≤ n) :
    (n + 1) * (9 * n - 2) < (5 * n + 2) * (3 * n - 1) := by
  have h : (5 * n + 2) * (3 * n - 1) - (n + 1) * (9 * n - 2) = 6 * n * n - 6 * n := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have h1 : 5 * n * (3 * n) = 15 * (n * n) := by
      calc 5 * n * (3 * n) = 5 * (n * (3 * n)) := Int.mul_assoc 5 n (3 * n)
        _ = 5 * (3 * (n * n)) := by rw [Int.mul_left_comm n 3 n]
        _ = (5 * 3) * (n * n) := (Int.mul_assoc 5 3 (n * n)).symm
        _ = 15 * (n * n) := rfl
    have h2 : n * (9 * n) = 9 * (n * n) := by rw [← Int.mul_assoc, Int.mul_comm n 9, Int.mul_assoc]
    have h3 : 6 * n * n = 6 * (n * n) := Int.mul_assoc 6 n n
    rw [h1, h2, h3]
    omega
  have hfac : 6 * n * n - 6 * n = 6 * n * (n - 1) := by
    rw [Int.mul_sub, Int.mul_one]
  have hpos : 0 < 6 * n * (n - 1) := Int.mul_pos (by omega) (by omega)
  omega

theorem codim2_descent_lt_one (n : Int) (hn : 2 ≤ n) :
    5 * n + 2 < 9 * n - 2 := by
  omega

/-- At n = 2, the codimension-2 descent threshold (5n+2)/(9n-2) coincides with
    Abardia-Wannerer's exact k = 2 threshold (n+1)/(2n) = 3/4. -/
theorem codim2_n2_coincides_aw :
    (5 * 2 + 2) * (2 * 2) = (2 + 1) * (9 * 2 - 2) := by
  omega

/-- Exact equivalence for codimension-2 complex cylinder descent failure on C^2:
    c_{2n-2,n-1} / c_{2n-2,n-2} > 14/9  <=>  (9n - 2) * t > 5n + 2 (for t = a / b, b > 0). -/
theorem codim2_descent_iff (n a b : Int) :
    9 * (2 * (n - 1) * (b + a)) > 14 * ((2 * n - 1) * b - a) ↔
    (9 * n - 2) * a > (5 * n + 2) * b := by
  have f1 : 2 * (n - 1) * (b + a) = 2 * (n * b) + 2 * (n * a) - 2 * b - 2 * a := by
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_one]
    rw [Int.mul_assoc 2 n b, Int.mul_assoc 2 n a]
    omega
  have f2 : (2 * n - 1) * b = 2 * (n * b) - b := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 2 n b]
  have f3 : (9 * n - 2) * a = 9 * (n * a) - 2 * a := by
    rw [Int.sub_mul, Int.mul_assoc 9 n a]
  have f4 : (5 * n + 2) * b = 5 * (n * b) + 2 * b := by
    rw [Int.add_mul, Int.mul_assoc 5 n b]
  rw [f1, f2, f3, f4]
  constructor <;> intro h <;> omega

/-! ### Section 3: Codimension-2 Quadratic Form q_mu Hyperbolicity & Eigenvalues (Theorem E) -/

/-- On the general cone 2*c0 < 3*c1 and 3*c1 < 4*c0 (with c0 > 0):
    A1 = 2*c0 - c1 > 0, A2 = c0 > 0, A3 = 3*c1 - 2*c0 > 0, and lineality margin 2*c1 - c0 > 0. -/
theorem codim2_cone_positivity (c0 c1 : Int) (hc0 : 0 < c0) (hlo : 2 * c0 < 3 * c1) (hhi : 3 * c1 < 4 * c0) :
    0 < 2 * c0 - c1 ∧ 0 < c0 ∧ 0 < 3 * c1 - 2 * c0 ∧ 0 < 2 * c1 - c0 := by
  refine ⟨?_, hc0, ?_, ?_⟩ <;> omega

/-- Exact lineality algebraic identity: 2*A2 + A3 - A1 = 2*(2*c1 - c0). -/
theorem codim2_lineality_identity (c0 c1 : Int) :
    let A1 := 2 * c0 - c1
    let A2 := c0
    let A3 := 3 * c1 - 2 * c0
    2 * A2 + A3 - A1 = 2 * (2 * c1 - c0) := by
  dsimp only
  omega

/-- Exact eigenvalues of Hess(q_mu) restricted to {q_mu(I, X) = 0} for V_E (t = a / b):
    A1 = 2*n*(b - a) > 0 for a < b, eig1 < 0 for all 0 <= a <= b,
    eig2 < 0 iff (3n-1)*a < (n+1)*b, and eig3 = -4*n*(n-1)*b < 0. -/
theorem codim2_A1_formula (n a b : Int) :
    let c0 := (2 * n - 1) * b - a
    let c1 := 2 * (n - 1) * (b + a)
    2 * c0 - c1 = 2 * n * (b - a) := by
  dsimp only
  have f1 : 2 * (n - 1) * (b + a) = 2 * (n * b) + 2 * (n * a) - 2 * b - 2 * a := by
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_one]
    rw [Int.mul_assoc 2 n b, Int.mul_assoc 2 n a]
    omega
  have f2 : (2 * n - 1) * b = 2 * (n * b) - b := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 2 n b]
  have f3 : 2 * n * (b - a) = 2 * (n * b) - 2 * (n * a) := by
    rw [Int.mul_sub, Int.mul_assoc 2 n b, Int.mul_assoc 2 n a]
  rw [f1, f2, f3]
  omega

theorem codim2_eig1_neg (n a b : Int) (hn : 3 ≤ n) (ha : 0 ≤ a) (hb : 0 < b) :
    let c0 := (2 * n - 1) * b - a
    let c1 := 2 * (n - 1) * (b + a)
    2 * c0 - 3 * c1 < 0 := by
  dsimp only
  have f1 : 2 * (n - 1) * (b + a) = 2 * (n * b) + 2 * (n * a) - 2 * b - 2 * a := by
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_one]
    rw [Int.mul_assoc 2 n b, Int.mul_assoc 2 n a]
    omega
  have f2 : (2 * n - 1) * b = 2 * (n * b) - b := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 2 n b]
  have f3 : (3 * n - 2) * a = 3 * (n * a) - 2 * a := by
    rw [Int.sub_mul, Int.mul_assoc 3 n a]
  have f4 : (n - 2) * b = n * b - 2 * b := by
    rw [Int.sub_mul]
  have hp1 : 0 ≤ (3 * n - 2) * a := Int.mul_nonneg (by omega) ha
  have hp2 : 0 < (n - 2) * b := Int.mul_pos (by omega) hb
  rw [f1, f2]
  rw [f3] at hp1
  rw [f4] at hp2
  omega

theorem codim2_eig2_iff (n a b : Int) :
    let c0 := (2 * n - 1) * b - a
    let c1 := 2 * (n - 1) * (b + a)
    3 * c1 - 4 * c0 < 0 ↔ (3 * n - 1) * a < (n + 1) * b := by
  dsimp only
  have f1 : 2 * (n - 1) * (b + a) = 2 * (n * b) + 2 * (n * a) - 2 * b - 2 * a := by
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_one]
    rw [Int.mul_assoc 2 n b, Int.mul_assoc 2 n a]
    omega
  have f2 : (2 * n - 1) * b = 2 * (n * b) - b := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 2 n b]
  have f3 : (3 * n - 1) * a = 3 * (n * a) - a := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 3 n a]
  have f4 : (n + 1) * b = n * b + b := by
    rw [Int.add_mul, Int.one_mul]
  rw [f1, f2, f3, f4]
  constructor <;> intro h <;> omega

theorem codim2_eig3_formula (n a b : Int) :
    let c0 := (2 * n - 1) * b - a
    let c1 := 2 * (n - 1) * (b + a)
    0 - (2 * (n - 1) * c0 + c1) = -4 * n * (n - 1) * b := by
  dsimp only
  have h0 : (n - 1) * ((2 * n - 1) * b - a) + (n - 1) * (b + a) = 2 * n * (n - 1) * b := by
    have hfact : (n - 1) * ((2 * n - 1) * b - a) + (n - 1) * (b + a) =
                 (n - 1) * (((2 * n - 1) * b - a) + (b + a)) := by
      rw [← Int.mul_add]
    rw [hfact]
    have hinner : ((2 * n - 1) * b - a) + (b + a) = 2 * n * b := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [hinner]
    rw [← Int.mul_assoc, Int.mul_comm (n - 1) (2 * n)]
  have hlhs : 2 * (n - 1) * ((2 * n - 1) * b - a) + 2 * (n - 1) * (b + a) =
              2 * ((n - 1) * ((2 * n - 1) * b - a) + (n - 1) * (b + a)) := by
    rw [Int.mul_assoc 2 (n - 1), Int.mul_assoc 2 (n - 1), ← Int.mul_add]
  rw [hlhs, h0]
  have hrhs : -4 * n * (n - 1) * b = -2 * (2 * n * (n - 1) * b) := by
    calc -4 * n * (n - 1) * b = (-2 * 2) * n * (n - 1) * b := rfl
      _ = -2 * (2 * n) * (n - 1) * b := by rw [Int.mul_assoc (-2) 2 n]
      _ = -2 * (2 * n * (n - 1)) * b := by rw [Int.mul_assoc (-2) (2 * n) (n - 1)]
      _ = -2 * (2 * n * (n - 1) * b) := by rw [Int.mul_assoc (-2) (2 * n * (n - 1)) b]
  rw [hrhs]
  omega

theorem codim2_eig3_neg (n b : Int) (hn : 2 ≤ n) (hb : 0 < b) :
    -4 * n * (n - 1) * b < 0 := by
  have hp1 : 0 < 4 * n := by omega
  have hp2 : 0 < n - 1 := by omega
  have hp3 : 0 < 4 * n * (n - 1) := Int.mul_pos hp1 hp2
  have hp4 : 0 < 4 * n * (n - 1) * b := Int.mul_pos hp3 hb
  have heq : -4 * n * (n - 1) * b = -(4 * n * (n - 1) * b) := by
    have h1 : -4 * n = -(4 * n) := Int.neg_mul 4 n
    rw [h1, Int.neg_mul, Int.neg_mul]
  omega

/-! ### Section 4: Degree-4 Kähler-Angle Obstruction (Theorem C(iii)) -/

/-- Degree-4 complex descent obstruction polynomial P_4(n, s1, s2) = (n-2)*s1 + 12*(n-1)*s2 - 6*n:
    Strictly positive at complex 2-plane C^2 (s1 = 2, s2 = 1) for all n >= 4. -/
theorem deg4_obstruction_complex_plane (n : Int) (hn : 4 ≤ n) :
    (n - 2) * 2 + 12 * (n - 1) * 1 - 6 * n > 0 := by
  omega

/-- Strictly negative at isotropic 4-plane R^4 (s1 = 0, s2 = 0) and mixed plane C + R^2 (s1 = 1, s2 = 0). -/
theorem deg4_obstruction_isotropic_and_mixed (n : Int) (hn : 4 ≤ n) :
    (n - 2) * 0 + 12 * (n - 1) * 0 - 6 * n < 0 ∧
    (n - 2) * 1 + 12 * (n - 1) * 0 - 6 * n < 0 := by
  constructor <;> omega

/-! ### Section 5: Local-to-Global Second-Variation Spectrum at B^{2n} (Theorem D) -/

/-- Cleared-denominator H_{p,q} eigenvalue numerator:
    N(n, k, a, b, p, q) = (2n-2)*b*(k-1) - (2n-2)*a*(p-q)^2 - ((k-1)*b - a)*(4*p*q + 2*(n-1)*(p+q)). -/
def lamNum (n k a b p q : Int) : Int :=
  (2 * n - 2) * b * (k - 1)
  - (2 * n - 2) * a * (p - q) * (p - q)
  - ((k - 1) * b - a) * (4 * p * q + 2 * (n - 1) * (p + q))

/-- Translations (p, q) = (1, 0) and (0, 1) are always in the kernel. -/
theorem spectrum_translation_zero (n k a b : Int) :
    lamNum n k a b 1 0 = 0 ∧ lamNum n k a b 0 1 = 0 := by
  unfold lamNum
  have e : 2 * n - 2 = 2 * (n - 1) := by omega
  have h1 : (2 * n - 2) * b * (k - 1) = (k - 1) * b * (2 * (n - 1)) := by
    rw [e, Int.mul_assoc, Int.mul_comm b (k - 1), Int.mul_comm (2 * (n - 1))]
  have h2 : (2 * n - 2) * a = a * (2 * (n - 1)) := by
    rw [e, Int.mul_comm]
  constructor
  · simp only [Int.sub_zero, Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero]
    rw [h1, h2, Int.sub_mul ((k - 1) * b) a]
    omega
  · have hsq : (0 - 1 : Int) * (0 - 1) = 1 := by decide
    have h01 : (2 * n - 2) * a * (0 - 1) * (0 - 1) = (2 * n - 2) * a := by
      rw [Int.mul_assoc ((2 * n - 2) * a), hsq, Int.mul_one]
    rw [h01]
    simp only [Int.mul_zero, Int.zero_add, Int.mul_one]
    rw [h1, h2, Int.sub_mul ((k - 1) * b) a]
    omega

/-- Exact H_{1,1} eigenvalue formula: lamNum(n, k, a, b, 1, 1) = 2 * (2*n*a - (n+1)*(k-1)*b). -/
theorem spectrum_H11_formula (n k a b : Int) :
    lamNum n k a b 1 1 = 2 * (2 * n * a - (n + 1) * (k - 1) * b) := by
  unfold lamNum
  have h1 : (1 - 1 : Int) = 0 := by omega
  rw [h1]
  simp only [Int.mul_zero, Int.sub_zero, Int.mul_one]
  have hsum : 4 + 2 * (n - 1) * (1 + 1) = 4 * n := by omega
  rw [hsum]
  have e1 : (2 * n - 2) * b * (k - 1) = (2 * n - 2) * ((k - 1) * b) := by
    rw [Int.mul_assoc, Int.mul_comm b (k - 1)]
  have e2 : (k - 1) * b * (4 * n) = 4 * n * ((k - 1) * b) := Int.mul_comm _ _
  have e3 : (n + 1) * (k - 1) * b = (n + 1) * ((k - 1) * b) := Int.mul_assoc _ _ _
  have e4 : a * (4 * n) = 4 * n * a := Int.mul_comm _ _
  rw [e1, Int.sub_mul ((k - 1) * b) a, e2, e3, e4]
  have hdiff : (2 * n - 2) * ((k - 1) * b) - 4 * n * ((k - 1) * b) =
               -(2 * (n + 1)) * ((k - 1) * b) := by
    rw [← Int.sub_mul]
    have : (2 * n - 2) - 4 * n = -(2 * (n + 1)) := by omega
    rw [this]
  have hcomb : (2 * n - 2) * ((k - 1) * b) - 4 * n * ((k - 1) * b) + 4 * n * a =
               2 * (2 * n * a - (n + 1) * ((k - 1) * b)) := by
    rw [hdiff]
    have hm : -(2 * (n + 1)) * ((k - 1) * b) = -(2 * ((n + 1) * ((k - 1) * b))) := by
      rw [Int.neg_mul, Int.mul_assoc]
    rw [hm, Int.mul_sub]
    have hm2 : 2 * (2 * n * a) = 4 * n * a := by
      calc 2 * (2 * n * a) = 2 * (2 * (n * a)) := by rw [Int.mul_assoc 2 n a]
        _ = (2 * 2) * (n * a) := (Int.mul_assoc 2 2 (n * a)).symm
        _ = 4 * n * a := (Int.mul_assoc 4 n a).symm
    rw [hm2]
    omega
  omega

/-- At k = 2, local H_{1,1} concavity holds iff 2*n*a <= (n+1)*b (Abardia-Wannerer threshold). -/
theorem spectrum_k2_threshold_iff (n a b : Int) :
    lamNum n 2 a b 1 1 ≤ 0 ↔ 2 * n * a ≤ (n + 1) * b := by
  rw [spectrum_H11_formula]
  have : (2 - 1 : Int) = 1 := by omega
  rw [this, Int.mul_one]
  constructor <;> intro h <;> omega

/-- Universal strict local concavity at B^{2n} for ALL k >= 3, ALL n >= 2, ALL 0 <= a <= b (b > 0),
    and EVERY spherical harmonic mode (p, q) with p >= 0, q >= 0, p + q >= 2. -/
theorem spectrum_strict_neg_k_ge_3 (n k a b p q : Int)
    (hn : 2 ≤ n) (hk : 3 ≤ k) (hb : 0 < b) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 2 ≤ p + q) :
    lamNum n k a b p q < 0 := by
  unfold lamNum
  have hc : 0 < (k - 1) * b - a := by
    have : 2 * b ≤ (k - 1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have h4pq : 0 ≤ 4 * p * q := Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hq
  have h2n : 2 * (n - 1) * 2 ≤ 2 * (n - 1) * (p + q) :=
    Int.mul_le_mul_of_nonneg_left hpq (by omega)
  have hterm1 : ((k - 1) * b - a) * (4 * (n - 1)) ≤
                ((k - 1) * b - a) * (4 * p * q + 2 * (n - 1) * (p + q)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hsq : 0 ≤ (p - q) * (p - q) := by
    by_cases hge : 0 ≤ p - q
    · exact Int.mul_nonneg hge hge
    · have hneg : 0 ≤ -(p - q) := by omega
      have heqneg : (p - q) * (p - q) = (-(p - q)) * (-(p - q)) := by rw [Int.neg_mul_neg]
      rw [heqneg]
      exact Int.mul_nonneg hneg hneg
  have hreeb : 0 ≤ (2 * n - 2) * a * (p - q) * (p - q) := by
    rw [Int.mul_assoc ((2 * n - 2) * a)]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) ha0) hsq
  by_cases heq : p = q
  · -- Case p = q >= 1: 4*p*q >= 4, so 4*p*q + 2*(n-1)*(p+q) >= 4*n!
    have h4pq4 : 4 ≤ 4 * p * q := by
      rw [heq, Int.mul_assoc 4 q q]
      have hq1 : 1 ≤ q := by omega
      have hqq : 1 ≤ q * q := by
        calc (1 : Int) = 1 * 1 := by decide
          _ ≤ q * q := Int.mul_le_mul hq1 hq1 (by omega) (by omega)
      omega
    have hbig : ((k - 1) * b - a) * (4 * n) ≤
                ((k - 1) * b - a) * (4 * p * q + 2 * (n - 1) * (p + q)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2kb : 2 * b ≤ (k - 1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hstep : 4 * n * a ≤ 4 * n * b := Int.mul_le_mul_of_nonneg_left hab (by omega)
    have hid : ((k - 1) * b - a) * (4 * n) - (2 * n - 2) * b * (k - 1) =
               (2 * n + 2) * ((k - 1) * b) - 4 * n * a := by
      rw [Int.sub_mul]
      have e1 : (k - 1) * b * (4 * n) = 4 * n * ((k - 1) * b) := Int.mul_comm _ _
      have e2 : (2 * n - 2) * b * (k - 1) = (2 * n - 2) * ((k - 1) * b) := by
        rw [Int.mul_assoc, Int.mul_comm b (k - 1)]
      have e3 : a * (4 * n) = 4 * n * a := Int.mul_comm _ _
      rw [e1, e2, e3]
      have hsub : 4 * n * ((k - 1) * b) - (2 * n - 2) * ((k - 1) * b) =
                  (2 * n + 2) * ((k - 1) * b) := by
        rw [← Int.sub_mul]
        have : 4 * n - (2 * n - 2) = 2 * n + 2 := by omega
        rw [this]
      omega
    have hpos : (2 * n + 2) * (2 * b) ≤ (2 * n + 2) * ((k - 1) * b) :=
      Int.mul_le_mul_of_nonneg_left h2kb (by omega)
    have h4b : (2 * n + 2) * (2 * b) = 4 * n * b + 4 * b := by
      rw [Int.add_mul]
      have e : 2 * n * (2 * b) = 4 * n * b := by
        calc 2 * n * (2 * b) = 2 * (n * (2 * b)) := Int.mul_assoc 2 n (2 * b)
          _ = 2 * (2 * (n * b)) := by rw [Int.mul_left_comm n 2 b]
          _ = (2 * 2) * (n * b) := (Int.mul_assoc 2 2 (n * b)).symm
          _ = 4 * n * b := (Int.mul_assoc 4 n b).symm
      rw [e]; omega
    omega
  · -- Case p != q: (p - q)^2 >= 1, so Reeb term >= (2n-2)*a!
    have hsq1 : 1 ≤ (p - q) * (p - q) := by
      have hne : p - q ≠ 0 := by omega
      have hpos : 0 < (p - q) * (p - q) := by
        by_cases hgt : 0 < p - q
        · exact Int.mul_pos hgt hgt
        · have hlt : p - q < 0 := by omega
          have : 0 < -(p - q) := by omega
          have heqneg : (p - q) * (p - q) = (-(p - q)) * (-(p - q)) := by
            rw [Int.neg_mul_neg]
          rw [heqneg]
          exact Int.mul_pos this this
      omega
    have hreeb1 : (2 * n - 2) * a ≤ (2 * n - 2) * a * (p - q) * (p - q) := by
      rw [Int.mul_assoc ((2 * n - 2) * a)]
      calc (2 * n - 2) * a = (2 * n - 2) * a * 1 := (Int.mul_one _).symm
        _ ≤ (2 * n - 2) * a * ((p - q) * (p - q)) :=
            Int.mul_le_mul_of_nonneg_left hsq1 (Int.mul_nonneg (by omega) ha0)
    -- Now (2n-2)*a + ((k-1)*b - a)*4*(n-1) - (2n-2)*b*(k-1) = (2n-2)*((k-1)*b - a) > 0!
    have hid2 : (2 * n - 2) * a + ((k - 1) * b - a) * (4 * (n - 1)) - (2 * n - 2) * b * (k - 1) =
                (2 * n - 2) * ((k - 1) * b - a) := by
      have e4 : 4 * (n - 1) = 2 * (2 * n - 2) := by omega
      rw [e4, ← Int.mul_assoc, Int.mul_comm ((k - 1) * b - a) 2]
      have e1 : (2 * n - 2) * b * (k - 1) = (2 * n - 2) * ((k - 1) * b) := by
        rw [Int.mul_assoc, Int.mul_comm b (k - 1)]
      have e2 : 2 * ((k - 1) * b - a) * (2 * n - 2) = (2 * n - 2) * (2 * ((k - 1) * b - a)) :=
        Int.mul_comm _ _
      rw [e1, e2]
      rw [← Int.mul_add, ← Int.mul_sub]
      congr 1
      omega
    have hpos2 : 0 < (2 * n - 2) * ((k - 1) * b - a) := Int.mul_pos (by omega) hc
    omega

/-! ### Section 6: Isotropic Inverse-Wallis Boundary & Jacobi Parameter Positivity (Theorems A(ii), F) -/

/-- For every isotropic subspace R^k in C^n (2 <= k <= n) and every 0 <= q < k/2,
    the consecutive ratio 2*(n-k+q+1)/(2*(n-k+q+1)+1) equals the exact degree-2 lower bound
    2*(m-1)/(2*m-1) at m = n - k + 2 + q, and lies strictly in (0, 1). -/
theorem isotropic_ratio_equals_deg2_lower_bound (n k q : Int) (hnk : k ≤ n) (hq : 0 ≤ q) :
    let m := n - k + 2 + q
    2 * (n - k + q + 1) = 2 * (m - 1) ∧
    2 * (n - k + q + 1) + 1 = 2 * m - 1 ∧
    0 < 2 * (n - k + q + 1) ∧
    2 * (n - k + q + 1) < 2 * (n - k + q + 1) + 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Jacobi parameters (alpha, beta) = (n - k, eps - 1/2) satisfy alpha >= 0 > -1,
    beta >= -1/2 > -1, and 2*p + alpha + (beta + 1/2) = n for all 2 <= k <= n. -/
theorem jacobi_parameters_admissible (n k : Nat) (hnk : k ≤ n) :
    let p := k / 2
    let eps := k % 2
    let alpha : Int := (n : Int) - (k : Int)
    let two_beta : Int := 2 * (eps : Int) - 1
    0 ≤ alpha ∧ -1 ≤ two_beta ∧ 2 * (p : Int) + alpha + (eps : Int) = (n : Int) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ### Section 7: Codimension-2 Lineality Strict Negativity of C2(I, X) & Ball Spectrum (Theorem E) -/

/-- On the entire closed hyperbolic cone 2*c0 <= 3*c1 <= 4*c0 (with c0 > 0) and all n >= 3,
    all four block coefficients of C2(I, X) on {C1(I, X) = 0} are strictly negative:
    (1) ||w||^2 block:  -(n-2)*(2*(n-3)*c0 + 3*c1) < 0,
    (2) ||H0||^2 block: -(2*(n-3)*(n-1)*c0 + (n-3)*c1 + (8*c0 - 5*c1)) < 0,
    (3) ||S||^2 block:  -(n-2)*(2*(n-2)*c0 + c1) < 0,
    (4) (x0, hbar) 2D block multiplier: -(n-2)*(n-1)*(2*n-3)*(2*(n-1)*c0 + c1) < 0. -/
theorem codim2_C2_w_neg (n c0 c1 : Int) (hn : 3 ≤ n) (hc0 : 0 < c0) (hlo : 2 * c0 ≤ 3 * c1) :
    0 < (n - 2) * (2 * (n - 3) * c0 + 3 * c1) := by
  have h1 : 0 < n - 2 := by omega
  have h2 : 0 ≤ (n - 3) * c0 := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 < 2 * (n - 3) * c0 + 3 * c1 := by
    rw [Int.mul_assoc 2 (n - 3) c0]
    omega
  exact Int.mul_pos h1 h3

theorem codim2_C2_H0_identity (n c0 c1 : Int) :
    2 * n * n * c0 - 8 * n * c0 + 14 * c0 + n * c1 - 8 * c1 =
    2 * (n - 3) * (n - 1) * c0 + (n - 3) * c1 + (8 * c0 - 5 * c1) := by
  have f1 : (n - 3) * (n - 1) = n * n - 4 * n + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
    omega
  rw [Int.mul_assoc 2 (n - 3) (n - 1), f1]
  rw [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
  rw [Int.mul_assoc 2 (n * n) c0, Int.mul_assoc 2 (4 * n) c0, Int.mul_assoc 2 3 c0]
  have e1 : 2 * n * n * c0 = 2 * (n * n * c0) := by
    rw [Int.mul_assoc 2 n n, Int.mul_assoc 2 (n * n) c0]
  have e2 : 8 * n * c0 = 2 * (4 * n * c0) := by
    calc 8 * n * c0 = (2 * 4) * n * c0 := rfl
      _ = 2 * (4 * n) * c0 := by rw [Int.mul_assoc 2 4 n]
      _ = 2 * (4 * n * c0) := by rw [Int.mul_assoc 2 (4 * n) c0]
  rw [e1, e2]
  omega

theorem codim2_C2_H0_neg (n c0 c1 : Int) (hn : 3 ≤ n) (hc0 : 0 < c0)
    (hlo : 2 * c0 ≤ 3 * c1) (hhi : 3 * c1 ≤ 4 * c0) :
    0 < 2 * (n - 3) * (n - 1) * c0 + (n - 3) * c1 + (8 * c0 - 5 * c1) := by
  have h1 : 0 ≤ (n - 3) * (n - 1) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ 2 * (n - 3) * (n - 1) * c0 := by
    rw [Int.mul_assoc 2 (n - 3) (n - 1)]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) h1) (by omega)
  have h3 : 0 ≤ (n - 3) * c1 := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 < 8 * c0 - 5 * c1 := by omega
  omega

theorem codim2_C2_S_and_2d_neg (n c0 c1 : Int) (hn : 3 ≤ n) (hc0 : 0 < c0) (hlo : 2 * c0 ≤ 3 * c1) :
    0 < (n - 2) * (2 * (n - 2) * c0 + c1) ∧
    0 < (n - 2) * (n - 1) * (2 * n - 3) * (2 * (n - 1) * c0 + c1) := by
  have ha : 0 < n - 2 := by omega
  have hb : 0 < n - 1 := by omega
  have hc : 0 < 2 * n - 3 := by omega
  have hd : 0 < 2 * (n - 2) * c0 + c1 := by
    have : 0 < (n - 2) * c0 := Int.mul_pos ha hc0
    rw [Int.mul_assoc 2 (n - 2) c0]
    omega
  have he : 0 < 2 * (n - 1) * c0 + c1 := by
    have : 0 < (n - 1) * c0 := Int.mul_pos hb hc0
    rw [Int.mul_assoc 2 (n - 1) c0]
    omega
  constructor
  · exact Int.mul_pos ha hd
  · exact Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) he

end UnitaryBM
