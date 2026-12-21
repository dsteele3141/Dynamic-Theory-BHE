/-
  CP15 — The black hole information paradox (classic problem 15)

  SOURCE (primary): DT-BHE bh_hawking_routes (T = κ/2π, S = A/4 per ℓ, I₅ = (L/ℓ) I₄),
  bh_evaporation (the mass falls in a geometry that keeps u⁴ = 0 imposed; the null source has
  k₄ = 0; under Q20 the channels are the SM sector and the graviton), bh_gsl (blackbody radiation
  carries (4/3) dE/T), bh_gregory_laflamme (x⁴-dependent horizons excluded at u⁴ = 0);
  cp3 (DT's arrow is coarse-grained). Companion Sage script: Layer3/Sage/cp15_bh_information.sage
  ([I1]–[I6]).
  Context: Hawking 1975/1976; Page 1976, 1993, 2013; Bekenstein 1981; Giddings 1992–94; Penington
  2019; Almheiri–Engelhardt–Marolf–Maxfield 2019; AHMST 2020; PSSY 2019 (islands).
  Units G = c = ħ = k_B = 1: S_BH = 4πM², T_H = 1/(8πM).

  Results:
    [I1] first_law (d S_BH/dM = 8πM = 1/T_H), hawking_total (∫₀^M₀ (4/3)/T_H dM = (4/3)·4πM₀²),
         hawking_mixed (the radiated coarse-grained entropy is > 0), solar_entropy (S₀ ∈ (1e77, 1.1e77), CODATA m_P = 2.176434e-8 kg, M_⊙ = 1.98847e30 kg as in the Sage scripts).
    [I2] pageS (Page 1993 average entropy, exact over ℚ), page_trivial (m = 1: 0), page_two_qubits
         (1/3), page_deficit (the correction (m − 1)/2n < 1/2), page_point ((4/3)(1 − s) = s ↔
         s = 4/7), page_time (1 − (4/7)^{3/2} ∈ (0.56, 0.57)).
    [I3] k4_zero (μ ≠ 0, μ k₄² = 0 ⇒ k₄ = 0), Ta4_zero (then μ k_a k₄ = 0).
    [I4] late_bound (S_BH(M_end) = (M_end/M₀)² S₀, the area fraction in the entanglement bound
         S(R) = S(B) ≤ S_BH(M_end)), partner_burst_late (remaining fraction at the 3.7e9 g cut
         < 6e-11 for a PBH finishing now; < 1e-47 for a solar-mass hole), remnant_short
         (S₀/4π > 8e75).
    [I5] gsl_blackbody (S_BH + S_rad grows as S_BH falls).
    [I6] island_le_hawking, island_peak (min((4/3)(1 − x), x) ≤ 4/7, attained at x = 4/7): the
         minimum of the conditional Page model; neither constructs an island.
  Not in Lean: R₅ = R₄ for product metrics ([I6], Sage symbolic), the Page curve for
  12 qubits and the random-state check ([I2], Sage), the island formula itself (context).
-/

import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace DTWilliams.BHInformation

open Real

/-! ## [I1] The paradox, as DT inherits it -/

/-- First law: d(4πM²)/dM = 8πM = 1/T_H with T_H = 1/(8πM). -/
theorem first_law (M : ℝ) :
    HasDerivAt (fun M : ℝ => 4 * π * M ^ 2) (1 / (1 / (8 * π * M))) M := by
  have h := ((hasDerivAt_pow 2 M).const_mul (4 * π))
  rw [one_div_one_div]
  convert h using 1
  push_cast
  ring

/-- Blackbody radiation carries (4/3)|dE|/T_H; radiating the whole hole gives (4/3) S_BH(0). -/
theorem hawking_total (M₀ : ℝ) :
    ∫ M in (0 : ℝ)..M₀, (4 / 3 : ℝ) * (8 * π * M) = (4 / 3) * (4 * π * M₀ ^ 2) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem hawking_mixed (M₀ : ℝ) (h : 0 < M₀) : 0 < (4 / 3 : ℝ) * (4 * π * M₀ ^ 2) := by
  positivity

theorem solar_entropy :
    (1e77 : ℝ) < 4 * π * (1.98847e30 / 2.176434e-8) ^ 2 ∧
    4 * π * (1.98847e30 / 2.176434e-8) ^ 2 < (1.1e77 : ℝ) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  constructor <;> nlinarith

/-! ## [I2] Unitary evaporation: the Page curve -/

/-- Page (1993): average entanglement entropy of an m-dim subsystem of a random pure state in
    m × n dimensions (m ≤ n). -/
def pageS (m n : ℕ) : ℚ :=
  (∑ k ∈ Finset.Ioc n (m * n), (1 : ℚ) / k) - ((m : ℚ) - 1) / (2 * n)

theorem page_trivial (n : ℕ) : pageS 1 n = 0 := by
  simp [pageS]

theorem page_two_qubits : pageS 2 2 = 1 / 3 := by
  unfold pageS
  rw [show Finset.Ioc 2 (2 * 2) = {3, 4} from by decide]
  norm_num

theorem page_deficit (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℝ) - 1) / (2 * n) < 1 / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- DT blackbody: the no-island radiation entropy (4/3)(S₀ − S_BH) meets S_BH at S_BH = (4/7) S₀. -/
theorem page_point (s : ℝ) : (4 / 3) * (1 - s) = s ↔ s = 4 / 7 := by
  constructor <;> intro h <;> linarith

/-- Lifetime ∝ M³ = (S/S₀)^{3/2} M₀³: the Page time is 1 − (4/7)·√(4/7) of the lifetime. -/
theorem page_time :
    (0.56 : ℝ) < 1 - (4 / 7) * √(4 / 7) ∧ 1 - (4 / 7) * √(4 / 7) < (0.57 : ℝ) := by
  have h1 : (0.755 : ℝ) < √(4 / 7) := by rw [Real.lt_sqrt] <;> norm_num
  have h2 : √(4 / 7) < (0.757 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-! ## [I3] No escape into the mass axis -/

theorem k4_zero (μ k₄ : ℝ) (hμ : μ ≠ 0) (h : μ * k₄ ^ 2 = 0) : k₄ = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hμ
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h

theorem Ta4_zero (μ k₄ : ℝ) (hμ : μ ≠ 0) (h : μ * k₄ ^ 2 = 0) (kₐ : ℝ) : μ * kₐ * k₄ = 0 := by
  rw [k4_zero μ k₄ hμ h, mul_zero]

/-! ## [I4] Late physics: an entanglement bound (area fractions) -/

theorem late_bound (Me M₀ : ℝ) (h : 0 < M₀) :
    4 * π * Me ^ 2 = (Me / M₀) ^ 2 * (4 * π * M₀ ^ 2) := by
  field_simp

theorem partner_burst_late :
    ((3.7e9 : ℝ) / 5.1e14) ^ 2 < 6e-11 ∧ ((3.7e6 : ℝ) / 1.98847e30) ^ 2 < 1e-47 := by
  constructor <;> norm_num

/-- Bekenstein: a Planck-mass remnant (R = 2, E = 1) holds ≤ 2πRE = 4π nats. -/
theorem remnant_short :
    (8e75 : ℝ) < 4 * π * (1.98847e30 / 2.176434e-8) ^ 2 / (4 * π) := by
  have hp : (0 : ℝ) < 4 * π := by positivity
  rw [mul_div_cancel_left₀ _ hp.ne']
  norm_num

/-! ## [I5] DT's arrow does not demand loss -/

/-- x = S_BH/S₀ falls; the coarse total x + (4/3)(1 − x) rises. -/
theorem gsl_blackbody (x y : ℝ) (h : y ≤ x) :
    x + (4 / 3) * (1 - x) ≤ y + (4 / 3) * (1 - y) := by
  linarith

/-! ## [I6] The conditional Page model (island minimum) -/

theorem island_le_hawking (x : ℝ) : min ((4 / 3) * (1 - x)) x ≤ (4 / 3) * (1 - x) :=
  min_le_left _ _

theorem island_peak :
    (∀ x : ℝ, min ((4 / 3) * (1 - x)) x ≤ 4 / 7) ∧ min ((4 / 3) * (1 - (4 / 7 : ℝ))) (4 / 7) = 4 / 7 := by
  refine ⟨fun x => ?_, by norm_num⟩
  rcases le_total x (4 / 7) with h | h
  · exact (min_le_right _ _).trans h
  · exact (min_le_left _ _).trans (by linarith)

end DTWilliams.BHInformation
