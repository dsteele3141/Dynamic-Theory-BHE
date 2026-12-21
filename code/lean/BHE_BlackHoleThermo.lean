/-
  BHE — Black hole thermodynamics recovered in Dynamic Theory (DT-BHE)

  SOURCE (primary): GR-SM selected case (g_a4 = 0, g44 = −1, metric independent of x⁴, K_ab = 0),
  so a DT black hole is a uniform black string (Kerr–Newman × mass axis), with the action
  regulated per unit length ℓ of x⁴ (κ = κ₅/ℓ). Companion Sage scripts (Layer3/Sage):
  bh_mechanics_laws ([A1]–[A9]), bh_hawking_routes ([B1]–[B6]), bh_gregory_laflamme
  ([C1]–[C6]), bh_evaporation ([D1]–[D6]), bh_gsl ([E1]–[E6]).
  Context: Bardeen–Carter–Hawking 1973; Christodoulou–Ruffini 1971; Smarr 1973; Hawking 1975;
  Gibbons–Hawking 1977; Jacobson 1995; Robinson–Wilczek 2005; Gregory–Laflamme 1993;
  Bekenstein 1974 (GSL). Units G = c = ħ = k_B = 1.

  Results:
    [A] kn_outer_root, kn_inner_root (r± are the roots of Δ), christodoulou_ruffini
        (M(A, J, Q)² = M²), crF_eq + crF_hasDerivAt_A/J/Q with first_law_A/J/Q (the FIRST LAW
        ∂M/∂A = κ/8π, ∂M/∂J = Ω, ∂M/∂Q = Φ, as real derivatives of M² = F(A, J, Q)), smarr,
        extremal_kappa_zero (THIRD-LAW limit), entropy_from_first_law (T = κ/2π ⇒ S = A/4).
    [B] schwarzschild_fprime, schwarzschild_TH (T = 1/(8πM)), near_horizon_rindler,
        euclidean_period (1/β = κ/2π), euclidean_entropy (S = A/4 from I = β²/16π),
        euclidean_entropy_per_ell (I₅ = (L/ℓ) I₄ ⇒ S₅ = (L/ℓ) A/4), jacobson_eta
        (η = 1/(4Għ)), anomaly_flux (f'(r_H)²/192π = πT²/12).
    [C] gl_horizon_data (a'(1) = (3k² − 8)/2), neumann_every_k (the edge keeps every cos kx⁴),
        gl_box_unstable (the lowest box mode π/L is unstable iff L > π/k_GL).
    [D] partner_average (∫₀^{π/p} sin(py) cos(py) dy = 0).
    [E] gsl_two_d, gsl_blackbody_entropy (∫₀^T 4a t² dt = (4/3) a T³), gsl_four_d,
        gsl_bath_factor ((x−1)²(x² + 2x/3 + 1/3)), gsl_bath_nonneg, gsl_bath_zero_iff,
        gsl_per_ell.
  Not in Lean: the 5D Einstein tensors of the black string and the Vaidya string, the GL
  master ODE and its shooting threshold k_GL r₊ = 0.876, the Planck and Fermi–Dirac integrals,
  the SI numbers (all Sage). k₄ = 0 for the flux is CP15's k4_zero.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace DTWilliams.BHE

open Real

/-! ## [A] Kerr–Newman: the laws of black hole mechanics -/

/-- Mass of the Kerr–Newman hole with outer horizon r₊, spin parameter a and charge Q. -/
noncomputable def knM (rp a Q : ℝ) : ℝ := (rp ^ 2 + a ^ 2 + Q ^ 2) / (2 * rp)
/-- Angular momentum J = aM. -/
noncomputable def knJ (rp a Q : ℝ) : ℝ := a * knM rp a Q
/-- Inner horizon r₋ (r₊ r₋ = a² + Q²). -/
noncomputable def knRm (rp a Q : ℝ) : ℝ := (a ^ 2 + Q ^ 2) / rp
/-- Horizon area. -/
noncomputable def knA (rp a : ℝ) : ℝ := 4 * π * (rp ^ 2 + a ^ 2)
/-- Surface gravity. -/
noncomputable def knKap (rp a Q : ℝ) : ℝ := (rp - knRm rp a Q) / (2 * (rp ^ 2 + a ^ 2))
/-- Horizon angular velocity. -/
noncomputable def knOm (rp a : ℝ) : ℝ := a / (rp ^ 2 + a ^ 2)
/-- Horizon electric potential. -/
noncomputable def knPhi (rp a Q : ℝ) : ℝ := Q * rp / (rp ^ 2 + a ^ 2)

/-- [A1] r₊ is a root of Δ = r² − 2Mr + a² + Q². -/
theorem kn_outer_root (rp a Q : ℝ) (h : rp ≠ 0) :
    rp ^ 2 - 2 * knM rp a Q * rp + a ^ 2 + Q ^ 2 = 0 := by
  unfold knM; field_simp; ring

/-- [A1] r₋ is a root of Δ. -/
theorem kn_inner_root (rp a Q : ℝ) (h : rp ≠ 0) :
    knRm rp a Q ^ 2 - 2 * knM rp a Q * knRm rp a Q + a ^ 2 + Q ^ 2 = 0 := by
  unfold knM knRm; field_simp; ring

/-- [A2] Christodoulou–Ruffini: M² = (A/16π)(1 + 4πQ²/A)² + 4πJ²/A. -/
theorem christodoulou_ruffini (rp a Q : ℝ) (h : 0 < rp) :
    knA rp a / (16 * π) * (1 + 4 * π * Q ^ 2 / knA rp a) ^ 2
      + 4 * π * knJ rp a Q ^ 2 / knA rp a = knM rp a Q ^ 2 := by
  have hs : 0 < rp ^ 2 + a ^ 2 := by positivity
  unfold knA knJ knM
  field_simp
  ring

/-- The Christodoulou–Ruffini function, expanded: F(A, J, Q) = M². -/
noncomputable def crF (A J Q : ℝ) : ℝ := A / (16 * π) + Q ^ 2 / 2 + π * Q ^ 4 / A + 4 * π * J ^ 2 / A

theorem crF_eq (A J Q : ℝ) (hA : A ≠ 0) :
    A / (16 * π) * (1 + 4 * π * Q ^ 2 / A) ^ 2 + 4 * π * J ^ 2 / A = crF A J Q := by
  unfold crF; field_simp; ring

/-- ∂F/∂A. -/
theorem crF_hasDerivAt_A (A J Q : ℝ) (hA : A ≠ 0) :
    HasDerivAt (fun A => crF A J Q) (1 / (16 * π) - (π * Q ^ 4 + 4 * π * J ^ 2) / A ^ 2) A := by
  have h1 : HasDerivAt (fun x : ℝ => x / (16 * π)) (1 / (16 * π)) A := by
    simpa using (hasDerivAt_id A).div_const (16 * π)
  have h2 : HasDerivAt (fun x : ℝ => (π * Q ^ 4 + 4 * π * J ^ 2) * x⁻¹)
      ((π * Q ^ 4 + 4 * π * J ^ 2) * (-(A ^ 2)⁻¹)) A :=
    HasDerivAt.const_mul _ (hasDerivAt_inv hA)
  have h3 := (h1.add_const (Q ^ 2 / 2)).add h2
  convert h3 using 1
  · funext x; simp only [Pi.add_apply]; unfold crF; ring
  · field_simp; ring

/-- ∂F/∂J. -/
theorem crF_hasDerivAt_J (A J Q : ℝ) :
    HasDerivAt (fun J => crF A J Q) (8 * π * J / A) J := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * J) J := by
    simpa using hasDerivAt_pow 2 J
  have h2 := (HasDerivAt.const_mul (4 * π / A) h1).const_add (A / (16 * π) + Q ^ 2 / 2 + π * Q ^ 4 / A)
  convert h2 using 1
  · funext x; unfold crF; ring
  · ring

/-- ∂F/∂Q. -/
theorem crF_hasDerivAt_Q (A J Q : ℝ) :
    HasDerivAt (fun Q => crF A J Q) (Q + 4 * π * Q ^ 3 / A) Q := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * Q) Q := by
    simpa using hasDerivAt_pow 2 Q
  have h2 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * Q ^ 3) Q := by
    simpa using hasDerivAt_pow 4 Q
  have h3 := ((HasDerivAt.const_mul (1 / 2 : ℝ) h1).add (HasDerivAt.const_mul (π / A) h2)).const_add
    (A / (16 * π) + 4 * π * J ^ 2 / A)
  convert h3 using 1
  · funext x; simp only [Pi.add_apply]; unfold crF; ring
  · ring

private lemma knM_pos (rp a Q : ℝ) (h : 0 < rp) : 0 < knM rp a Q := by
  unfold knM; positivity

/-- [A3] FIRST LAW, area term: ∂M/∂A = (∂F/∂A)/(2M) = κ/8π at the Kerr–Newman values. -/
theorem first_law_A (rp a Q : ℝ) (h : 0 < rp) :
    (1 / (16 * π) - (π * Q ^ 4 + 4 * π * knJ rp a Q ^ 2) / knA rp a ^ 2) / (2 * knM rp a Q)
      = knKap rp a Q / (8 * π) := by
  have hs : 0 < rp ^ 2 + a ^ 2 := by positivity
  have hM := knM_pos rp a Q h
  have hp : (0 : ℝ) < π := pi_pos
  unfold knJ knA knKap knRm at *
  unfold knM at *
  field_simp
  ring

/-- [A3] FIRST LAW, spin term: ∂M/∂J = Ω. -/
theorem first_law_J (rp a Q : ℝ) (h : 0 < rp) :
    (8 * π * knJ rp a Q / knA rp a) / (2 * knM rp a Q) = knOm rp a := by
  have hs : 0 < rp ^ 2 + a ^ 2 := by positivity
  have hM := knM_pos rp a Q h
  have hp : (0 : ℝ) < π := pi_pos
  unfold knJ knA knOm
  field_simp
  ring

/-- [A3] FIRST LAW, charge term: ∂M/∂Q = Φ. -/
theorem first_law_Q (rp a Q : ℝ) (h : 0 < rp) :
    (Q + 4 * π * Q ^ 3 / knA rp a) / (2 * knM rp a Q) = knPhi rp a Q := by
  have hs : 0 < rp ^ 2 + a ^ 2 := by positivity
  have hM := knM_pos rp a Q h
  have hp : (0 : ℝ) < π := pi_pos
  unfold knA knPhi at *
  unfold knM at *
  field_simp

/-- [A4] Smarr: M = κA/4π + 2ΩJ + ΦQ. -/
theorem smarr (rp a Q : ℝ) (h : 0 < rp) :
    knKap rp a Q * knA rp a / (4 * π) + 2 * knOm rp a * knJ rp a Q + knPhi rp a Q * Q
      = knM rp a Q := by
  have hs : 0 < rp ^ 2 + a ^ 2 := by positivity
  have hp : (0 : ℝ) < π := pi_pos
  unfold knKap knRm knA knOm knJ knPhi knM
  field_simp
  ring

/-- [A5] THIRD-LAW limit: at extremality (r₊² = a² + Q²) the surface gravity vanishes. -/
theorem extremal_kappa_zero (rp a Q : ℝ) (h : 0 < rp) (hext : rp ^ 2 = a ^ 2 + Q ^ 2) :
    knKap rp a Q = 0 := by
  unfold knKap knRm
  rw [← hext]
  have : rp ^ 2 / rp = rp := by field_simp
  rw [this, sub_self, zero_div]

/-- [A7] With T = κ/2π the area term of the first law is T dS with S = A/4. -/
theorem entropy_from_first_law (κ dA : ℝ) :
    κ / (2 * π) * (dA / 4) = κ / (8 * π) * dA := by
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp; ring

/-! ## [B] The Hawking temperature and S = A/4 by four routes -/

/-- [B1] Schwarzschild: f = 1 − 2M/r has f'(2M) = 1/(2M). -/
theorem schwarzschild_fprime (M : ℝ) (hM : 0 < M) :
    HasDerivAt (fun r : ℝ => 1 - 2 * M * r⁻¹) (1 / (2 * M)) (2 * M) := by
  have h0 : (2 * M) ≠ 0 := by positivity
  have h := (HasDerivAt.const_mul (2 * M) (hasDerivAt_inv h0)).const_sub 1
  convert h using 1
  field_simp

/-- [B1] T = f'(r_H)/4π = 1/(8πM). -/
theorem schwarzschild_TH (M : ℝ) (hM : 0 < M) : (1 / (2 * M)) / (4 * π) = 1 / (8 * π * M) := by
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp; ring

/-- [B1] Near the horizon, with r = r_H + f'(r_H) ρ²/4, the (τ, r) metric is Rindler:
    f'(r_H)(r − r_H) = ρ² (f'(r_H)/2)². -/
theorem near_horizon_rindler (fp rH ρ : ℝ) :
    fp * ((rH + fp * ρ ^ 2 / 4) - rH) = ρ ^ 2 * (fp / 2) ^ 2 := by ring

/-- [B1] Smoothness fixes the period β = 4π/f'(r_H), i.e. T = κ/2π with κ = f'(r_H)/2. -/
theorem euclidean_period (fp : ℝ) (h : fp ≠ 0) : 1 / (4 * π / fp) = (fp / 2) / (2 * π) := by
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp; ring

/-- Euclidean on-shell action of the Schwarzschild section, I₄(β) = β²/16π. -/
noncomputable def I4 (b : ℝ) : ℝ := b ^ 2 / (16 * π)

theorem I4_hasDerivAt (b : ℝ) : HasDerivAt I4 (b / (8 * π)) b := by
  have h := (hasDerivAt_pow 2 b).div_const (16 * π)
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  convert h using 1
  · rfl
  · norm_num; field_simp; ring

/-- [B2] Gibbons–Hawking: E = dI/dβ = β/8π = M and S = β dI/dβ − I = A/4 with A = 4π(2M)². -/
theorem euclidean_entropy (b : ℝ) :
    b * (b / (8 * π)) - I4 b = 4 * π * (2 * (b / (8 * π))) ^ 2 / 4 := by
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  unfold I4; field_simp; ring

/-- [B2] DT: the black string's action is (L/ℓ) I₄, so S₅ = (L/ℓ) A/4 (S = A/4 per ℓ). -/
theorem euclidean_entropy_per_ell (b L ℓ : ℝ) :
    b * ((L / ℓ) * (b / (8 * π))) - (L / ℓ) * I4 b
      = (L / ℓ) * (4 * π * (2 * (b / (8 * π))) ^ 2 / 4) := by
  rw [← euclidean_entropy]; ring

/-- [B3] Jacobson: Clausius + Unruh + S = ηA reproduce DT's surface equations iff η = 1/(4Għ). -/
theorem jacobson_eta (η G ħ : ℝ) (hη : 0 < η) (hG : 0 < G) (hħ : 0 < ħ) :
    2 * π / (ħ * η) = 8 * π * G ↔ η = 1 / (4 * G * ħ) := by
  have hp : (0 : ℝ) < π := pi_pos
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith [h]
  · intro h
    subst h
    field_simp
    ring

/-- [B4] Robinson–Wilczek: the anomaly flux f'(r_H)²/192π is the 2D Planck flux πT²/12
    at T = f'(r_H)/4π. -/
theorem anomaly_flux (fp : ℝ) : fp ^ 2 / (192 * π) = π * (fp / (4 * π)) ^ 2 / 12 := by
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp; ring

/-! ## [C] Gregory–Laflamme: the mass axis edge does not remove the instability -/

/-- [C4] Regular horizon data of the static mode: b'(1) = (a'(1) − 8)/3 and
    a'(1) = k² + b'(1) give a'(1) = (3k² − 8)/2. -/
theorem gl_horizon_data (k a1 b1 : ℝ) (h1 : 3 * b1 = a1 - 8) (h2 : a1 = k ^ 2 + b1) :
    a1 = (3 * k ^ 2 - 8) / 2 := by linarith

/-- [C5] The edge at x⁴ = 0 is Neumann-type: every cos(k x⁴) satisfies it, so the whole
    unstable band 0 < k < k_GL survives on the half-line. -/
theorem neumann_every_k (k : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (k * x)) 0 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul k).cos
  simpa using h

/-- [C5] On [0, L] with Neumann ends the lowest nonuniform mode is k₁ = π/L; it is unstable
    iff π/L < k_GL, i.e. iff L > π/k_GL. -/
theorem gl_box_unstable (L kGL : ℝ) (hL : 0 < L) (hk : 0 < kGL) :
    π / L < kGL ↔ π / kGL < L := by
  rw [div_lt_iff₀ hL, div_lt_iff₀ hk, mul_comm]

/-! ## [D] Evaporation: the partner standing mode -/

/-- [D6] A partner standing mode on the half-line has x⁴-averaged T_a4 = 0:
    ∫₀^{π/p} sin(py) cos(py) dy = 0. -/
theorem partner_average (p : ℝ) (hp : 0 < p) :
    ∫ y in (0 : ℝ)..(π / p), Real.sin (p * y) * Real.cos (p * y) = 0 := by
  have hp0 : p ≠ 0 := hp.ne'
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (π / p),
      HasDerivAt (fun y => Real.sin (p * y) ^ 2 / (2 * p))
        (Real.sin (p * y) * Real.cos (p * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun y => p * y) p y := by
      simpa using (hasDerivAt_id y).const_mul p
    have h2 := (h1.sin.pow 2).div_const (2 * p)
    convert h2 using 1
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y => Real.sin (p * y) * Real.cos (p * y)).intervalIntegrable _ _)]
  have : p * (π / p) = π := by field_simp
  simp [this]

/-! ## [E] The generalised second law -/

/-- [E3] s-wave (2D) emission into vacuum: the radiation carries 2E/T_H, the hole loses
    E/T_H, so dS_tot = +E/T_H > 0. -/
theorem gsl_two_d (E T : ℝ) (hE : 0 < E) (hT : 0 < T) :
    2 * E / T + (-(E / T)) = E / T ∧ 0 < 2 * E / T + (-(E / T)) := by
  constructor
  · ring
  · have : 2 * E / T + (-(E / T)) = E / T := by ring
    rw [this]; positivity

/-- [E4] 4D blackbody: s = ∫₀^T (du/dT')/T' dT' with u = aT'⁴, i.e. ∫₀^T 4a t² dt = (4/3) a T³. -/
theorem gsl_blackbody_entropy (a T : ℝ) :
    ∫ t in (0 : ℝ)..T, 4 * a * t ^ 2 = (4 / 3) * a * T ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- [E4] The blackbody flux carries (4/3)E/T_H > E/T_H, so the GSL holds for evaporation. -/
theorem gsl_four_d (E T : ℝ) (hE : 0 < E) (hT : 0 < T) : E / T < (4 / 3) * E / T := by
  rw [div_lt_div_iff_of_pos_right hT]; linarith

/-- [E5] Hole in a bath at x = T_r/T_H: the rate is σT_H³ h(x), h = x⁴ − (4/3)x³ + 1/3,
    and h factorises exactly. -/
theorem gsl_bath_factor (x : ℝ) :
    -(1 - x ^ 4) + (4 / 3) * (1 - x ^ 3) = (x - 1) ^ 2 * (x ^ 2 + (2 / 3) * x + 1 / 3) := by
  ring

/-- [E5] The total entropy never falls, for any bath temperature. -/
theorem gsl_bath_nonneg (x : ℝ) : 0 ≤ -(1 - x ^ 4) + (4 / 3) * (1 - x ^ 3) := by
  rw [gsl_bath_factor]
  have : 0 < x ^ 2 + (2 / 3) * x + 1 / 3 := by nlinarith [sq_nonneg (x + 1 / 3)]
  positivity

/-- [E5] … and is constant only at equilibrium, T_r = T_H. -/
theorem gsl_bath_zero_iff (x : ℝ) : -(1 - x ^ 4) + (4 / 3) * (1 - x ^ 3) = 0 ↔ x = 1 := by
  rw [gsl_bath_factor]
  have hq : 0 < x ^ 2 + (2 / 3) * x + 1 / 3 := by nlinarith [sq_nonneg (x + 1 / 3)]
  constructor
  · intro h
    have h' : (x - 1) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · linarith
    have : x - 1 = 0 := by simpa using h'
    linarith
  · intro h; subst h; ring

/-- [E6] Bookkeeping: a common positive factor L/ℓ preserves the sign of the reduced balance
    per ℓ. This does not derive an extensive assignment of matter entropy on the interval. -/
theorem gsl_per_ell (L ℓ d : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ) : 0 ≤ d ↔ 0 ≤ (L / ℓ) * d := by
  have : 0 < L / ℓ := by positivity
  constructor
  · intro h; positivity
  · intro h; exact (mul_nonneg_iff_of_pos_left this).mp h

end DTWilliams.BHE
