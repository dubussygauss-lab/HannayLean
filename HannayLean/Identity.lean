/- Section 3 and Appendix E.1 of the main text. -/
import HannayLean.Defs

open Real Set Filter Topology Polynomial MeasureTheory

namespace HannayLean

/-- Eq. (3) of the main text: on the orbit `S_x = √(2E/a) cos χ`, `S_z = √(2E/b) sin χ`
of `H = ½(a S_x² + b S_z²)`, the Euler equations `Ṡ_x = -b S_z S_y`, `Ṡ_z = a S_x S_y`
give `χ̇ = ω S_y` with `ω = √(ab)`. -/
theorem chi_dot (a b E : ℝ) (ha : 0 < a) (hb : 0 < b) (hE : 0 < E)
    (χ χ' Sx Sy Sz : ℝ → ℝ)
    (hSx : ∀ t, Sx t = Real.sqrt (2 * E / a) * Real.cos (χ t))
    (hSz : ∀ t, Sz t = Real.sqrt (2 * E / b) * Real.sin (χ t))
    (hdx : ∀ t, HasDerivAt Sx (-b * Sz t * Sy t) t)
    (hdz : ∀ t, HasDerivAt Sz (a * Sx t * Sy t) t)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) :
    ∀ t, χ' t = Real.sqrt (a * b) * Sy t := by
  intro t
  have hA0 : 0 < Real.sqrt (2 * E / a) := Real.sqrt_pos.2 (by positivity)
  have hB0 : 0 < Real.sqrt (2 * E / b) := Real.sqrt_pos.2 (by positivity)
  have hW0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hA2 : Real.sqrt (2 * E / a) ^ 2 = 2 * E / a := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (2 * E / b) ^ 2 = 2 * E / b := Real.sq_sqrt (by positivity)
  have hW2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  set A := Real.sqrt (2 * E / a) with hAdef
  set B := Real.sqrt (2 * E / b) with hBdef
  set W := Real.sqrt (a * b) with hWdef
  have hbB : b * B = W * A := by
    have h : (b * B) ^ 2 = (W * A) ^ 2 := by
      rw [mul_pow, mul_pow, hB2, hW2, hA2]; field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h
  have haA : a * A = W * B := by
    have h : (a * A) ^ 2 = (W * B) ^ 2 := by
      rw [mul_pow, mul_pow, hB2, hW2, hA2]; field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h
  have hSx' : Sx = fun t => A * Real.cos (χ t) := funext hSx
  have hSz' : Sz = fun t => B * Real.sin (χ t) := funext hSz
  have d1 : HasDerivAt Sx (A * (-Real.sin (χ t) * χ' t)) t := by
    rw [hSx']; exact ((hχ t).cos).const_mul A
  have d2 : HasDerivAt Sz (B * (Real.cos (χ t) * χ' t)) t := by
    rw [hSz']; exact ((hχ t).sin).const_mul B
  have e1 := (hdx t).unique d1
  have e2 := (hdz t).unique d2
  rw [hSz t] at e1
  rw [hSx t] at e2
  have f1 : Real.sin (χ t) * (χ' t - W * Sy t) = 0 := by
    have h : A * (Real.sin (χ t) * (χ' t - W * Sy t)) = 0 := by
      linear_combination e1 + (Real.sin (χ t) * Sy t) * hbB
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hA0.ne'
    · exact h
  have f2 : Real.cos (χ t) * (χ' t - W * Sy t) = 0 := by
    have h : B * (Real.cos (χ t) * (χ' t - W * Sy t)) = 0 := by
      linear_combination -e2 + (Real.cos (χ t) * Sy t) * haA
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hB0.ne'
    · exact h
  linear_combination Real.sin (χ t) * f1 + Real.cos (χ t) * f2
    - (χ' t - W * Sy t) * Real.sin_sq_add_cos_sq (χ t)

/-- Eq. (4) of the main text: if `χ̇ = ω S_y` and `χ` advances by `2π` in one period `T`,
the time average of `S_y` over the period is `ν/ω` with `ν = 2π/T`. -/
theorem Sy_mean (ω T : ℝ) (hω : 0 < ω) (hT : 0 < T) (χ Sy : ℝ → ℝ)
    (hSy : Continuous Sy) (hχ : ∀ t, HasDerivAt χ (ω * Sy t) t)
    (hper : χ T = χ 0 + 2 * π) :
    (1 / T) * ∫ t in (0 : ℝ)..T, Sy t = (2 * π / T) / ω := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := χ) (f' := fun t => ω * Sy t)
    (a := 0) (b := T) (fun t _ => hχ t) ((continuous_const.mul hSy).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, hper] at h
  have h2 : ∫ t in (0 : ℝ)..T, Sy t = 2 * π / ω := by
    field_simp; linarith
  rw [h2]; field_simp

/-- `E''(I) = -ρ'(E)/ρ(E)³` with `ρ = dI/dE` the level density, used after Eq. (5). -/
theorem second_deriv_inverse (Ifun Efun ρ ρ' : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hinv : ∀ i ∈ U, Ifun (Efun i) = i)
    (hE : ∀ i ∈ U, HasDerivAt Efun (1 / ρ (Efun i)) i)
    (hρ : ∀ i ∈ U, HasDerivAt ρ (ρ' (Efun i)) (Efun i))
    (hpos : ∀ i ∈ U, ρ (Efun i) ≠ 0) :
    ∀ i ∈ U, HasDerivAt (deriv Efun) (-ρ' (Efun i) / ρ (Efun i) ^ 3) i := by
  intro i hi
  have hev : deriv Efun =ᶠ[𝓝 i] fun j => (ρ (Efun j))⁻¹ := by
    filter_upwards [hU.mem_nhds hi] with j hj
    rw [(hE j hj).deriv, one_div]
  have hc : HasDerivAt (fun j => ρ (Efun j)) (ρ' (Efun i) * (1 / ρ (Efun i))) i :=
    (hρ i hi).comp i (hE i hi)
  have h := hc.inv (hpos i hi)
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  have := hpos i hi
  field_simp

/-- Eq. (5): inserting `⟨S_y⟩ = E'(I)/ω` into `ΔΘ = -π ∂_I⟨S_y⟩ - π`. -/
theorem hannay_from_identity (ω : ℝ) (hω : ω ≠ 0) (Efun avg : ℝ → ℝ) (I E2 : ℝ)
    (havg : avg = fun i => deriv Efun i / ω) (hE2 : HasDerivAt (deriv Efun) E2 I) :
    -π * deriv avg I - π = -π * (1 + E2 / ω) := by
  have h : HasDerivAt avg (E2 / ω) I := by rw [havg]; exact hE2.div_const ω
  rw [h.deriv]; ring

/-- Appendix E.1: with `κ = e^{2ψ}`, `ω = √(ab)`, `y = 2E/b` and the Frobenius coefficients
`v₁ = (1+κ)/(4κ)`, `v₂ = (9(1+κ)² - 12κ)/(64κ²)`, the cubic
`E(I) = ω(I - ½ cosh ψ I² - ¼ sinh² ψ I³)` inverts `I(y) = (y + v₁y²/2 + v₂y³/3)/(2√κ)`
through third order. -/
theorem series_inversion (b ψ : ℝ) (hb : 0 < b) :
    let κ := Real.exp (2 * ψ)
    let ω := b * Real.sqrt κ
    let v1 := (1 + κ) / (4 * κ)
    let v2 := (9 * (1 + κ) ^ 2 - 12 * κ) / (64 * κ ^ 2)
    let Iy := fun y : ℝ => (y + v1 * y ^ 2 / 2 + v2 * y ^ 3 / 3) / (2 * Real.sqrt κ)
    let EI := fun I : ℝ => ω * (I - 1 / 2 * Real.cosh ψ * I ^ 2 - 1 / 4 * Real.sinh ψ ^ 2 * I ^ 3)
    ∃ R : ℝ[X], ∀ I : ℝ, Iy (2 * EI I / b) = I + I ^ 4 * R.eval I := by
  dsimp only
  have hs0 : 0 < Real.exp ψ := Real.exp_pos ψ
  have hκ : Real.exp (2 * ψ) = Real.exp ψ ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  have hsq : Real.sqrt (Real.exp (2 * ψ)) = Real.exp ψ := by
    rw [hκ]; exact Real.sqrt_sq hs0.le
  have hc : Real.cosh ψ = (Real.exp ψ + (Real.exp ψ)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hsh : Real.sinh ψ = (Real.exp ψ - (Real.exp ψ)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  rw [hsq, hκ, hc, hsh]
  generalize Real.exp ψ = s at hs0 ⊢
  have hs : s ≠ 0 := hs0.ne'
  refine ⟨C (-5 * (s ^ 2 + 1) * (s ^ 4 + 1) / (32 * s ^ 3))
    + C ((s ^ 8 + 18 * s ^ 6 + 10 * s ^ 4 + 18 * s ^ 2 + 1) / (128 * s ^ 4)) * X
    + C ((s ^ 2 + 1) * (4 * s ^ 8 - 9 * s ^ 6 + 2 * s ^ 4 - 9 * s ^ 2 + 4) / (256 * s ^ 5)) * X ^ 2
    + C (-3 * (s ^ 2 - 1) ^ 2 * (3 * s ^ 4 + 2 * s ^ 2 + 3) / (1024 * s ^ 4)) * X ^ 3
    + C (-3 * (s ^ 2 - 1) ^ 4 * (s ^ 2 + 1) * (3 * s ^ 4 + 2 * s ^ 2 + 3) / (16384 * s ^ 7)) * X ^ 4
    + C (-(s ^ 2 - 1) ^ 6 * (3 * s ^ 4 + 2 * s ^ 2 + 3) / (65536 * s ^ 8)) * X ^ 5, fun I => ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

/-- Appendix E.1: from the cubic `E(I)`, `⟨S_y⟩ = E'/ω = 1 - I cosh ψ - ¾ I² sinh² ψ`, the
potential `Φ = -E''/ω = cosh ψ + (3/2) I sinh² ψ`, and `∂_ψ Φ = sinh ψ (1 + 3 I cosh ψ)`,
the first-order result `𝒟_W = 1 + 3 I cosh ψ`. -/
theorem series_DW (b ψ I : ℝ) (hb : 0 < b) :
    let ω := b * Real.sqrt (Real.exp (2 * ψ))
    let EI := fun (ψ I : ℝ) => b * Real.sqrt (Real.exp (2 * ψ)) *
      (I - 1 / 2 * Real.cosh ψ * I ^ 2 - 1 / 4 * Real.sinh ψ ^ 2 * I ^ 3)
    deriv (EI ψ) I / ω = 1 - I * Real.cosh ψ - 3 / 4 * I ^ 2 * Real.sinh ψ ^ 2 ∧
    -(deriv (deriv (EI ψ)) I) / ω = Real.cosh ψ + 3 / 2 * I * Real.sinh ψ ^ 2 ∧
    HasDerivAt (fun ψ => Real.cosh ψ + 3 / 2 * I * Real.sinh ψ ^ 2)
      (Real.sinh ψ * (1 + 3 * I * Real.cosh ψ)) ψ := by
  dsimp only
  have hω : 0 < b * Real.sqrt (Real.exp (2 * ψ)) :=
    mul_pos hb (Real.sqrt_pos.2 (Real.exp_pos _))
  set K := b * Real.sqrt (Real.exp (2 * ψ)) with hK
  set c := Real.cosh ψ with hcdef
  set h := Real.sinh ψ with hhdef
  have hd1 : ∀ x, HasDerivAt (fun I => K * (I - 1 / 2 * c * I ^ 2 - 1 / 4 * h ^ 2 * I ^ 3))
      (K * (1 - x * c - 3 / 4 * x ^ 2 * h ^ 2)) x := by
    intro x
    have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul (1 / 2 * c))).sub
      ((hasDerivAt_pow 3 x).const_mul (1 / 4 * h ^ 2))).const_mul K
    convert this using 1
    push_cast; ring
  have hD : deriv (fun I => K * (I - 1 / 2 * c * I ^ 2 - 1 / 4 * h ^ 2 * I ^ 3))
      = fun x => K * (1 - x * c - 3 / 4 * x ^ 2 * h ^ 2) := funext fun x => (hd1 x).deriv
  have hd2 : HasDerivAt (fun x => K * (1 - x * c - 3 / 4 * x ^ 2 * h ^ 2))
      (K * (-c - 3 / 2 * I * h ^ 2)) I := by
    have := (((hasDerivAt_const I (1 : ℝ)).sub ((hasDerivAt_id I).mul_const c)).sub
      ((hasDerivAt_pow 2 I).const_mul (3 / 4) |>.mul_const (h ^ 2))).const_mul K
    convert this using 1
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [(hd1 I).deriv]; field_simp
  · rw [hD, hd2.deriv]; field_simp; ring
  · have := (Real.hasDerivAt_cosh ψ).add (((Real.hasDerivAt_sinh ψ).pow 2).const_mul (3 / 2 * I))
    convert this using 1
    push_cast; ring


end HannayLean
