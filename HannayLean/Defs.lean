/-
Definitions shared by all files.
Supplement of Kam & Kuo, "The Hannay angle of a nonlinear spin diverges at the
excited-state quantum phase transition" (NJP submission).
-/
import Mathlib

open Real Set Filter Topology Polynomial

namespace HannayLean

/-- Eq. (S3) with real coefficients: `φ` is D-finite on `J` if a linear differential operator
of order `n` with real polynomial coefficients and nonzero leading coefficient annihilates it
on `J`. -/
def DFiniteOn (φ : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ℝ[X]), p n ≠ 0 ∧
    ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k φ x = 0

/-- Eq. (S3) as printed, with complex polynomial coefficients, for a real function. -/
def DFiniteOnC (φ : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ℂ[X]), p n ≠ 0 ∧
    ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1), (p k).eval (x : ℂ) * ((iteratedDeriv k φ x : ℝ) : ℂ) = 0

/-- A polynomial `P` in an operator `T` applied to `g`, through the iterates of `T`.
`T` need not be linear. -/
noncomputable def polyApply (P : ℝ[X]) (T : (ℝ → ℝ) → (ℝ → ℝ)) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (T^[j] g) x

/-- The scaling derivative `θ = x d/dx`. -/
noncomputable def thetaOp (g : ℝ → ℝ) : ℝ → ℝ := fun x => x * deriv g x

/-- The logarithmic setting of Section S4, with the integral of the period written as
`δ(s) = s (α(s) + β(s) ln(1/s))`, Eq. (S18). -/
structure Setting where
  s0 : ℝ
  hs0 : 0 < s0
  α : ℝ → ℝ
  β : ℝ → ℝ
  hα : AnalyticOnNhd ℝ α (Ioo (-s0) s0)
  hβ : AnalyticOnNhd ℝ β (Ioo (-s0) s0)
  hβ0 : 0 < β 0

namespace Setting

variable (S : Setting)

/-- `Λ = ln(1/s)`, Eq. (S4). -/
noncomputable def Lam (s : ℝ) : ℝ := Real.log (1 / s)

/-- The integral of the period, Eq. (S18). -/
noncomputable def δ (s : ℝ) : ℝ := s * (S.α s + S.β s * Lam s)

/-- Coefficient of the logarithm in the period `τ = δ'`. -/
noncomputable def A (s : ℝ) : ℝ := S.β s + s * deriv S.β s

/-- Regular part of the period `τ = δ'`. -/
noncomputable def B (s : ℝ) : ℝ := S.α s + s * deriv S.α s - S.β s

/-- The period `τ = D = B + A Λ`, which equals `δ'` on `(0, s0)`. -/
noncomputable def D (s : ℝ) : ℝ := S.B s + S.A s * Lam s

/-- The scaling derivative in `δ` written in the variable `s`, `Θ = ρ θ_s` with
`ρ = δ / (s τ)`, Eq. (S19). -/
noncomputable def Θ (h : ℝ → ℝ) : ℝ → ℝ := fun s => S.δ s / S.D s * deriv h s

end Setting

/-- The map `T_q φ = (1 + w⁻¹)(q φ - dφ/dw)` of Eq. (S14), written in the variable `x = 1/w`,
where it reads `T_q g = (1 + x)(q g + x² g')` on `ℝ[X]`. -/
noncomputable def Tq (q : ℕ) (g : ℝ[X]) : ℝ[X] :=
  (1 + X) * ((q : ℝ[X]) * g + X ^ 2 * derivative g)

end HannayLean
