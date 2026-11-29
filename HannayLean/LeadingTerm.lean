/- Section S3 (leading terms) and the leading term of Z in Section S4. -/
import HannayLean.Tq

open Real Set Filter Topology Polynomial
namespace HannayLean.AuxC

/-- decomposition g = g 0 + s h. -/
theorem an_split {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ ∀ s, g s = g 0 + s * h s := by
  obtain ⟨p, hp⟩ := hg
  refine ⟨dslope g 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, fun s => ?_⟩
  have := sub_smul_dslope g 0 s
  simp only [sub_zero, smul_eq_mul] at this
  linarith

variable (S : Setting)

noncomputable def A0 : ℝ := S.β 0
noncomputable def B0 : ℝ := S.α 0 - S.β 0
noncomputable def D0 (s : ℝ) : ℝ := B0 S + A0 S * Setting.Lam s
noncomputable def xx (s : ℝ) : ℝ := A0 S / D0 S s

inductive InR : (ℝ → ℝ) → Prop
  | an {g : ℝ → ℝ} : AnalyticAt ℝ g 0 → InR g
  | lam : InR Setting.Lam
  | invD : InR (fun s => 1 / S.D s)
  | invD0 : InR (fun s => 1 / D0 S s)
  | add {X Y : ℝ → ℝ} : InR X → InR Y → InR (fun s => X s + Y s)
  | mul {X Y : ℝ → ℝ} : InR X → InR Y → InR (fun s => X s * Y s)
  | congr {X Y : ℝ → ℝ} : InR X → X =ᶠ[𝓝[>] 0] Y → InR Y

variable {S}

theorem InR.of_eq {X Y : ℝ → ℝ} (h : InR S X) (e : ∀ s, X s = Y s) : InR S Y :=
  h.congr (Eventually.of_forall e)

theorem InR.const (c : ℝ) : InR S (fun _ => c) := InR.an analyticAt_const

theorem InR.id : InR S (fun s => s) := InR.an analyticAt_id

theorem InR.pow {X : ℝ → ℝ} (h : InR S X) (n : ℕ) : InR S (fun s => X s ^ n) := by
  induction n with
  | zero => exact (InR.const 1).of_eq (by simp)
  | succ n ih => exact (ih.mul h).of_eq (fun s => by ring)

theorem InR.sum {ι : Type*} (t : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ t, InR S (F i)) :
    InR S (fun s => ∑ i ∈ t, F i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (InR.const 0).of_eq (by simp)
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).of_eq (fun s => by rw [Finset.sum_insert ha])

theorem InR.peval {X : ℝ → ℝ} (h : InR S X) (φ : ℝ[X]) : InR S (fun s => φ.eval (X s)) := by
  induction φ using Polynomial.induction_on with
  | C a => exact (InR.const a).of_eq (by simp)
  | add p q hp hq => exact (hp.add hq).of_eq (by simp)
  | monomial n a _ => exact ((InR.const a).mul (h.pow (n+1))).of_eq (by simp)

theorem hA0 : 0 < A0 S := S.hβ0

theorem mem0 : (0:ℝ) ∈ Ioo (-S.s0) S.s0 := ⟨by linarith [S.hs0], S.hs0⟩

theorem anα : AnalyticAt ℝ S.α 0 := S.hα 0 mem0
theorem anβ : AnalyticAt ℝ S.β 0 := S.hβ 0 mem0
theorem anA : AnalyticAt ℝ S.A 0 := by
  have : S.A = fun s => S.β s + s * deriv S.β s := rfl
  rw [this]; exact (anβ (S := S)).add (analyticAt_id.mul (anβ (S := S)).deriv)
theorem anB : AnalyticAt ℝ S.B 0 := by
  have : S.B = fun s => S.α s + s * deriv S.α s - S.β s := rfl
  rw [this]; exact ((anα (S := S)).add (analyticAt_id.mul (anα (S := S)).deriv)).sub (anβ (S := S))

theorem A_zero : S.A 0 = A0 S := by simp [Setting.A, A0]
theorem B_zero : S.B 0 = B0 S := by simp [Setting.B, B0]

theorem Lam_tendsto : Tendsto Setting.Lam (𝓝[>] 0) atTop := by
  have : Setting.Lam = fun s => Real.log (s⁻¹) := by funext s; simp [Setting.Lam]
  rw [this]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem ev_Lam_ge (c : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ Setting.Lam s :=
  tendsto_atTop.1 Lam_tendsto c

theorem ev_pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin

theorem ev_D : ∀ᶠ s in 𝓝[>] (0:ℝ), A0 S * Setting.Lam s / 2 ≤ S.D s := by
  have hA : Tendsto S.A (𝓝[>] 0) (𝓝 (A0 S)) := by
    rw [← A_zero]; exact (anA.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hB : Tendsto S.B (𝓝[>] 0) (𝓝 (B0 S)) := by
    rw [← B_zero]; exact (anB.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h0 := hA0 (S := S)
  have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), 3 * A0 S / 4 < S.A s :=
    hA.eventually (Ioi_mem_nhds (by linarith))
  have e2 : ∀ᶠ s in 𝓝[>] (0:ℝ), -(|B0 S| + 1) < S.B s :=
    hB.eventually (Ioi_mem_nhds (by linarith [neg_abs_le (B0 S)]))
  filter_upwards [e1, e2, ev_Lam_ge (4 * (|B0 S| + 1) / A0 S), ev_Lam_ge 0] with s h1 h2 h3 h4
  have h5 : 4 * (|B0 S| + 1) ≤ A0 S * Setting.Lam s := by
    rw [div_le_iff₀ h0] at h3; linarith
  have h6 : 3 * A0 S / 4 * Setting.Lam s ≤ S.A s * Setting.Lam s :=
    mul_le_mul_of_nonneg_right h1.le h4
  simp only [Setting.D]; linarith

theorem ev_D0 : ∀ᶠ s in 𝓝[>] (0:ℝ), A0 S * Setting.Lam s / 2 ≤ D0 S s := by
  have h0 := hA0 (S := S)
  filter_upwards [ev_Lam_ge (2 * |B0 S| / A0 S)] with s h3
  have h5 : 2 * |B0 S| ≤ A0 S * Setting.Lam s := by
    rw [div_le_iff₀ h0] at h3; linarith
  simp only [D0]; linarith [neg_abs_le (B0 S)]

theorem ev_D_pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < S.D s := by
  filter_upwards [ev_D (S := S), ev_Lam_ge 1] with s h1 h2
  have := hA0 (S := S); nlinarith
theorem ev_D0_pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D0 S s := by
  filter_upwards [ev_D0 (S := S), ev_Lam_ge 1] with s h1 h2
  have := hA0 (S := S); nlinarith

/-- eventual statements in 𝓝[>]0 hold in a neighbourhood of nearby points. -/
theorem ev_nhds {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0:ℝ), p s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 s, p t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hu] with s hs
  exact Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hsub


theorem ev_D_ne : ∀ᶠ s in 𝓝[>] (0:ℝ), S.D s ≠ 0 := (ev_D_pos (S := S)).mono fun _ h => h.ne'
theorem ev_D0_ne : ∀ᶠ s in 𝓝[>] (0:ℝ), D0 S s ≠ 0 := (ev_D0_pos (S := S)).mono fun _ h => h.ne'

variable (S) in
/-- `X` has a derivative `Xd` eventually with `s * Xd ∈ R`. -/
def HasTh (X : ℝ → ℝ) : Prop :=
  ∃ Xd : ℝ → ℝ, InR S (fun s => s * Xd s) ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt X (Xd s) s

theorem hasTh_an {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) : HasTh S g :=
  ⟨deriv g, InR.an (analyticAt_id.mul hg.deriv),
    (hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
      fun _ hs => hs.differentiableAt.hasDerivAt⟩

theorem Lam_eq : Setting.Lam = fun s => -Real.log s := by
  funext s; simp [Setting.Lam, Real.log_inv]

theorem hasDerivAt_Lam {s : ℝ} (hs : s ≠ 0) : HasDerivAt Setting.Lam (-s⁻¹) s := by
  rw [Lam_eq]; exact (Real.hasDerivAt_log hs).neg

theorem hasTh_lam : HasTh S Setting.Lam := by
  refine ⟨fun s => -s⁻¹, (InR.const (-1)).congr ?_, ?_⟩
  · filter_upwards [ev_pos] with s hs
    field_simp
  · filter_upwards [ev_pos] with s hs
    exact hasDerivAt_Lam hs.ne'

theorem hasTh_add {X Y : ℝ → ℝ} (hX : HasTh S X) (hY : HasTh S Y) :
    HasTh S (fun s => X s + Y s) := by
  obtain ⟨Xd, h1, h2⟩ := hX
  obtain ⟨Yd, h3, h4⟩ := hY
  refine ⟨fun s => Xd s + Yd s, (h1.add h3).of_eq fun s => by ring, ?_⟩
  filter_upwards [h2, h4] with s a b
  exact a.add b

theorem hasTh_mul {X Y : ℝ → ℝ} (hX' : InR S X) (hY' : InR S Y) (hX : HasTh S X)
    (hY : HasTh S Y) : HasTh S (fun s => X s * Y s) := by
  obtain ⟨Xd, h1, h2⟩ := hX
  obtain ⟨Yd, h3, h4⟩ := hY
  refine ⟨fun s => Xd s * Y s + X s * Yd s, ((h1.mul hY').add (hX'.mul h3)).of_eq
    fun s => by ring, ?_⟩
  filter_upwards [h2, h4] with s a b
  exact a.mul b

theorem hasTh_inv {X : ℝ → ℝ} (hX : HasTh S X) (hne : ∀ᶠ s in 𝓝[>] (0:ℝ), X s ≠ 0)
    (hinv : InR S (fun s => 1 / X s)) : HasTh S (fun s => 1 / X s) := by
  obtain ⟨Xd, h1, h2⟩ := hX
  refine ⟨fun s => -(Xd s) / X s ^ 2, (((InR.const (-1)).mul h1).mul (hinv.mul hinv)).of_eq
    fun s => by ring, ?_⟩
  filter_upwards [h2, hne] with s a b
  simpa only [one_div] using a.inv b

theorem hasTh_congr {X Y : ℝ → ℝ} (hX : HasTh S X) (h : X =ᶠ[𝓝[>] (0:ℝ)] Y) : HasTh S Y := by
  obtain ⟨Xd, h1, h2⟩ := hX
  refine ⟨Xd, h1, ?_⟩
  filter_upwards [h2, ev_nhds h] with s a b
  exact a.congr_of_eventuallyEq (b.mono fun _ e => e.symm)

theorem InR.A : InR S S.A := InR.an anA
theorem InR.B : InR S S.B := InR.an anB
theorem InR.D : InR S S.D := (InR.B.add (InR.A.mul InR.lam)).of_eq fun _ => rfl
theorem InR.D0 : InR S (D0 S) :=
  ((InR.const _).add ((InR.const _).mul InR.lam)).of_eq fun _ => rfl
theorem InR.xx : InR S (xx S) :=
  ((InR.const (A0 S)).mul InR.invD0).of_eq fun s => by rw [AuxC.xx, mul_one_div]

theorem hasTh_D : HasTh S S.D :=
  hasTh_congr (hasTh_add (hasTh_an anB) (hasTh_mul InR.A InR.lam (hasTh_an anA) hasTh_lam))
    (Eventually.of_forall fun _ => rfl)
theorem hasTh_D0 : HasTh S (D0 S) :=
  hasTh_congr (hasTh_add (hasTh_an analyticAt_const)
    (hasTh_mul (InR.const _) InR.lam (hasTh_an analyticAt_const) hasTh_lam))
    (Eventually.of_forall fun _ => rfl)

theorem InR.hasTh {X : ℝ → ℝ} (h : InR S X) : HasTh S X := by
  induction h with
  | an hg => exact hasTh_an hg
  | lam => exact hasTh_lam
  | invD => exact hasTh_inv hasTh_D ev_D_ne InR.invD
  | invD0 => exact hasTh_inv hasTh_D0 ev_D0_ne InR.invD0
  | add _ _ i1 i2 => exact hasTh_add i1 i2
  | mul h1 h2 i1 i2 => exact hasTh_mul h1 h2 i1 i2
  | congr _ e i => exact hasTh_congr i e

/-- polylog bound. -/
theorem InR.bound {X : ℝ → ℝ} (h : InR S X) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ᶠ s in 𝓝[>] (0:ℝ), |X s| ≤ C * Setting.Lam s ^ M := by
  have hA := hA0 (S := S)
  induction h with
  | @an g hg =>
    refine ⟨|g 0| + 1, 0, ?_⟩
    have := (hg.continuousAt.tendsto).eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s hs
    rw [Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub (g s) (g 0)
    simp; linarith
  | lam =>
    refine ⟨1, 1, ?_⟩
    filter_upwards [ev_Lam_ge 0] with s hs
    simp [abs_of_nonneg hs]
  | invD =>
    refine ⟨2 / A0 S, 0, ?_⟩
    filter_upwards [ev_D (S := S), ev_Lam_ge 1, ev_D_pos (S := S)] with s h1 h2 h3
    rw [abs_of_pos (by positivity), pow_zero, mul_one, div_le_div_iff₀ h3 hA]
    nlinarith
  | invD0 =>
    refine ⟨2 / A0 S, 0, ?_⟩
    filter_upwards [ev_D0 (S := S), ev_Lam_ge 1, ev_D0_pos (S := S)] with s h1 h2 h3
    rw [abs_of_pos (by positivity), pow_zero, mul_one, div_le_div_iff₀ h3 hA]
    nlinarith
  | add _ _ i1 i2 =>
    obtain ⟨C1, M1, e1⟩ := i1
    obtain ⟨C2, M2, e2⟩ := i2
    refine ⟨|C1| + |C2|, M1 + M2, ?_⟩
    filter_upwards [e1, e2, ev_Lam_ge 1] with s a b c
    have p1 : Setting.Lam s ^ M1 ≤ Setting.Lam s ^ (M1 + M2) := pow_le_pow_right₀ c (by omega)
    have p2 : Setting.Lam s ^ M2 ≤ Setting.Lam s ^ (M1 + M2) := pow_le_pow_right₀ c (by omega)
    have q0 : 0 ≤ Setting.Lam s ^ M1 := by positivity
    have q1 : 0 ≤ Setting.Lam s ^ M2 := by positivity
    have r1 : C1 * Setting.Lam s ^ M1 ≤ |C1| * Setting.Lam s ^ (M1 + M2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) q0).trans
        (mul_le_mul_of_nonneg_left p1 (abs_nonneg _))
    have r2 : C2 * Setting.Lam s ^ M2 ≤ |C2| * Setting.Lam s ^ (M1 + M2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C2) q1).trans
        (mul_le_mul_of_nonneg_left p2 (abs_nonneg _))
    exact (abs_add_le _ _).trans (by rw [add_mul]; linarith)
  | mul _ _ i1 i2 =>
    obtain ⟨C1, M1, e1⟩ := i1
    obtain ⟨C2, M2, e2⟩ := i2
    refine ⟨|C1| * |C2|, M1 + M2, ?_⟩
    filter_upwards [e1, e2, ev_Lam_ge 1] with s a b c
    have q0 : 0 ≤ Setting.Lam s ^ M1 := by positivity
    have q1 : 0 ≤ Setting.Lam s ^ M2 := by positivity
    have a' := a.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) q0)
    have b' := b.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) q1)
    rw [abs_mul, pow_add]
    calc _ ≤ (|C1| * Setting.Lam s ^ M1) * (|C2| * Setting.Lam s ^ M2) :=
          mul_le_mul a' b' (abs_nonneg _) (by positivity)
      _ = _ := by ring
  | congr _ e i =>
    obtain ⟨C, M, e1⟩ := i
    exact ⟨C, M, by filter_upwards [e1, e] with s a b; rwa [← b]⟩

theorem tendsto_s_Lam_pow (M : ℕ) :
    Tendsto (fun s => s * Setting.Lam s ^ M) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 M one_ne_zero).comp
    tendsto_inv_nhdsGT_zero
  refine this.congr fun s => ?_
  simp [Setting.Lam, Function.comp, div_inv_eq_mul, mul_comm]

theorem InR.tendsto_mul {X : ℝ → ℝ} (h : InR S X) :
    Tendsto (fun s => s * X s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C, M, e⟩ := h.bound
  have := (tendsto_s_Lam_pow M).const_mul |C|
  rw [mul_zero] at this
  refine squeeze_zero_norm' ?_ this
  filter_upwards [e, ev_pos, ev_Lam_ge 0] with s a b c
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos b]
  have q0 : 0 ≤ Setting.Lam s ^ M := by positivity
  have := a.trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0)
  nlinarith


theorem hasDerivAt_xx {s : ℝ} (hs : s ≠ 0) (hD : D0 S s ≠ 0) :
    HasDerivAt (xx S) (xx S s ^ 2 / s) s := by
  have h1 : HasDerivAt (D0 S) (A0 S * (-s⁻¹)) s :=
    ((hasDerivAt_Lam hs).const_mul (A0 S)).const_add (B0 S)
  have h2 := (h1.inv hD).const_mul (A0 S)
  have e : xx S = fun x => A0 S * (D0 S x)⁻¹ := by funext x; simp [AuxC.xx, div_eq_mul_inv]
  rw [e]
  refine h2.congr_deriv ?_
  field_simp

/-- `ρ = (α + β Λ)/D = 1 + x + s ρ1`. -/
theorem rho_exp : ∃ ρ1 : ℝ → ℝ, InR S ρ1 ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    (S.α s + S.β s * Setting.Lam s) / S.D s = 1 + xx S s + s * ρ1 s := by
  obtain ⟨a1, ha1, ea⟩ := an_split (anα (S := S))
  obtain ⟨b1, hb1, eb⟩ := an_split (anβ (S := S))
  obtain ⟨A1, hA1, eA⟩ := an_split (anA (S := S))
  obtain ⟨B1, hB1, eB⟩ := an_split (anB (S := S))
  rw [A_zero] at eA
  rw [B_zero] at eB
  refine ⟨fun s => ((a1 s + b1 s * Setting.Lam s) * D0 S s - (S.α 0 + S.β 0 * Setting.Lam s)
      * (B1 s + A1 s * Setting.Lam s)) * (1 / S.D s) * (1 / D0 S s), ?_, ?_⟩
  · have hL := InR.lam (S := S)
    exact (((((InR.an ha1).add ((InR.an hb1).mul hL)).mul InR.D0).add
      ((InR.const (-1)).mul (((InR.const (S.α 0)).add ((InR.const (S.β 0)).mul hL)).mul
        ((InR.an hB1).add ((InR.an hA1).mul hL))))).mul InR.invD |>.mul InR.invD0).of_eq
      fun s => by ring
  · filter_upwards [ev_D_ne (S := S), ev_D0_ne (S := S)] with s h1 h2
    have key : (S.α s + S.β s * Setting.Lam s) * D0 S s = (D0 S s + A0 S) * S.D s +
        s * ((a1 s + b1 s * Setting.Lam s) * D0 S s - (S.α 0 + S.β 0 * Setting.Lam s)
          * (B1 s + A1 s * Setting.Lam s)) := by
      have hD : S.D s = S.B s + S.A s * Setting.Lam s := rfl
      rw [hD, eA s, eB s, ea s, eb s]
      simp only [AuxC.D0, AuxC.A0, AuxC.B0]; ring
    simp only [AuxC.xx]
    field_simp
    linear_combination key

variable (S) in
/-- leading term: `X ≡ s^q φ(x) mod F^{q+1}`. -/
def LT (q : ℕ) (φ : ℝ[X]) (X : ℝ → ℝ) : Prop :=
  ∃ Y : ℝ → ℝ, InR S Y ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), X s = s ^ q * φ.eval (xx S s) + s ^ (q + 1) * Y s

theorem LT.add {q : ℕ} {φ ψ : ℝ[X]} {X Y : ℝ → ℝ} (h1 : LT S q φ X) (h2 : LT S q ψ Y) :
    LT S q (φ + ψ) (fun s => X s + Y s) := by
  obtain ⟨U, hU, e1⟩ := h1
  obtain ⟨V, hV, e2⟩ := h2
  refine ⟨fun s => U s + V s, hU.add hV, ?_⟩
  filter_upwards [e1, e2] with s a b
  rw [a, b, eval_add]; ring

theorem LT.smul {q : ℕ} {φ : ℝ[X]} {X : ℝ → ℝ} (h : LT S q φ X) (c : ℝ) :
    LT S q (C c * φ) (fun s => c * X s) := by
  obtain ⟨U, hU, e1⟩ := h
  refine ⟨fun s => c * U s, (InR.const c).mul hU, ?_⟩
  filter_upwards [e1] with s a
  rw [a, eval_mul, eval_C]; ring

theorem LT.zero (q : ℕ) : LT S q 0 (fun _ => 0) :=
  ⟨fun _ => 0, InR.const 0, Eventually.of_forall fun s => by simp⟩

theorem LT.sum {ι : Type*} (t : Finset ι) {q : ℕ} {φ : ι → ℝ[X]} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ t, LT S q (φ i) (F i)) :
    LT S q (∑ i ∈ t, φ i) (fun s => ∑ i ∈ t, F i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using LT.zero (S := S) q
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have := h1.add h2
    simp only [Finset.sum_insert ha]
    exact this

theorem LT.inR {q : ℕ} {φ : ℝ[X]} {X : ℝ → ℝ} (h : LT S q φ X) :
    ∃ Y : ℝ → ℝ, InR S Y ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), X s = s ^ q * Y s := by
  obtain ⟨U, hU, e1⟩ := h
  refine ⟨fun s => φ.eval (xx S s) + s * U s, (InR.xx.peval φ).add (InR.id.mul hU), ?_⟩
  filter_upwards [e1] with s a
  rw [a]; ring


theorem InR.rho : InR S (fun s => (S.α s + S.β s * Setting.Lam s) / S.D s) :=
  (((InR.an anα).add ((InR.an anβ).mul InR.lam)).mul InR.invD).of_eq
    fun s => by rw [mul_one_div]

theorem LT.Θ {m : ℕ} {φ : ℝ[X]} {X : ℝ → ℝ} (h : LT S (m + 1) φ X) :
    LT S (m + 1) (Tq (m + 1) φ) (S.Θ X) := by
  obtain ⟨Y, hY, eX⟩ := h
  obtain ⟨Yd, hYd, hder⟩ := hY.hasTh
  obtain ⟨ρ1, hρ1, eρ⟩ := rho_exp (S := S)
  refine ⟨fun s => ρ1 s * (((m + 1 : ℕ) : ℝ) * φ.eval (xx S s) + xx S s ^ 2 *
      φ.derivative.eval (xx S s)) + ((S.α s + S.β s * Setting.Lam s) / S.D s) *
      (((m + 2 : ℕ) : ℝ) * Y s + s * Yd s), ?_, ?_⟩
  · exact (hρ1.mul (((InR.const _).mul (InR.xx.peval φ)).add
      ((InR.xx.pow 2).mul (InR.xx.peval _)))).add
      (InR.rho.mul (((InR.const _).mul hY).add hYd))
  · filter_upwards [ev_nhds eX, hder, eρ, ev_pos, ev_D0_ne (S := S)] with s hXn hd hr hs hD0
    have E := ((hasDerivAt_pow (m + 1) s).mul ((φ.hasDerivAt (xx S s)).comp s
      (hasDerivAt_xx hs.ne' hD0))).add ((hasDerivAt_pow (m + 1 + 1) s).mul hd)
    have hderiv := (Filter.EventuallyEq.deriv_eq (f := fun t => t ^ (m + 1) * eval (xx S t) φ +
      t ^ (m + 1 + 1) * Y t) hXn).trans E.deriv
    have hδ : S.δ s / S.D s = s * ((S.α s + S.β s * Setting.Lam s) / S.D s) := by
      simp only [Setting.δ]; ring
    show S.δ s / S.D s * deriv X s = _
    rw [hderiv, hδ, hr]
    simp only [Tq, eval_mul, eval_add, eval_one, eval_X, eval_pow, eval_natCast,
      Function.comp]
    push_cast
    field_simp
    ring


theorem Tq_C_mul (q : ℕ) (c : ℝ) (g : ℝ[X]) : Tq q (C c * g) = C c * Tq q g := by
  simp only [Tq, derivative_mul, derivative_C, zero_mul, zero_add]; ring

theorem Tq_iter_C_mul (q : ℕ) (c : ℝ) (j : ℕ) (g : ℝ[X]) :
    (Tq q)^[j] (C c * g) = C c * (Tq q)^[j] g := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, Tq_C_mul, ih]

theorem LT.iter {m : ℕ} {φ : ℝ[X]} {f : ℝ → ℝ} (h : LT S (m + 1) φ f) (j : ℕ) :
    LT S (m + 1) ((Tq (m + 1))^[j] φ) (S.Θ^[j] f) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.Θ

theorem LT.polyApply {m : ℕ} {c : ℝ} {f : ℝ → ℝ} (h : LT S (m + 1) (C c) f) (P : ℝ[X]) :
    LT S (m + 1) (C c * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((Tq (m + 1))^[j] 1))
      (polyApply P S.Θ f) := by
  have := LT.sum (Finset.range (P.natDegree + 1)) (fun j _ => (h.iter j).smul (P.coeff j))
  rw [Finset.mul_sum]
  convert this using 2 with j _
  have e : (Tq (m + 1))^[j] (C c) = C c * (Tq (m + 1))^[j] 1 := by
    rw [← Tq_iter_C_mul, mul_one]
  rw [e, smul_eq_C_mul]; ring

theorem LT.base {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0)
    (hfnc : ¬ ∀ᶠ s in 𝓝 0, f s = 0) : ∃ m : ℕ, ∃ c : ℝ, c ≠ 0 ∧ LT S (m + 1) (C c) f := by
  obtain ⟨n, g, hg, hg0, e⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 hfnc
  obtain ⟨h, hh, eh⟩ := an_split hg
  cases n with
  | zero =>
    exfalso; apply hg0
    have := e.self_of_nhds
    simpa [hf0] using this.symm
  | succ m =>
    refine ⟨m, g 0, hg0, h, InR.an hh, ?_⟩
    filter_upwards [e.filter_mono nhdsWithin_le_nhds] with s hs
    rw [hs, eh s, eval_C, sub_zero, smul_eq_mul]; ring

theorem LT.δpow {q : ℕ} {φ : ℝ[X]} {T : ℝ → ℝ} (h : LT S q φ T) (k : ℕ) :
    LT S q 0 (fun s => S.δ s ^ (k + 1) * T s) := by
  obtain ⟨Y, hY, e⟩ := h.inR
  have hU : InR S (fun s => S.α s + S.β s * Setting.Lam s) :=
    (InR.an anα).add ((InR.an anβ).mul InR.lam)
  refine ⟨fun s => s ^ k * (S.α s + S.β s * Setting.Lam s) ^ (k + 1) * Y s,
    ((InR.id.pow k).mul (hU.pow (k + 1))).mul hY, ?_⟩
  filter_upwards [e] with s hs
  have hδ : S.δ s = s * (S.α s + S.β s * Setting.Lam s) := rfl
  rw [hs, eval_zero, hδ, mul_pow]; ring

theorem LT.nonvanish {q : ℕ} {φ : ℝ[X]} {X : ℝ → ℝ} (h : LT S q φ X) (hφ : φ ≠ 0) :
    ∀ ε > 0, ∃ s ∈ Ioo 0 ε, X s ≠ 0 := by
  obtain ⟨Y, hY, e⟩ := h
  obtain ⟨ψ, hψ, hndvd⟩ := φ.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hφ 0
  rw [dvd_iff_isRoot, IsRoot.def] at hndvd
  set k := φ.rootMultiplicity 0
  simp only [map_zero, sub_zero] at hψ
  have hA := hA0 (S := S)
  -- the ratio
  have hW : InR S (fun s => Y s * (D0 S s / A0 S) ^ k) :=
    (hY.mul ((((InR.const (1 / A0 S)).mul InR.D0)).pow k)).of_eq fun s => by ring
  have hD0t : Tendsto (D0 S) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (Lam_tendsto.const_mul_atTop hA)
  have hxt : Tendsto (xx S) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hD0t
  have hlim : Tendsto (fun s => ψ.eval (xx S s) + s * (Y s * (D0 S s / A0 S) ^ k))
      (𝓝[>] 0) (𝓝 (ψ.eval 0)) := by
    have h1 := (ψ.continuous.tendsto 0).comp hxt
    simpa using h1.add hW.tendsto_mul
  have hev := hlim.eventually_ne hndvd
  intro ε hε
  have : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 ε ∧ X s ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε, hev, e, ev_D0_ne (S := S), ev_pos] with s hs h1 h2 h3 h4
    refine ⟨hs, fun hX => h1 ?_⟩
    have hx : xx S s ≠ 0 := div_ne_zero hA.ne' h3
    have hr : D0 S s / A0 S = (xx S s)⁻¹ := by rw [AuxC.xx, inv_div]
    have hk : xx S s ^ k * (xx S s)⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    have : X s = s ^ q * (xx S s ^ k * (ψ.eval (xx S s) + s * (Y s * (D0 S s / A0 S) ^ k))) := by
      rw [h2, hψ, eval_mul, eval_pow, eval_X, hr]
      linear_combination (-(s ^ (q + 1) * Y s)) * hk
    rw [hX] at this
    simpa [h4.ne', hx] using this.symm
  obtain ⟨s, hs, h⟩ := this.exists
  exact ⟨s, hs, h⟩

end HannayLean.AuxC

namespace HannayLean

/-- The function `Σ_{a0 ≤ a ≤ a1} δ^(a-a0) P_a(Θ) f` does not vanish identically near `0⁺`. -/
theorem key_nonvanishing (S : Setting) (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f (Ioo (-S.s0) S.s0))
    (hf0 : f 0 = 0) (hfnc : ¬ ∀ᶠ s in 𝓝 0, f s = 0) (a0 a1 : ℕ) (ha01 : a0 ≤ a1) (P : ℕ → ℝ[X])
    (hP : P a0 ≠ 0) :
    ∀ ε > 0, ∃ s ∈ Ioo 0 ε,
      ∑ a ∈ Finset.Icc a0 a1, S.δ s ^ (a - a0) * polyApply (P a) S.Θ f s ≠ 0 := by
  have hfa : AnalyticAt ℝ f 0 := hf 0 (AuxC.mem0 (S := S))
  obtain ⟨m, c, hc, hLT⟩ := AuxC.LT.base (S := S) hfa hf0 hfnc
  let R : ℕ → ℝ[X] := fun a =>
    ∑ j ∈ Finset.range ((P a).natDegree + 1), (P a).coeff j • ((Tq (m + 1))^[j] 1)
  have hterm : ∀ a ∈ Finset.Icc a0 a1, AuxC.LT S (m + 1) (if a = a0 then C c * R a0 else 0)
      (fun s => S.δ s ^ (a - a0) * polyApply (P a) S.Θ f s) := by
    intro a ha
    have hpa := hLT.polyApply (P a)
    by_cases h : a = a0
    · subst h
      simp only [Nat.sub_self, pow_zero, one_mul]
      exact hpa
    · obtain ⟨k, hk⟩ : ∃ k, a - a0 = k + 1 :=
        ⟨a - a0 - 1, by have := (Finset.mem_Icc.1 ha).1; omega⟩
      rw [if_neg h, hk]
      exact hpa.δpow k
  have hZ := AuxC.LT.sum _ hterm
  rw [Finset.sum_ite_eq' (Finset.Icc a0 a1) a0, if_pos (Finset.mem_Icc.2 ⟨le_rfl, ha01⟩)] at hZ
  exact hZ.nonvanish (mul_ne_zero (C_ne_zero.2 hc) (Tq_poly_one_ne_zero (m + 1) (by omega) (P a0) hP))

end HannayLean

