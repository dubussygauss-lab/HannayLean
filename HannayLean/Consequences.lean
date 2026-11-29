/- The "Consequences" paragraph of Section S5: rational coefficients and
inhomogeneous equations. -/
import HannayLean.Top

open Real Set Filter Topology Polynomial MeasureTheory

namespace HannayLean

namespace AuxR

/-- Coefficients of the derivative of `Σ_{l ≤ N} c_l φ^(l)`. -/
noncomputable def step (N : ℕ) (c : ℕ → ℝ[X]) (l : ℕ) : ℝ[X] :=
  (if l < N + 1 then derivative (c l) else 0) + (if l = 0 then 0 else c (l - 1))

lemma step_top (N : ℕ) (c : ℕ → ℝ[X]) : step N c (N + 1) = c N := by
  simp [step]

lemma deriv_step (φ g : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ J) (N : ℕ) (c : ℕ → ℝ[X])
    (hg : ∀ x ∈ J, g x = ∑ l ∈ Finset.range (N + 1), (c l).eval x * iteratedDeriv l φ x) :
    ∀ x ∈ J, deriv g x =
      ∑ l ∈ Finset.range (N + 1 + 1), (step N c l).eval x * iteratedDeriv l φ x := by
  intro x hx
  have hd : ∀ k, DifferentiableAt ℝ (iteratedDeriv k φ) x := by
    intro k
    rw [iteratedDeriv_eq_iterate]
    exact AuxA.diffAt_of_smooth hJ (AuxA.smooth_deriv_iter J hJ φ hφ k) hx
  have hev : g =ᶠ[𝓝 x] fun y =>
      ∑ l ∈ Finset.range (N + 1), (c l).eval y * iteratedDeriv l φ y :=
    Filter.eventually_of_mem (hJ.mem_nhds hx) hg
  have hdk : ∀ k ∈ Finset.range (N + 1),
      DifferentiableAt ℝ (fun y => (c k).eval y * iteratedDeriv k φ y) x :=
    fun k _ => (Polynomial.differentiableAt _).mul (hd k)
  rw [hev.deriv_eq, deriv_fun_sum hdk]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      deriv (fun y => (c k).eval y * iteratedDeriv k φ y) x =
        (derivative (c k)).eval x * iteratedDeriv k φ x +
          (c k).eval x * iteratedDeriv (k + 1) φ x := by
    intro k _
    rw [deriv_fun_mul (Polynomial.differentiableAt _) (hd k), Polynomial.deriv,
      iteratedDeriv_succ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp only [step, eval_add, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ l ∈ Finset.range (N + 1 + 1),
      (if l < N + 1 then derivative (c l) else 0).eval x * iteratedDeriv l φ x =
      ∑ l ∈ Finset.range (N + 1), (derivative (c l)).eval x * iteratedDeriv l φ x := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, if_false, eval_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.1 hk)]
  have e2 : ∑ l ∈ Finset.range (N + 1 + 1),
      (if l = 0 then 0 else c (l - 1)).eval x * iteratedDeriv l φ x =
      ∑ l ∈ Finset.range (N + 1), (c l).eval x * iteratedDeriv (l + 1) φ x := by
    rw [Finset.sum_range_succ']
    simp
  rw [e1, e2]

/-- Coefficients of `D^i (Σ_k p_k φ^(k))`. -/
noncomputable def coef (n : ℕ) (p : ℕ → ℝ[X]) : ℕ → ℕ → ℝ[X]
  | 0 => p
  | i + 1 => step (n + i) (coef n p i)

lemma coef_top (n : ℕ) (p : ℕ → ℝ[X]) : ∀ i, coef n p i (n + i) = p n
  | 0 => rfl
  | i + 1 => by
    show step (n + i) (coef n p i) (n + i + 1) = p n
    rw [step_top]; exact coef_top n p i

lemma iter_eq (φ h : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ J) (n : ℕ) (p : ℕ → ℝ[X])
    (hL : ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k φ x = h x) :
    ∀ i, ∀ x ∈ J, iteratedDeriv i h x =
      ∑ l ∈ Finset.range (n + i + 1), (coef n p i l).eval x * iteratedDeriv l φ x
  | 0 => by
    intro x hx
    rw [iteratedDeriv_zero]
    exact (hL x hx).symm
  | i + 1 => by
    intro x hx
    rw [iteratedDeriv_succ]
    exact deriv_step φ _ J hJ hφ (n + i) (coef n p i) (iter_eq φ h J hJ hφ n p hL i) x hx

end AuxR

/-- Rational coefficients reduce to polynomial ones by clearing denominators. -/
theorem dfinite_of_rational (φ : ℝ → ℝ) (J : Set ℝ) (n : ℕ) (p q : ℕ → ℝ[X])
    (hq : ∀ k ≤ n, ∀ x ∈ J, (q k).eval x ≠ 0) (hpn : p n ≠ 0)
    (h : ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1),
      (p k).eval x / (q k).eval x * iteratedDeriv k φ x = 0) :
    DFiniteOn φ J := by
  rcases J.eq_empty_or_nonempty with hJe | ⟨x0, hx0⟩
  · exact ⟨n, p, hpn, fun x hx => by simp [hJe] at hx⟩
  · classical
    have hqne : ∀ k ≤ n, q k ≠ 0 := fun k hk h0 => hq k hk x0 hx0 (by rw [h0, eval_zero])
    refine ⟨n, fun k => p k * ∏ j ∈ (Finset.range (n + 1)).erase k, q j, ?_, ?_⟩
    · refine mul_ne_zero hpn (Finset.prod_ne_zero_iff.2 fun j hj => hqne j ?_)
      have := Finset.mem_range.1 (Finset.mem_of_mem_erase hj); omega
    · intro x hx
      have hQ : ∀ k ∈ Finset.range (n + 1), (∏ j ∈ Finset.range (n + 1), (q j).eval x) =
          (q k).eval x * ∏ j ∈ (Finset.range (n + 1)).erase k, (q j).eval x :=
        fun k hk => (Finset.mul_prod_erase _ _ hk).symm
      calc ∑ k ∈ Finset.range (n + 1),
            (p k * ∏ j ∈ (Finset.range (n + 1)).erase k, q j).eval x * iteratedDeriv k φ x
          = (∏ j ∈ Finset.range (n + 1), (q j).eval x) * ∑ k ∈ Finset.range (n + 1),
              (p k).eval x / (q k).eval x * iteratedDeriv k φ x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hqk := hq k (by have := Finset.mem_range.1 hk; omega) x hx
            rw [hQ k hk, eval_mul, eval_prod]
            field_simp
        _ = 0 := by rw [h x hx, mul_zero]

/-- An inhomogeneous equation `L φ = h` with `h` D-finite makes `φ` D-finite. -/
theorem dfinite_of_inhomogeneous (φ h : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ J) (hh : DFiniteOn h J) (n : ℕ) (p : ℕ → ℝ[X])
    (hpn : p n ≠ 0)
    (hL : ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k φ x = h x) :
    DFiniteOn φ J := by
  obtain ⟨m, r, hrm, hM⟩ := hh
  classical
  refine ⟨n + m, fun l => ∑ i ∈ Finset.range (m + 1),
    r i * (if l < n + i + 1 then AuxR.coef n p i l else 0), ?_, ?_⟩
  · beta_reduce
    rw [Finset.sum_eq_single m]
    · rw [if_pos (by omega), AuxR.coef_top]; exact mul_ne_zero hrm hpn
    · intro i hi him
      rw [if_neg (by simp only [Finset.mem_range] at hi; omega), mul_zero]
    · intro hm; simp at hm
  · intro x hx
    rw [← hM x hx]
    have hI := fun i => AuxR.iter_eq φ h J hJ hφ n p hL i x hx
    have hext : ∀ i ∈ Finset.range (m + 1),
        ∑ l ∈ Finset.range (n + i + 1), (AuxR.coef n p i l).eval x * iteratedDeriv l φ x =
        ∑ l ∈ Finset.range (n + m + 1),
          if l < n + i + 1 then (AuxR.coef n p i l).eval x * iteratedDeriv l φ x else 0 := by
      intro i hi
      rw [← Finset.sum_filter]
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    symm
    calc ∑ i ∈ Finset.range (m + 1), (r i).eval x * iteratedDeriv i h x
        = ∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + m + 1), (r i).eval x *
            (if l < n + i + 1 then (AuxR.coef n p i l).eval x * iteratedDeriv l φ x
              else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hI i, hext i hi, Finset.mul_sum]
      _ = ∑ l ∈ Finset.range (n + m + 1), ∑ i ∈ Finset.range (m + 1), (r i).eval x *
            (if l < n + i + 1 then (AuxR.coef n p i l).eval x * iteratedDeriv l φ x
              else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [eval_finset_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs
          · rw [eval_mul]; ring
          · simp

namespace AuxR

/-- The energy of the top is smooth at every action of `(0, Is)`, via the local inverse of `δ`. -/
lemma top_contDiffAt (hK : DLMF_19_12_1) (a b : ℝ) (hb : 0 < b) (hab : b < a) (E : ℝ → ℝ)
    (hE : ∀ y ∈ Ioo 0 1, E (topI (a / b) y) = b / 2 * y) :
    ∀ y ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E (topI (a / b) y) := by
  obtain ⟨F, H, hF, hH, hF0, hFH⟩ := hK
  have hκ : 1 < a / b := by rw [lt_div_iff₀ hb]; linarith
  set κ := a / b with hκdef
  have hAt : AnalyticOnNhd ℝ (fun t => AuxE2.wf κ t * (F t / 2)) (Ioo (-1) 1) :=
    (AuxE2.wf_analytic hκ).mul hF.div_const
  have hBt : AnalyticOnNhd ℝ (fun t => AuxE2.wf κ t * H t) (Ioo (-1) 1) :=
    (AuxE2.wf_analytic hκ).mul hH
  obtain ⟨α, β, hα, hβ, hβ0, -, hode⟩ := exists_alpha_beta 1 one_pos _ _ hAt hBt
  have hA0 : 0 < AuxE2.wf κ 0 * (F 0 / 2) := by
    rw [hF0]; exact mul_pos (AuxE2.wf_pos hκ (by norm_num)) (by norm_num)
  let S : Setting := ⟨1, one_pos, α, β, hα, hβ, by rw [hβ0]; exact hA0⟩
  have hSD : ∀ μ ∈ Ioo (0 : ℝ) 1, S.D μ = AuxE2.wf κ μ * ellK (1 - μ) := by
    intro μ hμ
    have h := hode μ ⟨by linarith [hμ.1], hμ.2⟩
    simp only [Setting.D, Setting.A, Setting.B, Setting.Lam, S]
    rw [h.1, h.2, hFH μ hμ]; ring
  have hSDpos : ∀ μ ∈ Ioo (0 : ℝ) 1, 0 < S.D μ := by
    intro μ hμ; rw [hSD μ hμ]
    exact mul_pos (AuxE2.wf_pos hκ hμ.2) (AuxE2.ellK_pos (by linarith [hμ.1]))
  set f : ℝ → ℝ := fun μ => b / 2 * AuxE2.yf κ μ with hfdef
  have hfI : AnalyticOnNhd ℝ f (Ioo 0 1) := by
    intro t ht
    have hne : κ - t ≠ 0 := by linarith [ht.2]
    have : AnalyticAt ℝ (AuxE2.yf κ) t := by
      unfold AuxE2.yf
      exact analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div
        (analyticAt_const.sub analyticAt_id) hne)
    exact analyticAt_const.mul this
  have hderiv0 : ∀ μ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun μ => topI κ (AuxE2.yf κ μ) + S.δ μ) 0 μ := by
    intro μ hμ
    have hμκ : μ < κ := by linarith [hμ.2]
    have hy := AuxE2.yf_mem hκ hμ
    have h1 := (AuxE2.topI_hasDerivAt hκ ⟨by linarith [hy.1], hy.2⟩).comp μ
      (mu_identity_deriv κ μ hκ hμκ : HasDerivAt (AuxE2.yf κ) _ μ)
    have h2 := hasDerivAt_δ S μ hμ
    refine (h1.add h2).congr_deriv ?_
    rw [hSD μ hμ]
    have hm : topM κ (AuxE2.yf κ μ) = 1 - μ := mu_identity_m κ μ hκ hμκ
    have hr : 1 - AuxE2.yf κ μ / κ = (κ - 1) / (κ - μ) := mu_identity_ratio κ μ hκ hμκ
    have hq : 0 < (κ - 1) / (κ - μ) := div_pos (by linarith) (by linarith)
    unfold topU
    rw [hm, hr, Real.rpow_def_of_pos hq]
    unfold AuxE2.wf
    ring
  obtain ⟨Is, hIs⟩ : ∃ Is, ∀ μ ∈ Ioo (0 : ℝ) 1, topI κ (AuxE2.yf κ μ) + S.δ μ = Is :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun μ hμ => (hderiv0 μ hμ).differentiableAt.differentiableWithinAt)
      (fun μ hμ => (hderiv0 μ hμ).deriv)
  have hIs_y : ∀ y ∈ Ioo (0 : ℝ) 1, topI κ y = Is - S.δ (AuxE2.muf κ y) := by
    intro y hy
    have := hIs _ (AuxE2.muf_mem hκ hy)
    rw [AuxE2.yf_muf hκ hy] at this
    linarith
  have hG : ∀ s ∈ Ioo 0 1, (fun t => E (Is - t)) (S.δ s) = f s := by
    intro s hs
    show E (Is - S.δ s) = b / 2 * AuxE2.yf κ s
    rw [← hIs s hs, add_sub_cancel_right]
    exact hE _ (AuxE2.yf_mem hκ hs)
  intro y hy
  have hc := AuxD.contDiffAt_of_comp (S := S) (s1 := 1) (g := fun t => E (Is - t)) le_rfl
    hSDpos hfI hG
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (AuxE2.muf_mem hκ hy)
  have hpt : S.δ (AuxE2.muf κ y) = Is - topI κ y := by rw [hIs_y y hy]; ring
  rw [hpt] at hc
  have hc2 := ContDiffAt.comp (topI κ y) hc
    ((contDiffAt_const (c := Is)).sub contDiffAt_id)
  convert hc2 using 1
  funext u
  simp

end AuxR

/-- Theorem 1 with rational coefficients or a D-finite right-hand side: the energy of the
top satisfies neither kind of equation on any open interval of actions. -/
theorem theorem1_consequences (hK : DLMF_19_12_1) (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    ∃ Is : ℝ, 0 < Is ∧ topI (a / b) '' Ioo 0 1 = Ioo 0 Is ∧
      ∀ E : ℝ → ℝ, (∀ y ∈ Ioo 0 1, E (topI (a / b) y) = b / 2 * y) →
        ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo 0 Is →
          ContDiffOn ℝ (⊤ : ℕ∞) E J ∧
          (∀ (n : ℕ) (p q : ℕ → ℝ[X]), (∀ k ≤ n, ∀ x ∈ J, (q k).eval x ≠ 0) → p n ≠ 0 →
            ¬ ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1),
              (p k).eval x / (q k).eval x * iteratedDeriv k E x = 0) ∧
          (∀ (h : ℝ → ℝ), DFiniteOn h J → ∀ (n : ℕ) (p : ℕ → ℝ[X]), p n ≠ 0 →
            ¬ ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k E x = h x) := by
  obtain ⟨Is, hIs, -, himg, hmain⟩ := theorem1_conditional hK a b hb hab
  refine ⟨Is, hIs, himg, ?_⟩
  intro E hE J hJ hJne hJsub
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) E J := by
    intro t ht
    have ht' : t ∈ topI (a / b) '' Ioo 0 1 := himg ▸ hJsub ht
    obtain ⟨y, hy, rfl⟩ := ht'
    exact (AuxR.top_contDiffAt hK a b hb hab E hE y hy).contDiffWithinAt
  have hnd := (hmain E hE J hJ hJne hJsub).1
  refine ⟨hsm, ?_, ?_⟩
  · intro n p q hq hpn hall
    exact hnd (dfinite_of_rational E J n p q hq hpn hall)
  · intro h hh n p hpn hall
    exact hnd (dfinite_of_inhomogeneous E h J hJ hsm hh n p hpn hall)

end HannayLean

