/- Eqs. (S14)-(S15) of the supplement. -/
import HannayLean.Defs

open Polynomial

namespace HannayLean.AuxA

noncomputable def TqL (q : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := Tq q
  map_add' a b := by simp only [Tq, derivative_add]; ring
  map_smul' c a := by
    simp only [Tq, smul_eq_C_mul, derivative_mul, derivative_C, zero_mul, zero_add,
      RingHom.id_apply]; ring

lemma TqL_apply (q : ℕ) (g : ℝ[X]) : TqL q g = Tq q g := rfl

noncomputable def NL (q : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] := TqL q - algebraMap ℝ _ (q : ℝ)

lemma NL_X_pow_mul (q l : ℕ) (h : ℝ[X]) :
    NL q (X ^ l * h) = X ^ (l + 1) * ((q : ℝ[X]) * h + (1 + X) * ((l : ℝ[X]) * h + X * derivative h)) := by
  simp only [NL, LinearMap.sub_apply, TqL_apply, Module.algebraMap_end_apply, Tq]
  rw [derivative_mul, derivative_X_pow]
  rcases l with _ | l
  · simp [smul_eq_C_mul]; ring
  · simp only [smul_eq_C_mul, Nat.add_sub_cancel]
    simp only [map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
    ring

lemma NL_pow_one (q i : ℕ) : ∃ h : ℝ[X], (NL q ^ i) 1 = X ^ i * h ∧
    h.eval 0 = (ascPochhammer ℝ i).eval (q : ℝ) := by
  induction i with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨h, h1, h2⟩ := ih
    refine ⟨(q : ℝ[X]) * h + (1 + X) * ((i : ℝ[X]) * h + X * derivative h), ?_, ?_⟩
    · rw [pow_succ', Module.End.mul_apply, h1, NL_X_pow_mul]
    · simp [ascPochhammer_succ_eval, h2]; ring


lemma Tq_R_eq (q : ℕ) (P : ℝ[X]) :
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((Tq q)^[j] 1) = aeval (TqL q) P 1 := by
  rw [aeval_eq_sum_range, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Module.End.pow_apply]
  rfl

lemma aeval_taylor (q : ℕ) (P : ℝ[X]) :
    aeval (TqL q) P = ∑ i ∈ (taylor (q : ℝ) P).support, (taylor (q : ℝ) P).coeff i • NL q ^ i := by
  conv_lhs => rw [← sum_taylor_eq P (q : ℝ)]
  rw [Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, map_pow, map_sub, aeval_X, aeval_C, Algebra.smul_def]
  rfl

lemma Tq_coeff_expand (q : ℕ) (P : ℝ[X]) (j : ℕ) :
    (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((Tq q)^[j] 1)).coeff j =
      ∑ i ∈ (taylor (q : ℝ) P).support, (taylor (q : ℝ) P).coeff i * ((NL q ^ i) 1).coeff j := by
  rw [Tq_R_eq, aeval_taylor, LinearMap.coe_sum, Finset.sum_apply, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, coeff_smul, smul_eq_mul]

theorem Tq_lowest_aux (q : ℕ) (P : ℝ[X]) :
    let R := ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((Tq q)^[j] 1)
    let k := P.rootMultiplicity (q : ℝ)
    (∀ i < k, R.coeff i = 0) ∧
      R.coeff k = (taylor (q : ℝ) P).coeff k * (ascPochhammer ℝ k).eval (q : ℝ) := by
  intro R k
  have hk : k = (taylor (q : ℝ) P).natTrailingDegree := by
    simp only [k, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hc : ∀ i < k, (taylor (q : ℝ) P).coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hi)
  have hN : ∀ i j, j < i → ((NL q ^ i) 1).coeff j = 0 := by
    intro i j hji
    obtain ⟨h, h1, -⟩ := NL_pow_one q i
    rw [h1, coeff_X_pow_mul', if_neg (by omega)]
  constructor
  · intro j hj
    simp only [R]
    rw [Tq_coeff_expand]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hik : i < k
    · rw [hc i hik, zero_mul]
    · rw [hN i j (by omega), mul_zero]
  · simp only [R]
    rw [Tq_coeff_expand, Finset.sum_eq_single k]
    · obtain ⟨h, h1, h2⟩ := NL_pow_one q k
      rw [h1, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, h2]
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with h | h
      · rw [hc i h, zero_mul]
      · rw [hN i k h, mul_zero]
    · intro hk'
      rw [notMem_support_iff.mp hk', zero_mul]

end HannayLean.AuxA

namespace HannayLean

open HannayLean.AuxA

/-- Eq. (S15): the lowest term of `P(T_q) 1`.  With `k` the order of vanishing of `P` at `q`,
`P(T_q)1 = P^{(k)}(q)/k! · q(q+1)⋯(q+k-1) · x^k + (higher powers of x)`, where `x = 1/w`. -/
theorem Tq_poly_one_lowest (q : ℕ) (hq : 1 ≤ q) (P : ℝ[X]) (hP : P ≠ 0) :
    let R := ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((Tq q)^[j] 1)
    let k := P.rootMultiplicity (q : ℝ)
    (∀ i < k, R.coeff i = 0) ∧
      R.coeff k = (derivative^[k] P).eval (q : ℝ) / (k.factorial : ℝ) *
        (ascPochhammer ℝ k).eval (q : ℝ) := by
  intro R k
  obtain ⟨h1, h2⟩ := Tq_lowest_aux q P
  refine ⟨h1, ?_⟩
  have hd := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) P
  rw [LinearMap.coe_smul, Pi.smul_apply] at hd
  rw [h2, taylor_coeff, ← hd, eval_smul, nsmul_eq_mul]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rfl

/-- Eq. (S15), consequence: no nonzero polynomial in `T_q` kills `1`. -/
theorem Tq_poly_one_ne_zero (q : ℕ) (hq : 1 ≤ q) (P : ℝ[X]) (hP : P ≠ 0) :
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((Tq q)^[j] 1) ≠ 0 := by
  intro h0
  obtain ⟨-, h2⟩ := Tq_lowest_aux q P
  rw [h0, coeff_zero] at h2
  have hk : P.rootMultiplicity (q : ℝ) = (taylor (q : ℝ) P).natTrailingDegree := by
    simp only [rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hT : taylor (q : ℝ) P ≠ 0 := by rwa [ne_eq, taylor_eq_zero]
  have hc : (taylor (q : ℝ) P).coeff (P.rootMultiplicity (q : ℝ)) ≠ 0 := by
    rw [hk]; exact mt trailingCoeff_eq_zero.mp hT
  have hpos : 0 < (ascPochhammer ℝ (P.rootMultiplicity (q : ℝ))).eval (q : ℝ) :=
    ascPochhammer_pos _ _ (by exact_mod_cast hq)
  exact mul_ne_zero hc hpos.ne' h2.symm

end HannayLean

