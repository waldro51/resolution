import Desingularization.LogResolution.StableChartRefinement.DominantConstantTerm

section AevalCons

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_algebraMap_le_one (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h1 := hw c hc
    have h2 : ‖algebraMap k Ω c‖₊ = 1 := h1
    rw [← coe_nnnorm, h2]
    simp

theorem norm_aeval_sub_lt_one_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) {m : ℕ} {x x' : Fin m → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hx' : ∀ i, ‖x' i‖ ≤ 1) (hxx : ∀ i, ‖x i - x' i‖ < 1) (P : MvPolynomial (Fin m) k) :
    ‖aeval x P‖ ≤ 1 ∧ ‖aeval x' P‖ ≤ 1 ∧ ‖aeval x P - aeval x' P‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, sub_self, norm_zero]
    exact ⟨norm_algebraMap_le_one hw c, norm_algebraMap_le_one hw c, zero_lt_one⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.1 hQ.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.2.1 hQ.2.1), ?_⟩
    rw [show aeval x P + aeval x Q - (aeval x' P + aeval x' Q) =
      (aeval x P - aeval x' P) + (aeval x Q - aeval x' Q) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hP.1 (norm_nonneg _) (hx i),
      by rw [norm_mul]; exact mul_le_one₀ hP.2.1 (norm_nonneg _) (hx' i), ?_⟩
    rw [show aeval x P * x i - aeval x' P * x' i =
      (aeval x P - aeval x' P) * x i + aeval x' P * (x i - x' i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖aeval x P - aeval x' P‖ * 1 := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hP.2.2
    · rw [norm_mul]
      calc _ ≤ 1 * ‖x i - x' i‖ := mul_le_mul_of_nonneg_right hP.2.1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hxx i

theorem aeval_cons_eq_eval₂_finSuccEquiv {s : ℕ} (z : Ω) (W : Fin s → Ω) (P : MvPolynomial (Fin (s + 1)) k) :
    aeval (Fin.cons z W : Fin (s + 1) → Ω) P =
      Polynomial.eval₂ ((aeval W : MvPolynomial (Fin s) k →ₐ[k] Ω) : MvPolynomial (Fin s) k →+* Ω) z
        (finSuccEquiv k s P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => rw [map_add, map_add, Polynomial.eval₂_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hP, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero]
    | succ j => simp [finSuccEquiv_X_succ]

end PushedPoint
end Desingularization.LogResolution.PushedBall

end AevalCons

section ClosureSubfield

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def closureSubfield (K : IntermediateField k Ω) : Subfield Ω := K.toSubfield.topologicalClosure

theorem mem_closureSubfield_iff {x : Ω} : x ∈ closureSubfield K ↔ x ∈ closure (K : Set Ω) := Iff.rfl

theorem mem_closureSubfield_of_mem {x : Ω} (hx : x ∈ K) : x ∈ closureSubfield K := Subfield.le_topologicalClosure _ hx

def CoeffsMemClosure (K : IntermediateField k Ω) {e : ℕ} (Φ : MvPolynomial (Fin e) Ω) : Prop := ∀ d, Φ.coeff d ∈ closureSubfield K

theorem CoeffsMemClosure.mul {e : ℕ} {Φ Ψ : MvPolynomial (Fin e) Ω} (h1 : CoeffsMemClosure K Φ) (h2 : CoeffsMemClosure K Ψ) : CoeffsMemClosure K (Φ * Ψ) := by
  intro d
  rw [coeff_mul]
  exact sum_mem fun x _ => mul_mem (h1 _) (h2 _)

theorem CoeffsMemClosure.of_C {e : ℕ} {c : Ω} (hc : c ∈ closureSubfield K) : CoeffsMemClosure K (MvPolynomial.C c : MvPolynomial (Fin e) Ω) := by
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem CoeffsMemClosure.one {e : ℕ} : CoeffsMemClosure K (1 : MvPolynomial (Fin e) Ω) := by
  rw [← C_1]
  exact CoeffsMemClosure.of_C (one_mem _)

theorem CoeffsMemClosure.pow {e : ℕ} {Φ : MvPolynomial (Fin e) Ω} (h : CoeffsMemClosure K Φ) (n : ℕ) : CoeffsMemClosure K (Φ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact CoeffsMemClosure.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem CoeffsMemClosure.sum {e : ℕ} {ι : Type*} (s : Finset ι) {Φ : ι → MvPolynomial (Fin e) Ω} (h : ∀ i ∈ s, CoeffsMemClosure K (Φ i)) :
    CoeffsMemClosure K (∑ i ∈ s, Φ i) := by
  intro d
  rw [coeff_sum]
  exact sum_mem fun i hi => h i hi d

theorem CoeffsMemClosure.monomial {e : ℕ} {c : Ω} (hc : c ∈ closureSubfield K) (d₀ : Fin e →₀ ℕ) : CoeffsMemClosure K (MvPolynomial.monomial d₀ c) := by
  intro d
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem norm_coeff_le_norm_eval_of_isGaussTupleOver [CompleteSpace Ω] (hG : RestrictedPowerSeriesGaussNorm.{u}) {e : ℕ} {s' : Fin e → Ω}
    (hs' : IsGaussTupleOver (K.toSubfield : Set Ω) s' 1) (hs1 : ∀ i, ‖s' i‖ ≤ 1) (Φ : MvPolynomial (Fin e) Ω)
    (hΦ : CoeffsMemClosure K Φ) (d : Fin e →₀ ℕ) : ‖Φ.coeff d‖ ≤ ‖eval s' Φ‖ := by
  have ht : Tendsto (fun d => Φ.coeff d) cofinite (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact (Φ.support.finite_toSet.eventually_cofinite_notMem).mono fun d hd => (notMem_support_iff.1 hd).symm
  obtain ⟨d₀, h1, h2⟩ := hG Ω K.toSubfield e s' 1 one_pos le_rfl hs' hs1 (fun d => Φ.coeff d) ht hΦ
  have e1 : (∑' d, Φ.coeff d * ∏ i, s' i ^ d i) = eval s' Φ := by
    rw [tsum_eq_sum (s := Φ.support) (fun d hd => by rw [notMem_support_iff.1 hd, zero_mul]), eval_eq']
  rw [e1] at h1
  have := h2 d
  simp only [one_pow, mul_one] at this h1
  rw [h1]
  exact this

theorem exists_norm_eval_le_norm_coeff {e : ℕ} {s' : Fin e → Ω} (hs1 : ∀ i, ‖s' i‖ ≤ 1) (Φ : MvPolynomial (Fin e) Ω)
    (hΦ : Φ ≠ 0) : ∃ d ∈ Φ.support, ‖eval s' Φ‖ ≤ ‖Φ.coeff d‖ := by
  obtain ⟨d, hd, hmax⟩ := Φ.support.exists_max_image (fun d => ‖Φ.coeff d‖) (support_nonempty.2 hΦ)
  refine ⟨d, hd, ?_⟩
  rw [eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d' hd' => ?_
  rw [norm_mul, norm_prod]
  have hp : ∏ i, ‖s' i ^ d' i‖ ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg _)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
  calc _ ≤ ‖Φ.coeff d'‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hmax d' hd'

end PushedPoint
end Desingularization.LogResolution.PushedBall

end ClosureSubfield

section GaussTupleOverNormIdentity

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_eval_mul_eval_pow_eq_one_of_isGaussTupleOver [CompleteSpace Ω] (hG : RestrictedPowerSeriesGaussNorm.{u}) {e : ℕ} {s' : Fin e → Ω}
    (hs' : IsGaussTupleOver (K.toSubfield : Set Ω) s' 1) (hs1 : ∀ i, ‖s' i‖ ≤ 1)
    (H : MvPolynomial (Fin e) Ω) {m₀ : ℕ} (hm₀ : 0 < m₀) (hH : H.IsHomogeneous m₀) (hHc : CoeffsMemClosure K H)
    (hHn : ‖eval s' H‖ = 1) {κ : Ω} (hκ : κ ∈ closureSubfield K) (hκn : ‖κ‖ = 1) {Nn : ℕ} (hN : 0 < Nn)
    (F : Polynomial Ω) (hF : ∀ j, F.coeff j ∈ K) (hF1 : ∀ j, F.coeff j ≠ 0 → ‖F.coeff j‖ = 1) (hF0 : F ≠ 0) :
    ‖F.eval (κ * (eval s' H) ^ Nn)‖ = 1 := by
  classical
  have hz : ‖κ * (eval s' H) ^ Nn‖ = 1 := by rw [norm_mul, norm_pow, hHn, hκn, one_pow, one_mul]
  have hcoef : ∀ j, ‖F.coeff j‖ ≤ 1 := fun j => by
    by_cases h : F.coeff j = 0
    · rw [h, norm_zero]; exact zero_le_one
    · exact (hF1 j h).le
  apply le_antisymm
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul, norm_pow, hz, one_pow, mul_one]; exact hcoef j
  set Φ : MvPolynomial (Fin e) Ω := ∑ j ∈ F.support, MvPolynomial.C (F.coeff j * κ ^ j) * H ^ (Nn * j) with hΦ
  have hΦe : eval s' Φ = F.eval (κ * (eval s' H) ^ Nn) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, hΦ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, mul_pow, ← pow_mul, pow_mul']
    ring
  have hΦS : CoeffsMemClosure K Φ := CoeffsMemClosure.sum _ fun j _ =>
    (CoeffsMemClosure.of_C (mul_mem (mem_closureSubfield_of_mem (hF j)) (pow_mem hκ j))).mul (hHc.pow _)
  set J := F.natDegree
  have hJ : F.coeff J ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF0
  have hJs : J ∈ F.support := Polynomial.mem_support_iff.2 hJ
  have hterm : ∀ j, (MvPolynomial.C (F.coeff j * κ ^ j) * H ^ (Nn * j) : MvPolynomial (Fin e) Ω) ∈
      homogeneousSubmodule (Fin e) Ω (m₀ * (Nn * j)) := fun j => by
    have := (isHomogeneous_C (Fin e) (F.coeff j * κ ^ j)).mul (hH.pow (Nn * j))
    rw [zero_add] at this; exact this
  have hcomp : homogeneousComponent (m₀ * (Nn * J)) Φ = MvPolynomial.C (F.coeff J * κ ^ J) * H ^ (Nn * J) := by
    rw [hΦ, map_sum]
    rw [Finset.sum_congr rfl fun j _ => homogeneousComponent_of_mem (hterm j)]
    have hiff : ∀ j, (m₀ * (Nn * j) = m₀ * (Nn * J)) ↔ j = J := fun j => by
      constructor
      · intro h; exact Nat.eq_of_mul_eq_mul_left hN (Nat.eq_of_mul_eq_mul_left hm₀ h)
      · rintro rfl; rfl
    rw [Finset.sum_eq_single J (fun j _ hj => if_neg (fun h => hj ((hiff j).1 h.symm))) (fun h => absurd hJs h),
      if_pos rfl]
  have hce : ‖eval s' (homogeneousComponent (m₀ * (Nn * J)) Φ)‖ = 1 := by
    rw [hcomp, eval_mul, eval_C, eval_pow, norm_mul, norm_mul, norm_pow, norm_pow, hF1 J hJ, hκn, hHn]; simp
  have hc0 : homogeneousComponent (m₀ * (Nn * J)) Φ ≠ 0 := fun h0 => by
    rw [h0, map_zero, norm_zero] at hce; exact zero_ne_one hce
  obtain ⟨d, -, hle⟩ := exists_norm_eval_le_norm_coeff hs1 _ hc0
  rw [hce, coeff_homogeneousComponent] at hle
  rw [← hΦe]
  refine hle.trans ?_
  split_ifs
  · exact norm_coeff_le_norm_eval_of_isGaussTupleOver hG hs' hs1 Φ hΦS d
  · rw [norm_zero]; exact norm_nonneg _

end PushedPoint
end Desingularization.LogResolution.PushedBall

end GaussTupleOverNormIdentity
