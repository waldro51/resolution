module

public import Desingularization.CompleteValuedFields.SeminormOfRadiusContinuous
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected

@[expose] public section

section EvalAtTmulOne

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

theorem eq_of_map_mul_of_eq_on_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] (F₁ F₂ : K[X] → ℝ)
    (h₁ : ∀ p q, F₁ (p * q) = F₁ p * F₁ q) (h₂ : ∀ p q, F₂ (p * q) = F₂ p * F₂ q)
    (hC : ∀ c, F₁ (C c) = F₂ (C c)) (hX : ∀ c, F₁ (X - C c) = F₂ (X - C c)) (P : K[X]) :
    F₁ P = F₂ P := by
  have hm : ∀ s : Multiset K, F₁ (s.map fun a => X - C a).prod = F₂ (s.map fun a => X - C a).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using hC 1
    | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, h₁, h₂, ih, hX]
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P)),
    h₁, h₂, hC, hm]

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N']

noncomputable def evalAtTmulOne (a : N) : N'[X] →+* N ⊗[C] N' :=
  eval₂RingHom (Algebra.TensorProduct.includeRight : N' →ₐ[C] N ⊗[C] N').toRingHom (a ⊗ₜ 1)

theorem evalAtTmulOne_C (a : N) (b : N') : evalAtTmulOne (C := C) a (Polynomial.C b) = (1 : N) ⊗ₜ b := by
  simp [evalAtTmulOne]

theorem evalAtTmulOne_X (a : N) : evalAtTmulOne (C := C) (N' := N') a X = a ⊗ₜ 1 := by simp [evalAtTmulOne]

theorem evalAtTmulOne_map (a : N) (P : C[X]) :
    evalAtTmulOne (C := C) (N' := N') a (P.map (algebraMap C N')) = (aeval a P) ⊗ₜ (1 : N') := by
  have h1 : evalAtTmulOne (C := C) (N' := N') a (P.map (algebraMap C N')) = aeval (a ⊗ₜ[C] (1 : N')) P := by
    rw [evalAtTmulOne, coe_eval₂RingHom, eval₂_map, aeval_def]
    congr 1
    ext c
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  rw [h1]
  have := Polynomial.aeval_algHom_apply
    (Algebra.TensorProduct.includeLeft : N →ₐ[C] N ⊗[C] N') a P
  simpa using this

theorem evalAtTmulOne_X_sub_C (a : N) (c : C) :
    evalAtTmulOne (C := C) (N' := N') a (X - Polynomial.C (algebraMap C N' c)) =
      (a - algebraMap C N c) ⊗ₜ (1 : N') := by
  have := evalAtTmulOne_map (C := C) (N' := N') a (X - Polynomial.C c)
  simpa using this

theorem isMulUltrametricSeminorm_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') : Desingularization.NonarchimedeanAnalysis.DiscSeminorms.IsMulUltrametricSeminorm x ∧ x 1 = 1 := by
  obtain ⟨hm, hna, ht⟩ := hx
  have h0 : x 0 = 0 := by
    have := ht 0 1; rw [TensorProduct.zero_tmul] at this; simpa using this
  have h1 : x 1 = 1 := by
    have := ht 1 1; rw [Algebra.TensorProduct.one_def] at *; simpa using this
  have hneg1 : x (-1) = 1 := by
    have := ht (-1) 1
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def] at this; simpa using this
  have hneg : ∀ z, x (-z) = x z := fun z => by rw [neg_eq_neg_one_mul, hm, hneg1, one_mul]
  refine ⟨⟨h0, fun z => ?_, hm, hna, hneg⟩, h1⟩
  have := hna z (-z)
  rw [add_neg_cancel, h0, hneg, max_self] at this
  exact this

variable (a : N) {x : N ⊗[C] N' → ℝ}

theorem apply_evalAtTmulOne_C (hx : x ∈ tensorSpectrum C N N') (b : N') : x (evalAtTmulOne (C := C) a (Polynomial.C b)) = ‖b‖ := by
  rw [evalAtTmulOne_C, hx.2.2]; simp

theorem apply_evalAtTmulOne_X_sub_C (hx : x ∈ tensorSpectrum C N N') (c : C) :
    x (evalAtTmulOne (C := C) a (X - Polynomial.C (algebraMap C N' c))) = ‖a - algebraMap C N c‖ := by
  rw [evalAtTmulOne_X_sub_C, hx.2.2]; simp

theorem apply_evalAtTmulOne_map (hx : x ∈ tensorSpectrum C N N') (P : C[X]) :
    x (evalAtTmulOne (C := C) a (P.map (algebraMap C N'))) = ‖aeval a P‖ := by
  rw [evalAtTmulOne_map, hx.2.2]; simp

end
end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end EvalAtTmulOne

section DistanceToBaseField

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N) {x : N ⊗[C] N' → ℝ}

noncomputable def distToBaseField : ℝ := ⨅ c : C, ‖a - algebraMap C N c‖

theorem distToBaseField_nonneg : 0 ≤ distToBaseField (C := C) a := Real.iInf_nonneg fun _ => norm_nonneg _

theorem distToBaseField_le_norm_sub (c : C) : distToBaseField (C := C) a ≤ ‖a - algebraMap C N c‖ :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ c

theorem seminormOfRadius_map [IsAlgClosed C] (hx : x ∈ tensorSpectrum C N N') {r : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) (P : C[X]) :
    Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r (P.map (algebraMap C N')) = ‖aeval a P‖ := by
  obtain ⟨hv, hv1⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  refine eq_of_map_mul_of_eq_on_X_sub_C (fun P => Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r (P.map (algebraMap C N')))
    (fun P => ‖aeval a P‖) (fun p q => by simp only [Polynomial.map_mul, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr])
    (fun p q => by simp only [map_mul, norm_mul]) (fun c => ?_) (fun c => ?_) P
  · simp only [map_C, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_C hv hr, apply_evalAtTmulOne_C a hx, aeval_C, norm_algebraMap']
  · rw [Polynomial.map_sub, map_X, map_C, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_X_sub_C hv hv1 hr, apply_evalAtTmulOne_X_sub_C a hx, map_sub, aeval_X,
      aeval_C]
    exact max_eq_left (hρ c)

theorem seminormOfRadius_distToBaseField_eq {y : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (hy : y ∈ tensorSpectrum C N N') (f : N'[X]) :
    Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x (distToBaseField (C := C) a) f = Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) y (distToBaseField (C := C) a) f := by
  obtain ⟨hv, hv1⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  obtain ⟨hw, hw1⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hy
  have hE : Set.EqOn (fun r => Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r f)
      (fun r => Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) y r f) (Set.Ioi (distToBaseField (C := C) a)) := by
    intro r hr
    have hr' : distToBaseField (C := C) a < r := hr
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hr'
    have h0 : 0 ≤ r := (distToBaseField_nonneg a).trans hr'.le
    simp only
    rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_eq_gaussNorm_taylor hv hv1 h0 (algebraMap C N' c) (by rw [apply_evalAtTmulOne_X_sub_C a hx]; exact hc.le),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_eq_gaussNorm_taylor hw hw1 h0 (algebraMap C N' c) (by rw [apply_evalAtTmulOne_X_sub_C a hy]; exact hc.le)]
    congr 1
    funext b
    rw [apply_evalAtTmulOne_C a hx, apply_evalAtTmulOne_C a hy]
  have := hE.closure (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.continuous_seminormOfRadius f) (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.continuous_seminormOfRadius f)
  rw [closure_Ioi] at this
  exact this (Set.mem_Ici.mpr le_rfl)

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end DistanceToBaseField

section RationalFunctionRepresentation

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N)

theorem exists_eq_aeval_div_aeval_ne_zero (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (n : N) :
    ∃ P Q : C[X], aeval a Q ≠ 0 ∧ n = aeval a P / aeval a Q := by
  obtain ⟨P, Q, h⟩ := hN n
  by_cases hQ : aeval a Q = 0
  · exact ⟨0, 1, by simp, by rw [h, hQ, div_zero]; simp⟩
  · exact ⟨P, Q, hQ, h⟩

theorem exists_mul_evalAtTmulOne_eq_evalAtTmulOne (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (z : N ⊗[C] N') :
    ∃ Q : C[X], aeval a Q ≠ 0 ∧ ∃ f : N'[X],
      z * evalAtTmulOne (C := C) (N' := N') a (Q.map (algebraMap C N')) = evalAtTmulOne a f := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, by simp, 0, by simp⟩
  | tmul n b =>
    obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval_ne_zero a hN n
    refine ⟨Q, hQ, P.map (algebraMap C N') * Polynomial.C b, ?_⟩
    rw [map_mul, evalAtTmulOne_map, evalAtTmulOne_map, evalAtTmulOne_C, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, div_mul_cancel₀ _ hQ]
    simp
  | add z w hz hw =>
    obtain ⟨Q₁, h₁, f₁, e₁⟩ := hz
    obtain ⟨Q₂, h₂, f₂, e₂⟩ := hw
    refine ⟨Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂,
      f₁ * Q₂.map (algebraMap C N') + f₂ * Q₁.map (algebraMap C N'), ?_⟩
    rw [Polynomial.map_mul, map_mul, map_add, map_mul, map_mul, ← e₁, ← e₂]
    ring

theorem evalAtTmulOne_injective (ha : Transcendental C a) :
    Function.Injective (evalAtTmulOne (C := C) (N' := N') a) := by
  let e1 := polyEquivTensor C N'
  let L := LinearMap.lTensor N' (aeval (R := C) a).toLinearMap
  let cm := Algebra.TensorProduct.comm C N' N
  have hL : Function.Injective L :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (transcendental_iff_injective.mp ha)
  let M := Algebra.TensorProduct.map (AlgHom.id C N') (aeval (R := C) a)
  have hML : ∀ w, M w = L w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b q => simp [M, L]
    | add w w' h h' => rw [map_add, map_add, h, h']
  have hM : Function.Injective M := fun w w' h => hL (by rw [← hML, ← hML, h])
  have key : ∀ f : N'[X], evalAtTmulOne (C := C) (N' := N') a f = cm (M (e1 f)) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalAtTmulOne_C, evalAtTmulOne_X, map_mul, map_pow, map_mul,
        map_pow]
      simp [e1, M, cm, Algebra.TensorProduct.tmul_pow]
  intro f g h
  rw [key, key] at h
  exact e1.injective (hM (cm.injective h))

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end RationalFunctionRepresentation

section PointAtRadius

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N) (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q)

noncomputable def denominator (z : N ⊗[C] N') : C[X] := Classical.choose (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)

noncomputable def numerator (z : N ⊗[C] N') : N'[X] :=
  Classical.choose (Classical.choose_spec (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)).2

theorem aeval_denominator_ne_zero (z : N ⊗[C] N') : aeval a (denominator a hN z) ≠ 0 :=
  (Classical.choose_spec (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)).1

theorem mul_evalAtTmulOne_denominator_eq_numerator (z : N ⊗[C] N') :
    z * evalAtTmulOne (C := C) (N' := N') a ((denominator a hN z).map (algebraMap C N')) = evalAtTmulOne a (numerator a hN z) :=
  Classical.choose_spec (Classical.choose_spec (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)).2

noncomputable def pointAtRadius (x : N ⊗[C] N' → ℝ) (r : ℝ) (z : N ⊗[C] N') : ℝ :=
  Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r (numerator a hN z) / ‖aeval a (denominator a hN z)‖

variable {a hN} {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointAtRadius_eq_seminormOfRadius_div [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) (z : N ⊗[C] N') (Q : C[X]) (hQ : aeval a Q ≠ 0)
    (f : N'[X]) (hf : z * evalAtTmulOne (C := C) (N' := N') a (Q.map (algebraMap C N')) = evalAtTmulOne a f) :
    pointAtRadius a hN x r z = Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r f / ‖aeval a Q‖ := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  have e : numerator a hN z * Q.map (algebraMap C N') = f * (denominator a hN z).map (algebraMap C N') := by
    apply evalAtTmulOne_injective a ha
    rw [map_mul, map_mul, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z, ← hf]; ring
  have e2 := congrArg (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r) e
  rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, seminormOfRadius_map a hx hr hρ, seminormOfRadius_map a hx hr hρ] at e2
  rw [pointAtRadius, div_eq_div_iff (norm_ne_zero_iff.mpr (aeval_denominator_ne_zero a hN z)) (norm_ne_zero_iff.mpr hQ), e2]

theorem pointAtRadius_zero (hx : x ∈ tensorSpectrum C N N') : pointAtRadius a hN x 0 = x := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  funext z
  rw [pointAtRadius, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_zero hv, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z, hx.1, apply_evalAtTmulOne_map a hx, mul_div_assoc,
    div_self (norm_ne_zero_iff.mpr (aeval_denominator_ne_zero a hN z)), mul_one]

theorem continuous_pointAtRadius : Continuous fun r => pointAtRadius a hN x r := by
  refine continuous_pi fun z => ?_
  exact (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.continuous_seminormOfRadius _).div_const _

theorem pointAtRadius_distToBaseField_eq {y : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (hy : y ∈ tensorSpectrum C N N') :
    pointAtRadius a hN x (distToBaseField (C := C) a) = pointAtRadius a hN y (distToBaseField (C := C) a) := by
  funext z
  rw [pointAtRadius, pointAtRadius, seminormOfRadius_distToBaseField_eq a hx hy]

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end PointAtRadius

section TranscendentalConnectedness

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointAtRadius_mem_tensorSpectrum [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) : pointAtRadius a hN x r ∈ tensorSpectrum C N N' := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  have q1 := fun z : N ⊗[C] N' => aeval_denominator_ne_zero a hN z
  refine ⟨fun z w => ?_, fun z w => ?_, fun n b => ?_⟩
  · rw [pointAtRadius_eq_seminormOfRadius_div ha hx hr hρ (z * w) (denominator a hN z * denominator a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w)) (numerator a hN z * numerator a hN w) (by
        rw [Polynomial.map_mul, map_mul, map_mul, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z, ← mul_evalAtTmulOne_denominator_eq_numerator a hN w]; ring),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, map_mul, norm_mul, pointAtRadius, pointAtRadius]
    ring
  · have hA := norm_pos_iff.mpr (q1 z)
    have hB := norm_pos_iff.mpr (q1 w)
    rw [pointAtRadius_eq_seminormOfRadius_div ha hx hr hρ (z + w) (denominator a hN z * denominator a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w))
        (numerator a hN z * (denominator a hN w).map (algebraMap C N') +
          numerator a hN w * (denominator a hN z).map (algebraMap C N')) (by
        rw [Polynomial.map_mul, map_mul, map_add, map_mul, map_mul, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z,
          ← mul_evalAtTmulOne_denominator_eq_numerator a hN w]; ring), pointAtRadius, pointAtRadius, map_mul, norm_mul]
    have h1 := Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_add_le (ι := evalAtTmulOne (C := C) (N' := N') a) hv hr
      (numerator a hN z * (denominator a hN w).map (algebraMap C N'))
      (numerator a hN w * (denominator a hN z).map (algebraMap C N'))
    rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, seminormOfRadius_map a hx hr hρ, seminormOfRadius_map a hx hr hρ] at h1
    rw [div_le_iff₀ (mul_pos hA hB)]
    refine h1.trans (le_of_eq ?_)
    rw [max_mul_of_nonneg _ _ (mul_pos hA hB).le]
    congr 1 <;> field_simp
  · obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval_ne_zero a hN n
    rw [pointAtRadius_eq_seminormOfRadius_div ha hx hr hρ _ Q hQ (P.map (algebraMap C N') * Polynomial.C b) (by
        rw [map_mul, evalAtTmulOne_map, evalAtTmulOne_map, evalAtTmulOne_C, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, div_mul_cancel₀ _ hQ]; simp),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, seminormOfRadius_map a hx hr hρ, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_C hv hr, apply_evalAtTmulOne_C a hx, norm_div]
    ring

theorem isConnected_tensorSpectrum_of_transcendental [IsAlgClosed C] (ha : Transcendental C a)
    (hN' : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (hne : (tensorSpectrum C N N').Nonempty) :
    IsConnected (tensorSpectrum C N N') := by
  obtain ⟨x₀, hx₀⟩ := hne
  set hN := hN'
  refine ⟨⟨x₀, hx₀⟩, isPreconnected_of_forall (pointAtRadius a hN x₀ (distToBaseField (C := C) a)) fun y hy => ?_⟩
  have hI : ∀ r ∈ Set.Icc 0 (distToBaseField (C := C) a), pointAtRadius a hN y r ∈ tensorSpectrum C N N' := fun r hr =>
    pointAtRadius_mem_tensorSpectrum ha hy hr.1 fun c => hr.2.trans (distToBaseField_le_norm_sub a c)
  refine ⟨(fun r => pointAtRadius a hN y r) '' Set.Icc 0 (distToBaseField (C := C) a), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hI r hr
  · exact ⟨distToBaseField (C := C) a, ⟨distToBaseField_nonneg a, le_rfl⟩, pointAtRadius_distToBaseField_eq hy hx₀⟩
  · exact ⟨0, ⟨le_rfl, distToBaseField_nonneg a⟩, pointAtRadius_zero hy⟩
  · exact isPreconnected_Icc.image _ continuous_pointAtRadius.continuousOn

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end TranscendentalConnectedness
