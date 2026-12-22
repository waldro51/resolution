module

public import Desingularization.LogResolution.UniformizationStates.DenseSubfieldConnectedness
public import Desingularization.LogResolution.AbhyankarInequality.HenselizationDescent
public import Desingularization.LogResolution.AbhyankarInequality.TypeFourSeparableExtension
public import Desingularization.LogResolution.AbhyankarInequality.ArtinSchreierSubextension
public import Desingularization.CompleteValuedFields.SeminormOfRadiusContinuous
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

section AlgebraicOverZMod

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_pow_eq_one_of_isAlgebraic_zmod {S : Type u} [Field S] [Algebra (ZMod p) S] {t : S}
    (ht : IsAlgebraic (ZMod p) t) (h0 : t ≠ 0) : ∃ n, 0 < n ∧ t ^ n = 1 := by
  let K := IntermediateField.adjoin (ZMod p) {t}
  haveI : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  haveI : Finite K := Module.finite_of_finite (ZMod p)
  letI : Fintype K := Fintype.ofFinite K
  let t' : K := IntermediateField.AdjoinSimple.gen (ZMod p) t
  have ht' : t' ≠ 0 := fun h => h0 (by simpa [t'] using congrArg Subtype.val h)
  have h1 := FiniteField.pow_card_sub_one_eq_one t' ht'
  have hc : 1 < Fintype.card K := Fintype.one_lt_card
  refine ⟨Fintype.card K - 1, by omega, ?_⟩
  simpa [t'] using congrArg Subtype.val h1

theorem norm_eq_one_of_isAlgebraic_zmod {S : Type u} [NormedField S] [Algebra (ZMod p) S] {t : S}
    (ht : IsAlgebraic (ZMod p) t) (h0 : t ≠ 0) : ‖t‖ = 1 := by
  obtain ⟨n, hn, h⟩ := exists_pow_eq_one_of_isAlgebraic_zmod ht h0
  have : ‖t‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) hn.ne').mp this

theorem isTrivialOn_algebraicClosure_zmod {S : Type u} [NormedField S] [IsUltrametricDist S] [Algebra (ZMod p) S] :
    Desingularization.LogResolution.Henselization.IsTrivialOn (algebraicClosure (ZMod p) S) S NormedField.valuation := by
  intro c hc
  have h0 : (c : S) ≠ 0 := fun h => hc (Subtype.ext h)
  have := norm_eq_one_of_isAlgebraic_zmod (p := p) (mem_algebraicClosure_iff.mp c.2) h0
  ext; simpa using this

theorem mem_range_of_isAlgebraic_zmod {C S : Type u} [Field C] [Field S] [IsAlgClosed C] [Algebra (ZMod p) C]
    [Algebra (ZMod p) S] (φ : C →+* S) {t : S} (ht : IsAlgebraic (ZMod p) t) :
    t ∈ φ.range := by
  have hm : minpoly (ZMod p) t ≠ 0 := minpoly.ne_zero ht.isIntegral
  set mC := (minpoly (ZMod p) t).map (algebraMap (ZMod p) C)
  have hmC : mC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) C).injective).mpr hm
  have hroots := roots_map_of_injective_of_card_eq_natDegree φ.injective
    (IsAlgClosed.card_roots_eq_natDegree (p := mC))
  have hcomp : φ.comp (algebraMap (ZMod p) C) = algebraMap (ZMod p) S := Subsingleton.elim _ _
  have hmS : mC.map φ = (minpoly (ZMod p) t).map (algebraMap (ZMod p) S) := by
    rw [Polynomial.map_map, hcomp]
  have hmem : t ∈ (mC.map φ).roots := by
    rw [mem_roots (Polynomial.map_ne_zero_iff φ.injective |>.mpr hmC), hmS, IsRoot,
      eval_map_algebraMap, minpoly.aeval]
  rw [← hroots] at hmem
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hmem
  exact ⟨r, hr⟩

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end AlgebraicOverZMod

section TranscendentalConnectedness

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

end TranscendentalConnectedness

section DenseAdjoinConnectedness

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

theorem tensorSpectrum_nonempty_of_amalgamationProperty (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : (tensorSpectrum C N N').Nonempty := by
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ := hAm C N N' (algebraMap C N) (algebraMap C N')
    (fun c => ⟨norm_algebraMap' N c, norm_algebraMap' N' c⟩)
  refine ⟨_, mem_tensorSpectrum_of_ringHom (tensorProductLift f₁ f₂ hc) ?_⟩
  intro a b
  rw [tensorProductLift_tmul, norm_mul, h₁, h₂]

noncomputable instance instNormedAlgebraIntermediateField (F : IntermediateField C N) : NormedAlgebra C F :=
  { (inferInstance : Algebra C F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : N)‖ ≤ ‖c‖ * ‖(x : N)‖
      rw [IntermediateField.coe_smul, norm_smul] }

theorem isConnected_tensorSpectrum_of_dense_adjoin [IsAlgClosed C] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (a : N) (ha : Transcendental C a)
    (hd : ∀ n : N, ∀ ε : ℝ, 0 < ε → ∃ m ∈ IntermediateField.adjoin C {a}, ‖n - m‖ < ε) :
    IsConnected (tensorSpectrum C N N') := by
  set F := IntermediateField.adjoin C {a}
  let a₀ : F := IntermediateField.AdjoinSimple.gen C a
  have hval : ∀ P : C[X], ((aeval a₀ P : F) : N) = aeval a P := fun P =>
    (Polynomial.aeval_algHom_apply F.val a₀ P).symm
  have ha₀ : Transcendental C a₀ := by
    intro h
    apply ha
    obtain ⟨P, hP, e⟩ := h
    exact ⟨P, hP, by rw [← hval, e]; rfl⟩
  have hN : ∀ n : F, ∃ P Q : C[X], n = aeval a₀ P / aeval a₀ Q := by
    intro n
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_simple_iff C (n : N)).mp n.2
    refine ⟨P, Q, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, hval, hval]
    exact e
  have h0 := isConnected_tensorSpectrum_of_transcendental (N' := N') ha₀ hN (tensorSpectrum_nonempty_of_amalgamationProperty hAm)
  refine isConnected_tensorSpectrum_of_dense hAm F.val (fun x => rfl) ?_ h0
  intro l ε hε
  obtain ⟨m, hm, h⟩ := hd l ε hε
  exact ⟨⟨m, hm⟩, h⟩

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end DenseAdjoinConnectedness

section TypeFourConnectedness

section RangeIntermediateField

open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [Algebra C S]
  [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

def rangeIntermediateField (p : ℕ) [Fact p.Prime] (C S : Type u) [Field C] [NormedField S] [Algebra C S] [IsAlgClosed C]
    [Algebra (ZMod p) S] [Algebra (ZMod p) C] : IntermediateField (algebraicClosure (ZMod p) S) S :=
  Subfield.toIntermediateField (algebraMap C S).fieldRange fun c =>
    mem_range_of_isAlgebraic_zmod (p := p) (algebraMap C S) (mem_algebraicClosure_iff.mp c.2)

theorem isAlgClosed_rangeIntermediateField : IsAlgClosed (rangeIntermediateField p C S) := by
  let f : C →+* rangeIntermediateField p C S :=
    { toFun := fun c => ⟨algebraMap C S c, c, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf : Function.Bijective f := ⟨fun a b h => (algebraMap C S).injective
    (congrArg Subtype.val h), fun ⟨x, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
  exact IsAlgClosed.of_ringEquiv C _ (RingEquiv.ofBijective f hf)

end
end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end RangeIntermediateField

section TypeFourPoints

open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

theorem isSeparable_of_separable_of_coeff_mem {K S : Type*} [Field K] [Field S] [Algebra K S] (F : IntermediateField K S)
    {x : S} (P : S[X]) (hP : P.Separable) (hx : P.eval x = 0) (hc : ∀ i, P.coeff i ∈ F) :
    IsSeparable F x := by
  obtain ⟨Q, hQ'⟩ : P ∈ Polynomial.lifts (algebraMap F S) :=
    (lifts_iff_coeff_lifts P).mpr fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩
  have hQ : Q.map (algebraMap F S) = P := hQ'
  have hQs : Q.Separable := (separable_map (algebraMap F S)).mp (by rw [hQ]; exact hP)
  have hQx : aeval x Q = 0 := by rw [aeval_def, ← eval_map, hQ, hx]
  exact hQs.of_dvd (minpoly.dvd F x hQx)

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [IsUltrametricDist S]
  [Algebra C S] [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

theorem isTypeFour_of_forall_exists_lt {T : S} {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖) :
    Desingularization.LogResolution.Henselization.IsTypeFour NormedField.valuation (rangeIntermediateField p C S) T := by
  have hlow : ∀ c : rangeIntermediateField p C S, (⟨δ, hδ.le⟩ : ℝ≥0) ≤ NormedField.valuation (T - (c : S)) := by
    rintro ⟨x, c, rfl⟩
    show δ ≤ ‖T - algebraMap C S c‖
    exact hTδ c
  refine ⟨lt_of_lt_of_le (show (0 : ℝ≥0) < ⟨δ, hδ.le⟩ from hδ) (le_ciInf hlow), ?_⟩
  rintro _ ⟨c, rfl⟩ heq
  obtain ⟨c', hc'⟩ := hTim c
  have h1 : LocalMonomialization.valDist NormedField.valuation T (rangeIntermediateField p C S) ≤
      NormedField.valuation (T - algebraMap C S c') :=
    ciInf_le (OrderBot.bddBelow _) (⟨algebraMap C S c', c', rfl⟩ : rangeIntermediateField p C S)
  rw [← heq] at h1
  have h2 : NormedField.valuation (T - algebraMap C S c') < NormedField.valuation (T - algebraMap C S c) :=
    hc'
  exact absurd h1 (not_le.mpr h2)

theorem mem_rangeIntermediateField_sup_adjoin_of_mem_adjoin {T : S} {y : S} (hy : y ∈ IntermediateField.adjoin C {T}) :
    y ∈ (rangeIntermediateField p C S ⊔ IntermediateField.adjoin (algebraicClosure (ZMod p) S) {T}) := by
  set L := rangeIntermediateField p C S ⊔ IntermediateField.adjoin (algebraicClosure (ZMod p) S) {T}
  have hT : T ∈ L := (le_sup_right : _ ≤ L) (mem_adjoin_simple_self _ T)
  have hA : ∀ P : C[X], aeval T P ∈ L := by
    intro P
    rw [aeval_eq_sum_range]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact L.mul_mem ((le_sup_left : _ ≤ L) ⟨P.coeff i, rfl⟩) (pow_mem hT i)
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff C y).mp hy
  exact L.div_mem (hA P) (hA Q)

end
end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end TypeFourPoints

section TypeFourConnectedness

open Polynomial IntermediateField Desingularization.LogResolution.Henselization
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem exists_connected_intermediateField_of_isTypeFour (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) {C S : Type u} [NormedField C] [NormedField S]
    [IsUltrametricDist S] [IsAlgClosed S] [NormedAlgebra C S] [IsAlgClosed C] [CharP C p]
    (T : S) {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖)
    (s : Finset S) (hs : ∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧
      ∀ i, P.coeff i ∈ IntermediateField.adjoin C {T}) :
    ∃ H : IntermediateField C S, T ∈ H ∧ (∀ x ∈ s, x ∈ H) ∧
      ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
        IsConnected (tensorSpectrum C H N') := by
  letI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra (ZMod p) C := ZMod.algebra C p
  set k := algebraicClosure (ZMod p) S
  haveI : Desingularization.PerfectBaseField k := @Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k _ (IsAlgClosure.isAlgClosed (ZMod p))
  haveI : CharP k p := (algebraMap k S).charP (algebraMap k S).injective p
  set w : Valuation S ℝ≥0 := NormedField.valuation
  have hw : IsTrivialOn k S w := isTrivialOn_algebraicClosure_zmod (p := p)
  have hTow : SeparableExtensionTypeFourHenselization k S w := separableExtensionTypeFourHenselization hw (HenselizationAndApproximation.henselizationHasIsometricConjugates p hw) (HenselizationAndApproximation.isometricConjugatesHenselianUp hw)
    (HenselizationAndApproximation.typeFourPointProperties hw) (containsArtinSchreierExtension_of_isTrivialOn hw) (HenselizationAndApproximation.artinSchreierTypeFourPoint p hw)
  haveI hC' : IsAlgClosed (rangeIntermediateField p C S) := isAlgClosed_rangeIntermediateField
  set L := rangeIntermediateField p C S ⊔ IntermediateField.adjoin k {T}
  set F := HenselizationField.henselizationField w L
  have hLF : ∀ y ∈ L, y ∈ F := fun y hy => HenselizationField.self_subset_henselization w L hy
  have h4 := isTypeFour_of_forall_exists_lt (p := p) hδ hTδ hTim
  obtain ⟨T₁, h41, hH⟩ := hTow (rangeIntermediateField p C S) F T s hC' h4 rfl (fun x hx => by
    obtain ⟨P, hP, hPx, hPc⟩ := hs x hx
    exact isSeparable_of_separable_of_coeff_mem F P hP hPx fun i => hLF _ (mem_rangeIntermediateField_sup_adjoin_of_mem_adjoin (hPc i)))
  set L₁ := rangeIntermediateField p C S ⊔ IntermediateField.adjoin k {T₁}
  set H₁ := HenselizationField.henselizationField w L₁
  let H : IntermediateField C S := Subfield.toIntermediateField H₁.toSubfield fun c =>
    HenselizationField.self_subset_henselization w L₁ ((le_sup_left : _ ≤ L₁) ⟨c, rfl⟩)
  have memH : ∀ y, y ∈ F ⊔ IntermediateField.adjoin k (↑s : Set S) → y ∈ H := by
    intro y hy
    have : y ∈ ((F ⊔ IntermediateField.adjoin k (↑s : Set S) : IntermediateField k S) : Set S) := hy
    rw [hH] at this
    exact this
  refine ⟨H, memH T ((le_sup_left : F ≤ _) (hLF T ((le_sup_right : _ ≤ L)
    (mem_adjoin_simple_self k T)))), fun x hx => memH x ((le_sup_right : _ ≤ F ⊔ _)
      (subset_adjoin k _ hx)), ?_⟩
  intro N' _ _ _
  have hT₁H : T₁ ∈ H :=
    HenselizationField.self_subset_henselization w L₁ ((le_sup_right : _ ≤ L₁) (mem_adjoin_simple_self k T₁))
  let a : H := ⟨T₁, hT₁H⟩
  have hval : ∀ P : C[X], ((aeval a P : H) : S) = aeval T₁ P := fun P =>
    (Polynomial.aeval_algHom_apply H.val a P).symm
  refine isConnected_tensorSpectrum_of_dense_adjoin hAm a ?_ ?_
  · intro halg
    have h1 : IsAlgebraic C T₁ := by
      obtain ⟨P, hP, e⟩ := halg
      exact ⟨P, hP, by rw [← hval, e]; rfl⟩
    haveI : Algebra.IsAlgebraic C (IntermediateField.adjoin C {T₁}) :=
      isAlgebraic_adjoin_simple h1.isIntegral
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin C {T₁})
    have hmem : T₁ ∈ (⊥ : IntermediateField C S) := hbot ▸ mem_adjoin_simple_self C T₁
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hle : LocalMonomialization.valDist w T₁ (rangeIntermediateField p C S) ≤ w (T₁ - T₁) :=
      ciInf_le (OrderBot.bddBelow _) (⟨T₁, c, hc⟩ : rangeIntermediateField p C S)
    rw [sub_self, map_zero] at hle
    exact absurd h41.1 (not_lt.mpr hle)
  · intro n ε hε
    obtain ⟨G, hGc, hG⟩ := (HenselizationAndApproximation.typeFourPointProperties hw (rangeIntermediateField p C S) T₁ hC' h41).2.2.1 (n : S) n.2
      ⟨ε, hε.le⟩ hε
    obtain ⟨P, hP'⟩ : G ∈ Polynomial.lifts (algebraMap C S) :=
      (lifts_iff_coeff_lifts G).mpr fun i => hGc i
    have hP : P.map (algebraMap C S) = G := hP'
    refine ⟨aeval a P, IntermediateField.algebra_adjoin_le_adjoin C {a}
      (Polynomial.aeval_mem_adjoin_singleton C a), ?_⟩
    have : ‖(n : S) - aeval T₁ P‖ < ε := by
      have e : aeval T₁ P = G.eval T₁ := by rw [aeval_def, ← eval_map, hP]
      rw [e]; exact hG
    rw [← hval] at this
    exact this

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end TypeFourConnectedness

end TypeFourConnectedness

section PurelyInseparableConnectedness

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

theorem isConnected_tensorSpectrum_of_restrict_injective (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (hinj : ∀ y₁ ∈ tensorSpectrum C N₂ N', ∀ y₂ ∈ tensorSpectrum C N₂ N',
      (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t)) → y₁ = y₂)
    (h : IsConnected (tensorSpectrum C N N')) : IsConnected (tensorSpectrum C N₂ N') := by
  refine isConnected_of_isPreconnected_fibers (f := fun (y : N₂ ⊗[C] N' → ℝ) t => y (tensorMapLeft f t))
    (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_ h ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
    · intro hx
      obtain ⟨y, hy, e⟩ := exists_comp_tensorMapLeft_eq_of_mem hAm f hf hx
      exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact hinj y₁ h₁ y₂ h₂ ((Set.mem_singleton_iff.mp e₁).trans (Set.mem_singleton_iff.mp e₂).symm)

theorem exists_tensorMapLeft_eq_pow_of_purelyInseparable {p : ℕ} [Fact p.Prime] [CharP C p] [Nontrivial (N₂ ⊗[C] N')] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ m : ℕ, ∃ k : N, f k = l ^ p ^ m) (z : N₂ ⊗[C] N') :
    ∃ m : ℕ, ∃ u : N ⊗[C] N', tensorMapLeft f u = z ^ p ^ m := by
  haveI : CharP (N₂ ⊗[C] N') p :=
    charP_of_injective_algebraMap (algebraMap C (N₂ ⊗[C] N')).injective p
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul l b =>
    obtain ⟨m, k, hk⟩ := hp l
    refine ⟨m, k ⊗ₜ (b ^ p ^ m), ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, ← hk]
    simp [tensorMapLeft]
  | add z w hz hw =>
    obtain ⟨m₁, u₁, h₁⟩ := hz
    obtain ⟨m₂, u₂, h₂⟩ := hw
    refine ⟨m₁ + m₂, u₁ ^ p ^ m₂ + u₂ ^ p ^ m₁, ?_⟩
    rw [add_pow_char_pow, map_add, map_pow, map_pow, h₁, h₂, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, add_comm m₂ m₁]

theorem eq_of_comp_tensorMapLeft_eq_of_purelyInseparable {p : ℕ} [Fact p.Prime] [CharP C p] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ m : ℕ, ∃ k : N, f k = l ^ p ^ m)
    {y₁ y₂ : N₂ ⊗[C] N' → ℝ} (h₁ : y₁ ∈ tensorSpectrum C N₂ N') (h₂ : y₂ ∈ tensorSpectrum C N₂ N')
    (h : (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t))) : y₁ = y₂ := by
  haveI : Nontrivial (N₂ ⊗[C] N') := ⟨⟨0, 1, fun e => by
    have := apply_one_of_mem_tensorSpectrum h₁
    rw [← e, apply_zero_of_mem_tensorSpectrum h₁] at this
    exact zero_ne_one this⟩⟩
  funext z
  obtain ⟨m, u, hu⟩ := exists_tensorMapLeft_eq_pow_of_purelyInseparable (p := p) f hp z
  have e := congrFun h u
  simp only [hu] at e
  have pw : ∀ (y : N₂ ⊗[C] N' → ℝ) (hy : y ∈ tensorSpectrum C N₂ N') (n : ℕ), y (z ^ n) = y z ^ n := by
    intro y hy n
    induction n with
    | zero => simp [apply_one_of_mem_tensorSpectrum hy]
    | succ n ih => rw [pow_succ, apply_mul_of_mem_tensorSpectrum hy, ih, pow_succ]
  rw [pw y₁ h₁, pw y₂ h₂] at e
  exact (pow_left_inj₀ (apply_nonneg_of_mem_tensorSpectrum h₁ z) (apply_nonneg_of_mem_tensorSpectrum h₂ z)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp e

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end PurelyInseparableConnectedness

open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem exists_separable_aeval_pow_eq_zero {C N : Type u} [Field C] [Field N] [Algebra C N] [CharP C p] (a : N) {x : N}
    (hx : IsAlgebraic (adjoin C {a}) x) :
    ∃ (n : ℕ) (g : (adjoin C {a})[X]), g.Separable ∧ aeval (x ^ p ^ n) g = 0 := by
  haveI : CharP N p := charP_of_injective_algebraMap (algebraMap C N).injective p
  haveI : CharP (adjoin C {a}) p :=
    (algebraMap (adjoin C {a}) N).charP (algebraMap (adjoin C {a}) N).injective p
  obtain ⟨n, g, hg, he⟩ := exists_separable_of_irreducible (p := p)
    (minpoly.irreducible hx.isIntegral) (Fact.out : p.Prime).ne_zero
  refine ⟨n, g, hg, ?_⟩
  rw [← expand_aeval, he, minpoly.aeval]

theorem exists_separable_eval_map_pow_eq_zero {C N S : Type u} [Field C] [Field N] [Field S] [Algebra C N] [Algebra C S]
    [CharP C p] (φ : N →ₐ[C] S) (a : N) {x : N} (hx : IsAlgebraic (adjoin C {a}) x) :
    ∃ n : ℕ, ∃ P : S[X], P.Separable ∧ P.eval (φ (x ^ p ^ n)) = 0 ∧
      ∀ i, P.coeff i ∈ adjoin C {φ a} := by
  obtain ⟨n, g, hg, hgx⟩ := exists_separable_aeval_pow_eq_zero (p := p) a hx
  let ψ : adjoin C {a} →+* S := φ.toRingHom.comp (algebraMap (adjoin C {a}) N)
  refine ⟨n, g.map ψ, hg.map, ?_, fun i => ?_⟩
  · rw [eval_map, show φ (x ^ p ^ n) = φ.toRingHom (x ^ p ^ n) from rfl, ← hom_eval₂, ← aeval_def,
      hgx, map_zero]
  · rw [coeff_map]
    have hm : (adjoin C {a}).map φ = adjoin C {φ a} := by
      rw [adjoin_map, Set.image_singleton]
    rw [← hm]
    exact ⟨_, (g.coeff i).2, rfl⟩

theorem exists_pos_le_norm_sub_algebraMap {C N : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
    [CompleteSpace C] {a : N} (ha : a ∉ Set.range (algebraMap C N)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : C, δ ≤ ‖a - algebraMap C N c‖ := by
  have hiso : Isometry (algebraMap C N) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap C N) fun c => norm_algebraMap' N c
  have hcl : IsClosed (Set.range (algebraMap C N)) :=
    (hiso.isUniformInducing.isComplete_range).isClosed
  have : a ∉ closure (Set.range (algebraMap C N)) := by rwa [hcl.closure_eq]
  rw [Metric.mem_closure_iff] at this
  push_neg at this
  obtain ⟨δ, hδ, h⟩ := this
  exact ⟨δ, hδ, fun c => by rw [← dist_eq_norm]; exact h _ ⟨c, rfl⟩⟩

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
