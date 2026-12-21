module

public import Desingularization.CompleteValuedFields.BoundedUltrametricSeminorm
public import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient

@[expose] public section

section UltrametricNormOfValuation

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.IsometricAmalgamation

noncomputable def valuationOfMultiplicative {T : Type*} [CommRing T] {ν μ : T → ℝ} (h : Desingularization.NonarchimedeanAnalysis.Amalgamation.IsBoundedUltrametricSeminorm ν μ)
    (hm : ∀ x y, μ (x * y) = μ x * μ y) : Valuation T ℝ≥0 where
  toFun x := (μ x).toNNReal
  map_zero' := by simp [h.zero]
  map_one' := by simp [h.one]
  map_mul' x y := by rw [hm, Real.toNNReal_mul (h.nonneg x)]
  map_add_le_max' x y := by
    rcases le_max_iff.1 (h.add x y) with h1 | h1
    · exact le_max_of_le_left (Real.toNNReal_le_toNNReal h1)
    · exact le_max_of_le_right (Real.toNNReal_le_toNNReal h1)

theorem valuationOfMultiplicative_apply {T : Type*} [CommRing T] {ν μ : T → ℝ} (h : Desingularization.NonarchimedeanAnalysis.Amalgamation.IsBoundedUltrametricSeminorm ν μ)
    (hm : ∀ x y, μ (x * y) = μ x * μ y) (x : T) : (valuationOfMultiplicative h hm x : ℝ) = μ x :=
  Real.coe_toNNReal _ (h.nonneg x)

theorem exists_ultrametric_normedField_of_valuation {T : Type u} [CommRing T] (w : Valuation T ℝ≥0) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (φ : T →+* K),
      ∀ x, ‖φ x‖ = (w x : ℝ) := by
  set D := T ⧸ w.supp
  set w' : Valuation D ℝ≥0 := w.onQuot le_rfl with hw'
  have hS : nonZeroDivisors D ≤ w'.supp.primeCompl := by
    intro s hs
    change s ∉ w'.supp
    rw [hw', Valuation.supp_quot_supp]
    intro h0
    exact nonZeroDivisors.ne_zero hs h0
  set w'' := w'.extendToLocalization hS (FractionRing D)
  refine ⟨Desingularization.LogResolution.Henselization.SpectralValuation.WithValuationAbs w'', inferInstance, inferInstance,
    (WithAbs.equiv _).symm.toRingHom.comp ((algebraMap D (FractionRing D)).comp
      (Ideal.Quotient.mk _)), fun x => ?_⟩
  rw [Desingularization.LogResolution.Henselization.SpectralValuation.norm_withValuationAbs]
  change ((w'' (algebraMap D (FractionRing D) (Ideal.Quotient.mk _ x)) : ℝ≥0) : ℝ) = w x
  rw [Valuation.extendToLocalization_apply_map_apply]
  have key := congrArg (fun v : Valuation T ℝ≥0 => v x)
    (Valuation.onQuot_comap_eq w (le_refl w.supp))
  rw [Valuation.comap_apply] at key
  rw [hw', key]

end Desingularization.LogResolution.AlgClosedValuedFields.IsometricAmalgamation

end UltrametricNormOfValuation

section CompleteIsometricAmalgamation

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.IsometricAmalgamation

theorem exists_isometric_amalgamation_of_completeSpace {R A B : Type u} [NormedField R] [CompleteSpace R] [NormedField A]
    [NormedField B] [IsUltrametricDist A] [IsUltrametricDist B] [Algebra R A] [Algebra R B]
    (hA : ∀ c : R, ‖algebraMap R A c‖ = ‖c‖) (hB : ∀ c : R, ‖algebraMap R B c‖ = ‖c‖) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (fA : A →+* K) (fB : B →+* K),
      (∀ x, ‖fA x‖ = ‖x‖) ∧ (∀ x, ‖fB x‖ = ‖x‖) ∧
        fA.comp (algebraMap R A) = fB.comp (algebraMap R B) := by
  have hν : Desingularization.NonarchimedeanAnalysis.Amalgamation.IsBoundedUltrametricSeminorm (Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm (R := R) (A := A) (B := B)) Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm :=
    ⟨Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_nonneg, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_zero, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_neg, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_add_le_max, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_mul_le, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_one hA hB,
      fun _ => le_rfl⟩
  obtain ⟨μ, hμ, hm⟩ := Desingularization.NonarchimedeanAnalysis.Amalgamation.exists_multiplicative_isBoundedUltrametricSeminorm _ hν
  obtain ⟨K, _, _, φ, hφ⟩ := exists_ultrametric_normedField_of_valuation (valuationOfMultiplicative hμ hm)
  have hunit : ∀ (u u' : A ⊗[R] B) (r : ℝ), 0 < r → u * u' = 1 → μ u ≤ r → μ u' ≤ r⁻¹ →
      μ u = r := by
    intro u u' r hr h1 hu hu'
    refine le_antisymm hu ?_
    have := hm u u'
    rw [h1, hμ.one] at this
    have h0 : 0 ≤ μ u := hμ.nonneg u
    calc r = r * 1 := (mul_one r).symm
      _ = r * (μ u * μ u') := by rw [this]
      _ ≤ r * (μ u * r⁻¹) := by gcongr
      _ = μ u := by field_simp
  have hleft : ∀ a : A, μ (a ⊗ₜ[R] (1 : B)) = ‖a‖ := by
    intro a
    by_cases ha : a = 0
    · rw [ha, TensorProduct.zero_tmul, hμ.zero, norm_zero]
    refine hunit _ (a⁻¹ ⊗ₜ[R] (1 : B)) _ (norm_pos_iff.2 ha) ?_ ?_ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ ha, mul_one,
        Algebra.TensorProduct.one_def]
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, mul_one]))
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, mul_one, norm_inv]))
  have hright : ∀ b : B, μ ((1 : A) ⊗ₜ[R] b) = ‖b‖ := by
    intro b
    by_cases hb : b = 0
    · rw [hb, TensorProduct.tmul_zero, hμ.zero, norm_zero]
    refine hunit _ ((1 : A) ⊗ₜ[R] b⁻¹) _ (norm_pos_iff.2 hb) ?_ ?_ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hb, mul_one,
        Algebra.TensorProduct.one_def]
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, one_mul]))
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, one_mul, norm_inv]))
  refine ⟨K, inferInstance, inferInstance, φ.comp Algebra.TensorProduct.includeLeftRingHom,
    φ.comp (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom, fun a => ?_,
    fun b => ?_, ?_⟩
  · rw [RingHom.comp_apply, hφ, valuationOfMultiplicative_apply, Algebra.TensorProduct.includeLeftRingHom_apply, hleft]
  · rw [RingHom.comp_apply, hφ, valuationOfMultiplicative_apply]
    change μ ((1 : A) ⊗ₜ[R] b) = ‖b‖
    exact hright b
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    change φ (algebraMap R A c ⊗ₜ[R] (1 : B)) = φ ((1 : A) ⊗ₜ[R] algebraMap R B c)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Desingularization.LogResolution.AlgClosedValuedFields.IsometricAmalgamation

end CompleteIsometricAmalgamation

section IsometricAmalgamation

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem isAlgClosedClosure : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u} := Desingularization.NonarchimedeanAnalysis.Amalgamation.isAlgClosedClosure

theorem existsIsometricCompleteAlgClosed : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u} := Desingularization.NonarchimedeanAnalysis.Amalgamation.existsIsometricCompleteAlgClosed

theorem amalgamationProperty : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u} := by
  intro N N₁ N₂ _ _ _ _ _ g₁ g₂ hg
  obtain ⟨S₁, _, _, _, _, e₁, he₁⟩ := existsIsometricCompleteAlgClosed N₁
  obtain ⟨S₂, _, _, _, _, e₂, he₂⟩ := existsIsometricCompleteAlgClosed N₂
  set k₁ := e₁.comp g₁ with hk₁
  set k₂ := e₂.comp g₂ with hk₂
  have hk₁n : ∀ x, ‖k₁ x‖ = ‖x‖ := fun x => by rw [hk₁, RingHom.comp_apply, he₁, (hg x).1]
  have hk₂n : ∀ x, ‖k₂ x‖ = ‖x‖ := fun x => by rw [hk₂, RingHom.comp_apply, he₂, (hg x).2]
  have hk₁c : Continuous k₁ := (AddMonoidHomClass.isometry_of_norm k₁ hk₁n).continuous
  have hk₂c : Continuous k₂ := (AddMonoidHomClass.isometry_of_norm k₂ hk₂n).continuous
  set h₁ := UniformSpace.Completion.extensionHom k₁ hk₁c with hh₁
  set h₂ := UniformSpace.Completion.extensionHom k₂ hk₂c with hh₂
  have hiso : ∀ {S : Type u} [NormedField S] [CompleteSpace S] (k : N →+* S) (hk : ∀ x, ‖k x‖ = ‖x‖)
      (hc : Continuous k) (x : UniformSpace.Completion N),
      ‖UniformSpace.Completion.extensionHom k hc x‖ = ‖x‖ := by
    intro S _ _ k hk hc x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_extension)
        continuous_norm) fun a => ?_
    rw [UniformSpace.Completion.extensionHom_coe, hk, UniformSpace.Completion.norm_coe]
  letI : Algebra (UniformSpace.Completion N) S₁ := h₁.toAlgebra
  letI : Algebra (UniformSpace.Completion N) S₂ := h₂.toAlgebra
  obtain ⟨K, _, _, fA, fB, hA, hB, hAB⟩ :=
    IsometricAmalgamation.exists_isometric_amalgamation_of_completeSpace (R := UniformSpace.Completion N) (A := S₁) (B := S₂)
      (fun c => hiso k₁ hk₁n hk₁c c) (fun c => hiso k₂ hk₂n hk₂c c)
  obtain ⟨S, _, _, _, _, eK, heK⟩ := existsIsometricCompleteAlgClosed K
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, (eK.comp fA).comp e₁,
    (eK.comp fB).comp e₂, fun x => by simp only [RingHom.comp_apply, heK, hA, he₁],
    fun x => by simp only [RingHom.comp_apply, heK, hB, he₂], ?_⟩
  refine RingHom.ext fun n => ?_
  have h1 : e₁ (g₁ n) = algebraMap (UniformSpace.Completion N) S₁ (n : UniformSpace.Completion N) :=
    (UniformSpace.Completion.extensionHom_coe k₁ hk₁c n).symm
  have h2 : e₂ (g₂ n) = algebraMap (UniformSpace.Completion N) S₂ (n : UniformSpace.Completion N) :=
    (UniformSpace.Completion.extensionHom_coe k₂ hk₂c n).symm
  have h3 := RingHom.congr_fun hAB (n : UniformSpace.Completion N)
  simp only [RingHom.comp_apply] at h3 ⊢
  rw [h1, h2, h3]

end Desingularization.LogResolution.AlgClosedValuedFields

end IsometricAmalgamation
