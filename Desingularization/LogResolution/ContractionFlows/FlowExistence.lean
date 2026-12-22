module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.LogResolution.ContractionFlows.CurriedSeriesFlow
public import Desingularization.LogResolution.ContractionFlows.CoordinateLineSubstitution
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Desingularization.LogResolution.ContractionFlows.VisibleFlows
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
public import Desingularization.LogResolution.ContractionFlows.CompletedTaylorSeriesMap
public import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap

@[expose] public section

section CoefficientwiseTaylorExpansion

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open MvPowerSeries

lemma single_none_add_mapDomain_some_eq_optionElim {σ : Type*} (m : ℕ) (I : σ →₀ ℕ) :
    Finsupp.single none m + Finsupp.mapDomain some I = I.optionElim m := by
  ext a
  cases a with
  | none =>
    rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.optionElim_apply_none, add_zero]
  | some x =>
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp),
      Finsupp.mapDomain_apply_of_injective (Option.some_injective _), Finsupp.optionElim_apply_some, zero_add]

lemma optionEquivLeft_rename_some {σ : Type*} {R : Type*} [CommRing R] (f : MvPowerSeries σ R) :
    optionEquivLeft σ R (rename (Function.Embedding.some : σ ↪ Option σ) f) = PowerSeries.C f := by
  ext m x
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    have h := coeff_embDomain_rename (R := R) (Function.Embedding.some) f x
    rw [Finsupp.embDomain_eq_mapDomain] at h
    rw [← single_none_add_mapDomain_some_eq_optionElim, Finsupp.single_zero, zero_add]
    exact h
  · rw [coeff_rename_eq_zero, coeff_zero]
    rintro ⟨y, hy⟩
    have := congrArg (fun z : Option σ →₀ ℕ => z none) hy
    simp only [Finsupp.optionElim_apply_none] at this
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at this
    exact hm this.symm

lemma coeff_optionElim_rename_some {σ : Type*} {R : Type*} [CommRing R] (g : MvPowerSeries σ R)
    (m : ℕ) (I : σ →₀ ℕ) :
    coeff (I.optionElim m) (rename (Function.Embedding.some : σ ↪ Option σ) g) =
      if m = 0 then coeff I g else 0 := by
  rw [← coeff_coeff_optionEquivLeft, optionEquivLeft_rename_some, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma zero_eq_optionElim_zero {σ : Type*} : (0 : Option σ →₀ ℕ) = (0 : σ →₀ ℕ).optionElim 0 := by
  rw [Finsupp.optionElim_zero, Finsupp.single_zero]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ} {K' : Subfield P}

noncomputable def coeffwiseTaylor (tay' : K' →+* MvPowerSeries (Fin n) P) :
    PowerSeries K' →+* MvPowerSeries (Option (Fin n)) P :=
  ((optionEquivLeft (Fin n) P).symm.toRingHom).comp (PowerSeries.map tay')

noncomputable def flowInCoords (tay' : K' →+* MvPowerSeries (Fin n) P) (ψ : K' →+* PowerSeries K')
    (u : Fin n → K') (i : Fin n) : MvPowerSeries (Option (Fin n)) P :=
  coeffwiseTaylor tay' (ψ (u i)) - C ((u i : K') : P)

lemma optionEquivLeft_coeffwiseTaylor (tay' : K' →+* MvPowerSeries (Fin n) P) (f : PowerSeries K') :
    optionEquivLeft (Fin n) P (coeffwiseTaylor tay' f) = PowerSeries.map tay' f := by
  simp only [coeffwiseTaylor, RingHom.comp_apply]
  exact (optionEquivLeft (Fin n) P).apply_symm_apply _

lemma coeff_optionElim_coeffwiseTaylor (tay' : K' →+* MvPowerSeries (Fin n) P) (f : PowerSeries K') (m : ℕ)
    (I : Fin n →₀ ℕ) :
    coeff (I.optionElim m) (coeffwiseTaylor tay' f) = coeff I (tay' (PowerSeries.coeff m f)) := by
  rw [← coeff_coeff_optionEquivLeft, optionEquivLeft_coeffwiseTaylor, PowerSeries.coeff_map]

lemma constantCoeff_coeffwiseTaylor (tay' : K' →+* MvPowerSeries (Fin n) P) (f : PowerSeries K') :
    constantCoeff (coeffwiseTaylor tay' f) = constantCoeff (tay' (PowerSeries.coeff 0 f)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, zero_eq_optionElim_zero, coeff_optionElim_coeffwiseTaylor,
    coeff_zero_eq_constantCoeff_apply]

lemma coeff_optionElim_flowInCoords (tay' : K' →+* MvPowerSeries (Fin n) P) (ψ : K' →+* PowerSeries K')
    (u : Fin n → K') (i : Fin n) (m : ℕ) (I : Fin n →₀ ℕ) :
    coeff (I.optionElim m) (flowInCoords tay' ψ u i) = coeff I (tay' (PowerSeries.coeff m (ψ (u i)))) -
      (if m = 0 then coeff I (C ((u i : K') : P)) else 0) := by
  rw [flowInCoords, map_sub, coeff_optionElim_coeffwiseTaylor,
    show (C ((u i : K') : P) : MvPowerSeries (Option (Fin n)) P) =
      rename (Function.Embedding.some : Fin n ↪ Option (Fin n)) (C ((u i : K') : P)) by
      rw [rename_C], coeff_optionElim_rename_some]

lemma coeffwiseTaylor_C (tay' : K' →+* MvPowerSeries (Fin n) P) (y : K') :
    coeffwiseTaylor tay' (PowerSeries.C y) =
      subst (fun m => (X (some m) : MvPowerSeries (Option (Fin n)) P)) (tay' y) := by
  apply (optionEquivLeft (Fin n) P).injective
  have e : (fun m => (X (some m) : MvPowerSeries (Option (Fin n)) P)) =
      X ∘ ⇑(Function.Embedding.some : Fin n ↪ Option (Fin n)) := rfl
  rw [optionEquivLeft_coeffwiseTaylor, PowerSeries.map_C, e, ← rename_eq_subst, optionEquivLeft_rename_some]

lemma coeffwiseTaylor_X (tay' : K' →+* MvPowerSeries (Fin n) P) :
    coeffwiseTaylor tay' PowerSeries.X = (X none : MvPowerSeries (Option (Fin n)) P) := by
  apply (optionEquivLeft (Fin n) P).injective
  rw [optionEquivLeft_coeffwiseTaylor, PowerSeries.map_X, optionEquivLeft_X_none]

theorem flowInCoords_spec {p : ℕ} [Fact p.Prime] [CharP P p] (tay' : K' →+* MvPowerSeries (Fin n) P)
    (u : Fin n → K') (htc : ∀ x, constantCoeff (tay' x) = (x : P))
    (htu : ∀ m, tay' (u m) = C ((u m : K') : P) + X m)
    (htle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖)
    (hdec : ∀ x : K', ∃ a : (Fin n → Fin p) → K', x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (ψ : K' →+* PowerSeries K') (hψc : ∀ x, PowerSeries.coeff 0 (ψ x) = x)
    (hψu1 : ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (u i))‖ ≤ 1) :
    (∀ i, AlgClosedValuedFields.CoeffNormLeOne (flowInCoords tay' ψ u i) ∧ constantCoeff (flowInCoords tay' ψ u i) = 0) ∧
    (∀ i (I : Fin n →₀ ℕ), coeff (Finsupp.mapDomain some I) (flowInCoords tay' ψ u i) =
      coeff I (X i : MvPowerSeries (Fin n) P)) ∧
    (∀ i (m : ℕ) (I : Fin n →₀ ℕ), 0 < m →
      coeff (Finsupp.single none m + Finsupp.mapDomain some I) (flowInCoords tay' ψ u i) =
        coeff I (tay' (PowerSeries.coeff m (ψ (u i))))) ∧
    (∀ x, subst (flowInCoords tay' ψ u) (tay' x) = coeffwiseTaylor tay' (ψ x)) := by
  classical
  have hU : ∀ U : Option (Fin n) →₀ ℕ, U = U.some.optionElim (U none) :=
    fun U => (Finsupp.optionElim_some U).symm
  have h0 : ∀ i I, coeff (I.optionElim 0) (flowInCoords tay' ψ u i) =
      coeff I (X i : MvPowerSeries (Fin n) P) := by
    intro i I
    rw [coeff_optionElim_flowInCoords, if_pos rfl, hψc, htu, map_add]
    ring
  have hpos : ∀ i m I, 0 < m → coeff (I.optionElim m) (flowInCoords tay' ψ u i) =
      coeff I (tay' (PowerSeries.coeff m (ψ (u i)))) := by
    intro i m I hm
    rw [coeff_optionElim_flowInCoords, if_neg hm.ne', sub_zero]
  have hcc : ∀ i, constantCoeff (flowInCoords tay' ψ u i) = 0 := by
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply, zero_eq_optionElim_zero, h0,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
  refine ⟨fun i => ⟨fun U => ?_, hcc i⟩, fun i I => ?_, fun i m I hm => ?_, fun x => ?_⟩
  · rw [hU U]
    rcases Nat.eq_zero_or_pos (U none) with h | h
    · rw [h, h0, coeff_X]
      split_ifs <;> simp
    · rw [hpos _ _ _ h]
      exact (htle _ _).trans (hψu1 i _ h)
  · have e := single_none_add_mapDomain_some_eq_optionElim 0 I
    rw [Finsupp.single_zero, zero_add] at e
    rw [e, h0]
  · rw [single_none_add_mapDomain_some_eq_optionElim, hpos _ _ _ hm]
  · have hs : HasSubst (flowInCoords tay' ψ u) := hasSubst_of_constantCoeff_zero hcc
    have key := Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis p u hdec ((substAlgHom (R := P) hs).toRingHom.comp tay')
      ((coeffwiseTaylor tay').comp ψ) ?_ ?_
    · have := congrArg (fun F : K' →+* MvPowerSeries (Option (Fin n)) P => F x) key
      simpa using this
    · intro m
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        substAlgHom_apply]
      rw [htu, subst_add hs, subst_C, MvPowerSeries.subst_X hs, flowInCoords]
      ring
    · intro y
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        substAlgHom_apply]
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hcc, htc, constantCoeff_coeffwiseTaylor, hψc, htc]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

end CoefficientwiseTaylorExpansion

section NormalFormJacobian

open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

theorem hasConstantNorm_jacobian_normalFormSeries {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatLevelEtaleInjective k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) {G : GroundField p K v} {e' : ℕ} (hF : ValuedPBasisFrame k p v G t s e')
    (Y : DescentLevel p η t (j + 1) hj .flat) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β') := by
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hsep := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF
  have h1 := (hBaseMapHomogeneous K P v G η hF.vff hF.thick hη hSm n t (j + 1) hj Y.S hbig hsep).2.1
  have h2 := hFI K P v G η hF.vff hF.thick hη hSm n t (j + 1) hj Y.S Y.w Y.β' hbig h1 Y.st
  exact h2.1

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

end NormalFormJacobian

section BaseSubfieldConstants

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

theorem eq_C_of_mem_baseSubfield {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [Field P] [Algebra k P]
    (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (K' : Subfield P)
    (hB : ∀ h ∈ DeckTransformations.baseSubfield k t j, η h ∈ K') (ψ : K' →+* PowerSeries K')
    (hk : ∀ (c : k) (x : K'), (x : P) = algebraMap k P c → ψ x = PowerSeries.C x)
    (ht : ∀ m : Fin n, (m : ℕ) < j → ∀ x : K', (x : P) = η (t m) → ψ x = PowerSeries.C x) :
    ∀ (x : K') (h : K), h ∈ DeckTransformations.baseSubfield k t j → (x : P) = η h → ψ x = PowerSeries.C x := by
  intro x h hh
  revert x
  induction hh using IntermediateField.adjoin_induction with
  | mem a ha =>
    intro x hx
    obtain ⟨m, hm, rfl⟩ := ha
    exact ht m hm x hx
  | algebraMap c =>
    intro x hx
    exact hk c x (by rw [hx, AlgHom.commutes])
  | add a b ha hb iha ihb =>
    intro x hx
    have hx' : x = ⟨η a, hB a ha⟩ + ⟨η b, hB b hb⟩ := by
      apply Subtype.ext
      simp [hx, map_add]
    rw [hx', map_add, map_add, iha _ rfl, ihb _ rfl]
  | mul a b ha hb iha ihb =>
    intro x hx
    have hx' : x = ⟨η a, hB a ha⟩ * ⟨η b, hB b hb⟩ := by
      apply Subtype.ext
      simp [hx, map_mul]
    rw [hx', map_mul, map_mul, iha _ rfl, ihb _ rfl]
  | inv a ha iha =>
    intro x hx
    set y : K' := ⟨η a, hB a ha⟩ with hy
    have hx' : x = y⁻¹ := by
      apply Subtype.ext
      simp [hy, hx, map_inv₀]
    have hyC : ψ y = PowerSeries.C y := iha _ rfl
    rw [hx']
    by_cases h0 : y = 0
    · simp [h0]
    · have h1 : ψ y⁻¹ * ψ y = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      have h2 : PowerSeries.C y * PowerSeries.C y⁻¹ = (1 : PowerSeries K') := by
        rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      calc ψ y⁻¹ = ψ y⁻¹ * (PowerSeries.C y * PowerSeries.C y⁻¹) := by rw [h2, mul_one]
        _ = (ψ y⁻¹ * ψ y) * PowerSeries.C y⁻¹ := by rw [hyC, mul_assoc]
        _ = PowerSeries.C y⁻¹ := by rw [h1, one_mul]

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

end BaseSubfieldConstants

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma charP_normedField [CharP k p] : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_coeffField [CharP k p] (Y : DescentLevel p η t (j + 1) hj .flat) : CharP Y.T.K' p :=
  charP_of_injective_ringHom (f := (algebraMap k P).codRestrict Y.T.K'
    (fun c => Y.T.le₁ (Y.T.P₀_k c))) (RingHom.injective _) p

lemma exists_pow_pow_eq_of_mem_perfectSubfield (Y : DescentLevel p η t (j + 1) hj .flat) : ∀ (N : ℕ) (x : P), x ∈ Y.T.P₀ →
    ∃ y ∈ Y.T.P₀, y ^ p ^ N = x
  | 0, x, hx => ⟨x, hx, by simp⟩
  | N + 1, x, hx => by
    obtain ⟨y, hy, hyx⟩ := exists_pow_pow_eq_of_mem_perfectSubfield Y N x hx
    obtain ⟨y', hy', hy'y⟩ := Y.T.P₀_perf y hy
    exact ⟨y', hy', by rw [pow_succ', pow_mul, hy'y, hyx]⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem Desingularization.NilpotentDerivations.TaylorFlow

theorem existsFlow_of_baseMapHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatLevelEtaleInjective k p) : ExistsFlow k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hs Y _ _ _
  classical
  have := charP_normedField (k := k) (P := P) (p := p)
  have := charP_coeffField Y
  obtain ⟨T, hT, -⟩ := FiberSystems.existsUniqueTaylorMap (p := p) Y.T.K' (Fin (j + 1)) Y.T.u Y.T.opb
  set u := Y.T.u with hu_def
  have hdec := Y.T.opb.1
  have htayE : Y.tay' = (MvPowerSeries.map Y.T.K'.subtype).comp T := by
    refine Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis p u hdec _ _ (fun m => ?_) (fun x => ?_)
    · rw [Y.tay'_u, RingHom.comp_apply, hT.gen, map_add, map_C, map_X]; rfl
    · rw [Y.tay'_c, RingHom.comp_apply, constantCoeff_map, hT.const]; rfl
  have htay : ∀ x, Y.tay' x = MvPowerSeries.map Y.T.K'.subtype (T x) := fun x => by
    rw [htayE]; rfl
  have hdet : (linearPartMatrix T (HasseExpansion.baseCoordImage Y)).det ≠ 0 := by
    have hc := (hasConstantNorm_jacobian_normalFormSeries hBaseMapHomogeneous hFI v η t s j hj hη hF Y).1
    intro h0; apply hc
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det, RingHom.mapMatrix_apply]
    have : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Y.β' a)).map constantCoeff =
        (linearPartMatrix T (HasseExpansion.baseCoordImage Y)).map Y.T.K'.subtype := by
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, ← coeff_zero_eq_constantCoeff_apply,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, ← HasseExpansion.taylorImmediate_baseCoordImage Y a, htay, coeff_map, linearPartMatrix, Matrix.of_apply, zero_add]
      simp
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  set i₀ : Fin (j + 1) := Fin.last j with hi₀
  set S : Set Y.T.K' := {x | (x : P) ∈ Y.T.P₀} with hSdef
  obtain ⟨lam, κ, c, D, hlS, hlam0, hκ, hκc, hD0, hDE, hED, hb1, hbmax⟩ :=
    exists_inverse_scaledSystem_convergent_radius (p := p) T hT.const hT.le (HasseExpansion.baseCoordImage Y) hdet i₀ S (fun r hr => by
      obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
      exact ⟨⟨x, Y.T.le₁ hx⟩, hx, hxr⟩)
  have hSp : ∀ x ∈ S, ∀ N, ∃ y : Y.T.K', y ^ p ^ N = x := fun x hx N => by
    obtain ⟨y, hy, hyx⟩ := exists_pow_pow_eq_of_mem_perfectSubfield Y N x hx
    exact ⟨⟨y, Y.T.le₁ hy⟩, Subtype.ext (by simpa using hyx)⟩
  have hTS : ∀ x ∈ S, T x = C x := fun x hx => eq_C_of_forall_exists_pow_pow_eq T hT.const x (hSp x hx)
  set z : Fin (j + 1) → PowerSeries Y.T.K' := fun i => subst (axisLine i₀ c) (D i) with hzdef
  have hz : ∀ i, constantCoeff (z i) = 0 := constantCoeff_subst_axisLine c hD0
  set ψ := flowMap T z hz with hψdef
  have hzc : ∀ i d, PowerSeries.coeff d (z i) = coeff (Finsupp.single i₀ d) (D i) * c ^ d :=
    fun i d => coeff_subst_axisLine i₀ c (D i) d
  have hz1 : ∀ i d, ‖PowerSeries.coeff d (z i)‖ ≤ 1 := by
    intro i d
    rw [hzc]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hD0]; simp
    · rw [norm_mul, norm_pow]; exact hb1 i d hd
  have hψu : ∀ i, ψ (u i) = PowerSeries.C (u i) + z i := fun i => flowMap_eq_C_add_of_eq_C_add_X z hz (u i) i (hT.gen i)
  have hψu' : ∀ i m, 0 < m → PowerSeries.coeff m (ψ (u i)) = PowerSeries.coeff m (z i) := by
    intro i m hm
    rw [hψu, map_add, PowerSeries.coeff_C, if_neg hm.ne', zero_add]
  have hψu1 : ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (u i))‖ ≤ 1 := fun i m hm => by
    rw [hψu' i m hm]; exact hz1 i m
  have hTlam : T lam = C lam := hTS lam hlS
  have htlam : Y.tay' lam = C (lam : P) := by rw [htay, hTlam, map_C]; rfl
  have hψbv : ∀ m, ψ (HasseExpansion.baseCoordImage Y m) = PowerSeries.C (HasseExpansion.baseCoordImage Y m) +
      if m = i₀ then PowerSeries.C lam * PowerSeries.X else 0 := fun m =>
    flowMap_basis (T := T) (i₀ := i₀) (c := c) hκ hκc hD0 hDE m
  obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := flowInCoords_spec (p := p) Y.tay' u Y.tay'_c Y.tay'_u Y.tay'_le hdec ψ
    (coeff_zero_flowMap hT.const z hz) hψu1
  have hB : ∀ h ∈ baseSubfield k t j, η h ∈ Y.T.K' := by
    intro h hh
    apply Y.T.B₀_le h
    rw [Y.B₀_eq]
    have hsub : t '' {m : Fin n | (m : ℕ) < j} ⊆ t '' {m : Fin n | (m : ℕ) < j + 1} :=
      Set.image_mono fun m hm => by
        have hm' : (m : ℕ) < j := hm
        show (m : ℕ) < j + 1
        omega
    have hh' : h ∈ IntermediateField.adjoin k (t '' {m : Fin n | (m : ℕ) < j}) := hh
    exact IntermediateField.adjoin.mono (F := k) (S := t '' {m : Fin n | (m : ℕ) < j}) _ hsub hh'
  refine ⟨{
    lam := lam
    lam_mem := ⟨hlS, hlam0⟩
    ψ := ψ
    const := coeff_zero_flowMap hT.const z hz
    le := norm_coeff_flowMap_le hT.le z hz hz1
    apply_eq_C_of_mem_perfectSubfield := fun x hx => flowMap_eq_C_of_eq_C z hz x (hTS x hx)
    apply_eq_C_of_base := eq_C_of_mem_baseSubfield η t j Y.T.K' hB ψ
      (fun c' x hx => flowMap_eq_C_of_eq_C z hz x (hTS x (by show (x : P) ∈ Y.T.P₀; rw [hx]; exact Y.T.P₀_k c')))
      (fun m hm x hx => by
        have hxt : x = HasseExpansion.baseCoordImage Y ⟨m, by omega⟩ := Subtype.ext (by rw [hx, HasseExpansion.coe_baseCoordImage]; rfl)
        rw [hxt, hψbv, if_neg (fun h => by
          have := congrArg Fin.val h; simp [hi₀] at this; omega), add_zero])
    mv := fun x hx => by
      have hxt : x = HasseExpansion.baseCoordImage Y i₀ := Subtype.ext (by rw [hx, HasseExpansion.coe_baseCoordImage]; rfl)
      rw [hxt, hψbv, if_pos rfl]
    iter := fun x l m => coeff_flowMap_coeff_flowMap T hT.const u hT.gen hdec (HasseExpansion.baseCoordImage Y) lam κ c hκ hκc hTlam i₀ D hD0
      hDE hED x l m
    max := by
      rintro ⟨r, ρ, hr, hρ, h⟩
      obtain ⟨i, d, hd, hgt⟩ := hbmax r hr
      have := h i d hd
      rw [hψu' i d hd, hzc, norm_mul, norm_pow] at this
      rw [mul_pow, ← mul_assoc] at hgt
      linarith
    φ := flowInCoords Y.tay' ψ u
    flow := ⟨hφ1, hφ2, fun m => by
      rw [← HasseExpansion.taylorImmediate_baseCoordImage Y m, hφ4, hψbv, map_add, coeffwiseTaylor_C]
      split_ifs with hm
      · rw [map_mul, coeffwiseTaylor_C, coeffwiseTaylor_X, htlam, subst_C]
      · rw [map_zero]⟩
    φ_eq := fun i m I hm => hφ3 i m I hm }⟩

end Desingularization.LogResolution.ArtinSchreierFlows
