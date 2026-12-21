module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.LogRegularAtCenter
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SeparablePthPowers
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBallPreservation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionBallInvariance

@[expose] public section

section RenameInl

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasSubst_X_inl (σ υ : Type) [Finite σ] :
    HasSubst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
  hasSubst_of_constantCoeff_zero (fun l => by simp)

noncomputable def renameInlMap (i : K →ₐ[k] K') (σ υ : Type) [Finite σ] :
    MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ υ) K' :=
  ((substAlgHom (hasSubst_X_inl (K' := K') σ υ)).restrictScalars (⊥ : Subfield k)).comp
    (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) (MvPowerSeries.map (i : K →+* K')))

variable (i : K →ₐ[k] K') {σ υ : Type} [Finite σ]

theorem mapInl_apply (F : MvPowerSeries σ K) :
    renameInlMap i σ υ F = subst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K'))
      (MvPowerSeries.map (i : K →+* K') F) := by
  simp [renameInlMap, mapAlgHom_apply]

theorem mapInl_C (f : K) : renameInlMap i σ υ (C f) = C (i f) := by
  rw [mapInl_apply, map_C, subst_C]
  rfl

theorem mapInl_X (l : σ) : renameInlMap i σ υ (X l) = X (Sum.inl l) := by
  rw [mapInl_apply, map_X, subst_X (hasSubst_X_inl σ υ)]

theorem constantCoeff_mapInl (F : MvPowerSeries σ K) :
    constantCoeff (renameInlMap i σ υ F) = i (constantCoeff F) := by
  rw [mapInl_apply, PushedValuationIsInvariant.constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_X_inl σ υ) (fun l => by simp), constantCoeff_map]
  rfl

theorem hasCoeffsIn_mapInl (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'}
    (hS : ∀ g ∈ S, i g ∈ S')
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) :
    HasCoeffsIn (S' : Set K') (renameInlMap i σ υ F) := by
  have h1 : HasCoeffsIn (spanIn S' {1}) (MvPowerSeries.map (i : K →+* K') F) := by
    intro d
    rw [coeff_map, mem_spanIn_singleton]
    exact ⟨_, hS _ (hF d), by rw [mul_one]; rfl⟩
  have hnc : HasZeroConstantCoeffIn (S' : Set K')
      (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
    fun l => ⟨BallPushProperties.hasCoeffsIn_X S' _, by simp⟩
  have h2 := hSA.coefIn_subst hnc h1
  intro d
  rw [mapInl_apply]
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 (h2 d)
  rw [e, mul_one]
  exact ha

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end RenameInl

section TranslationBallOfPureTranscendental

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {σ υ : Type}

theorem isUnitMultiple_map_of_eq_renameInlMap [Finite σ] (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'} (hS : ∀ g ∈ S, i g ∈ S')
    {τ : PowerSeriesHom k K' (σ ⊕ υ)} {q₀ : K → MvPowerSeries σ K} {f : K} (h : IsUnitMultiple (S : Set K) q₀ f)
    (hq : τ (i f) = renameInlMap i σ υ (q₀ f)) : IsUnitMultiple (S' : Set K') τ (i f) := by
  obtain ⟨u, hu, hu1, he⟩ := h
  refine ⟨renameInlMap i σ υ u, hasCoeffsIn_mapInl i hSA hS hu, by rw [constantCoeff_mapInl, hu1, map_one], ?_⟩
  rw [hq, he, map_mul, mapInl_C]

theorem exists_isTranslationBall_of_isPureTranscendentalBy [Fintype σ] [Fintype υ] (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (v : υ → K') (hV : IsPureTranscendentalBy i v) (q₀ : PowerSeriesHom k K σ) (x : σ → K)
    (ε : σ → Bool) (hb : IsTranslationBall k q₀ x ε) :
    ∃ q : PowerSeriesHom k K' (σ ⊕ υ), IsTranslationBall k q (Sum.elim (fun l => i (x l)) v) (Sum.elim ε fun _ => true) ∧
      (∀ f, q (i f) = renameInlMap i σ υ (q₀ f)) ∧ ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a)) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ υ) K' := (renameInlMap i σ υ).comp q₀
  obtain ⟨q, hqm, hqi, hqv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun a => C (v a) * (1 + X (Sum.inr a))) hV.1 hV.2
    (fun f => by simp only [ψ, AlgHom.comp_apply]; rw [constantCoeff_mapInl, hb.1 f]) (fun a => by simp)
  refine ⟨q, ⟨hqm, BallPushProperties.generatesOverPthPowers_sumElim_of_isPureTranscendentalBy i v x hV hb.2.1, ?_, ?_, ?_⟩, fun f => hqi f, hqv⟩
  · have h2 := GaussExtensionBallInvariance.pDegree_add_card i v hV hb.2.2.1
    simpa [Fintype.card_sum] using h2
  · rintro (l | a)
    · simp only [Sum.elim_inl]
      rw [hqi]
      show renameInlMap i σ υ (q₀ (x l)) = _
      rw [hb.2.2.2.1 l]
      by_cases h : ε l = true <;> simp [h, map_mul, map_add, map_one, mapInl_C, mapInl_X]
    · simp only [Sum.elim_inr, if_true]
      rw [hqv]; simp
  · rintro (l | a) h
    · exact (map_ne_zero i).2 (hb.2.2.2.2 l h)
    · exact hV.1.ne_zero a

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end TranslationBallOfPureTranscendental

section UnitDenominatorFractions

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C_of_mem {σ : Type} {S : Subalgebra k K} {c : K} (hc : c ∈ S) : HasCoeffsIn (S : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact S.zero_mem

theorem hasCoeffsIn_one {σ : Type} (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_pow {σ : Type} {S : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) (n : ℕ) :
    HasCoeffsIn (S : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one S
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

def unitDenominatorFractions (A B : Subalgebra k K) : Subalgebra k K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, IsUnitIn B b ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd, BallPushProperties.isUnitIn_mul hbU hdU, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    exact ⟨a * d + b * c, A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc), b * d, A.mul_mem hb hd,
      BallPushProperties.isUnitIn_mul hbU hdU, by rw [div_add_div _ _ hbU.2.1 hdU.2.1]⟩
  algebraMap_mem' := fun r => ⟨algebraMap k K r, A.algebraMap_mem r, 1, A.one_mem, BallPushProperties.isUnitIn_one B, by rw [div_one]⟩

variable (i : K →ₐ[k] K')

theorem isLocalizationOf_map_sup_adjoin {R A₂ : Subalgebra k K} (hloc : IsLocalizationOf A₂ R) (T : Set K') :
    IsLocalizationOf (A₂.map i ⊔ Algebra.adjoin k T) (Algebra.adjoin k (i '' (R : Set K) ∪ T)) := by
  set B' := Algebra.adjoin k (i '' (R : Set K) ∪ T)
  set A := A₂.map i ⊔ Algebra.adjoin k T
  have hmap : ∀ a ∈ A₂, i a ∈ A := fun a ha => (le_sup_left : A₂.map i ≤ A) ⟨a, ha, rfl⟩
  refine ⟨sup_le ?_ (Algebra.adjoin_mono Set.subset_union_right), ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Algebra.subset_adjoin (Or.inl ⟨a, hloc.1 ha, rfl⟩)
  · intro x hx
    have hle : B' ≤ unitDenominatorFractions A B' := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨f, hf, rfl⟩ | ht)
      · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 f hf
        refine ⟨i a, hmap a ha, i b, hmap b hb, ⟨Algebra.subset_adjoin (Or.inl ⟨b, hloc.1 hb, rfl⟩),
          (map_ne_zero i).2 hbU.2.1, ?_⟩, by rw [map_div₀]⟩
        rw [← map_inv₀]
        exact Algebra.subset_adjoin (Or.inl ⟨b⁻¹, hbU.2.2, rfl⟩)
      · exact ⟨_, (le_sup_right : Algebra.adjoin k T ≤ A) (Algebra.subset_adjoin ht), 1, A.one_mem,
          BallPushProperties.isUnitIn_one B', (div_one _).symm⟩
    exact hle hx

theorem isFractionSubalgebra_map_sup_adjoin (R : Subalgebra k K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → K')
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (T : Set K') (hT : Set.range v ⊆ T) :
    IsFractionSubalgebra (R.map i ⊔ Algebra.adjoin k T) := by
  intro z
  set D := R.map i ⊔ Algebra.adjoin k T
  let F : Subfield K' := Subfield.closure (D : Set K')
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map i, y ∈ D := fun y hy => (le_sup_left : R.map i ≤ D) hy
  have hk : ∀ c : k, algebraMap k K' c ∈ F := fun c => hDF _ (Subalgebra.algebraMap_mem D c)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ⟨a, ha, rfl⟩)) (hDF _ (hSD _ ⟨b, hb, rfl⟩))
    · exact hDF _ ((le_sup_right : Algebra.adjoin k T ≤ D) (Algebra.subset_adjoin (hT ⟨a, rfl⟩)))
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set K') ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem fg_map_sup_adjoin {A₂ : Subalgebra k K} (hA : A₂.FG) {T : Set K'} (hT : T.Finite) :
    (A₂.map i ⊔ Algebra.adjoin k T).FG :=
  (hA.map i).sup (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end UnitDenominatorFractions
