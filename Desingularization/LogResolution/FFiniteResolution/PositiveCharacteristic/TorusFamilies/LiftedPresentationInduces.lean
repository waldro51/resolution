module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftedPresentation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt

@[expose] public section

section FormalGroupLaw

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def formalGroupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem formalGroupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) : HasSubst (formalGroupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold formalGroupLaw; split_ifs <;> simp)

theorem formalGroupLaw_map (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (formalGroupLaw n T ε j).map (i : K →+* K') = formalGroupLaw n (i T) ε j := by
  unfold formalGroupLaw; split_ifs <;> simp

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem compExpansion_map_eq_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (f : K) : compExpansion τ' τ' (i f) = mapCoeffs i (compExpansion τ τ f) := by
  ext d; rw [coeff_compExpansion, h, coeff_mapCoeffs, h, coeff_mapCoeffs, coeff_mapCoeffs, coeff_compExpansion]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := DFunLike.congr_fun h1 x; simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := DFunLike.congr_fun h2 x; simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this

theorem compExpansion_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
    (h₁ : τ₁ x = C x) (h₂ : τ₂ x = C x) : compExpansion τ₁ τ₂ x = C x := by
  classical
  ext d
  rw [coeff_compExpansion, h₂, coeff_C, coeff_C]
  by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [if_pos hd2, h₁, coeff_C]
    by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).2 ⟨hd1, hd2⟩)]
    · rw [if_neg hd1, if_neg (fun h => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).1)]
  · rw [if_neg hd2, map_zero, map_zero, if_neg (fun h => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).2)]

theorem compExpansion_eq_subst_formalGroupLaw (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, compExpansion τ τ f = subst (formalGroupLaw n T ε) (τ f)) (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, compExpansion τ' τ' f = subst (formalGroupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (formalGroupLaw_hasSubst n (i T) ε)).restrictScalars (⊥ : Subfield k)).comp τ'
  have hψ : ∀ f, ψ f = subst (formalGroupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have hagree : ∀ f ∈ Set.range i ∪ Set.range v, φ f = ψ f := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, compExpansion_map_eq_mapCoeffs i τ' τ hi a, hp a, hi, mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst (formalGroupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact formalGroupLaw_map i n T ε j
    · rw [hφ, hψ, hv, compExpansion_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (formalGroupLaw_hasSubst n (i T) ε), AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp
  have key := hPowerSeriesHomExtensionLaws.algHom_ext_of_eq_on_algebraMap (Set.range i ∪ Set.range v) φ ψ hQ2
    (fun c => hagree _ (Or.inl ⟨algebraMap k K c, i.commutes c⟩)) hagree
  intro f
  rw [← hφ, key, hψ]

theorem isGroupLaw_liftPres (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) (hp : p.IsGroupLaw) : (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).IsGroupLaw :=
  compExpansion_eq_subst_formalGroupLaw hSA hPowerSeriesHomExtensionLaws i v hQ.2.2 p.N p.τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ p.T p.ε hp (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ p)
    (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end FormalGroupLaw

section PrincipalCover

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton {R : Subalgebra k K} {t x : K} : x ∈ spanIn R {t} ↔ ∃ r ∈ R, x = r * t := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R S ⊆ spanIn R T := by
  unfold spanIn at *
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  spanIn_subset_of_subset_spanIn (h.trans (subset_spanIn R T))

theorem mem_integralClosureIdeal_of_mem_spanIn {R : Subalgebra k K} {I : Set K} {x : K} (h : x ∈ spanIn R I) : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  classical
  refine ⟨1, fun j => if j = 1 then -x else 0, one_pos, fun j => ?_, ?_⟩
  · dsimp only
    by_cases hj : j = 1
    · subst hj
      rw [if_pos rfl, pow_one]
      exact Submodule.neg_mem _ h
    · rw [if_neg hj]
      exact Submodule.zero_mem _
  · simp

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem pullback_eq_spanIn (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    (hl : IsLocalSubalgebra R) (J : IdealSheaf k K) : pullback X J R = spanIn R (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₁, hR₁, hd, hf⟩
    rw [hV.dom_eq hX hR₁ hR hl hd (dominates_refl R)] at hf
    exact hf
  · intro hf
    exact ⟨R, hR, dominates_refl R, hf⟩

theorem isLocalizationOf_localizationAway (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {h : K} (hh : h ∈ A) (h0 : h ≠ 0) :
    IsLocalizationOf A (localizationAway A h) := by
  refine ⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (hB.mem_away hh h0).mp hx
  have hhA : ∀ y ∈ A, y ∈ localizationAway A h := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  refine ⟨h ^ n * x, hn, h ^ n, A.pow_mem hh n, ⟨hhA _ (A.pow_mem hh n), pow_ne_zero _ h0, ?_⟩, ?_⟩
  · have hinv : h⁻¹ ∈ localizationAway A h := Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
    rw [← inv_pow]
    exact (localizationAway A h).pow_mem hinv n
  · field_simp

theorem exists_finite_principal_cover_of_isAffineChart (hB : SubalgebraSpecProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hI : IsCoherentIdeal X π)
    (hP : ∀ R ∈ X, GlobalPresentations.IsPrincipalAt π R) {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) (hAX : spec A ⊆ X) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ (∀ R ∈ spec A, ∃ h ∈ T, IsUnitIn R h) ∧
      ∀ h ∈ T, h ≠ 0 ∧ ∃ g ∈ localizationAway A h, g ≠ 0 ∧ ∀ R ∈ spec (localizationAway A h), π R = spanIn R {g} := by
  obtain ⟨S, hSf, hSA, ⟨f₀, hf₀S, hf₀⟩, hS⟩ := hI A hA hAX
  let G : Set K := {h | h ∈ A ∧ h ≠ 0 ∧ ∃ g ∈ localizationAway A h, g ≠ 0 ∧
    ∀ R ∈ spec (localizationAway A h), π R = spanIn R {g}}
  have hcov : ∀ R ∈ spec A, ∃ h ∈ G, IsUnitIn R h := by
    intro R hR
    obtain ⟨hRl, hRA⟩ := hB.spec_iff.mp hR
    obtain ⟨g₀, hg₀⟩ := hP R (hAX hR)
    have hS' : spanIn R S = spanIn R {g₀} := by rw [← hS R hR, hg₀]
    have hg₀0 : g₀ ≠ 0 := by
      rintro rfl
      have : f₀ ∈ spanIn R {(0 : K)} := hS' ▸ subset_spanIn R S hf₀S
      obtain ⟨r, _, hr⟩ := mem_spanIn_singleton.mp this
      exact hf₀ (by simp [hr])
    obtain ⟨t, htS, ht0, ht⟩ := hB.gen_of_princ hRl hg₀0 hS'
    have hT : {x | ∃ s ∈ S, x = s / t}.Finite := by
      have : {x | ∃ s ∈ S, x = s / t} = (fun s => s / t) '' S := by
        ext x
        simp [eq_comm]
      rw [this]
      exact hSf.image _
    have hTR : {x | ∃ s ∈ S, x = s / t} ⊆ R := by
      rintro _ ⟨s, hs, rfl⟩
      have : s ∈ spanIn R {t} := ht ▸ subset_spanIn R S hs
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp this
      rw [mul_div_assoc, div_self ht0, mul_one]
      exact hr
    obtain ⟨h, hhA, hhU, hsub⟩ := hB.spread hR hT hTR
    refine ⟨h, ⟨hhA, hhU.2.1, t, Algebra.subset_adjoin (Or.inl (hSA htS)), ht0, ?_⟩, hhU⟩
    intro R₂ hR₂
    have hR₂A : R₂ ∈ spec A :=
      ((hB.away_chart hA hhA hhU.2.1).2 ▸ hR₂ : R₂ ∈ {R ∈ spec A | IsUnitIn R h}).1
    rw [hS R₂ hR₂A]
    apply le_antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro s hs
      have hst : s / t ∈ localizationAway A h := hsub ⟨s, hs, rfl⟩
      have hle : localizationAway A h ≤ R₂ := (hB.spec_iff.mp hR₂).2.1
      exact mem_spanIn_singleton.mpr ⟨s / t, hle hst, by rw [div_mul_cancel₀ _ ht0]⟩
    · exact spanIn_mono (Set.singleton_subset_iff.mpr htS)
  obtain ⟨T', hT'G, hT'f, hT'⟩ := hB.qc hA (T := G) (fun h hh => hh.1)
  refine ⟨T', hT'f, fun h hh => (hT'G hh).1, fun R hR => hT' R hR (hcov R hR), fun h hh => ?_⟩
  exact (hT'G hh).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end PrincipalCover

section LiftedPresentationInduces

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

section
variable {L : Type u} [Field L] [Algebra k L] {σ : Type} {S : Subalgebra k L}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (hG : HasCoeffsIn (S : Set L) G) :
    HasCoeffsIn (S : Set L) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => S.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_C {x : L} (hx : x ∈ S) : HasCoeffsIn (S : Set L) (C x : MvPowerSeries σ L) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hx, S.zero_mem]

theorem hasCoeffsIn_one : HasCoeffsIn (S : Set L) (1 : MvPowerSeries σ L) := by
  rw [← map_one (C (σ := σ) (R := L))]
  exact hasCoeffsIn_C S.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (n : ℕ) : HasCoeffsIn (S : Set L) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

end

theorem isUnitMultiple_of_pullback_hasCoeffsIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hKp : PreservationProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K}
    {p : LocalPresentation k K} {A₁ : Subalgebra k K} (hA₁ : GlobalPresentations.IsAffineChart A₁) (hA₁X : spec A₁ ⊆ X) {g : K} (hg : g ∈ A₁)
    (hg0 : g ≠ 0) (hπ : ∀ R ∈ spec A₁, π R = spanIn R {g})
    (hst : ∀ R ∈ spec A₁, ∀ f ∈ pullback X π R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback X π R)) (p.τ f)) : IsUnitMultiple A₁ p.τ g := by
  refine ⟨C g⁻¹ * p.τ g, fun d => ?_, ?_, ?_⟩
  · refine hB.mem_local.mpr ?_
    intro R hR
    have hpt : IsPoint R := ⟨A₁, hA₁, hR⟩
    obtain ⟨hRl, hRn, -⟩ := hB.pt hpt
    have hAR : A₁ ≤ R := (hB.spec_iff.mp hR).2.1
    have hpull : pullback X π R = spanIn R {g} := by
      rw [pullback_eq_spanIn hV hX (hA₁X hR) hRl, hπ R hR, spanIn_spanIn]
    have h1 := hst R hR g (by rw [hpull]; exact subset_spanIn R _ rfl)
    rw [hpull] at h1
    obtain ⟨u, hu, -, hτ⟩ := hKp.princ p.τ p.id0 hRn (hAR hg) hg0 h1
    have : C g⁻¹ * p.τ g = u := by
      rw [hτ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg0, map_one, one_mul]
    rw [this]
    exact hu d
  · rw [map_mul, constantCoeff_C, p.id0, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem inducesPresentation_liftPres (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) {A₀ : Subalgebra k K} (hK : Preserves p.τ (A₀ : Set K)) (hT : p.T ∈ A₀) :
    InducesPresentation A₀ (i.comp A₀.val) p (liftPres hPowerSeriesHomExtensionLaws i v N hQ p) := by
  refine ⟨rfl, fun a => rfl, ⟨hT, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
  · exact hK f f.2 _
  · show coeff d ((liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
    rw [liftPres_expansion_map]
    change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
      i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
    rw [finCongr_refl]
    exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm

theorem cubeAlgebra_le_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeAlgebra i A g v N ≤ cubeChartOfGenerator i A g v N := le_normalization _

theorem map_mem_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) {a : K}
    (ha : a ∈ A) : i a ∈ cubeChartOfGenerator i A g v N :=
  cubeAlgebra_le_cubeChartOfGenerator i A g v N (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end LiftedPresentationInduces
