module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitRadiusCodimZero
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansionCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HasCodimensionBound
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankConditionTransport
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ComapRadicalSingleton
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinedPairTranscendental
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueOfLiftedCoefficients

@[expose] public section

section BallAppendCodimension

section WordExpansionUnitMultiple

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem preserves_and_isUnitMultiple_wordExpansion (hM : BirationalSubalgebras.ModelProperties k) (hch : ChainProperties k) (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    {C : TorusVarietyWithBoundary k K j} {c : PresentationChain C C.X} {z : Subalgebra k K} (hz : z ∈ C.X) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt z l) :
    Preserves (wordExpansion l).τ (z : Set K) ∧ ∀ m ∈ monomials (pullback C.X C.π) z, IsUnitMultiple (z : Set K) (wordExpansion l).τ m := by
  have hmem := (hch.word_ok c hz hl).1
  have hk : ∀ p ∈ l, Preserves p.τ (z : Set K) := fun p hp => (hch.mapsCoeffsInto_of_isMember c C.var C.inv hz (hmem p hp)).1
  refine ⟨hA.word_keeps l z.zero_mem hk, fun m hm => hA.word_scales l hk fun p hp => ?_⟩
  exact ((hch.pi c (hM.self C).1 (isOpenIn_self C.var) C.inv).2 z hz p (hmem p hp)).2 m hm

theorem inv_mul_coeff_wordExpansion_mem_nonUnitsIn (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hch : ChainProperties k) (hA : PowerSeriesMapProperties k) (hBS : BallRankConditions.BallPresentationCoeffSmall k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
    {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K} (hset : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) (hT : ¬ IsUnitIn z T) (hTm : T ∈ monomials (pullback C.X C.π) z)
    {y : Subalgebra k A.K} (hy : y ∈ V) (hdom : Dominates z (y.map i)) {l : List (LocalPresentation k B.K)} (hl : c.IsPresentationWordAt z l)
    {p : LocalPresentation k B.K} (hp : IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) {n u : B.K} (hsm : BallRankConditions.IsImageOrCubeWitness i A.boundaryIdeal y T n u)
    (hn : n ∈ monomials (pullback C.X C.π) z) :
    ∀ d₁ (d₂ : Fin p.N →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ ((wordExpansion l).τ (coeff d₂ (p.τ (n * u)))) ∈ nonUnitsIn z := by
  classical
  intro d₁ d₂ hd₂
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  obtain ⟨W, hW, -⟩ := hA.word_hom l
  have hWe : (wordExpansion l).τ = W := funext fun f => (hW f).symm
  rcases hsm with ⟨n₁, hn₁, u₁, hu₁, rfl, rfl⟩ | ⟨hnT, rfl⟩
  · obtain ⟨a, ha, hcoef⟩ := hBS A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn₁ u₁ hu₁ d₂ hd₂
    rw [← map_mul, hcoef, hWe]
    obtain ⟨hk, hsc⟩ := preserves_and_isUnitMultiple_wordExpansion hM hch hA hz hl
    obtain ⟨Un, hUn, -, hWn⟩ := hsc _ hn
    obtain ⟨UT, hUT, -, hCoverSubset⟩ := hsc _ hTm
    rw [hWe] at hWn hCoverSubset hk
    have hTz : T ∈ z := hTm.1
    have hne : i n₁ ≠ 0 := hn.2.1
    have hWa : HasCoeffsIn z (W a) := hk a ha
    have e : W (i n₁ * T * a) = MvPowerSeries.C (i n₁ * T) * (Un * UT * W a) := by
      rw [map_mul, map_mul, hWn, hCoverSubset, map_mul MvPowerSeries.C]; ring
    rw [e, coeff_C_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hc : coeff d₁ (Un * UT * W a) ∈ z :=
      hasCoeffsIn_mul hb hzl (hasCoeffsIn_mul hb hzl hUn hUT) hWa d₁
    rw [mul_comm]
    exact mul_mem_nonUnitsIn hb hzl hc ⟨hTz, hT⟩
  · have hpT : p.T = T := hp.1.choose_spec.2.1
    rw [mul_one, hnT, ← hpT, p.apply_radius, coeff_C, if_neg hd₂, hWe, map_zero, map_zero, mul_zero]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

end WordExpansionUnitMultiple

section PresentationWordAppend

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasUnitCoeff_compExpansion {K : Type u} [Field K] [Algebra k K] {σ β : Type} {z : Subalgebra k K}
    (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (h0 : ∀ f, constantCoeff (τ₂ f) = f) (x : K)
    (h : HasUnitCoeff z (τ₁ x)) : HasUnitCoeff z (compExpansion τ₁ τ₂ x) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0), ?_⟩
  rw [coeff_compExpansion, Equiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply, h0]
  exact hd

theorem renameEquiv_C_mul {K : Type u} [Field K] {σ σ' : Type} (e : σ ≃ σ') (c : K) (S : MvPowerSeries σ K) :
    renameEquiv K e (MvPowerSeries.C c * S) = MvPowerSeries.C c * renameEquiv K e S := by
  rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgEquiv.commutes, ← MvPowerSeries.c_eq_algebraMap]

theorem isPresentationWordAt_append (htor : TorusPresentationProperties k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {C : TorusVarietyWithBoundary k K j}
    {c c' : PresentationChain C C.X} {mb : PresentationFamily C.X} (hM : c'.M = c.M ++ [mb]) {z : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt z l) {p : LocalPresentation k K} (hp : p ∈ mb.presentationsAt z) : c'.IsPresentationWordAt z (l ++ [p]) := by
  obtain ⟨l', rfl, h⟩ := hl
  refine ⟨l' ++ [p], by rw [htor.congr c'.isTor c.isTor]; rfl, ?_⟩
  rw [hM]
  exact List.rel_append h (List.Forall₂.cons hp List.Forall₂.nil)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

end PresentationWordAppend

section NonUnitCenterCodimension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codAtOfNotIsUnitCenter_of_modelProperties (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hch : ChainProperties k) (htor : TorusPresentationProperties k) (hA : PowerSeriesMapProperties k)
    (hadd : RatiosAlgIndependentAppendRatio k) (h1 : BallRankConditions.RankConditionAtBallPoint k) (h2 : BallRankConditions.RankConditionTransport k) (h3 : BallRankConditions.BallPresentationCoeffSmall k) (h5 : BallRankConditions.AdjoinedPairTranscendental k) :
    RankCodimAtCenterOfNotIsUnitIn k := by
  intro A B i T N s V C c J' c' E m hset happ hcod hE hEpr u hu z hz hcz hT hlt hyp
  obtain ⟨y, hy, hdom, f, hf, hbound, p₀, hp₀, d, hd, hdeq⟩ := hyp
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpb := hball z hz p hp
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  have hy1 := h1 A B i T N s V C c J' m hset hcod y hy
  obtain ⟨hTm, ⟨mu, hmu, hqu⟩ | ⟨l, hl, ρ, n, uu, n', uu', htr, hcond, hrank, hsmall⟩⟩ :=
    h2 A B i T N s V C c J' m hset y hy z hz hdom hy1
  · exact Or.inl ⟨mu, by rw [hM']; exact List.mem_append_left _ hmu, hqu⟩
  obtain ⟨n₀, u₀, n₀', u₀', hn₀, hn₀', hu₀, hu₀', hU₀, hU₀', hnew⟩ :=
    h5 A B i T N s V C c J' c' mb E l p hset hM' hball hE hEpr u hu z hz hcz hT hl hp y hy hdom f hf hbound
      p₀ hp₀ d hd hdeq
  obtain ⟨hF₀, hG₀, hbz, hcross⟩ := hnew
  have hTz : T ∈ z := hTm.1
  have hR1 := hadd z hzl _ _ _ _ hrank hF₀ hG₀ hbz hcross
  have hdiff : ∀ (n₁ u₁ : Fin ρ → B.K), (∀ a, BallRankConditions.IsImageOrCubeWitness i A.boundaryIdeal y T (n₁ a) (u₁ a)) →
      (∀ a, n₁ a ∈ monomials (pullback C.X C.π) z) → ∀ (F₀ : MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) B.K) a dd,
      coeff dd (Fin.append (fun a => MvPowerSeries.C (n₁ a)⁻¹ * compExpansion (wordExpansion l).τ p.τ (n₁ a * u₁ a)) (fun _ : Fin 1 => F₀) a -
        Fin.append (fun a => renameVars Sum.inl (MvPowerSeries.C (n₁ a)⁻¹ * (wordExpansion l).τ (n₁ a * u₁ a)))
          (fun _ : Fin 1 => F₀) a) ∈ nonUnitsIn z := by
    intro n₁ u₁ hs hm F₀ a dd
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left]
      exact coeff_compExpansion_sub_renameVars_mem_nonUnitsIn (wordExpansion l).τ p.τ p.id0 (n₁ a) (n₁ a * u₁ a)
        (inv_mul_coeff_wordExpansion_mem_nonUnitsIn hb hM hch hA h3 hset hz hT hTm hy hdom hl hpb (hs a) (hm a)) dd
    · simp only [Fin.append_right, sub_self, map_zero]
      exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  have hR2 := ratiosAlgIndependent_of_coeff_sub_mem_nonUnitsIn hb hzl _ _ _ _ hR1
    (hdiff n uu (fun a => (hsmall a).1) (fun a => (hcond a).1) _)
    (hdiff n' uu' (fun a => (hsmall a).2) (fun a => (hcond a).2.1) _)
  have hRatiosAlgIndep := ratiosAlgIndependent_renameEquiv (wordAppendVarsEquiv p l).symm _ _ hR2
  refine Or.inr ⟨l ++ [p], isPresentationWordAt_append htor hM' hl hp, ρ + 1, Fin.append n (fun _ => n₀), Fin.append uu (fun _ => u₀),
    Fin.append n' (fun _ => n₀'), Fin.append uu' (fun _ => u₀'), ?_, ?_, ?_⟩
  · rw [show ρ + 1 + m = ρ + (m + 1) by omega]; exact htr
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left, wordExpansion_append_singleton]
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hcond a
      exact ⟨h1', h2', h3', h4', hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpansion _ _ p.id0 _ h5'), hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpansion _ _ p.id0 _ h6')⟩
    · simp only [Fin.append_right, wordExpansion_append_singleton]
      exact ⟨hn₀, hn₀', hu₀, hu₀', hasUnitCoeff_renameEquiv _ hU₀, hasUnitCoeff_renameEquiv _ hU₀'⟩
  · convert hRatiosAlgIndep using 1
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, wordExpansion_append_singleton, renameEquiv_C_mul]
      · simp only [Fin.append_right, wordExpansion_append_singleton, renameEquiv_C_mul]
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, wordExpansion_append_singleton, renameEquiv_C_mul]
      · simp only [Fin.append_right, wordExpansion_append_singleton, renameEquiv_C_mul]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

end NonUnitCenterCodimension

section BallAppendCodimension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballAppendCodimBound_of_modelProperties (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hlf : BallAppending.LocalizationProperties k) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k)
    (hrtc : CodimLEOfRankCodim k) (hch : ChainProperties k) (htor : TorusPresentationProperties k) (hA : PowerSeriesMapProperties k) (hadd : RatiosAlgIndependentAppendRatio k) (hAtY : BallRankConditions.RankConditionAtBallPoint k)
    (hToZ : BallRankConditions.RankConditionTransport k) (hBS : BallRankConditions.BallPresentationCoeffSmall k) (hNP : BallRankConditions.AdjoinedPairTranscendental k) : BallAppending.BallAppendCodimBound k :=
  CongruenceModNonUnits.ballAppendCodimBound_of_codAtOfNotIsUnitCenter hb hM hlf hCodimZeroOfUnitRadius hrtc
    (CongruenceModNonUnits.codAtOfNotIsUnitCenter_of_modelProperties hb hM hch htor hA hadd hAtY hToZ hBS hNP)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end BallAppendCodimension

end BallAppendCodimension

section RankConditionAtBallPoint

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rankConditionAtBallPoint_of_modelProperties (hM : BirationalSubalgebras.ModelProperties k) (hCodimLEStableUnderBlowup : CodimLEStableUnderBlowup k) (hctr : RankCodimOfCodimLE k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions.RankConditionAtBallPoint k := by
  intro A B i T N s V C c J' m hset hcod y hy
  have hyW : y ∈ normalizedBlowup A.space s := hset.op.1 hy
  have hQ : A.F.IsAdmissibleIdeal A.F.X s := hset.st.1
  have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := ⟨s, hQ, rfl⟩
  obtain ⟨w, hw, -, hwc⟩ := (hM.surj hmod hyW).1
  have hself : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hop : IsOpenIn A.F.X A.F.X := CongruenceModNonUnits.isOpenIn_self A.F.var
  have h1 : A.c.HasCodimLE A.F.X w (m + 1) := hcod w hw
  have h2 : A.c.HasCodimLE (normalizedBlowup A.F.X s) w (m + 1) :=
    hCodimLEStableUnderBlowup A.K A.j A.F A.F.X A.F.X A.c hself hop A.F.inv w hw s (m + 1) hset.st h1
  exact hctr A.K A.j A.F A.F.X A.F.X A.c (normalizedBlowup A.F.X s) hself hop A.F.inv
    (Or.inr ⟨s, ⟨hQ.1, hQ.2.1, hset.st.2⟩, hQ.2.2, rfl⟩) w hw y hyW hwc (m + 1) h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end RankConditionAtBallPoint

section BallPresentationSmallCoefficients

section LogCoordinateSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SmallBallCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra k K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun q _ => R.mul_mem (hF _) (hG _)

theorem mem_spanIn_singleton {z : Subalgebra k K} {g x : K} : x ∈ spanIn z {g} ↔ ∃ a ∈ z, x = g * a := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩

theorem exists_coeff_mul_eq_mul_of_isLogCoordinateSystem {π : IdealSheaf k K} {y : Subalgebra k K} {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool}
    {τ₀ : PowerSeriesHom k K σ} (hL : IsLogCoordinateSystem π y x ε τ₀) {n₁ u₁ : K} (hn : n₁ ∈ monomials π y) (hu : u₁ ∈ y) (d : σ →₀ ℕ) :
    ∃ r ∈ y, coeff d (τ₀ (n₁ * u₁)) = n₁ * r := by
  obtain ⟨U, hU, -, hτ⟩ := hL.scales n₁ hn
  refine ⟨coeff d (U * τ₀ u₁), hasCoeffsIn_mul hU (hL.keeps u₁ hu) d, ?_⟩
  rw [map_mul, hτ, mul_assoc, coeff_C_mul]
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_coeff_expansion_eq_mul (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') {T : K'} (π : IdealSheaf k K) {y : Subalgebra k K}
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra k K'} (hle : y.map i ≤ z) (hT : T ∈ z)
    {p : LocalPresentation k K'} (hp : IsBallPresentation i π y ![T] T p) {n₁ u₁ : K} (hn : n₁ ∈ monomials π y) (hu : u₁ ∈ y)
    (d : Fin p.N →₀ ℕ) (hd : d ≠ 0) : ∃ a ∈ z, coeff d (p.τ (i (n₁ * u₁))) = i n₁ * T * a := by
  obtain ⟨c, e, hb⟩ := (hBallTranslationProperties.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hL⟩ := (hBallTranslationProperties.pt π y c hPt hπ hne).1
  rw [hBallTranslationProperties.coef i T _ _ τ₀ p e hL.move hL.tr hL.sep hb]
  obtain ⟨r, hr, hrr⟩ := exists_coeff_mul_eq_mul_of_isLogCoordinateSystem hL hn hu (Finsupp.equivMapDomain e d)
  rw [hrr]
  have hdeg : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
  refine ⟨T ^ m * i r, z.mul_mem (z.pow_mem hT m) (hle ⟨r, hr, rfl⟩), ?_⟩
  rw [hm, pow_succ, map_mul]; ring

theorem coeff_subst_mem_of_hasZeroConstantCoeffIn (hBallTranslationProperties : BallTranslationProperties k) {N N' : ℕ} {z : Subalgebra k K'} {c : Fin N → MvPowerSeries (Fin N') K'}
    (hc : HasZeroConstantCoeffIn (z : Set K') c) (S : Submodule z K') {F : MvPowerSeries (Fin N) K'}
    (hF : ∀ d, d ≠ 0 → coeff d F ∈ S) (d' : Fin N' →₀ ℕ) (hd' : d' ≠ 0) : coeff d' (subst c F) ∈ S := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun a => (hc a).2
  have hsplit : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [hsplit, subst_add hs, subst_C, map_add, coeff_C, if_neg hd', zero_add]
  have h1 := hBallTranslationProperties.deg (R := z) c (F - C (constantCoeff F)) hc d'
  unfold spanIn at h1
  have hle : Submodule.span z {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧
      g = coeff d (F - C (constantCoeff F))} ≤ S := by
    rw [Submodule.span_le]
    rintro g ⟨d, -, rfl⟩
    by_cases h0 : d = 0
    · subst h0
      simp [S.zero_mem]
    · rw [map_sub, coeff_C, if_neg h0, sub_zero]
      exact hF d h0
  exact hle h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SmallBallCoefficients

end LogCoordinateSubstitution

section BallPresentationSmallCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace SmallBallCoefficients
section
variable {k : Type u} [Field k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K}
  {V : BirationalSpace k A.K} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isOpenIn_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenIn V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem liesOver_space (h : IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isPoint_and_boundaryIdeal_subset_and_ne_zero (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  have hid : IsCoherentIdeal V A.boundaryIdeal := (hIdealSheafProperties.pull_idl A.F.var (isOpenIn_self h) (liesOver_space h) A.F.idl).1
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self h) hid hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem eq_of_dominates (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (h : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {y R : Subalgebra k A.K} (hy : y ∈ V) (hR : R ∈ V)
    (hdy : Dominates z (y.map i)) (hdR : Dominates z (R.map i)) : R = y := by
  obtain ⟨A1, hA1, hzA1, -⟩ := hVar.pt C.var hz
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hB.pt ⟨A1, hA1, hzA1⟩).1
  have hvar : IsNormalSeparatedVariety (normalizedBlowup A.space s) := (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1
  exact hVar.dom_eq hvar (h.op.1 hR) (h.op.1 hy) (CubePullbackMonomials.isLocal_comap i z hloc)
    (CubePullbackMonomials.dominates_comap i R z hdR) (CubePullbackMonomials.dominates_comap i y z hdy)
end
end SmallBallCoefficients

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballPresentationCoeffSmall_of_ballTranslationProperties (hBallTranslationProperties : BallTranslationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k)
    (hIdealSheafProperties : BirationalSubalgebras.IdealSheafProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k := by
  intro A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn u₁ hu d hd
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hcc, hpp⟩ := hp
  have hRy : R = y := SmallBallCoefficients.eq_of_dominates hB hVar hNormalizedBlowupProperties hset hz hy hR hdom hdR
  subst hRy
  have hTz : T ∈ z := CongruenceModNonUnits.mem_of_isBallLocalization hB hset hz
  obtain ⟨hPt, hπ, hne⟩ := SmallBallCoefficients.isPoint_and_boundaryIdeal_subset_and_ne_zero hset hIdealSheafProperties hR
  let S : Submodule z B.K := Submodule.span z {i n₁ * T}
  have hF : ∀ d', d' ≠ 0 → coeff d' (p''.τ (i (n₁ * u₁))) ∈ S := by
    intro d' hd'
    obtain ⟨a, ha, he⟩ := SmallBallCoefficients.exists_coeff_expansion_eq_mul hBallTranslationProperties i A.boundaryIdeal hPt hπ hne hdom.1 hTz hp'' hn hu d' hd'
    rw [he]
    exact SmallBallCoefficients.mem_spanIn_singleton.2 ⟨a, ha, rfl⟩
  have hmem := SmallBallCoefficients.coeff_subst_mem_of_hasZeroConstantCoeffIn hBallTranslationProperties hcc.1 S hF d hd
  rw [← hpp] at hmem
  exact SmallBallCoefficients.mem_spanIn_singleton.1 hmem

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end BallPresentationSmallCoefficients

end BallPresentationSmallCoefficients

section AppendRatioIndependence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ratiosAlgIndependent_append_ratio : RatiosAlgIndependentAppendRatio k := by
  intro K _ _ σ β z hz ρ F G F₀ G₀ hR hF₀ hG₀ hbG hbt
  have hloc : IsLocalRing z := isLocalRing_of_isLocalSubalgebra hz
  have hbG0 : HasCoeffsIn (z : Set K) (inrDegreeZeroPart G₀) := hasCoeffsIn_inrDegreeZeroPart z hG₀
  have hbF0 : HasCoeffsIn (z : Set K) (inrDegreeZeroPart F₀) := hasCoeffsIn_inrDegreeZeroPart z hF₀
  have hFi : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (hR.1 i).1
  have hGi : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (hR.1 i).2.1
  have hF' : ∀ i, HasCoeffsIn (z : Set K) (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀) i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasCoeffsIn_renameVars z _ (hFi i)
    · rw [Fin.append_right]; exact hF₀
  have hG' : ∀ i, HasCoeffsIn (z : Set K) (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀) i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasCoeffsIn_renameVars z _ (hGi i)
    · rw [Fin.append_right]; exact hG₀
  refine ⟨fun i => ⟨hF' i, hG' i, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasUnitCoeff_renameVars z sum_inl_injective (hR.1 i).2.2
    · rw [Fin.append_right]
      obtain ⟨d, hd⟩ := hbG
      refine ⟨d, ?_⟩
      rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart] at hd
      split_ifs at hd
      · exact hd
      · exact absurd rfl hd.2.1
  have hRL : ∀ D (g : (Fin ρ →₀ ℕ) → IsLocalRing.ResidueField z), (∃ α ∈ exponentBox ρ D, g α ≠ 0) →
      ∑ α ∈ exponentBox ρ D, C (g α) * monomialProduct D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hFi i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hGi i))) α ≠ 0 := by
    rintro D g ⟨α₀, hα₀, hg₀⟩
    choose y hy using fun α => IsLocalRing.residue_surjective (g α)
    have hqz : ∀ β, (polynomialOnBox D (fun a : exponentBox ρ D => (y a.1 : K))).coeff β ∈ z := by
      intro β; rw [coeff_polynomialOnBox]; split_ifs
      · exact (y _).2
      · exact z.zero_mem
    have hu := hR.2 D _ hqz ⟨α₀, by
      rw [coeff_polynomialOnBox, dif_pos hα₀]
      exact isUnitIn_of_residue_ne_zero z (y α₀) (by rw [hy]; exact hg₀)⟩ (degreeOf_polynomialOnBox_le _)
    rw [homogenizedSum_eq_sum_exponentBox (support_polynomialOnBox_subset _)] at hu
    have hsum' : ∑ α ∈ exponentBox ρ D, C ((polynomialOnBox D (fun a : exponentBox ρ D => (y a.1 : K))).coeff α) * monomialProduct D F G α =
        ∑ α ∈ exponentBox ρ D, C ((y α : K)) * monomialProduct D F G α :=
      Finset.sum_congr rfl fun α hα => by rw [coeff_polynomialOnBox, dif_pos hα]
    rw [hsum'] at hu
    have hS : HasCoeffsIn (z : Set K) (∑ α ∈ exponentBox ρ D, C ((y α : K)) * monomialProduct D F G α) :=
      hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z _ (y α).2) (hasCoeffsIn_monomialProduct z F G hFi hGi α)
    rw [hasUnitCoeff_iff_map_residue_ne_zero z _ hS, map_residue_liftCoeffs_sum_monomialProduct z F G hFi hGi _ (fun α => (y α : K)) (fun α => (y α).2) hS] at hu
    intro h0
    apply hu
    rw [← h0]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hy α]
  have hGL : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts.inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀)) ≠ 0 := by
    have := (hasUnitCoeff_iff_map_residue_ne_zero z _ hbG0).mp hbG
    rwa [map_residue_liftCoeffs_inrDegreeZeroPart z G₀ hbG0 hG₀] at this
  have htL : MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F₀ hF₀) *
        Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts.inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀)) -
      MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀) *
        Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts.inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F₀ hF₀)) ≠ 0 := by
    have hT : HasCoeffsIn (z : Set K) (F₀ * inrDegreeZeroPart G₀ - G₀ * inrDegreeZeroPart F₀) := fun d => by
      rw [map_sub]; exact z.sub_mem (hasCoeffsIn_mul z hF₀ hbG0 d) (hasCoeffsIn_mul z hG₀ hbF0 d)
    have := (hasUnitCoeff_iff_map_residue_ne_zero z _ hT).mp hbt
    rw [liftCoeffs_eq_of_map_eq z _ hT (liftCoeffs z F₀ hF₀ * liftCoeffs z _ hbG0 - liftCoeffs z G₀ hG₀ * liftCoeffs z _ hbF0)
      (by simp only [map_sub, map_mul, map_liftCoeffs])] at this
    rw [map_sub, map_mul, map_mul, map_residue_liftCoeffs_inrDegreeZeroPart z G₀ hbG0 hG₀, map_residue_liftCoeffs_inrDegreeZeroPart z F₀ hbF0 hF₀] at this
    exact this
  intro D q hqz hqu hdeg
  have hsupp := support_subset_exponentBox_of_degreeOf_le hdeg
  rw [homogenizedSum_eq_sum_exponentBox hsupp]
  have hS : HasCoeffsIn (z : Set K) (∑ ν ∈ exponentBox (ρ + 1) D, C (q.coeff ν) *
      monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
        (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν) :=
    hasCoeffsIn_sum z _ _ fun ν _ => hasCoeffsIn_mul z (hasCoeffsIn_C z _ (hqz ν)) (hasCoeffsIn_monomialProduct z _ _ hF' hG' ν)
  rw [hasUnitCoeff_iff_map_residue_ne_zero z _ hS, map_residue_liftCoeffs_sum_monomialProduct z _ _ hF' hG' _ (fun ν => q.coeff ν) hqz hS]
  have eF : (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ (hF' i))) =
      Fin.append (fun i => renameVars Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hFi i))))
        (fun _ : Fin 1 => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F₀ hF₀)) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [liftCoeffs_congr z (Fin.append_left _ _ i) (hF' _) (hasCoeffsIn_renameVars z _ (hFi i)), map_residue_liftCoeffs_renameVars z (F i) _ (hFi i),
        Fin.append_left]
    · rw [liftCoeffs_congr z (Fin.append_right _ _ a) (hF' _) hF₀, Fin.append_right]
  have eG : (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ (hG' i))) =
      Fin.append (fun i => renameVars Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hGi i))))
        (fun _ : Fin 1 => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀)) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [liftCoeffs_congr z (Fin.append_left _ _ i) (hG' _) (hasCoeffsIn_renameVars z _ (hGi i)), map_residue_liftCoeffs_renameVars z (G i) _ (hGi i),
        Fin.append_left]
    · rw [liftCoeffs_congr z (Fin.append_right _ _ a) (hG' _) hG₀, Fin.append_right]
  rw [eF, eG]
  refine sum_exponentBox_succ_monomialProduct_append_ne_zero _ _ _ _ hRL hGL htL D (fun ν => IsLocalRing.residue z ⟨q.coeff ν, hqz ν⟩) ?_
  obtain ⟨ν₀, hν₀⟩ := hqu
  refine ⟨ν₀, hsupp (MvPolynomial.mem_support_iff.mpr hν₀.2.1), ?_⟩
  intro h0
  exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    ((isUnitIn_iff_isUnit z _).mp hν₀)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end AppendRatioIndependence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballAppendCodimBound_of_valuativeCriterion (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hNV : GlobalPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k)
    (hPowerSeriesHomExt : BallFamilies.PowerSeriesHomExtensionLaws k) (hST : BallFamilies.TaylorSubstitutionOfLogSubmersive k) (hStabilityProperties : BallFamilies.StabilityProperties k) (hLF : BallAppending.LocalizationProperties k) (hT : BallFamilies.TorusPresentationProperties k)
    (hBallTranslationProperties : BallFamilies.BallTranslationProperties k) (hVT : BirationalSubalgebras.ValuativeCriterion k) : BallAppending.BallAppendCodimBound k := by
  have hRC := codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI
  have hCR := rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb
  have hCodimZeroOfUnitRadius := codimZeroOfUnitRadius_of_taylorMap k hB hV hI hIcl hM hTP hMonomialsMemMono hKp hCh hSA hPowerSeriesHomExt hST hStabilityProperties hRC
  have hY := rankConditionAtBallPoint_of_modelProperties k hM (codimLEStableUnderBlowup_of_normalVariety k hB hV hI hP hM hNV hGaussPointExistsUnique) hCR
  have hZ := rankConditionTransport_of_ratiosAlgIndependent k hB hV hCh hT (cubeWordsExist k) (ratiosAlgIndependentMap k) (ratiosAlgIndependentAppendVariables k)
  have hS := ballPresentationCoeffSmall_of_ballTranslationProperties k hBallTranslationProperties hB hV hNb hI
  have hN := adjoinedPairTranscendental_of_ballProperties k hB hV hI hNb hVT hIcl hP hM hLF hCh hSA hPowerSeriesHomExt hBallTranslationProperties
  exact ballAppendCodimBound_of_modelProperties k hB hM hLF hCodimZeroOfUnitRadius hRC hCh hT hSA (ratiosAlgIndependent_append_ratio k) hY hZ hS hN
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
