module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansionCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions

@[expose] public section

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
