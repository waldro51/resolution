module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundFromGaussPoint
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitsInCodimensionZero
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionZeroOfUnitRadius
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialCountBound
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInRadicalIn
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialInIntegralClosureBound
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimZeroOfMonomialIntegralClosure

@[expose] public section

section StableBlowupCodimension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEPreservedByStableBlowup_of_unitMem (ha : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimLEStableUnderBlowup k) (hb : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitMemOfCodimZero k) (hc : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimZeroOfUnitRadius k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.CodimLEPreservedByStableBlowup k := by
  intro K _ _ j F W V c hW hV hI w hw
  exact ⟨ha K j F W V c hW hV hI w hw, hb K j F W V c hW hV hI w hw, hc K j F W V c hW hV hI w hw⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end StableBlowupCodimension

section DominatingMonomialPullback

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialPullbacks

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R' R : Subalgebra k K} (hw : w.HasCenterOn R') (hd : Dominates R' R) :
    w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hf' : f ∈ R' := hd.1 hf
  refine ⟨(hw.2 f hf').1, ?_⟩
  rw [(hw.2 f hf').2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h
    have hN : f ∈ nonUnitsIn R' := hd.2 (show f ∈ nonUnitsIn R from ⟨hf, h⟩)
    exact hN.2

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  unfold spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨(a : K), h a.2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem radicalIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S :=
  fun _ hf => ⟨h hf.1, hf.2.choose, spanIn_mono h S hf.2.choose_spec⟩

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {n : K} (hn : n ∈ R) {T : Set K} (hT : T ⊆ radicalIn R {n}) :
    spanIn R T ⊆ radicalIn R {n} := by
  let I : Ideal R := Ideal.span {⟨n, hn⟩}
  let P : Submodule R K := Submodule.map (Algebra.linearMap R K) I.radical
  have key : ∀ (f : K) (hf : f ∈ R), f ∈ radicalIn R {n} ↔ (⟨f, hf⟩ : R) ∈ I.radical := by
    intro f hf
    constructor
    · rintro ⟨_, m, hm⟩
      refine ⟨m, ?_⟩
      unfold spanIn at hm
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      rw [Ideal.mem_span_singleton']
      refine ⟨a, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, ← ha]
      rfl
    · rintro ⟨m, hm⟩
      refine ⟨hf, m, ?_⟩
      rw [Ideal.mem_span_singleton'] at hm
      obtain ⟨a, ha⟩ := hm
      unfold spanIn
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      have hv := congrArg Subtype.val ha
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow] at hv
      rw [Subalgebra.smul_def]
      exact hv
  have hTP : T ⊆ P := by
    intro t ht
    exact ⟨⟨t, (hT ht).1⟩, (key t (hT ht).1).1 (hT ht), rfl⟩
  have hPr : (P : Set K) ⊆ radicalIn R {n} := by
    rintro x ⟨y, hy, rfl⟩
    exact (key (y : K) y.2).2 hy
  intro x hx
  unfold spanIn at hx
  exact hPr ((Submodule.span_le.mpr hTP) hx)

theorem mem_monomials_pullback_of_dominates (hI : IdealSheafProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} {X₀ ξ ξ' : Subalgebra k K} (hX : IsNormalSeparatedVariety X)
    (h0 : X₀ ∈ X) (hl : IsLocalSubalgebra ξ) (hl' : IsLocalSubalgebra ξ') (hd : Dominates ξ X₀) (hd' : Dominates ξ' ξ) {n : K}
    (hn : n ∈ monomials (pullback X π) ξ) : n ∈ monomials (pullback X π) ξ' := by
  obtain ⟨hnξ, hn0, hsub⟩ := hn
  refine ⟨hd'.1 hnξ, hn0, ?_⟩
  rw [hI.pull_at hX h0 hl' (dominates_trans hd' hd)]
  rw [hI.pull_at hX h0 hl hd] at hsub
  apply spanIn_subset_radicalIn_singleton (hd'.1 hnξ)
  intro f hf
  exact radicalIn_mono hd'.1 (hsub (Submodule.subset_span hf))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialPullbacks

end DominatingMonomialPullback

section NormalVarietyBlowupCodimension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialPullbacks
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEStableUnderBlowup_of_normalVariety (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k)
    (hP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k) (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.NormalizedBlowupIsVariety k)
    (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimLEStableUnderBlowup k := by
  intro K _ _ j F W V c hW hVW hInv w hw J m hJ hcod
  rcases hcod with ⟨R, hR, hwR, hU⟩ | ⟨R, hR, hwR, l, hl, η, hη, ξ, hξ, hηξ, ρ, n, d, a, b, htr, hcond, hind⟩
  all_goals
    obtain ⟨hWvar, -, hMod, -, -, hiff⟩ := hM.var hW
    have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨R, hR⟩
    have hVV : IsOpenIn V V := ⟨subset_rfl, hVW.2⟩
    obtain ⟨⟨hJidl, hJinv, hJcos⟩, -⟩ := hJ
    have hone : ∀ S ∈ V, S ∈ F.X → (1 : K) ∈ F.π S → (1 : K) ∈ J S := by
      intro S hS hSX h1
      have h1' : (1 : K) ∈ pullback F.X F.π S := ((hiff S).2 ⟨hSX, h1⟩).2
      obtain ⟨-, e, he⟩ := hJcos S hS h1'
      rw [one_pow, (hI.at_pt hVV hJidl hS).2.1] at he
      exact he
    have hwW : w.R ∈ W := ((hiff w.R).2 ⟨hw.1, hw.2.1⟩).1
    have hwspec : w.R ∈ spec R := (hV.gen hWvar (hVW.1 hR)).2 ⟨hwW, hwR.1⟩
    obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hR
    have hwV : w.R ∈ V := hAV (hB.trans hRA hwspec)
    obtain ⟨-, -, -, -, hcen⟩ := hN K j F V J hVvar hInv hJidl hJinv
    obtain ⟨R', ⟨hR'n, hwR'⟩, -⟩ := hcen w ⟨R, hR, hwR⟩ ⟨w.R, hwV, rfl, hone w.R hwV hw.1 hw.2.1⟩
    have hRR' : Dominates R' R := by
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR'n
      rw [hP.cen_uniq hVvar hR₀ hR (hasCenter_of_dominates hwR' hdom) hwR] at hdom
      exact hdom
  · obtain ⟨mm, hmm, p, hp, hpU⟩ := hU
    refine Or.inl ⟨R', hR'n, hwR', mm, hmm, p, ?_, hRR'.1 hpU.1, hpU.2.1, hRR'.1 hpU.2.2⟩
    obtain ⟨i, hi, R₀, hR₀, hd⟩ := hp
    exact ⟨i, hi, R₀, hR₀, dominates_trans hRR' hd⟩
  · have hηt : η ∈ F.tube V := ((hGaussPointExistsUnique K j F W V c hW hVW hInv w hw).2 η hη).1
    have hηV : η.R ∈ V := by
      obtain ⟨-, -, -, -, h, -⟩ := hη
      exact h
    obtain ⟨ξ', ⟨hξ'n, hηξ'⟩, -⟩ := hcen η ⟨ξ, hξ, hηξ⟩ ⟨η.R, hηV, rfl, hone η.R hηV hηt.1 hηt.2.1⟩
    have hξξ' : Dominates ξ' ξ := by
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hξ'n
      rw [hP.cen_uniq hVvar hR₀ hξ (hasCenter_of_dominates hηξ' hdom) hηξ] at hdom
      exact hdom
    obtain ⟨X₀, hX₀, hξX₀⟩ := hMod.1 ξ (hVW.1 hξ)
    have hlξ : IsLocalSubalgebra ξ := hP.cen_loc hηξ
    have hlξ' : IsLocalSubalgebra ξ' := hP.cen_loc hηξ'
    have hl' : c.IsPresentationWordAt R' l := by
      obtain ⟨l', rfl, hF⟩ := hl
      refine ⟨l', rfl, hF.imp fun mm p hp => ?_⟩
      obtain ⟨i, hi, R₀, hR₀, hd⟩ := hp
      exact ⟨i, hi, R₀, hR₀, dominates_trans hRR' hd⟩
    refine Or.inr ⟨R', hR'n, hwR', l, hl', η, hη, ξ', hξ'n, hηξ', ρ, n, d, a, b, htr, fun i => ?_, hind⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcond i
    exact ⟨hRR'.1 h1, hRR'.1 h2, mem_monomials_pullback_of_dominates hI F.var hX₀ hlξ hlξ' hξX₀ hξξ' h3,
      mem_monomials_pullback_of_dominates hI F.var hX₀ hlξ hlξ' hξX₀ hξξ' h4, h5, h6, h7, h8⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end NormalVarietyBlowupCodimension

section FixesBaseModSet

section ResidueTranscendenceBasisExistence

open MvPolynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K]

theorem coe_aeval_subalgebra (z : Subalgebra k K) {ι : Type} (v : ι → z) (q : MvPolynomial ι k) :
    aeval (fun i => (v i : K)) q = ((aeval v q : z) : K) := by
  have h := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := k) v z.val)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at h
  exact h.symm

theorem essFiniteType_residueField_of_isPoint (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {z : Subalgebra k K} (hz : IsPoint z) [IsLocalRing z] :
    Algebra.EssFiniteType k (IsLocalRing.ResidueField z) := by
  obtain ⟨-, -, -, -, -, -, hess⟩ := hB.pt hz
  have : Algebra.FiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId z _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.EssFiniteType.of_finiteType _ _
  exact Algebra.EssFiniteType.comp k z _

theorem exists_liftsResidueTranscendenceBasis (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (z : Subalgebra k K) (hz : IsPoint z) [IsLocalRing z] :
    ∃ (d' : ℕ) (W' : Fin d' → K), LiftsResidueTranscendenceBasis z W' ∧ Algebra.trdeg k (IsLocalRing.ResidueField z) = d' := by
  classical
  haveI := essFiniteType_residueField_of_isPoint hB hz
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (IsLocalRing.ResidueField z)
  haveI : Finite s := finite_of_isTranscendenceBasis hs
  haveI : Fintype s := Fintype.ofFinite s
  let w : Fin (Fintype.card s) → (IsLocalRing.ResidueField z) :=
    fun i => ((Fintype.equivFin s).symm i : _)
  have hw : IsTranscendenceBasis k w := hs.comp_equiv (Fintype.equivFin s).symm
  let ρ : z →ₐ[k] (IsLocalRing.ResidueField z) :=
    IsScalarTower.toAlgHom k z (IsLocalRing.ResidueField z)
  have hρ : ∀ x : z, ρ x = IsLocalRing.residue z x := fun x => rfl
  have hres : ∀ {ι : Type} (v : ι → z) (q : MvPolynomial ι k),
      ρ (aeval v q) = aeval (fun i => ρ (v i)) q :=
    fun v q => by
      have h := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := k) v ρ)
      simpa using h
  have hU : ∀ x : z, IsUnitIn z (x : K) ↔ ρ x ≠ 0 := fun x => by
    rw [hB.isU_iff, hρ, IsLocalRing.residue_ne_zero_iff_isUnit]
  let L : (IsLocalRing.ResidueField z) → z := Function.surjInv IsLocalRing.residue_surjective
  have hL : ∀ x, ρ (L x) = x := fun x => Function.surjInv_eq IsLocalRing.residue_surjective x
  let W' : Fin (Fintype.card s) → K := fun i => (L (w i) : K)
  refine ⟨Fintype.card s, W', ⟨fun p hp => ?_, fun f hf => ?_⟩, ?_⟩
  · have e1 : aeval W' p = ((aeval (fun i => L (w i)) p : z) : K) := coe_aeval_subalgebra z _ p
    rw [e1, hU, hres]
    simp only [hL]
    intro h0
    exact hp ((algebraicIndependent_iff.mp hw.1) p h0)
  · set v : Option (Fin (Fintype.card s)) → z :=
      fun o => Option.elim o ⟨f, hf⟩ (fun i => L (w i))
    have hnot : ¬ AlgebraicIndependent k
        (fun o : Option (Fin (Fintype.card s)) => o.elim (ρ ⟨f, hf⟩) w) :=
      fun h => (AlgebraicIndependent.option_iff.mp h).2 ((hw.isAlgebraic).isAlgebraic _)
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨q, hq0, hq⟩ := hnot
    refine ⟨q, hq, ?_⟩
    have e1 : aeval (fun o => Option.elim o f W') q = ((aeval v q : z) : K) := by
      rw [← coe_aeval_subalgebra z v q]; congr 2; funext o; cases o <;> rfl
    rw [e1]
    refine ⟨(aeval v q).2, fun h => (hU _).mp h ?_⟩
    rw [hres, ← hq0]; congr 2; funext o; cases o <;> simp [v, hL]
  · have h := hw.lift_cardinalMk_eq_trdeg
    simpa using h.symm

theorem card_eq_trdeg_add_pDegree (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (z : Subalgebra k K) (hz : IsPoint z) [IsLocalRing z] {d : ℕ}
    (W : Fin d → K)
    (hW : IsResiduePBasisLift z W) {d' : ℕ} (hd' : Algebra.trdeg k (IsLocalRing.ResidueField z) = d') :
    d = d' + pDegree k := by
  haveI := essFiniteType_residueField_of_isPoint hB hz
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  have hκk : ringExpChar (IsLocalRing.ResidueField z) = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k _
  haveI : Fact (ringExpChar K).Prime := ⟨hKk ▸ (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  haveI : CharP (IsLocalRing.ResidueField z) (ringExpChar K) := by
    rw [hKk]
    exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField z)).injective _
  have h1 := ExistsHomogeneousLogCoord.isPBasis_residue_of_isResiduePBasisLift z W hW
  have h2 : HasPDegree (ringExpChar (IsLocalRing.ResidueField z)) (IsLocalRing.ResidueField z) d := by
    rw [hκk, ← hKk]; exact ⟨hKk ▸ hpk, _, h1⟩
  exact IsPDegree.unique h2 (pDegreeEqTrdegAddPDegree k _ d' hd')

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end ResidueTranscendenceBasisExistence

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K)

def FixesBaseModSet {σ : Type} (J : Set K) (τ : K → MvPowerSeries σ K) : Prop :=
  ∀ c : k, ∀ d, coeff d (τ (algebraMap k K c)) - coeff d (C (algebraMap k K c) : MvPowerSeries σ K) ∈ J

private theorem mul_mem_spanIn {S : Set K} {r x : K} (hr : r ∈ z) (hx : x ∈ spanIn z S) : r * x ∈ spanIn z S := by
  have := Submodule.smul_mem (Submodule.span z S) (⟨r, hr⟩ : z) (show x ∈ Submodule.span z S from hx)
  rwa [Subalgebra.smul_def] at this

theorem hasCoeffsIn_spanIn_of_isUnitMultiple (hSA : PowerSeriesMapProperties k) {σ : Type} {S : Set K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ (z : Set K)) (hsc : ∀ s ∈ S, IsUnitMultiple (z : Set K) τ s) :
    ∀ y ∈ spanIn z S, HasCoeffsIn (spanIn z S) (τ y) := by
  intro y hy
  change y ∈ Submodule.span z S at hy
  induction hy using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨u, hu, -, hτ⟩ := hsc s hs
    intro d
    rw [hτ, coeff_C_mul, mul_comm]
    exact mul_mem_spanIn z (hu d) (Submodule.subset_span hs)
  | zero => intro d; simp only [map_zero, coeff_zero]; exact (Submodule.span z S).zero_mem
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact (Submodule.span z S).add_mem (hx d) (hy d)
  | smul r y _ hy =>
    show HasCoeffsIn (spanIn z S) (τ ((r : K) * y))
    rw [map_mul]
    exact hSA.coefIn_mul (hk _ r.2) hy

theorem fixesBaseModSet_compExpansion (hSA : PowerSeriesMapProperties k) {σ₁ σ₂ : Type} {S : Set K} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (hk₁ : Preserves τ₁ (z : Set K)) (hsc : ∀ s ∈ S, IsUnitMultiple (z : Set K) τ₁ s)
    (h₁ : FixesBaseModSet (k := k) (spanIn z S) τ₁) (h₂ : FixesBaseModSet (k := k) (spanIn z S) τ₂) :
    FixesBaseModSet (k := k) (spanIn z S) (compExpansion τ₁ τ₂) := by
  classical
  intro c d
  set x := algebraMap k K c
  set d₁ := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set d₂ := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hd : coeff d (compExpansion τ₁ τ₂ x) = coeff d₁ (τ₁ (coeff d₂ (τ₂ x))) := rfl
  have hd0 : d = 0 ↔ d₁ = 0 ∧ d₂ = 0 := by
    rw [← Prod.mk_eq_zero, ← (Finsupp.sumFinsuppAddEquivProdFinsupp).map_eq_zero_iff]; rfl
  have hj := h₂ c d₂
  set j := coeff d₂ (τ₂ x) - coeff d₂ (C x : MvPowerSeries σ₂ K)
  have hspan := hasCoeffsIn_spanIn_of_isUnitMultiple z hSA τ₁ hk₁ hsc j hj d₁
  have e : coeff d₂ (τ₂ x) = coeff d₂ (C x : MvPowerSeries σ₂ K) + j := by simp [j]
  rw [hd, e, map_add, map_add, coeff_C, coeff_C]
  by_cases h2 : d₂ = 0
  · have h1 := h₁ c d₁
    rw [coeff_C] at h1
    have hdd : (d = 0) = (d₁ = 0) := by rw [hd0]; simp [h2]
    simp only [h2, if_true]
    rw [show (if d = 0 then x else 0) = (if d₁ = 0 then x else 0) by simp only [hdd]]
    have : coeff d₁ (τ₁ x) + coeff d₁ (τ₁ j) - (if d₁ = 0 then x else 0) =
        (coeff d₁ (τ₁ x) - (if d₁ = 0 then x else 0)) + coeff d₁ (τ₁ j) := by ring
    rw [this]
    exact (Submodule.span z S).add_mem h1 hspan
  · have hdn : ¬ d = 0 := fun h => h2 (hd0.1 h).2
    simp only [h2, hdn, if_false, map_zero, coeff_zero, zero_add, sub_zero]
    exact hspan

theorem fixesBaseModSet_wordExpansion (hSA : PowerSeriesMapProperties k) {S : Set K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (z : Set K) ∧ (∀ s ∈ S, IsUnitMultiple (z : Set K) p.τ s) ∧
      FixesBaseModSet (k := k) (spanIn z S) p.τ) → FixesBaseModSet (k := k) (spanIn z S) (wordExpansion l).τ
  | [], _ => by
    intro c d
    have e : coeff d ((wordExpansion ([] : List (LocalPresentation k K))).τ (algebraMap k K c)) =
        coeff d (C (algebraMap k K c) : MvPowerSeries (wordExpansion ([] : List (LocalPresentation k K))).σ K) := rfl
    rw [e, sub_self]; exact (Submodule.span z S).zero_mem
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl := fixesBaseModSet_wordExpansion hSA l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact fixesBaseModSet_compExpansion z hSA p.τ (wordExpansion l).τ hp.1 hp.2.1 hp.2.2 hl

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, r a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, _ :: _, List.Forall₂.cons hab h, _, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := exists_mem_of_forall₂_of_mem_right h hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem fixesBaseModMaximal_of_fixesBaseModSet [IsLocalRing z] {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hτ : Preserves τ (z : Set K)) {J : Set K} (hJ : J ⊆ nonUnitsIn z) (h : FixesBaseModSet (k := k) J τ) : FixesBaseModMaximal τ hτ := by
  classical
  intro c
  have hF : HasCoeffsIn (z : Set K) (τ (algebraMap k K c)) := hτ _ (z.algebraMap_mem c)
  rw [residueSeriesRingHom_apply]
  ext d
  have hl := coeff_liftCoeffsOrZero hF d
  have hdiff := (hJ (h c d)).2
  show coeff d (residueSeries z (τ (algebraMap k K c))) = coeff d (C (IsLocalRing.residue z (algebraMap k z c)))
  rw [← map_liftCoeffsOrZero hF, residueSeries_map, coeff_map, coeff_C]
  rw [coeff_C] at hdiff
  split_ifs at hdiff ⊢ with hd0
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, ← isUnitIn_iff_isUnit]
    have e : (((coeff d (liftCoeffsOrZero z (τ (algebraMap k K c))) - algebraMap k z c : z)) : K) =
        coeff d (τ (algebraMap k K c)) - algebraMap k K c := by
      rw [Subalgebra.coe_sub, hl]; rfl
    rw [e]; exact hdiff
  · rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit, hl]
    simpa using hdiff

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end FixesBaseModSet

section MonomialMaximalIdealCodimZero

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem maximalIdealMonomialOfCodimZero (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) (hIdl : BirationalSubalgebras.IdealSheafProperties k) (hMod : BirationalSubalgebras.ModelProperties k)
    (hSA : PowerSeriesMapProperties k) (hCh : ChainProperties k) (hGa : GaussPointProperties k) (hKp : PreservationProperties k) (hGD : GoodnessDescendsFromGenericTranslate k)
    (hMonomialDivUnitMulMonomial : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) : MaximalIdealMonomialOfCodimZero k := by
  intro K _ _ j F W V c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ hGood hnu hCod
  classical
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hdat, hR⟩ := hCod.resolve_left hnu
  have hgen := (hGa.gen0 c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ l hl).2
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have hτfun : (wordExpansion l).τ = fun f => τ f := funext fun f => (hτeq f).symm
  rw [hτfun] at hgen hR hdat
  have : Finite (wordExpansion l).σ := (wordExpansion l).fin
  set π := pullback F.X F.π with hπ
  have hMv := hMod.var hModel
  have hWvar : IsNormalSeparatedVariety W := hMv.1
  have hVW : V ⊆ W := hOpen.1
  have hVvar : IsNormalSeparatedVariety V := hVar.openVar K V W hWvar hOpen ⟨z, hz⟩
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hPt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVar.pt hWvar (hVW hR)
    exact ⟨A, hA, hRA⟩
  have hPz := hPt z hz
  have hPξ := hPt ξ hξ
  have : IsLocalRing z := hB.loc_iff.1 (hB.pt hPz).1
  have hξloc : IsLocalSubalgebra ξ := (hB.pt hPξ).1
  have hle : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
  have hπI : IsCoherentIdeal W π := hMv.2.2.2.1.1
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hTspan⟩ := hIdl.at_pt hWo hπI (hVW hz)
  have hπξz : π ξ = spanIn ξ (π z) := hIdl.gen hWvar hπI (hVW hz) (hVW hξ) hle
  have hπξ : π ξ ⊆ ξ := (hIdl.at_pt hWo hπI (hVW hξ)).1
  have hπne : ∃ f ∈ π z, f ≠ 0 := ⟨f0, by rw [hTspan]; exact Submodule.subset_span hf0T, hf0⟩
  have hmem := (hCh.word_ok c hz hl).1
  have hpi := (hCh.pi c hModel hOpen hInvV).2 z hz
  have hpk : ∀ p ∈ l, Preserves p.τ (z : Set K) := fun p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInvV hz (hmem p hp)).1
  have hτk : Preserves τ (z : Set K) := by
    have := hSA.word_keeps l (S := (z : Set K)) (zero_mem z) hpk
    rwa [hτfun] at this
  have hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m := by
    intro m hm
    have := hSA.word_scales l (R := z) hpk (fun p hp => (hpi p (hmem p hp)).2 m hm)
    rwa [hτfun] at this
  have hrad : ∀ f ∈ π z, HasCoeffsIn (radicalIn z (π z)) (τ f) := by
    have hk : ∀ p ∈ l, Preserves p.τ (radicalIn z (π z)) := fun p hp =>
      hKp.krad p.τ (hpk p hp) hπz (hpi p (hmem p hp)).1
    have := hSA.word_keeps l (S := radicalIn z (π z)) ⟨zero_mem z, 1, by simp [spanIn]⟩ hk
    rw [hτfun] at this
    intro f hf
    exact this f ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  obtain ⟨C'⟩ := hGood
  have hGDz := hGD τ z ξ π hτmove hPz hτk hgen hπz hπne hπξz hrad
  obtain ⟨c', hr, -⟩ := hGDz.2.2.2 C'
  have hzloc : IsLocalSubalgebra z := (hB.pt hPz).1
  obtain ⟨l', hll', hF2⟩ := id hl
  set S : Set K := {x | ∃ p ∈ l', x = p.T} with hSdef
  have hmemb : ∀ p ∈ l', ∃ m ∈ c.M, p ∈ m.presentationsAt z := fun p hp => ResidueSeriesAlgebraicity.exists_mem_of_forall₂_of_mem_right hF2 hp
  have hSz : S ⊆ nonUnitsIn z := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m, hm, hpm⟩ := hmemb p hp
    exact ⟨(hCh.mapsCoeffsInto_of_isMember c hVvar hInvV hz (Or.inr ⟨m, hm, hpm⟩)).2.1, fun hU => hnu ⟨m, hm, p, hpm, hU⟩⟩
  have hJ : spanIn z S ⊆ nonUnitsIn z := fun x hx => by
    rw [← hB.nonU_add hzloc]
    exact (Submodule.span_mono hSz : Submodule.span z S ≤ Submodule.span z (nonUnitsIn z)) hx
  have hSmono : ∀ s ∈ S, s = 0 ∨ s ∈ monomials π z := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩ := hmemb p hp
    rcases c.rad m hm i with h0 | hmo
    · exact Or.inl h0
    · right
      have hR₀m := hmo R₀ hR₀
      have hR₀V : R₀ ∈ V := (m.chart i).2.1 hR₀
      have hπzR₀ : π z = spanIn z (π R₀) := hIdl.gen hWvar hπI (hVW hR₀V) (hVW hz) hdom.1
      have hTz : (m.p i).T ∈ z := hdom.1 hR₀m.1
      refine ⟨hTz, hR₀m.2.1, ?_⟩
      rw [hπzR₀, ← GoodnessDescendsFromGenericTranslate.spanIn_radicalIn]
      refine (Submodule.span_mono (fun f hf => ?_) : Submodule.span z (π R₀) ≤ Submodule.span z (radicalIn z {(m.p i).T}))
      obtain ⟨hfR₀, n, hn⟩ := hR₀m.2.2 hf
      refine ⟨hdom.1 hfR₀, n, ?_⟩
      change f ^ n ∈ Submodule.span R₀ {(m.p i).T} at hn
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hdom.1 a.2⟩, ha⟩
  have hsc : ∀ q ∈ l, ∀ s ∈ S, IsUnitMultiple (z : Set K) q.τ s := by
    intro q hq s hs
    rcases hSmono s hs with h0 | hmo
    · subst h0
      exact ⟨1, fun d => by rw [coeff_one]; split_ifs <;> simp [one_mem, zero_mem], by simp, by simp⟩
    · exact (hpi q (hmem q hq)).2 s hmo
  have hFixesBaseMod : ∀ q ∈ l, ResidueSeriesAlgebraicity.FixesBaseModSet (k := k) (spanIn z S) q.τ := by
    intro q hq
    rw [hll'] at hq
    rcases List.mem_cons.1 hq with rfl | hq'
    · obtain ⟨-, -, hN, hτt⟩ := c.isTor
      intro a d
      have hc0 : algebraMap k K a ∈ F.G.pc 0 := by
        rw [Algebra.algebraMap_eq_smul_one]; exact (F.G.pc 0).smul_mem a F.G.one
      have e := hτt 0 _ hc0
      simp only [Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, mul_one] at e
      rw [e, sub_self]; exact (Submodule.span z S).zero_mem
    · obtain ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩ := hmemb q hq'
      obtain ⟨-, -, -, hkt⟩ := (m.chart i).2.2.1
      have hAR₀ : m.A i ≤ R₀ := ((hB.spec_iff.1 hR₀).2).1
      intro a d
      obtain ⟨G, hG, hGe⟩ := hkt a
      rw [← map_sub, hGe, coeff_C_mul, mul_comm]
      have hTS : (m.p i).T ∈ S := ⟨m.p i, hq', rfl⟩
      have := Submodule.smul_mem (Submodule.span z S) (⟨_, hdom.1 (hAR₀ (hG d))⟩ : z) (Submodule.subset_span hTS)
      rwa [Subalgebra.smul_def] at this
  have hword := ResidueSeriesAlgebraicity.fixesBaseModSet_wordExpansion z hSA l (fun q hq => ⟨hpk q hq, hsc q hq, hFixesBaseMod q hq⟩)
  have hk : ResidueSeriesAlgebraicity.FixesBaseModMaximal τ hτk := ResidueSeriesAlgebraicity.fixesBaseModMaximal_of_fixesBaseModSet z τ hτk hJ (fun a d => by rw [hτeq]; exact hword a d)
  haveI : IsLocalRing ξ := hB.loc_iff.1 hξloc
  obtain ⟨d', W', hW', htrd⟩ := ResidueSeriesAlgebraicity.exists_liftsResidueTranscendenceBasis hB ξ hPξ
  have hρ := ResidueSeriesAlgebraicity.le_card_add_numMonomials_of_ratiosAlgIndependent hB τ π hτk hgen hle C' c' hr hS (fun a ha => (hMonomialsMemMono K π z hPz hπz c' a ha).1)
    (hMonomialDivUnitMulMonomial K π z hPz c') n u n' u' (fun i => ⟨(hdat i).1, (hdat i).2.1, (hdat i).2.2.1, (hdat i).2.2.2.1⟩) hR
    hk W' hW'
  have hCd : C'.d = d' + pDegree k := ResidueSeriesAlgebraicity.card_eq_trdeg_add_pDegree hB ξ hPξ C'.W C'.res htrd
  haveI := essFiniteType_of_isPoint hB hPξ
  obtain ⟨dK, hdK, hD⟩ := (pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 C'.dim
  rw [hdK] at htr
  have hle' : dK ≤ ρ + 0 := by exact_mod_cast htr
  have hc0 : C'.c = 0 := by omega
  have hy : Set.range C'.y = ∅ := by
    have : IsEmpty (Fin C'.c) := by rw [hc0]; infer_instance
    exact Set.range_eq_empty _
  have hmaxl := C'.maxl
  rw [hy, Set.union_empty] at hmaxl
  apply Set.Subset.antisymm
  · intro f hf
    rw [hmaxl] at hf
    refine Submodule.span_mono ?_ hf
    rintro g ⟨a, ha, ha0, rfl⟩
    have := hMonomialsMemMono K π ξ hPξ hπξ C' a ha
    exact ⟨this.1, this.2.2 ha0⟩
  · intro f hf
    rw [← hB.nonU_add hξloc]
    refine Submodule.span_mono ?_ hf
    exact fun g hg => hg.2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end MonomialMaximalIdealCodimZero

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem unitMemOfCodimZero_of_codimZeroOfUnitRadius (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hGO : GlobalPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.BallTranslationProperties k) (hMonomialDivisor : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k)
    (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) : UnitMemOfCodimZero k := by
  have hRank := rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb
  have hR0 := maximalIdealMonomialOfCodimZero k hB hV hI hM hSA hCh hGam hKp hGD hMonomialDivisor hMonomialsMemMono
  exact unitMemOfCodimZero_of_ballProperties k hGaussPointExistsUnique hGO hRank hR0 hGD hGam hCh hSA hKp hBall hB hI hM hV hCodimZeroOfUnitRadius hIcl

theorem codimLEPreservedByStableBlowup_of_stabilityProperties (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hGO : GlobalPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.BallTranslationProperties k) (hMonomialDivisor : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k)
    (hNV : GlobalPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) (hPowerSeriesHomExt : BallFamilies.PowerSeriesHomExtensionLaws k)
    (hST : BallFamilies.TaylorSubstitutionOfLogSubmersive k) (hStabilityProperties : BallFamilies.StabilityProperties k) : GlobalPresentations.CodimLEPreservedByStableBlowup k := by
  have hCodimZeroOfUnitRadius := codimZeroOfUnitRadius_of_taylorMap k hB hV hI hIcl hM hTP hMonomialsMemMono hKp hCh hSA hPowerSeriesHomExt hST hStabilityProperties
    (codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI)
  have hCodimLEStableUnderBlowup := codimLEStableUnderBlowup_of_normalVariety k hB hV hI hP hM hNV hGaussPointExistsUnique
  have hUnitMemOfCodimZero := unitMemOfCodimZero_of_codimZeroOfUnitRadius k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointExistsUnique hGO hBall hMonomialDivisor hMonomialsMemMono
    hCodimZeroOfUnitRadius hIcl
  exact codimLEPreservedByStableBlowup_of_unitMem k hCodimLEStableUnderBlowup hUnitMemOfCodimZero hCodimZeroOfUnitRadius

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
