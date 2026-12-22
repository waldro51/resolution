module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialIntegralClosure
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals

@[expose] public section

section TaylorSpanIntegralClosure

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialValuationBound
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def MonomialValuationBound : Prop := ∀ (A : LocalizedFrame k), A.HasCodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ R,
  IsCenterOnBlowup A.F s w R → IsLogRegular A.boundaryIdeal R → ∀ MI : IdealSheaf k A.K, A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI →
  (∀ R' ∈ {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R}, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal A.boundaryIdeal (pullback A.space J) MI R' ∧ IsMonomialIdeal A.boundaryIdeal MI R') →
  ∀ μ ∈ MI R ∩ monomials A.boundaryIdeal R, w.v μ ≤ A.idealNorm J w

variable {k}
theorem hasTaylor_mono {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    {P Q : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} (h : HasTaylorFamily π R P)
    (hPQ : ∀ σ τ, P σ τ → Q σ τ) : HasTaylorFamily π R Q := by
  obtain ⟨c, τ, h0, hT, hP⟩ := h
  exact ⟨c, τ, h0, hT, hPQ _ _ hP⟩

theorem apply_subset_apply_of_isLogDerivativeClosure {K : Type u} [Field K] [Algebra k K] {π I MI : IdealSheaf k K} {R : Subalgebra k K}
    (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal π I MI R) : I R ⊆ MI R := by
  obtain ⟨c, τ, h0, -, hM⟩ := h
  intro f hf
  rw [hM]
  apply Submodule.subset_span
  refine ⟨f, hf, 0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h0]

theorem idealNorm_nonneg {K : Type u} [Field K] [Algebra k K] (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) :
    0 ≤ idealNorm W J w := by
  unfold idealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

variable (k)
theorem of_bound (hB : MonomialValuationBound k) (hGO : GoodLocusIsOpen k) (hPQ : PullbackIsAdmissible k) (hMM : TaylorCoeffIdealMonomial k)
    (hMS : MonomialIdealSeen k) : DominatesOfCodimZero k := by
  intro A hcod s J hs hJ w hw hGd
  obtain ⟨R, ⟨hRW, hwR⟩, hgood⟩ := hGd
  have hMW : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hGW, hGinv, -⟩ := hGO A.K A.j A.F (normalizedBlowup A.F.X s) hMW
  have hJG := hPQ A.K A.j A.F (normalizedBlowup A.F.X s) {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} J hMW hGW hJ.1
  obtain ⟨MI, hMIq, hMI, -⟩ := hMM A.K A.j A.F (normalizedBlowup A.F.X s) {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R}
    (pullback A.F.X J) hMW hGW hGinv (fun R hR => hR.2) hJG
  have hRG : R ∈ {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} := ⟨hRW, hgood⟩
  obtain ⟨hMOf, hMono⟩ := hMI R hRG
  have hbd := hB A hcod s J hs hJ w hw R ⟨hRW, hwR⟩ hgood MI hMIq hMI
  have hsee := (hMS A.K A.j A.F (normalizedBlowup A.F.X s) R (MI R ∩ monomials (pullback A.F.X A.F.π) R) hMW hRW hgood
    Set.inter_subset_right).2 w hw hwR (A.idealNorm J w) (idealNorm_nonneg _ _ _) hbd
  refine ⟨R, hRW, hwR, hasTaylor_mono hsee ?_⟩
  intro σ τ hτ f hf
  apply hτ
  rw [← hMono]
  exact apply_subset_apply_of_isLogDerivativeClosure hMOf hf

theorem toFun_le_idealNorm_of_mem_integralClosure (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k) (hG : GaussNormProperties k)
    (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : IsCoherentIdeal A.space J) {w : A.Point} {z : Subalgebra k A.K}
    (hz : z ∈ normalizedBlowup A.space s) (hw : w.HasCenterOn z) {μ : A.K} (hμ : μ ∈ integralClosureIdeal z (pullback A.space J z)) (hμz : μ ∈ z) :
    w.v μ ≤ A.idealNorm J w := by
  have hMX := (hM.self A.F).1
  have hMs := hM.isModel_normalizedBlowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hM.var hMs
  have hoS : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hJs := (hI.pull_idl A.F.var hoS hMod.1 hJ).1
  obtain ⟨hsub, -, T, hT, ⟨f0, hf0, -⟩, hJT⟩ := hI.at_pt hoS hJs hz
  have hTz : T ⊆ z := fun x hx => hsub (by rw [hJT]; exact Submodule.subset_span hx)
  have h1 := (hPt.norm hVs hz hw hT ⟨f0, hf0⟩ hTz hJT).2
  have h2 := hPt.norm_pull A.F.var hVs hMod.1 hJ ⟨z, hz, hw⟩
  have hb : ∀ f ∈ pullback A.space J z, w.v f ≤ A.idealNorm J w := fun f hf => by
    show w.v f ≤ idealNorm A.F.X J w
    rw [← h2]; exact h1 f hf
  exact (hG.span_le (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hsub (idealNorm_nonneg _ _ _) hb).2 μ hμ hμz

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialValuationBound

end TaylorSpanIntegralClosure

section MonomialRadicals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem exists_mem_of_forall₂ {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, r a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons (b := b) h t, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, by simp, h⟩
    · obtain ⟨b', hb', hr⟩ := exists_mem_of_forall₂ t a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hr⟩

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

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
    have : f ∈ nonUnitsIn R' := hd.2 (show f ∈ nonUnitsIn R from ⟨hf, h⟩)
    exact this.2

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} {S T : Set K} (h : R ≤ R') (hS : S ⊆ spanIn R' T) :
    spanIn R S ⊆ spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact (Submodule.span R' T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' T).add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]; exact (Submodule.span R' T).smul_mem _ hx

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have : r * x = (⟨r, hr⟩ : R) • x := rfl
  rw [this]; exact (Submodule.span R S).smul_mem _ hx

theorem mul_mem_spanIn_image_mul {R : Subalgebra k K} {S : Set K} (c : K) {x : K} (hx : x ∈ spanIn R S) :
    c * x ∈ spanIn R ((fun y => c * y) '' S) := by
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_spanIn ⟨x, hx, rfl⟩
  | zero => rw [mul_zero]; exact (Submodule.span R _).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add]; exact (Submodule.span R _).add_mem hx hy
  | smul a x _ hx =>
    have e : c * (a • x) = a • (c * x) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact (Submodule.span R _).smul_mem _ hx

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (spanIn_subset_spanIn_of_le h subset_spanIn))
    (spanIn_subset_spanIn_of_le le_rfl (fun x hx => subset_spanIn (subset_spanIn hx)))

theorem radicalIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S :=
  fun _ hf => ⟨h hf.1, hf.2.choose, spanIn_subset_spanIn_of_le h subset_spanIn hf.2.choose_spec⟩

theorem mul_mem_radicalIn_singleton {R : Subalgebra k K} {m x r : K} (hx : x ∈ radicalIn R {m}) (hr : r ∈ R) : r * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  refine ⟨R.mul_mem hr hxR, n, ?_⟩
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_spanIn_singleton_iff.2 ⟨r ^ n * a, R.mul_mem (R.pow_mem hr n) ha, by rw [mul_pow, e]; ring⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m z : K} (hm : m ∈ R) (hz : z ∈ R) :
    z ∈ radicalIn R {m} ↔ (⟨z, hz⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨-, n, hn⟩
    obtain ⟨a, ha, e⟩ := mem_spanIn_singleton_iff.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, ?_⟩⟩
    apply Subtype.ext
    simp [e]
  · rintro ⟨n, hn⟩
    obtain ⟨a, e⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hz, n, mem_spanIn_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
    have := congrArg Subtype.val e
    simpa using this.symm

theorem add_mem_radicalIn_singleton {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  have hx' := (mem_radicalIn_singleton_iff hm hx.1).1 hx
  have hy' := (mem_radicalIn_singleton_iff hm hy.1).1 hy
  rw [mem_radicalIn_singleton_iff hm (R.add_mem hx.1 hy.1)]
  exact add_mem hx' hy'

theorem zero_mem_radicalIn_singleton {R : Subalgebra k K} {m : K} : (0 : K) ∈ radicalIn R {m} :=
  ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R _).zero_mem⟩

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {m : K} {S : Set K} (hm : m ∈ R) (hS : ∀ y ∈ S, y ∈ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact zero_mem_radicalIn_singleton
  | add y z _ _ hy hz => exact add_mem_radicalIn_singleton hm hy hz
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_radicalIn_singleton hy a.2

theorem radicalIn_spanIn_singleton {R : Subalgebra k K} {m : K} : radicalIn R (spanIn R {m}) = radicalIn R {m} := by
  unfold radicalIn
  have : spanIn R (spanIn R {m}) = spanIn R {m} := by
    unfold spanIn; rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
  rw [this]

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ monomials π R) (hb : b ∈ monomials π R) :
    a * b ∈ monomials π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, n', hn'⟩ := hb.2.2 hf
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨r', hr', e'⟩ := mem_spanIn_singleton_iff.1 hn'
  exact ⟨hfR, n + n', mem_spanIn_singleton_iff.2 ⟨r * r', R.mul_mem hr hr', by rw [pow_add, e, e']; ring⟩⟩

theorem pow_mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {g m : K} (hg : g ∈ monomials π R) (hm : m ∈ monomials π R) :
    ∀ d : ℕ, g ^ d * m ∈ monomials π R
  | 0 => by rw [pow_zero, one_mul]; exact hm
  | d + 1 => by
    have := mul_mem_monomials hg (pow_mul_mem_monomials hg hm d)
    rw [pow_succ]; convert this using 1; ring

theorem span_singleton_pow_le {R : Subalgebra k K} (g : K) :
    ∀ d : ℕ, (Submodule.span R {g} ^ d : Submodule R K) ≤ Submodule.span R {g ^ d}
  | 0 => by
    rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | d + 1 => by
    rw [pow_succ, pow_succ]
    calc (Submodule.span R {g} ^ d * Submodule.span R {g} : Submodule R K)
        ≤ Submodule.span R {g ^ d} * Submodule.span R {g} := mul_le_mul' (span_singleton_pow_le g d) le_rfl
      _ = Submodule.span R {g ^ d * g} := by rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem subset_of_isTaylorCoeffIdeal {π I MI : IdealSheaf k K} {R : Subalgebra k K}
    (h : IsTaylorCoeffIdeal π I MI R) : I R ⊆ MI R := by
  obtain ⟨c, τ, h0, -, hM⟩ := h
  intro f hf
  rw [hM]
  apply Submodule.subset_span
  refine ⟨f, hf, 0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h0]

theorem hasTaylorFamily_mono {π : IdealSheaf k K} {R : Subalgebra k K}
    {P Q : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} (h : HasTaylorFamily π R P)
    (hPQ : ∀ σ τ, P σ τ → Q σ τ) : HasTaylorFamily π R Q := by
  obtain ⟨c, τ, h0, hT, hP⟩ := h
  exact ⟨c, τ, h0, hT, hPQ _ _ hP⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds

end MonomialRadicals

section MonomialValuationBound

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem pullback_eq_spanIn_of_dominates (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    {R z : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hzR : Dominates z R) (J0 : IdealSheaf k A.K) :
    pullback A.space J0 z = spanIn z (pullback A.space J0 R) := by
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := ⟨s, hs, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  rw [← hI.pull_pull A.F.var hVs hModifs.1 hz ⟨R, hR, hzR⟩]
  exact hI.pull_at hVs hR hz hzR

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem monomialValuationBound (hMonomialMemIntegralClosure : MonomialMemIntegralClosure k) (hEU : StrictStableIdealExtends k) (hCL : ChainLiftsToBlowup k) (hStabilityProperties : StabilityProperties k)
    (hLL : LogBlowupPreservesLogRegular k) (hGO : GoodLocusIsOpen k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k)
    (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k) (hG : GaussNormProperties k) : MonomialValuationBound k := by
  intro A hcod s J hs hJ w hw R hCn hgood MI hMIq hMI μ hμ
  have hMX : A.F.IsNormalizedBlowup A.space := (hM.self A.F).1
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  have hSS : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hXX : IsOpenIn A.space A.space := ⟨subset_rfl, fun R hR => hV.pt A.F.var hR⟩
  obtain ⟨hGop, hGinv, -⟩ := hGO A.K A.j A.F (normalizedBlowup A.F.X s) hMs
  have hRG : R ∈ {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} := ⟨hCn.1, hgood⟩
  have hGG : IsOpenIn {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} := ⟨subset_rfl, hGop.2⟩
  obtain ⟨-, c', hc'tor, hsame⟩ := hCL A.c hMX hXX A.F.inv s {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} hs hGop
  have hS' : IsStrictlyStable c' {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI :=
    hStabilityProperties.mono c' hMs hGop hGinv _ MI hGG hMIq.1 (fun R' hR' => (hMI R' hR').2)
  have hS : IsStrictlyStable A.c {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI := by
    refine ⟨hMIq.1, fun R' hR' p hp => hS'.2 R' hR' p ?_⟩
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · exact Or.inl hc'tor.symm
    · obtain ⟨m', hm', hmm'⟩ := exists_mem_of_forall₂ hsame m hm
      exact Or.inr ⟨m', hm', by rw [hmm' R' hR']; exact hpm⟩
  obtain ⟨I, d, hIst, hInbl, hIpull⟩ := hEU A s _ MI hs hGop ⟨R, hRG⟩ hS hMIq.2.2
  have hMI' : A.F.IsNormalizedBlowup (normalizedBlowup A.space I) := ⟨I, hIst.1, rfl⟩
  obtain ⟨z, ⟨hz, hwz⟩, -⟩ := hM.centre hMI' hw
  have hzloc : BirationalSubalgebras.IsLocalSubalgebra z := hPt.cen_loc hwz
  have hcl := (hM.closeUp A.K A.j A.F (normalizedBlowup A.space s) _ MI hMs hGop ⟨R, hRG⟩ hGinv hMIq).1.1
  obtain ⟨R₁, hR₁, hzR⟩ := (hNormalizedBlowupProperties.var hVs hcl).2.1.1 z (hInbl ▸ hz)
  have hR₁R : R₁ = R := hPt.cen_uniq hVs hR₁ hCn.1 (hasCenter_of_dominates hwz hzR) hCn.2
  rw [hR₁R] at hzR
  have hpl := fun J0 => pullback_eq_spanIn_of_dominates hI hM A hs.1 hCn.1 hzloc hzR J0
  have hpsQ := hM.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.space s) (normalizedBlowup A.space s) s hMs hSS hs.1
  obtain ⟨g, hg⟩ := (hNormalizedBlowupProperties.var A.F.var hs.1.1).2.2.1 R hCn.1
  obtain ⟨hpsR, -, T0, -, ⟨f0, hf0T, hf0⟩, hT0⟩ := hI.at_pt hSS hpsQ.1 hCn.1
  have hgR : g ∈ R := hpsR (by rw [hg]; exact subset_spanIn (Set.mem_singleton g))
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f0 ∈ spanIn R {(0 : A.K)} := by rw [← hg, hT0]; exact subset_spanIn hf0T
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 this
    exact hf0 (by rw [e, mul_zero])
  have hgM : g ∈ monomials A.boundaryIdeal R := ⟨hgR, hg0, fun f hf => by
    have := hpsQ.2.2 R hCn.1 hf
    rwa [hg, radicalIn_spanIn_singleton] at this⟩
  have hTM : (fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R) ⊆ monomials A.boundaryIdeal R := by
    rintro _ ⟨m, hm, rfl⟩; exact pow_mul_mem_monomials hgM hm.2 d
  have hPullbackEqSpan : pullback A.space I R = spanIn R ((fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R)) := by
    rw [hIpull R hRG]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_le le_rfl
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ Submodule.span R {g ^ d} := by
        apply span_singleton_pow_le g d
        have : Submodule.span R (pullback A.space s R) = Submodule.span R {g} := by
          rw [hg]; exact Submodule.span_eq _
        rw [← this]; exact ha
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha'
      have hb' : b ∈ spanIn R (MI R ∩ monomials A.boundaryIdeal R) := by rw [← (hMI R hRG).2]; exact hb
      rw [mul_assoc]
      exact mul_mem_spanIn hr (mul_mem_spanIn_image_mul (g ^ d) hb')
    · apply spanIn_subset_spanIn_of_le le_rfl
      rintro _ ⟨m, hm, rfl⟩
      refine subset_spanIn ⟨g ^ d, ?_, m, hm.1, rfl⟩
      apply Submodule.pow_mem_pow
      rw [hg]; exact Submodule.subset_span (subset_spanIn (Set.mem_singleton g))
  obtain ⟨hzG, hIsM, -⟩ := hLL A.K A.j A.F s I R z hs.1 hIst.1 hCn.1 hz hzR hgood ⟨_, hTM, hPullbackEqSpan⟩
  obtain ⟨h, hh⟩ := (hNormalizedBlowupProperties.var A.F.var hIst.1.1).2.2.1 z hz
  have hzT : spanIn z ((fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R)) = spanIn z {h} := by
    rw [← hh, hpl I, hPullbackEqSpan, spanIn_spanIn_of_le hzR.1]
  have hμT : g ^ d * μ ∈ (fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R) := ⟨μ, hμ, rfl⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : g ^ d * μ ∈ spanIn z {(0 : A.K)} := by rw [← hzT]; exact subset_spanIn hμT
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 this
    exact (hTM hμT).2.1 (by rw [e, mul_zero])
  obtain ⟨_, ⟨μ', hμ', rfl⟩, -, hzT'⟩ := hB.gen_of_princ hzloc hh0 hzT
  have hgd0 : g ^ d ≠ 0 := pow_ne_zero d hg0
  have hMIsub : MI R ⊆ spanIn z {μ'} := by
    rw [(hMI R hRG).2]
    apply spanIn_subset_spanIn_of_le hzR.1
    intro x hx
    have : g ^ d * x ∈ spanIn z {g ^ d * μ'} := by rw [← hzT']; exact subset_spanIn ⟨x, hx, rfl⟩
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 this
    refine mem_spanIn_singleton_iff.2 ⟨r, hr, ?_⟩
    apply mul_left_cancel₀ hgd0
    rw [e]; ring
  have hμ'z : μ' ∈ z := hzR.1 hμ'.2.1
  have hμ'0 : μ' ≠ 0 := hμ'.2.2.1
  have hμ'M : μ' ∈ monomials A.boundaryIdeal z := by
    refine ⟨hμ'z, hμ'0, ?_⟩
    show pullback A.space A.F.π z ⊆ radicalIn z {μ'}
    rw [hpl A.F.π]
    exact spanIn_subset_radicalIn_singleton hμ'z (fun y hy => radicalIn_mono hzR.1 (hμ'.2.2.2 hy))
  have hJR : pullback A.space J R ⊆ MI R := subset_of_isTaylorCoeffIdeal (hMI R hRG).1
  have hJz : pullback A.space J z ⊆ spanIn z {μ'} := by
    rw [hpl J]; exact spanIn_subset_spanIn_of_le le_rfl (fun f hf => hMIsub (hJR hf))
  have hdiv : ∀ f ∈ pullback A.space J z, f / μ' ∈ z := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (hJz hf)
    rwa [mul_div_assoc, div_self hμ'0, mul_one]
  have hJRsub : pullback A.space J R ⊆ R :=
    (hI.at_pt hSS (hM.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.space s) (normalizedBlowup A.space s) J hMs hSS hJ.1).1 hCn.1).1
  have hTay : HasTaylorFamily A.boundaryIdeal z (fun _ τ => spanIn z (MI R) =
      spanIn z {g | ∃ f ∈ spanIn z (pullback A.space J R), ∃ d, g = coeff d (τ f)}) :=
    hIsM (pullback A.space J R) (MI R) hJRsub (hMI R hRG).1
  have hTay' : HasTaylorFamily A.boundaryIdeal z (fun _ τ =>
      (1 : A.K) ∈ spanIn z {g | ∃ f ∈ pullback A.space J z, ∃ d, g = coeff d (τ f) / μ'}) := by
    apply hasTaylorFamily_mono hTay
    intro σ τ hτ
    have h1 : μ' ∈ spanIn z {g | ∃ f ∈ spanIn z (pullback A.space J R), ∃ d, g = coeff d (τ f)} := by
      rw [← hτ]; exact subset_spanIn hμ'.1
    have h2 := mul_mem_spanIn_image_mul μ'⁻¹ h1
    rw [inv_mul_cancel₀ hμ'0] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨f, hf, e, rfl⟩, rfl⟩
    refine ⟨f, by rw [hpl J]; exact hf, e, ?_⟩
    rw [div_eq_mul_inv, mul_comm]
  have hicl := hMonomialMemIntegralClosure A hcod I J hIst hJ w hw z ⟨hz, hwz⟩ hzG μ' hμ'M hdiv hTay'
  have hle := MonomialValuationBound.toFun_le_idealNorm_of_mem_integralClosure k hV hI hM hPt hG A hIst.1 hJ.1.1 hz hwz hicl hμ'z
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (hMIsub hμ.1)
  rw [e, w.mul r (hwz.1 hr) μ' (hwz.1 hμ'z)]
  calc w.v r * w.v μ' ≤ 1 * w.v μ' := mul_le_mul_of_nonneg_right (hwz.2 r hr).1 (w.nonneg _)
    _ = w.v μ' := one_mul _
    _ ≤ A.idealNorm J w := hle

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end MonomialValuationBound

section CodimZeroOfMonomialIntegralClosure

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem of_monomialMemIntegralClosure (hMonomialMemIntegralClosure : MonomialMemIntegralClosure k) (hEU : StrictStableIdealExtends k) (hCL : ChainLiftsToBlowup k) (hStabilityProperties : StabilityProperties k)
    (hLL : LogBlowupPreservesLogRegular k) (hGO : GoodLocusIsOpen k) (hMM : TaylorCoeffIdealMonomial k) (hMS : MonomialIdealSeen k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k)
    (hG : GaussNormProperties k) : DominatesOfCodimZero k :=
  MonomialValuationBound.of_bound k (monomialValuationBound k hMonomialMemIntegralClosure hEU hCL hStabilityProperties hLL hGO hB hV hI hNormalizedBlowupProperties hM hPt hG)
    hGO hM.pullbackIdealQuasiCoherent hMM hMS

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CodimZeroOfMonomialIntegralClosure
