module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeCenter
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartsOverChart
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartRadical
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFrame
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeBlowupLiesOver
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeTaylorSubstitution
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HasseNormBallSup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeGrading
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePullbackStable
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePreimageOpenInvariant
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamilyLift
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChainLift
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedPresentationsCommute
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstRename
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeLogJacobianUnit
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeGaussExtension

@[expose] public section

section CubeExistenceFromChains

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeProperties_of_cubeGradingCharacterization (hG : CubeGradingCharacterization k) (hcod : CodimLEOnCube k) (hS : CubePullbackStable k) (hP : CubePointRestriction k) (hE : CubeGaussExtensionExists k)
    (hO : CubePreimageOpenInvariant k) : BallAppending.CubeProperties k := by
  intro A B i ι _ v N h
  obtain ⟨σ, hσ⟩ := h.wt
  have hV : IsCubeVariables i v N := ⟨h.pos, h.indep, h.gen⟩
  obtain ⟨-, he, hr⟩ := hG i ι v N A.F.G B.F.G σ hV hσ
  have hS' := hS A B i ι v N h
  exact ⟨by simp only [LocalizedFrame.effectiveDim, he], by simp only [LocalizedFrame.rank, hr], hcod A B i ι v N h, hS'.1,
    hS'.2.1, hS'.2.2, hP A B i ι v N h, hE A B i ι v N h, hO A B i ι v N h⟩

theorem cubePreservesLogRegular_of_cubeTubeGoodOfGood (hGd : CubeTubeGoodOfGood k) (hDn : CubeHasseNormBallSupEq k) : BallAppending.CubePreservesLogRegular k := by
  intro A B i ι _ v N h s hs u hu w hw hg
  refine ⟨hGd A B i ι v N h s hs u hu w hw hg, ?_⟩
  intro J hJ
  exact hDn A B i ι v N h s hs u hu w hw hg J hJ

theorem existsCube_of_cubeChainLifts (hGE : CubeGradingExists k) (hF : CubeFrameExists k) (hC : CubeChainLifts k) : BallAppending.ExistsCube k := by
  intro A K' _ _ i ι _ v N hN hind hgen
  have hV : IsCubeVariables i v N := ⟨hN, hind, hgen⟩
  obtain ⟨G', σ, hpc⟩ := hGE i ι v N A.F.G hV
  have htr : ∀ f, IsHomogeneous A.F.G f → IsHomogeneous G' (i f) := by
    rintro f ⟨l, hf⟩
    refine ⟨fun b => Sum.elim l (0 : ι → ℤ) (σ b), ?_⟩
    show i f ∈ (G'.pc _ : Set K')
    rw [hpc]
    exact ⟨f, hf, by simp⟩
  have hv : ∀ a, IsHomogeneous G' (v a) := by
    intro a
    classical
    refine ⟨fun b => Sum.elim (0 : Fin A.j → ℤ) (Pi.single a 1) (σ b), ?_⟩
    show v a ∈ (G'.pc _ : Set K')
    rw [hpc]
    refine ⟨1, A.F.G.one, ?_⟩
    rw [map_one, one_mul, Finset.prod_eq_single a]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · simp
  obtain ⟨F', hX, hGG, hπ, hpp⟩ := hF i ι v N A.F hV A.pp G' htr hv
  have hpc' : ∀ l e, (F'.G.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i A.F.G v l e := by
    rw [hGG]
    exact hpc
  obtain ⟨c', hl⟩ := hC A i ι v N F' σ hV hX hπ hpc'
  refine ⟨_, F', c', hpp, ⟨hN, hind, hgen, hX, fun R' _ => by rw [hπ], ⟨σ, fun l e f hf => ?_⟩, hl⟩⟩
  show _ ∈ (F'.G.pc _ : Set K')
  rw [hpc']
  exact ⟨f, hf, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeExistenceFromChains

section CubePointGoodOfGood

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u

section
variable (k : Type u) [Field k]

theorem CubePointGoodOfGood.isLogRegular_of_mem_spec_cubeChartOfGenerator [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (m : ℕ) (v : Fin m → K')
    (N : Fin m → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (R : Subalgebra k K) (π : IdealSheaf k K) (g : K) (π' : IdealSheaf k K') (hRpt : IsPoint R) (hgR : g ∈ R) (hg0 : g ≠ 0)
    (hπR : π R = spanIn R {g}) (hgood : IsLogRegular π R) (R' : Subalgebra k K') (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N))
    (hdom : Dominates R' (R.map i)) (hπ' : π' R' = spanIn R' {i g}) : IsLogRegular π' R' := by
  obtain ⟨C⟩ := hgood
  let π₀ : IdealSheaf k K := fun S => spanIn S {g}
  let C₀ : LogCoordinates R (π₀ R) := logCoordOfRadEq C (by rw [hπR])
  have hgMono : g ∈ monomials π₀ R := by
    refine ⟨hgR, hg0, fun x hx => ⟨spanIn_subset R (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, hu⟩ := hMonomialDivUnitMulMonomial K π₀ R hRpt C₀ g hgMono
  set u := g / laurentMonomial C₀.e a with hudef
  have hgu : g = u * laurentMonomial C₀.e a := by rw [hudef, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ spec (localizationAway A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (localizationAway A f) R hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : R ∈ spec (localizationAway (localizationAway A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : localizationAway A f ≤ localizationAway (localizationAway A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA1 : u ∈ localizationAway (localizationAway A f) s := hA'A1 (hT (by simp))
  have hLCc := hLC
  obtain ⟨-, -, -, -, hPG, -, ha₀Q, -, hrad⟩ := hLCc
  have hQA1 : ∀ q ∈ C₀.Q, laurentMonomial C₀.e q ∈ localizationAway (localizationAway A f) s :=
    fun q hq => hPG.2.1 (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  have hLC1 := isLogChart_cubeBase hB i v hv hgen hv0 hLC
  let π₂ : IdealSheaf k K' := fun S => spanIn S {i g}
  obtain ⟨-, hLC3⟩ := hCS K' _ π₂ (cubeBase i (localizationAway (localizationAway A f) s) v) (C₀.r + m) C₀.c C₀.d (appendUnits i C₀.e v hv0) (prodNonnegExponents m C₀.Q)
    (cubeChartMonoid C₀.Q a N) (i ∘ C₀.y) (i ∘ C₀.W) (Fin.append a₀ 1) hLC1 (prodNonnegExponents_le_cubeChartMonoid _ _ _) (cubeChartMonoid_fg C₀.fg a N) (mem_saturation_of_nsmul_mem _)
    (radicalIn_spanIn_map_eq_of_mem_spec_cubeChart hB i v hv0 N hQA1 haQ ha₀Q huA1 hgu hrad)
  have hR'A3 : R' ∈ spec (cubeChart i (localizationAway (localizationAway A f) s) C₀.e v hv0 C₀.Q a N) :=
    mem_spec_cubeChart_of_dominates hB i v hv0 N hRA1 hQA1 haQ hu hgu hLC3.1 hR' hdom
  obtain ⟨C', -⟩ := hCG K' π₂ _ _ _ _ _ _ _ _ _ hLC3 R' hR'A3
  exact ⟨by rw [hπ']; exact C'⟩

theorem cubePointGoodOfGood_of_logChartProperties [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) : CubePointGoodOfGood k := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQV hRpt hgR hg0 hπR hgood R' hR' hdom hπ'
  classical
  let σ := Fintype.equivFin ι
  have hrv : Set.range (v ∘ σ.symm) = Set.range v := σ.symm.surjective.range_comp v
  have hq : cubeChartOfGenerator i R g v N = cubeChartOfGenerator i R g (v ∘ σ.symm) (N ∘ σ.symm) := by
    unfold cubeChartOfGenerator
    rw [hrv]
    have : Set.range (fun b => i g ^ (N ∘ σ.symm) b / (v ∘ σ.symm) b) = Set.range (fun a => i g ^ N a / v a) :=
      σ.symm.surjective.range_comp (fun a => i g ^ N a / v a)
    rw [this]
  refine isLogRegular_of_mem_spec_cubeChartOfGenerator k hB hGC hCS hCG hMonomialDivUnitMulMonomial i _ (v ∘ σ.symm) (N ∘ σ.symm) (hQV.2.1.comp _ σ.symm.injective)
    (by rw [hrv]; exact hQV.2.2) R π g π' hRpt hgR hg0 hπR hgood R' (hq ▸ hR') hdom hπ'
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubePointGoodOfGood

section CubePointRestriction

section CenterComap

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') (S : Subalgebra k K') (x : K) :
    IsUnitIn (S.comap i) x ↔ IsUnitIn S (i x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

def comap (i : K →ₐ[k] K') (u : GlobalPresentations.SeminormPoint k K') : GlobalPresentations.SeminormPoint k K where
  R := u.R.comap i
  v f := u.v (i f)
  junk x hx := u.junk _ (fun h => hx ((Subalgebra.mem_comap _ _ _).2 h))
  nonneg x := u.nonneg _
  one := by show u.v (i 1) = 1; rw [map_one]; exact u.one
  mul x hx y hy := by
    show u.v (i (x * y)) = u.v (i x) * u.v (i y)
    rw [map_mul]; exact u.mul _ ((Subalgebra.mem_comap _ _ _).1 hx) _ ((Subalgebra.mem_comap _ _ _).1 hy)
  add x hx y hy := by
    show u.v (i (x + y)) ≤ max (u.v (i x)) (u.v (i y))
    rw [map_add]; exact u.add _ ((Subalgebra.mem_comap _ _ _).1 hx) _ ((Subalgebra.mem_comap _ _ _).1 hy)
  triv c := by show u.v (i (algebraMap k K c)) ≤ 1; rw [AlgHom.commutes]; exact u.triv c
  supp x hx := by
    show u.v (i x) = 0 ↔ ¬ IsUnitIn (u.R.comap i) x
    rw [u.supp _ ((Subalgebra.mem_comap _ _ _).1 hx), isUnitIn_comap_iff]

lemma comap_hasCenter (i : K →ₐ[k] K') (u : GlobalPresentations.SeminormPoint k K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hu : u.HasCenterOn R') (hd : Dominates R' (R.map i)) : (comap i u).HasCenterOn R := by
  obtain ⟨hle, hv⟩ := hu
  obtain ⟨hmap, hnon⟩ := hd
  have hmem : ∀ f ∈ R, i f ∈ R' := fun f hf => hmap (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  refine ⟨fun f hf => (Subalgebra.mem_comap _ _ _).2 (hle (hmem f hf)), fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hv (i f) (hmem f hf)
  refine ⟨h1, ?_⟩
  show u.v (i f) < 1 ↔ ¬ IsUnitIn R f
  rw [h2]
  constructor
  · intro hn hU
    refine hn ⟨hmem f hf, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero]; exact hU.2.1
    · rw [← map_inv₀]; exact hmem _ hU.2.2
  · intro hn
    have hnu : i f ∈ nonUnitsIn (R.map i) := by
      refine ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun hU => hn ⟨hf, ?_, ?_⟩⟩
      · intro h0; exact hU.2.1 (by rw [h0, map_zero])
      · obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hU.2.2
        have hgi' : i g = i f⁻¹ := by rw [hgi, map_inv₀]
        have : g = f⁻¹ := RingHom.injective (i : K →+* K') hgi'
        rw [← this]; exact hg
    exact (hnon hnu).2

lemma apply_mem_span_image (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    (T : Set K) (x : K) (hx : x ∈ Submodule.span R T) : i x ∈ Submodule.span R' (i '' T) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have hr : i r ∈ R' := h (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    have : i (r • x) = (⟨i r, hr⟩ : R') • i x := by
      change i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    (T : Set K) : spanIn R' (i '' spanIn R T) = spanIn R' (i '' T) := by
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_span_image i h T x hx
  · exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.image_mono Submodule.subset_span))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction

end CenterComap

section CubePointRestriction

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma idealNorm_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (w : GlobalPresentations.SeminormPoint k K) (h : ∀ R ∈ W, J R = J' R) :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor <;> rintro ⟨R, hR, hc, f, hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

lemma idealNorm_pullbackIdeal_eq_idealNorm_comap (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'}
    (hX : IsNormalSeparatedVariety X) (hX' : IsNormalSeparatedVariety X') {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (u : GlobalPresentations.SeminormPoint k K')
    {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R ∈ X) (hR' : R' ∈ X') (huc : u.HasCenterOn R')
    (hdom : Dominates R' (R.map i)) (hpull : pullbackIdeal i X J R' = spanIn R' (i '' J R)) :
    idealNorm X' (pullbackIdeal i X J) u = idealNorm X J (comap i u) := by
  have hopen : IsOpenIn X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hJR, -, T, hTfin, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt hopen hJ hR
  have hTR : T ⊆ R := fun t ht => hJR (by rw [hJT]; exact Submodule.subset_span ht)
  have hwc := comap_hasCenter i u huc hdom
  have hpJ : pullbackIdeal i X J R' = spanIn R' (i '' T) := by
    rw [hpull, hJT, spanIn_image_spanIn i hdom.1]
  have hT'R : i '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩
    exact hdom.1 (Subalgebra.mem_map.2 ⟨t, hTR ht, rfl⟩)
  obtain ⟨⟨g, hg, hA⟩, hAle⟩ := hP.norm hX hR hwc hTfin ⟨f, hfT⟩ hTR hJT
  obtain ⟨⟨_, ⟨t, ht, rfl⟩, hB⟩, hBle⟩ :=
    hP.norm hX' hR' huc (hTfin.image i) ⟨i f, f, hfT, rfl⟩ hT'R hpJ
  apply le_antisymm
  · rw [hB]
    exact hAle t (by rw [hJT]; exact Submodule.subset_span ht)
  · rw [hA]
    exact hBle (i g) (by rw [hpJ]; exact Submodule.subset_span ⟨g, hg, rfl⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePointRestriction_of_valuativePointProperties (hUniqueCubeCenter : ExistsUniqueCenterOfMemMonomialCube k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) :
    CubePointRestriction k := by
  intro A B i ι _ v N hc u hu
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hcen := hUniqueCubeCenter i ι v N A.F.X A.F.π hqv A.F.var A.F.idl A.pp
  obtain ⟨huR, hu1, R', hR', huc⟩ := hu
  have huR' : u.R ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact huR
  have hR'' : R' ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  have h1 : (1 : B.K) ∈ pullbackIdeal i A.F.X A.F.π u.R := by rw [← hc.π_eq u.R huR]; exact hu1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -, hlast⟩ := hcen u.R huR'
  obtain ⟨h1R₀, hspec⟩ := hlast h1
  obtain ⟨hwX, hle⟩ := (hV.gen A.F.var hR₀).1 hspec
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, -, -⟩ := hcen R' hR''
  have hnorm : ∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J (comap i u) := fun J hJ =>
    idealNorm_pullbackIdeal_eq_idealNorm_comap hV hI hP i A.F.var B.F.var hJ u hR hR' huc hdom (hpull J)
  refine ⟨comap i u, ⟨hwX, ?_, R, hR, comap_hasCenter i u huc hdom⟩, ⟨rfl, fun _ => rfl⟩, ?_, hnorm, ?_⟩
  · show (1 : A.K) ∈ A.F.π (u.R.comap i)
    rw [hI.gen A.F.var A.F.idl hR₀ hwX hle]
    exact Submodule.subset_span h1R₀
  · show idealNorm B.F.X B.F.π u = idealNorm A.F.X A.F.π (comap i u)
    rw [idealNorm_congr u hc.π_eq]
    exact hnorm A.F.π A.F.idl
  · intro s hs y y' hy hy'
    obtain ⟨hyn, hyc⟩ := hy
    obtain ⟨hy'n, hy'c⟩ := hy'
    have hy'n' : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
      rw [← hc.X_eq]; exact hy'n
    obtain ⟨y₀, hy₀, hd, -⟩ := hCubeBlowupLiesOver i ι v N A.F hqv A.pp s hs y' hy'n'
    have hvar := (hN.var A.F.var hs.1).1
    have := hP.cen_uniq hvar hyn hy₀ hyc (comap_hasCenter i u hy'c hd)
    subst this
    exact hd
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubePointRestriction

end CubePointRestriction

section CubeTubeGoodOfGood

section CubePullbackIdealAdmissible

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTubeGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_congr {W W' : BirationalSpace k K} {J J' : IdealSheaf k K} (hW : W = W') (hJ : ∀ R ∈ W, J R = J' R)
    (R' : Subalgebra k K) : pullback W J R' = pullback W' J' R' := by
  subst hW
  unfold pullback
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, hJ R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (hJ R hR).symm ▸ hf⟩
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullbackIdeal_congr (i : K →ₐ[k] K') {V : BirationalSpace k K} {J J' : IdealSheaf k K} (hJ : ∀ R ∈ V, J R = J' R)
    (R' : Subalgebra k K') : pullbackIdeal i V J R' = pullbackIdeal i V J' R' := by
  unfold pullbackIdeal
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, g, hg, rfl⟩
    exact ⟨R, hR, hd, g, hJ R hR ▸ hg, rfl⟩
  · rintro ⟨R, hR, hd, g, hg, rfl⟩
    exact ⟨R, hR, hd, g, (hJ R hR).symm ▸ hg, rfl⟩

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R') (g : K) :
    spanIn R' (i '' spanIn R {g}) = spanIn R' {i g} := by
  unfold spanIn
  apply le_antisymm
  · rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hx)
    have ha : i (a : K) ∈ R' := hR ⟨a, a.2, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨i a, ha⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, map_mul]
  · rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    rintro _ rfl
    exact ⟨g, Submodule.subset_span rfl, rfl⟩

theorem eq_of_isRestriction (i : K →ₐ[k] K') {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w)
    (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨hR, hv⟩ := h
  obtain ⟨hR', hv'⟩ := h'
  rcases w with ⟨R, vv, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', vv', _, _, _, _, _, _, _⟩
  simp only at hR hR' hv hv'
  subst hR
  subst hR'
  have : vv = vv' := funext fun f => (hv f).trans (hv' f).symm
  subst this
  rfl
end

section
variable {k : Type u} [Field k]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem isHomogeneous_map_and_vars_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A.F.G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G (i f)) ∧ ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  refine ⟨fun f ⟨l, hl⟩ => ⟨fun b => Sum.elim l 0 (σ b), by simpa using hσ l 0 f hl⟩,
    fun a => ⟨fun b => Sum.elim 0 (Pi.single a 1) (σ b), ?_⟩⟩
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have hp : (∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b) = v a := by
    rw [Fintype.prod_eq_single a (fun b hb => by simp [hb])]
    simp
  rwa [map_one, one_mul, hp] at h

theorem isAdmissibleIdeal_pullbackIdeal (hP : CubePullbackIdeals k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) :
    B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space s) := by
  obtain ⟨-, hJ⟩ := hP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hJ s hs.1
  have hX : B.space = monomialCube i A.F.X A.F.π v N := hc.X_eq
  refine ⟨hX ▸ h1, hX ▸ (h3 B.F.G (isHomogeneous_map_and_vars_of_isCube hc).1 (isHomogeneous_map_and_vars_of_isCube hc).2).2 hs.2.1, ?_⟩
  intro R' hR'
  have hc2 := h2 (pullback A.F.X A.F.π) hs.2.2 R' (hX ▸ hR')
  rw [hI.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR',
    pullbackIdeal_congr i (fun R hR => (hI.pull_self A.F.var A.F.idl hR).symm) R']
  exact hc2
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTubeGoodOfGood

end CubePullbackIdealAdmissible

section CubeTubeGoodOfGood

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTubeGoodOfGood
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeTubeGoodOfGood_of_cubePointGoodOfGood (hP : CubePullbackIdeals k) (hN : CubeBlowupLiesOver k) (hG : CubePointGoodOfGood k) (hF : CubePointRestriction k) (hI : IdealSheafProperties k) (hM : ModelProperties k)
    (hB : NormalizedBlowupProperties k) : CubeTubeGoodOfGood k := by
  intro A B i ι _ v N hc s hs u hu w hw hgd
  obtain ⟨y, ⟨hy, hwy⟩, hgy⟩ := hgd
  have hq := isAdmissibleIdeal_pullbackIdeal hP hI hc hs
  obtain ⟨y', ⟨hy', huy'⟩, -⟩ := hM.centre (F := B.F) (W := normalizedBlowup B.F.X (pullbackIdeal i A.space s)) ⟨_, hq, rfl⟩ hu
  obtain ⟨w', -, hw', -, -, hdom⟩ := hF A B i ι v N hc u hu
  obtain rfl : w' = w := eq_of_isRestriction i hw' hw
  have hyy' : Dominates y' (y.map i) := hdom s hs y y' ⟨hy, hwy⟩ ⟨hy', huy'⟩
  have hy'm : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
    rw [← hc.X_eq]
    exact hy'
  obtain ⟨y₁, hy₁, -, huniq, ⟨g, hg, hg0, hπg, hspec⟩, hpullJ⟩ :=
    hN i ι v N A.F (isCubeVariables_of_isCube hc) A.pp s hs y' hy'm
  obtain rfl : y = y₁ := huniq y hy hyy'
  refine ⟨y', ⟨hy', huy'⟩, ?_⟩
  have hpt : IsPoint y := by
    obtain ⟨⟨S, -, -, hS, hW⟩, -⟩ := (hB.var A.F.var hs.1).1
    have hy2 := hy
    rw [hW, Set.mem_iUnion₂] at hy2
    obtain ⟨C, hC, hyC⟩ := hy2
    exact ⟨C, hS C hC, hyC⟩
  have hπ' : pullback B.F.X B.F.π y' = spanIn y' {i g} := by
    rw [pullback_congr hc.X_eq hc.π_eq y', hpullJ A.F.π, hπg]
    exact spanIn_image_spanIn_singleton i hyy'.1 g
  exact hG i ι v N y (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) (isCubeVariables_of_isCube hc) hpt hg hg0 hπg hgy y' hspec hyy' hπ'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeTubeGoodOfGood

end CubeTubeGoodOfGood

section CubeTorusCommutesInduced

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
universe u

theorem CubeTorusCommutesInduced.rename_congr {L : Type u} [Field L] {σ τ : Type} {f g : σ → τ} [Filter.TendstoCofinite f]
    [Filter.TendstoCofinite g] (h : f = g) (p : MvPowerSeries σ L) : rename f p = rename g p := by
  subst h; rfl

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeTorusCommutesInduced_of_powerSeriesMapProperties (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : CubeTorusCommutesInduced k := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ R R' tor q tor' q' hQ hpc htor htor' hR hvR hC hInd
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, hN', hτ'⟩ := htor'
  obtain ⟨⟨hq, -, -, hqτ⟩, hqv⟩ := hInd
  have hq' : ∀ x, q'.τ (i x) = rename (finCongr hq).symm.toEmbedding (mapCoeffs i (q.τ x)) := by
    intro x; ext d
    obtain ⟨_, hd⟩ := hqτ ⟨x, Algebra.mem_top⟩ d
    have hd' := eq_embDomain_equivMapDomain_symm (finCongr hq).symm d
    rw [Equiv.symm_symm] at hd'
    conv_rhs => rw [hd']
    rw [coeff_embDomain_rename, coeff_mapCoeffs]
    exact hd
  have hti := expansion_map_eq_rename_mapCoeffs i v G G' σ tor tor' hB hpc hN hN' hτ hτ'
  have htv := expansion_cubeVariable_eq i v G G' σ tor' hpc hN' hτ'
  obtain ⟨g, hg1, hg2, hg⟩ := hC
  set ρ := baseVarEmbedding σ hN hN' with hρ
  set e₂ : Fin q.N ↪ Fin q'.N := (finCongr hq).symm.toEmbedding with he₂
  set S : Fin tor.N ⊕ Fin q.N ↪ Fin tor'.N ⊕ Fin q'.N := ρ.sumMap e₂ with hS
  set g' : Fin q'.N → MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
    fun m => rename S (mapCoeffs i (g (finCongr hq m))) with hg'
  have hXm : ∀ m, (X (Sum.inr m) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K') =
      rename S (mapCoeffs i (X (Sum.inr (finCongr hq m)))) := by
    intro m; rw [mapCoeffs_X, rename_X]; simp [hS, he₂]
  have hg2' : ∀ m, ∀ d : (Fin tor'.N ⊕ Fin q'.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
      coeff d (g' m) = 0 := by
    intro m d hd
    rw [hg']
    by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [hS, sumFinsuppEquivProdFinsupp_embDomain_sumMap] at hd
      rw [coeff_embDomain_rename, coeff_mapCoeffs, hg2 _ d₀ (Finsupp.embDomain_eq_zero.1 hd), map_zero]
    · exact coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex
  have hsub' : HasSubst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g') := by
    refine hasSubst_of_constantCoeff_zero (fun s => ?_)
    cases s with
    | inl b => simp
    | inr m =>
      rw [Sum.elim_inr, ← coeff_zero_eq_constantCoeff_apply]
      exact hg2' m 0 (Finsupp.ext fun _ => rfl)
  have hsub : HasSubst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor.N ⊕ Fin q.N) K)) g) := by
    refine hasSubst_of_constantCoeff_zero (fun s => ?_)
    cases s with
    | inl b => simp
    | inr m =>
      rw [Sum.elim_inr, ← coeff_zero_eq_constantCoeff_apply]
      exact hg2 m 0 (Finsupp.ext fun _ => rfl)
  refine ⟨g', fun m => ⟨?_, ?_⟩, hg2', ?_⟩
  · intro d
    rw [hg']
    by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [coeff_embDomain_rename, coeff_mapCoeffs]
      exact hR (Subalgebra.mem_map.2 ⟨_, (hg1 _).1 d₀, rfl⟩)
    · rw [coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex]; exact R'.zero_mem
  · intro d hd
    rw [hXm m, hg']
    by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [hS, sumFinsuppEquivProdFinsupp_embDomain_sumMap] at hd
      rw [coeff_embDomain_rename, coeff_mapCoeffs, coeff_embDomain_rename, coeff_mapCoeffs,
        (hg1 _).2 d₀ (Finsupp.embDomain_eq_zero.1 hd)]
    · rw [coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex, coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex]
  · have : IsDomain (MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K') := NoZeroDivisors.to_isDomain _
    obtain ⟨Φ₁, hΦ₁⟩ := hA.exists_powerSeriesHom_compose q'.τ tor'.τ
    obtain ⟨Φ₂, hΦ₂⟩ := hA.exists_powerSeriesHom_compose tor'.τ q'.τ
    let Ψ₁ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
      ((rename (Equiv.sumComm (Fin q'.N) (Fin tor'.N)).toEmbedding :
        MvPowerSeries (Fin q'.N ⊕ Fin tor'.N) K' →ₐ[K'] _).restrictScalars (⊥ : Subfield k)).comp Φ₁
    let Ψ₂ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
      ((substAlgHom hsub').restrictScalars (⊥ : Subfield k)).comp Φ₂
    have hΨ₁ : ∀ f, Ψ₁ f = rename (Equiv.sumComm (Fin q'.N) (Fin tor'.N)).toEmbedding (compExpansion q'.τ tor'.τ f) := by
      intro f; rw [← hΦ₁]; rfl
    have hΨ₂ : ∀ f, Ψ₂ f = subst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g')
        (compExpansion tor'.τ q'.τ f) := by
      intro f; rw [← hΦ₂, ← substAlgHom_apply hsub']; rfl
    have key : Ψ₁ = Ψ₂ := by
      refine hB.algHom_ext_of_range_algebraMap_subset (Set.range i ∪ Set.range v) Ψ₁ Ψ₂ hQ.2.2 ?_
      rintro f (⟨x, rfl⟩ | ⟨a, rfl⟩)
      · have hsa : ∀ s, Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g' (S s) =
            rename S (mapCoeffs i (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor.N ⊕ Fin q.N) K)) g s)) := by
          intro s
          cases s with
          | inl b => rw [Sum.elim_inl, mapCoeffs_X, rename_X]; rfl
          | inr m =>
            show g' (e₂ m) = _
            rw [hg', Sum.elim_inr, he₂]
            simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
        rw [hΨ₁, hΨ₂, compExpansion_map_eq_rename_mapCoeffs i e₂ ρ q.τ tor.τ q'.τ tor'.τ hq' hti x,
          compExpansion_map_eq_rename_mapCoeffs i ρ e₂ tor.τ q.τ tor'.τ q'.τ hti hq' x, subst_rename_mapCoeffs i S hsub hsub' hsa, ← hg x,
          comp_equivMapDomain_sumComm_eq_rename, mapCoeffs_eq_map, mapCoeffs_eq_map, ← rename_map, rename_rename, rename_rename]
        refine CubeTorusCommutesInduced.rename_congr ?_ _
        funext s
        cases s <;> rfl
      · have hfix : ∀ e, q'.τ (coeff e (tor'.τ (v a))) = C (coeff e (tor'.τ (v a))) := by
          classical
          intro e
          have h1 : q'.τ (coeff e (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)) : MvPowerSeries (Fin tor'.N) K')) =
              C (coeff e (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)) : MvPowerSeries (Fin tor'.N) K')) := by
            rw [map_add, coeff_one, coeff_X]
            split_ifs <;> simp
          rw [htv a, coeff_C_mul, map_mul, hqv a, h1, map_mul]
        rw [hΨ₁, hΨ₂, compExpansion_of_forall_coeff_eq_C q'.τ tor'.τ (v a) hfix, compExpansion_of_eq_C tor'.τ q'.τ (v a) (hqv a),
          subst_rename _ hsub', rename_rename, rename_eq_subst]
        congr 1
    intro f
    rw [comp_equivMapDomain_sumComm_eq_rename, ← hΨ₁, key, hΨ₂]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeTorusCommutesInduced

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePreservesLogRegular_of_ballTranslationProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : IdealSheafProperties k)
    (hN : NormalizedBlowupProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCS : LogCharts.LogChartSaturatedBaseChange k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hBallTranslationProperties : BallTranslationProperties k)
    (hST : TaylorSubstitutionOfLogSubmersive k) : BallAppending.CubePreservesLogRegular k := by
  have hC : ExistsUniqueCenterOfMemMonomialCube k := cubeCenter_of_subalgebraSpec_of_variety (k := k) hB hV
  have hH : CubeChartsOverChart k := cubeChartsOverChart_of_normalizationFinite (k := k) hB hV hGr hNF hNI
  have hG : CubePointGoodOfGood k := cubePointGoodOfGood_of_logChartProperties (k := k) hB hGC hCS hCG hMonomialDivisor
  have hP : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverChart (k := k) hC hH hB hV hI hGr
  have hL : CubeBlowupLiesOver k := cubeBlowupLiesOver_of_normalizedBlowupProperties (k := k) hC hH hP hB hV hI hN
  have hF : CubePointRestriction k := cubePointRestriction_of_valuativePointProperties (k := k) hC hL hV hI hPt hN
  have hD : CubeTubeGoodOfGood k := cubeTubeGoodOfGood_of_cubePointGoodOfGood (k := k) hP hL hG hF hI hM hN
  have hT : CubeTaylorMapsSubstitution k := cubeTaylorMapsSubstitution_of_taylorSubstitution (k := k) hB hNF hSA hPowerSeriesHomExt hK hBallTranslationProperties hST
  exact cubePreservesLogRegular_of_cubeTubeGoodOfGood k hD (cubeHasseNormBallSupEq_of_taylorMapExistsUniqueAtPoint (k := k) hV hN hL hF hP hT hD hTP hBallTranslationProperties)

theorem cubeProperties_of_codimLEOnCube (hcod : CodimLEOnCube k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) (hChF : ChainProperties k)
    (hK : PreservationProperties k) (hGa : GaussNormProperties k) (hM : ModelProperties k) : BallAppending.CubeProperties k := by
  have hC : ExistsUniqueCenterOfMemMonomialCube k := cubeCenter_of_subalgebraSpec_of_variety (k := k) hB hV
  have hH : CubeChartsOverChart k := cubeChartsOverChart_of_normalizationFinite (k := k) hB hV hGr hNF hNI
  have hP : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverChart (k := k) hC hH hB hV hI hGr
  have hL : CubeBlowupLiesOver k := cubeBlowupLiesOver_of_normalizedBlowupProperties (k := k) hC hH hP hB hV hI hN
  exact cubeProperties_of_cubeGradingCharacterization k (cubeGradingCharacterization (k := k)) hcod (cubePullbackStable_of_chainProperties (k := k) hC hP hChF hK hB hI hIc)
    (cubePointRestriction_of_valuativePointProperties (k := k) hC hL hV hI hPt hN) (cubeGaussExtensionExists_of_gaussNormProperties (k := k) hB hV hI hPt hM hGa)
    (cubePreimageOpenInvariant_of_normalizedBlowupProperties (k := k) hB hV hGr hI hN hN2 hL hP)

theorem existsCube (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCS : LogCharts.LogChartSaturatedBaseChange k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hAB : CarrierBaseChange k) (hChF : ChainProperties k) (hTor : TorusPresentationProperties k) (hSubm : LogSubmersiveOfLogJacobianUnit k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) :
    BallAppending.ExistsCube k := by
  have hC : ExistsUniqueCenterOfMemMonomialCube k := cubeCenter_of_subalgebraSpec_of_variety (k := k) hB hV
  have hH : CubeChartsOverChart k := cubeChartsOverChart_of_normalizationFinite (k := k) hB hV hGr hNF hNI
  have hG : CubePointGoodOfGood k := cubePointGoodOfGood_of_logChartProperties (k := k) hB hGC hCS hCG hMonomialDivisor
  have hL : CubeFamilyLifts k := cubeFamilyLifts (k := k) hB hV hK hSA hPowerSeriesHomExt hAB hChF hH
  have hCh : CubeChainLifts k := cubeChainLifts_of_cubePointGoodOfGood (k := k) hL (inducedPresentationsCommute (k := k) hSA hPowerSeriesHomExt) (cubeTorusCommutesInduced_of_powerSeriesMapProperties (k := k) hSA hPowerSeriesHomExt)
    (cubeLogJacobianUnit_of_monomialsMemMono (k := k) hSubm hSA hK hMonomialsMemMono hB hNF) hC hG hTor hChF hK hB hV hI hIc
    (monomialOverCubePoints_of_logChartProperties (k := k) hB hGC hCS hCG hMonomialDivisor hMonomialsMemMono)
  exact existsCube_of_cubeChainLifts k (cubeGradingExists (k := k)) (cubeFrameExists_of_cubeChartsOverChart (k := k) hC hH hG hB hV hI hGr) hCh

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
