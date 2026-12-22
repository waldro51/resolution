module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.IdealNormIntegralClosure
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.NormalizationAndSpanIn
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AdjoinImageVars
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RestrictionCenter

@[expose] public section

section CubeChartCenters

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem center_mem_spec_adjoin_div_of_le (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) (s a b : IdealSheaf k A.K) (w : A.Point)
    (y y' : Subalgebra k A.K) (f g : A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (ha : A.F.IsAdmissibleIdeal A.space a) (hb : A.F.IsAdmissibleIdeal A.space b)
    (hw : w ∈ A.F.tube A.space) (hy : IsCenterOnBlowup A.F s w y) (hy' : IsCenterOnBlowup A.F (mulIdeal s (addIdeal a b)) w y')
    (hfa : pullback A.space a y = spanIn y {f}) (hgb : pullback A.space b y = spanIn y {g}) (hfg : w.v f ≤ w.v g) :
    y' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((y : Set A.K) ∪ {f / g}))) := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hXo : IsOpenIn A.space A.space := isOpenIn_self hL.var hX
  have hab : IsCoherentIdeal A.space (addIdeal a b) := (hL.idls.ops ha.1 hb.1).2.1
  have hsab : IsCoherentIdeal A.space (mulIdeal s (addIdeal a b)) := (hL.idls.ops hs.1 hab).1
  have hM : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hqab : A.F.IsAdmissibleIdeal A.space (addIdeal a b) := (hL.model.qops hM hXo ha hb).2.1
  have hqs' : A.F.IsAdmissibleIdeal A.space (mulIdeal s (addIdeal a b)) := (hL.model.qops hM hXo hs hqab).1
  obtain ⟨hV1, hmod1, -, -⟩ := hL.normalizedBlowup.var hX hs.1
  have hOv : LiesOver (normalizedBlowup A.space s) A.space := hmod1.1
  have hJ' : IsCoherentIdeal (normalizedBlowup A.space s) (pullback A.space (addIdeal a b)) :=
    (hL.idls.pull_idl hX (isOpenIn_self hL.var hV1) hOv hab).1
  have hmul := (hL.nbl2.mul hX hs.1 hab).1
  have hy'W : y' ∈ normalizedBlowup (normalizedBlowup A.space s) (pullback A.space (addIdeal a b)) := hmul ▸ hy'.1
  have hpr : IsPrincipalAt (pullback A.space (mulIdeal s (addIdeal a b))) y' := (hL.normalizedBlowup.var hX hsab).2.2.1 y' hy'.1
  have hprs : IsPrincipalAt (pullback A.space s) y' := ((hC.cn.pr_mul hqs' hs hqab hy'.1).1 hpr).1
  have hdom : Dominates y' y := (hC.cn.dom hs hqs' hw hy hy').2 hprs
  obtain ⟨R1, hR1, j, -, -, B, -, -, hyR1⟩ := hy.1
  have hly : IsLocalSubalgebra y := hL.valuation_point.cen_loc hy.2
  have hly' : IsLocalSubalgebra y' := hL.valuation_point.cen_loc hy'.2
  have hd1 : Dominates y' R1 := dominates_trans hdom hyR1
  have hpa : ∀ (c : IdealSheaf k A.K) (t : A.K), pullback A.space c y = spanIn y {t} → pullback A.space c y' = spanIn y' {t} := by
    intro c t ht
    rw [hL.idls.pull_at hX hR1 hly' hd1, ← spanIn_spanIn_of_le hdom.1, ← hL.idls.pull_at hX hR1 hly hyR1, ht,
      spanIn_spanIn_of_le hdom.1]
  have hJy : pullback A.space (addIdeal a b) y = spanIn y {f, g} := by
    rw [(hL.idls.pull_ops (I := a) (J := b) hX hly ⟨R1, hR1, hyR1⟩).2.1]
    show spanIn y (pullback A.space a y ∪ pullback A.space b y) = _
    rw [hfa, hgb, spanIn_union_spanIn_singleton]
  have hJy' : pullback A.space (addIdeal a b) y' = spanIn y' {f, g} := by
    rw [(hL.idls.pull_ops (I := a) (J := b) hX hly' ⟨R1, hR1, hd1⟩).2.1]
    show spanIn y' (pullback A.space a y' ∪ pullback A.space b y') = _
    rw [hpa a f hfa, hpa b g hgb, spanIn_union_spanIn_singleton]
  have hne : ∀ (c : IdealSheaf k A.K) (t : A.K), IsCoherentIdeal A.space c → pullback A.space c y = spanIn y {t} → t ≠ 0 := by
    intro c t hc ht ht0
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_isCoherentIdeal hL.var hL.idls hX hc hR1
    have : x ∈ spanIn y {t} := by
      rw [← ht, hL.idls.pull_at hX hR1 hly hyR1]; exact subset_spanIn y _ hx
    obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton_iff.1 this
    exact hx0 (by rw [ht0, mul_zero])
  have hf0 : f ≠ 0 := hne a f ha.1 hfa
  have hg0 : g ≠ 0 := hne b g hb.1 hgb
  have hfy : f ∈ y := by
    have h1 : f ∈ spanIn y {f} := subset_spanIn y _ rfl
    rw [← hfa, hL.idls.pull_at hX hR1 hly hyR1] at h1
    exact spanIn_subset_subalgebra_of_subset (fun x hx => hyR1.1 ((hL.idls.at_pt hXo ha.1 hR1).1 hx)) h1
  have hpos : 0 < w.v f := by
    have h0 := hL.model.pos hM hXo ha.1 ha.2.2 hw
    rw [← hL.valuation_point.norm_pull hX hV1 hOv ha.1 ⟨y, hy.1, hy.2⟩] at h0
    obtain ⟨⟨t, ht, he⟩, -⟩ := hL.valuation_point.norm (J := pullback A.space a) hV1 hy.1 hy.2 (Set.finite_singleton f)
      (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 hfy) hfa
    rw [Set.mem_singleton_iff.1 ht] at he
    rwa [he] at h0
  have hfgy' : f / g ∈ y' := by
    obtain ⟨t0, hprinc⟩ := (hL.normalizedBlowup.var hV1 hJ').2.2.1 y' hy'W
    rw [hL.idls.pull_pull hX hV1 hOv hly' ⟨y, hy.1, hdom⟩, hJy'] at hprinc
    have ht00 : t0 ≠ 0 := by
      rintro rfl
      have : g ∈ spanIn y' {(0 : A.K)} := hprinc ▸ subset_spanIn y' _ (Or.inr rfl)
      obtain ⟨r, -, hr⟩ := mem_spanIn_singleton_iff.1 this
      exact hg0 (by rw [hr, mul_zero])
    obtain ⟨t, ht, -, hspan⟩ := hL.base.gen_of_princ hly' ht00 hprinc
    rcases ht with rfl | rfl
    · have : g ∈ spanIn y' {t} := hspan ▸ subset_spanIn y' _ (Or.inr rfl)
      obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 this
      have hrU : IsUnitIn y' r := by
        by_contra hc
        have hlt := ((hy'.2.2 r hr).2).2 hc
        have hm := w.mul r (hy'.2.1 hr) t (hy'.2.1 (hdom.1 hfy))
        rw [← hre] at hm
        have h0 := w.nonneg r
        nlinarith
      have : t / g = r⁻¹ := by rw [hre, div_mul_cancel_right₀ hf0]
      rw [this]; exact hrU.2.2
    · have : f ∈ spanIn y' {t} := hspan ▸ subset_spanIn y' _ (Or.inl rfl)
      obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 this
      rw [hre, mul_div_cancel_right₀ _ hg0]; exact hr
  set T := GlobalPresentations.normalization (Algebra.adjoin k ((y : Set A.K) ∪ {f / g})) with hT
  have hn' : IsNormal y' := isNormal_of_mem hL.base hL.var ((hL.normalizedBlowup.var hV1 hJ').1) hy'W
  have hTy' : T ≤ y' := normalization_le_of_isNormal hn' (Algebra.adjoin_le (Set.union_subset hdom.1
    (Set.singleton_subset_iff.2 hfgy')))
  obtain ⟨Rs, ⟨hRsT, hRsd⟩, -⟩ := hL.base.centre hly' hTy'
  have hblc : normalizedBlowupChart y {f, g} g = T := by
    unfold normalizedBlowupChart
    congr 1
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨x', hx', rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · show x' / g ∈ _
        rcases hx' with h | h
        · rw [h]; exact Algebra.subset_adjoin (Or.inr rfl)
        · rw [h, div_self hg0]; exact Subalgebra.one_mem _
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [Set.mem_singleton_iff.1 hx]
        exact Algebra.subset_adjoin (Or.inr ⟨f, Or.inl rfl, rfl⟩)
  have hRsn : Rs ∈ normalizedBlowup (normalizedBlowup A.space s) (pullback A.space (addIdeal a b)) :=
    ((hL.normalizedBlowup.at_pt hV1 hJ' hy.1 hJy).2 ⟨g, Or.inr rfl, hg0, hblc ▸ hRsT⟩).1
  have hy'Rs : y' ∈ spec Rs := (hL.var.gen (hL.normalizedBlowup.var hV1 hJ').1 hRsn).2 ⟨hy'W, hRsd.1⟩
  rw [eq_of_mem_spec_of_dominates hL.base hy'Rs hRsd]
  exact hRsT

theorem boundaryIdeal_eq_and_center_mem_spec_cubeChart (hF : BallAppending.FamilyProperties k) (hQ : BallFamilies.CubeBlowupLiesOver k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) (s : IdealSheaf k A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (z : B.Point)
    (hz : z ∈ B.F.tube B.space) (w : A.Point) (y : Subalgebra k A.K) (y' : Subalgebra k B.K) (p : A.K) (hzw : IsRestriction i z w)
    (hy : IsCenterOnBlowup A.F s w y) (hy' : IsCenterOnBlowup B.F (pullbackIdeal i A.space s) z y') (hp : A.boundaryIdeal y = spanIn y {p}) :
    B.boundaryIdeal y' = spanIn y' {i p} ∧ y' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (i '' (y : Set A.K) ∪
      (Set.range v ∪ Set.range fun a => i p ^ N a / v a)))) := by
  have hq : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hy'n : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := hc.X_eq ▸ hy'.1
  obtain ⟨y0, -, -, huniq, ⟨g, hg, hg0, hπg, hspec⟩, hpull⟩ := hQ i ι v N A.F hq A.pp s hs y' hy'n
  obtain ⟨w', -, hzw', -, -, hcen⟩ := (hF.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 z hz
  obtain rfl : w' = w := isRestriction_unique hzw' hzw
  have hdy : Dominates y' (y.map i) := hcen s hs y y' hy hy'
  obtain rfl : y = y0 := huniq y hy.1 hdy
  have hpg : spanIn y {p} = spanIn y {g} := hp.symm.trans hπg
  obtain ⟨r, hr, hpr⟩ := mem_spanIn_singleton_iff.1 (hpg ▸ subset_spanIn y {p} rfl)
  obtain ⟨r', hr', hgr⟩ := mem_spanIn_singleton_iff.1 (hpg ▸ subset_spanIn y {g} rfl)
  refine ⟨?_, ?_⟩
  · have e1 : B.boundaryIdeal y' = pullback (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X A.F.π) y' := by
      show spanIn y' _ = spanIn y' _
      congr 1
      ext x
      constructor
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, hc.π_eq R hR ▸ hx⟩
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, (hc.π_eq R (hc.X_eq ▸ hR)).symm ▸ hx⟩
    rw [e1, hpull A.F.π]
    change spanIn y' (i '' A.boundaryIdeal y) = _
    rw [hp]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      rintro x ⟨x0, hx0, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_spanIn_singleton_iff.1 hx0
      rw [map_mul]
      exact mem_spanIn_singleton_iff.2 ⟨i t, hdy.1 ⟨t, ht, rfl⟩, rfl⟩
    · apply spanIn_subset_of_subset_spanIn
      rintro x rfl
      exact subset_spanIn y' _ ⟨p, subset_spanIn y _ rfl, rfl⟩
  · have e2 : Algebra.adjoin k ((y.map i : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) =
        Algebra.adjoin k (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) := by
      rw [Subalgebra.coe_map]
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro x ((hx | hx) | ⟨a, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hx)
        · exact Algebra.subset_adjoin (Or.inr (Or.inl hx))
        · show i g ^ N a / v a ∈ (Algebra.adjoin k _ : Subalgebra k B.K)
          rw [hgr, map_mul, mul_pow, mul_div_assoc]
          have h1 : i r' ∈ Algebra.adjoin k (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) :=
            Algebra.subset_adjoin (Or.inl ⟨r', hr', rfl⟩)
          have h2 : i p ^ N a / v a ∈ Algebra.adjoin k (i '' (y : Set A.K) ∪
              (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) :=
            Algebra.subset_adjoin (Or.inr (Or.inr ⟨a, rfl⟩))
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
      · apply Algebra.adjoin_le
        rintro x (hx | hx | ⟨a, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
        · show i p ^ N a / v a ∈ (Algebra.adjoin k _ : Subalgebra k B.K)
          rw [hpr, map_mul, mul_pow, mul_div_assoc]
          have h1 : i r ∈ Algebra.adjoin k ((i '' (y : Set A.K)) ∪ Set.range v ∪
              Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, hr, rfl⟩))
          have h2 : i g ^ N a / v a ∈ Algebra.adjoin k ((i '' (y : Set A.K)) ∪ Set.range v ∪
              Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
    have : cubeChartOfGenerator i y g v N = GlobalPresentations.normalization (Algebra.adjoin k (i '' (y : Set A.K) ∪
        (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) := by
      unfold cubeChartOfGenerator; rw [e2]
    exact this ▸ hspec

theorem centersOnCubesAndBlowups_of_familyProperties (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) (hQ : BallFamilies.CubeBlowupLiesOver k) : CentersOnCubesAndBlowups k :=
  ⟨fun A B i ι _ v N hc s hs z hz w y y' p hzw hy hy' hp => boundaryIdeal_eq_and_center_mem_spec_cubeChart hF hQ A B i ι v N hc s hs z hz w y y' p hzw hy hy' hp,
   fun A s a b w y y' f g hs ha hb hw hy hy' hfa hgb hfg => center_mem_spec_adjoin_div_of_le hL hC A s a b w y y' f g hs ha hb hw hy hy' hfa hgb hfg⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end CubeChartCenters

section GaussPointsOfCubes

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def GaussPointsOfCubes.GaussPointIsGaussExtension : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ z ∈ B.F.tube B.space, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ →
    IsGaussExtension i v (fun a => z.v (v a)) η ζ

theorem gaussPointsOfCubes_of_gaussPointIsGaussExtension (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyProperties k) (hFc : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hGaussBoundRules : GaussBoundRules k)
    (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsExist k) (hH : HomogeneousComponentsOfStableIdeal k) (h1 : GaussPointsOfCubes.GaussPointIsGaussExtension k) : GaussPointsOfCubes k := by
  intro A B i ι _ v N hc
  refine ⟨h1 A B i ι v N hc, fun η ζ c hη hcb hG => ?_⟩
  have hζt := (GaussPointsOfCubes.mem_tube_and_exists_center_of_isGaussExtension hL hGE A B i ι v N hc η ζ c hη hcb hG).1
  refine ⟨hζt, ?_, ?_⟩
  · intro hisG
    exact GaussPointsOfCubes.isGaussPoint_of_isGaussExtension hL hFc hGaussBoundRules hGE hW A B i ι v N hc η ζ c hη hcb hG hisG
  · intro s hs hSA
    exact GaussPointsOfCubes.isInvariantUnderUnitBall_pullbackIdeal_of_isCube hL hF hC hH A B i ι v N hc s hs η ζ hζt hG.1 hSA

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end GaussPointsOfCubes

section AdjoinImageVarsIntegrallyClosed

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_div_adjoinImageVars_of_isFractionSubalgebra (A₀ : Subalgebra k K) (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hA₀ : IsFractionSubalgebra A₀)
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : K', ∃ a ∈ adjoinImageVars A₀ i v, ∃ b ∈ adjoinImageVars A₀ i v, b ≠ 0 ∧ x = a / b := by
  have hcd := exists_mul_mem_adjoinImageVars A₀ i v (fun d => d ∈ A₀ ∧ d ≠ 0) ⟨A₀.one_mem, one_ne_zero⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩) (fun a ha => ha.1) Set.univ
    (fun y _ => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₀ y
      exact ⟨b, ⟨hb, hb0⟩, by field_simp; exact ha⟩)
  rw [Set.image_univ] at hcd
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases ht0 : t = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [ht0]⟩
  obtain ⟨d₁, hd₁, h₁⟩ := hcd r hr
  obtain ⟨d₂, hd₂, h₂⟩ := hcd t ht
  have hi1 : i d₁ ≠ 0 := by simpa using hd₁.2
  have hi2 : i d₂ ≠ 0 := by simpa using hd₂.2
  refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (map_mem_adjoinImageVars A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * t), Subalgebra.mul_mem _ (map_mem_adjoinImageVars A₀ i v hd₁.1) h₂, by simp [hi1, hi2, ht0], ?_⟩
  field_simp

theorem isIntegrallyClosed_adjoinImageVars (A₀ : Subalgebra k K) [IsIntegrallyClosed A₀] (i : K →ₐ[k] K') {ι : Type} [Fintype ι]
    (v : ι → K') (hv : AlgebraicIndependent i.fieldRange v) : IsIntegrallyClosed (adjoinImageVars A₀ i v) := by
  haveI := isIntegrallyClosed_mvPolynomial A₀ ι
  let f : MvPolynomial ι A₀ →+* adjoinImageVars A₀ i v :=
    (evalVars A₀ i v).codRestrict (adjoinImageVars A₀ i v) (fun p => (mem_adjoinImageVars_iff_exists_evalVars A₀ i v _).2 ⟨p, rfl⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      apply evalVars_injective A₀ i v hv
      have := congrArg (fun z : adjoinImageVars A₀ i v => (z : K')) h
      simpa [f] using this
    · rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := (mem_adjoinImageVars_iff_exists_evalVars A₀ i v x).1 hx
      exact ⟨p, rfl⟩
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hbij)

theorem isNormal_of_isIntegrallyClosed (A : Subalgebra k K') [IsIntegrallyClosed A]
    (hfrac : ∀ z : K', ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) : IsNormal A := by
  haveI : IsFractionRing A K' := IsFractionRing.of_field A K' fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hz⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K')).1 hx
  exact y.2

theorem isIntegrallyClosed_localizationAway (hB : SubalgebraSpecProperties k) (D : Subalgebra k K') [IsIntegrallyClosed D] {m : K'} (hm : m ∈ D) (hm0 : m ≠ 0) :
    IsIntegrallyClosed (localizationAway D m) := by
  have hle : D ≤ localizationAway D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra D (localizationAway D m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let M : Submonoid D := Submonoid.powers ⟨m, hm⟩
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (fun h => hm0 (congrArg Subtype.val h)))
  have hinv : m⁻¹ ∈ localizationAway D m := Algebra.subset_adjoin (Or.inr rfl)
  haveI : _root_.IsLocalization M (localizationAway D m) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨(m⁻¹) ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
      show (((y : D) : K')) * (m⁻¹) ^ n = 1
      rw [← hn]
      simp [hm0]
    · obtain ⟨n, hn⟩ := (hB.mem_away hm hm0).1 z.2
      refine ⟨(⟨m ^ n * z, hn⟩, ⟨⟨m, hm⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : K') * (((⟨m, hm⟩ : D) ^ n : D) : K') = m ^ n * z
      simp [mul_comm]
    · have : (x : K') = y := congrArg (fun t : localizationAway D m => (t : K')) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAway D m) M hM

end

theorem isLocalizationOf_adjoinImageVars_of_mem_spec_normalization {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (hB : SubalgebraSpecProperties k)
    (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (hV : IsPureTranscendentalBy i v) {R : Subalgebra k K} (hR : IsPoint R)
    (E Z : Subalgebra k K') (hE : E ≤ Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v ∪ Set.range fun a => (v a)⁻¹))
    (hZ : Z ∈ spec (GlobalPresentations.normalization E)) (hvZ : ∀ a, IsUnitIn Z (v a)) (hRZ : adjoinImageVars R i v ≤ Z) :
    IsLocalizationOf (adjoinImageVars R i v) Z := by
  classical
  have hp := hB.pt hR
  haveI : IsIntegrallyClosed R := hp.2.2.2.2.2.1
  haveI := isIntegrallyClosed_adjoinImageVars R i v hV.1
  have hfr := exists_eq_div_adjoinImageVars_of_isFractionSubalgebra R i v hp.2.2.1 hV.2
  set m : K' := ∏ a, v a with hmdef
  have hv0 : ∀ a, v a ≠ 0 := fun a => (hvZ a).2.1
  have hmA : m ∈ adjoinImageVars R i v := Subalgebra.prod_mem _ fun a _ => var_mem_adjoinImageVars R i v a
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
  have hAL : adjoinImageVars R i v ≤ localizationAway (adjoinImageVars R i v) m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  haveI := isIntegrallyClosed_localizationAway hB (adjoinImageVars R i v) hmA hm0
  have hLn : IsNormal (localizationAway (adjoinImageVars R i v) m) := isNormal_of_isIntegrallyClosed _ fun z => by
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfr z
    exact ⟨a, hAL ha, b, hAL hb, hb0, hz⟩
  have hEL : E ≤ localizationAway (adjoinImageVars R i v) m := by
    refine le_trans hE (Algebra.adjoin_le ?_)
    rintro z ((⟨c, hc, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hAL (map_mem_adjoinImageVars R i v hc)
    · exact hAL (var_mem_adjoinImageVars R i v a)
    · refine (hB.mem_away hmA hm0).2 ⟨1, ?_⟩
      have : m ^ 1 * (v a)⁻¹ = ∏ b ∈ Finset.univ.erase a, v b := by
        rw [pow_one, hmdef, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a)]
        field_simp [hv0 a]
      rw [this]
      exact Subalgebra.prod_mem _ fun b _ => var_mem_adjoinImageVars R i v b
  have hNL : GlobalPresentations.normalization E ≤ localizationAway (adjoinImageVars R i v) m := normalization_le_of_isNormal hLn hEL
  have hmZ : IsUnitIn Z m := by
    refine ⟨Subalgebra.prod_mem _ fun a _ => (hvZ a).1, hm0, ?_⟩
    rw [hmdef, ← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun a _ => (hvZ a).2.2
  refine ⟨hRZ, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 hZ).2).2 x hx
  obtain ⟨n₁, h₁⟩ := (hB.mem_away hmA hm0).1 (hNL ha)
  obtain ⟨n₂, h₂⟩ := (hB.mem_away hmA hm0).1 (hNL hb)
  refine ⟨m ^ n₂ * (m ^ n₁ * a), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hmA _) h₁,
    m ^ n₁ * (m ^ n₂ * b), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hmA _) h₂, ?_, ?_⟩
  · have hpow : ∀ n : ℕ, IsUnitIn Z (m ^ n) := fun n =>
      ⟨Subalgebra.pow_mem _ hmZ.1 _, pow_ne_zero _ hm0, by rw [← inv_pow]; exact Subalgebra.pow_mem _ hmZ.2.2 _⟩
    refine ⟨Z.mul_mem (hpow n₁).1 (Z.mul_mem (hpow n₂).1 hbU.1),
      mul_ne_zero (hpow n₁).2.1 (mul_ne_zero (hpow n₂).2.1 hbU.2.1), ?_⟩
    rw [mul_inv, mul_inv]
    exact Z.mul_mem (hpow n₁).2.2 (Z.mul_mem (hpow n₂).2.2 hbU.2.2)
  · have hb0 := hbU.2.1
    field_simp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end AdjoinImageVarsIntegrallyClosed

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussPointIsGaussExtension_of_gaussPointExistsUnique (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFc : BallAppending.FamilyHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsExist k)
    (hQ : BallFamilies.ExistsUniqueCenterOfMemMonomialCube k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : GaussPointsOfCubes.GaussPointIsGaussExtension k := by
  intro A B i ι _ v N hc z hz w η ζ hr hη hζ
  classical
  have hV : IsPureTranscendentalBy i v := ⟨hc.indep, hc.gen⟩
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hXA : IsNormalSeparatedVariety A.space := A.F.var
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hMB : B.F.IsNormalizedBlowup B.space := (hL.model.self B.F).1
  have hOB : IsOpenIn B.space B.space := GaussPointsOfCubes.isOpenIn_self hL.var hXB
  have hOA : IsOpenIn A.space A.space := GaussPointsOfCubes.isOpenIn_self hL.var hXA
  have hmc : ∀ S ∈ B.space, S ∈ monomialCube i A.F.X A.F.π v N := fun S hS => by rw [← hc.X_eq]; exact hS
  have hζt : ζ ∈ B.F.tube B.space := ((hGaussPointExistsUnique B.K B.j B.F B.space B.space B.c hMB hOB B.F.inv z hz).2 ζ hζ).1
  obtain ⟨R'', hR'', hζc''⟩ := hζt.2.2
  have hζζ : B.c.IsGaussPoint ζ ζ := (hFc.gaussPointProperties.inv B.c hMB hOB B.F.inv z hz ζ hζ).2.1
  have hζX : ζ.R ∈ B.space := hζt.1
  obtain ⟨R, hR, hwc, hRη, hηX, l, hl, hgη⟩ := hη
  have hζ' := hζ
  obtain ⟨R', hR', hzc, hR'ζ, -, -, -, -⟩ := hζ'
  obtain ⟨R₀, hR₀, hdom₀', -, -, -, hdomc₀, -, hg₀, -⟩ := hQ i ι v N A.F.X A.F.π hqv hXA A.F.idl A.pp R' (hmc R' hR')
  have hRR : R₀ = R := hL.valuation_point.cen_uniq hXA hR₀ hR (VariableRestriction.hasCenter_of_isRestriction_of_dominates hr hzc hdomc₀) hwc
  have hdom₀ : Dominates R' (R.map i) := hRR ▸ hdom₀'
  have hiR : ∀ f ∈ R, i f ∈ R' := fun f hf => hdom₀.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  obtain ⟨l₃, hl₃, e, e', he, -, -, hτi, hτv⟩ := hW A B i ι v N hc R' hR' R hR hdom₀ l hl
  have hg₃ := (hFc.gaussPointProperties.gen0 B.c hMB hOB B.F.inv z hz ζ hζ R' hR' R'' hR'' hzc hζc'' l₃ hl₃).1
  have hkeep : Preserves (wordExpansion l).τ (R : Set A.K) := hFc.seriesExpansion_exists.word_keeps l R.zero_mem fun p hp =>
    (hFc.chainProperties.mapsCoeffsInto_of_isMember A.c hXA A.F.inv hR ((hFc.chainProperties.word_ok A.c hR hl).1 p hp)).1
  have hMaxContactCover : ∀ f ∈ R, η.v f = ζ.v (i f) := by
    intro f hf
    rw [hgη f hf, hg₃ (i f) (hiR f hf), hτi,
      GaussPointsOfCubes.gaussNorm_renameVars_map_of_isRestriction hr e he (fun d => (hwc.2 _ (hkeep f hf d)).1)]
  obtain ⟨R₁, hR₁, hdom₁, hspec₁, -, -, -, -, hg₁, hone₁⟩ :=
    hQ i ι v N A.F.X A.F.π hqv hXA A.F.idl A.pp ζ.R (hmc ζ.R hζX)
  have hπζ : (1 : B.K) ∈ pullbackIdeal i A.space A.F.π ζ.R := by rw [← hc.π_eq ζ.R hζX]; exact hζt.2.1
  obtain ⟨h1R₁, hcomap₁⟩ := hone₁ hπζ
  obtain ⟨g, hgR₁⟩ := A.pp R₁ hR₁
  obtain ⟨hqeq, hva⟩ := hg₁ g hgR₁
  have hcX : ζ.R.comap i ∈ A.space := ((hL.var.gen hXA hR₁).1 hcomap₁).1
  have hRc : R ≤ ζ.R.comap i := fun f hf => hR'ζ (hiR f hf)
  have hcR : ζ.R.comap i ∈ spec R := (hL.var.gen hXA hR).2 ⟨hcX, hRc⟩
  have hηR : η.R ∈ spec R := (hL.var.gen hXA hR).2 ⟨hηX, hRη⟩
  have hηeq : η = GaussPointsOfCubes.restrictPoint i ζ := hL.valuation_point.ext hηR hcR fun f hf => hMaxContactCover f hf
  have hres : IsRestriction i ζ η := by rw [hηeq]; exact GaussPointsOfCubes.isRestriction_restrictPoint i ζ
  have hlocS : IsLocalizationOf R₁ η.R := by rw [hres.1]; exact (hL.base.spec_iff.1 hcomap₁).2
  have hpt₁ : IsPoint R₁ := by
    obtain ⟨affineChart, hA0, hRA0, -⟩ := hL.var.pt hXA hR₁
    exact ⟨affineChart, hA0, hRA0⟩
  have hgmem : g ∈ R₁ := (hL.idls.at_pt hOA A.F.idl hR₁).1
    (by rw [hgR₁]; exact GaussPointsOfCubes.subset_spanIn R₁ {g} rfl)
  obtain ⟨r, hr₁, hrg⟩ := GaussPointsOfCubes.mem_spanIn_singleton_iff.1 (hgR₁ ▸ h1R₁)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hrg
  have hig : (i g)⁻¹ ∈ ζ.R := by
    have : (i g)⁻¹ = i r :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_comm, ← hrg, map_one])
    rw [this]; exact hdom₁.1 (Subalgebra.mem_map.2 ⟨r, hr₁, rfl⟩)
  have hvZ : ∀ a, IsUnitIn ζ.R (v a) := by
    intro a
    obtain ⟨hvR, hv0, hqR, -⟩ := hva a
    refine ⟨hvR, hv0, ?_⟩
    have hig0 : i g ≠ 0 := (map_ne_zero i).2 hg0
    have : (v a)⁻¹ = i g ^ N a / v a * ((i g)⁻¹) ^ N a := by
      rw [div_eq_mul_inv, mul_comm (i g ^ N a), mul_assoc, ← mul_pow, mul_inv_cancel₀ hig0, one_pow, mul_one]
    rw [this]; exact ζ.R.mul_mem hqR (ζ.R.pow_mem hig _)
  have hRZ : GaussPointsOfCubes.adjoinImageVars R₁ i v ≤ ζ.R := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hdom₁.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
    · exact (hva a).1
  have hE : Algebra.adjoin k ((R₁.map i : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) ≤
      Algebra.adjoin k (i '' (R₁ : Set A.K) ∪ Set.range v ∪ Set.range fun a => (v a)⁻¹) := by
    refine Algebra.adjoin_le ?_
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨f, hf, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · show i g ^ N a / v a ∈ _
      rw [div_eq_mul_inv]
      show i g ^ N a * (v a)⁻¹ ∈ Algebra.adjoin k (i '' (R₁ : Set A.K) ∪ Set.range v ∪ Set.range fun a => (v a)⁻¹)
      refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) ?_
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨g, hgmem, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hZ : ζ.R ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R₁.map i : Set B.K) ∪ Set.range v ∪
      Set.range (fun a => i g ^ N a / v a)))) := by
    rw [hqeq] at hspec₁; exact hspec₁
  have hlocζ := GaussPointsOfCubes.isLocalizationOf_adjoinImageVars_of_mem_spec_normalization hL.base i v hV hpt₁ _ ζ.R hE hZ hvZ hRZ
  obtain ⟨R₂, hR₂, hdom₂, -⟩ := hQ i ι v N A.F.X A.F.π hqv hXA A.F.idl A.pp R'' (hmc R'' hR'')
  obtain ⟨l₂, hl₂⟩ := hFc.chainProperties.word_ex A.c hXA hR₂
  obtain ⟨l₄, hl₄, e₄, e₄', he₄, he₄', hdisj₄, hτi₄, hτv₄⟩ := hW A B i ι v N hc R'' hR'' R₂ hR₂ hdom₂ l₂ hl₂
  have hg₄ := (hFc.gaussPointProperties.gen0 B.c hMB hOB B.F.inv ζ hζt ζ hζζ R'' hR'' R'' hR'' hζc'' hζc'' l₄ hl₄).1
  obtain ⟨τh₄, hτh₄, hm₄⟩ := hFc.seriesExpansion_exists.word_hom l₄
  obtain ⟨τh₂, hτh₂, hm₂⟩ := hFc.seriesExpansion_exists.word_hom l₂
  have hfix₄ : IsInvariantUnderUnitPolydisc ζ τh₄ :=
    GaussPointsOfCubes.isInvariantUnderUnitPolydisc_of_gaussNorm_eq hL hFc hGaussBoundRules B ζ R'' hR'' hζc'' hζX l₄ hl₄ hg₄ τh₄ hτh₄ hm₄
  obtain ⟨θ, hθi, hθv, hθc⟩ := VariableRestriction.exists_torusPowerSeriesHom_of_cubeWord i v τh₂ τh₄ e₄ e₄' he₄ he₄' hdisj₄ hm₂
    (fun f => by rw [hτh₄, hτi₄, hτh₂]) (fun a => by rw [hτh₄, hτv₄])
  have hfixθ : IsInvariantUnderUnitPolydisc ζ θ := by
    intro f hf
    obtain ⟨h1, h2⟩ := hfix₄ f hf
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [hθc]; exact h1 _
    · rw [hθc, GaussPointsOfCubes.radiusPow_one hGaussBoundRules, mul_one]
      have := h2 (Finsupp.mapDomain e₄' n)
      rwa [GaussPointsOfCubes.radiusPow_one hGaussBoundRules, mul_one] at this
  have hG := hGE.ofTor θ R₁ hV hres hlocS hlocζ hθi hθv hfixθ
  obtain ⟨g₀, hg₀R⟩ := A.pp R₀ hR₀
  have hrad : ∀ a, ζ.v (v a) = z.v (v a) := by
    intro a
    have hvR' : v a ∈ R' := ((hg₀ g₀ hg₀R).2 a).1
    rw [hg₃ _ hvR', hτv]
    exact GaussPointsOfCubes.gaussNorm_C_mul_one_add_X z (hzc.1 hvR') (e' a)
  have hfun : (fun a => ζ.v (v a)) = fun a => z.v (v a) := funext hrad
  rw [hfun] at hG
  exact hG

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
