module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ToricWallGoodness
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGrading
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InvariantChartDescent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallOpenInvariance
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusIdealStability
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientOpenLiesOver
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallBlowupOfPullback
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealCosupport
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealCoherence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealPreservation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientPointsInBlowup

@[expose] public section

section WallTorificationExistence

section IdealProducts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MulIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mulIdeal_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold mulIdeal spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma span_coe_eq (R : Subalgebra k K) (N : Submodule R K) : Submodule.span R (N : Set K) = N :=
  Submodule.span_eq N

lemma mulIdeal_powIdeal_mulIdeal (P T : IdealSheaf k K) (d : ℕ) (R : Subalgebra k K) :
    mulIdeal (powIdeal P d) (mulIdeal P T) R = mulIdeal (powIdeal P (d + 1)) T R := by
  rw [mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, mulIdeal_eq_span_mul]
  unfold powIdeal
  rw [span_coe_eq, span_coe_eq, span_coe_eq, pow_succ, mul_assoc]

lemma mem_mulIdeal_iff_of_spanIn_singleton (P T : IdealSheaf k K) (R : Subalgebra k K) (g : K) (S : Set K)
    (hP : P R = spanIn R {g}) (hT : T R = spanIn R S) (x : K) :
    x ∈ mulIdeal P T R ↔ ∃ t ∈ T R, g * t = x := by
  rw [mulIdeal_eq_span_mul, hP, hT]
  unfold spanIn
  rw [span_coe_eq, span_coe_eq]
  exact Submodule.mem_span_singleton_mul

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MulIdeals

end IdealProducts

section WallTorificationExistence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace MulIdeals
variable {k : Type u} [Field k]

lemma mem_normalizedBlowup_singleton_of_dominates (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hCG : ClosureExtensionOfIdeal k) {K : Type u} [Field K] [Algebra k K]
    {W V : BirationalSpace k K} (P T : IdealSheaf k K) (hW : IsNormalSeparatedVariety W) (hVW : IsOpenIn V W) (hV0 : V.Nonempty)
    (hJ : IsCoherentIdeal V (mulIdeal P T)) {R' R'' : Subalgebra k K} (hR'V : R' ∈ V) (g : K) (hg : P R' = spanIn R' {g})
    (S : Set K) (hS : T R' = spanIn R' S)
    (hR'' : R'' ∈ normalizedBlowup W (extendFromOpen V (mulIdeal P T))) (hdom : Dominates R'' R') : R'' ∈ normalizedBlowup {R'} T := by
  obtain ⟨R0, hR0, j, hj, hj0, A', rfl, hsp, hdom0⟩ := hR''
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.mp hsp).1
  have hR0eq : R0 = R' := hV.dom_eq hW hR0 (hVW.1 hR'V) hloc hdom0 hdom
  rw [hR0eq] at hj hsp
  have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hW hVW hV0
  have hcl : extendFromOpen V (mulIdeal P T) R' = mulIdeal P T R' := (hCG hW hVvar hJ).2.1 R' hR'V
  rw [hcl] at hj hsp
  have hmem := mem_mulIdeal_iff_of_spanIn_singleton P T R' g S hg hS
  obtain ⟨t, ht, rfl⟩ := (hmem j).mp hj
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hj0
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hj0
  have himg : (fun f => f / (g * t)) '' mulIdeal P T R' = (fun f => f / t) '' T R' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t', ht', rfl⟩ := (hmem x).mp hx
      exact ⟨t', ht', (mul_div_mul_left t' t hg0).symm⟩
    · rintro ⟨t', ht', rfl⟩
      exact ⟨g * t', (hmem _).mpr ⟨t', ht', rfl⟩, mul_div_mul_left t' t hg0⟩
  rw [himg] at hsp
  exact ⟨R', rfl, t, ht, ht0, _, rfl, hsp, hdom⟩

end MulIdeals

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallTorification (hExtUp : StrictStableIdealExtends k) (hWO : WallIsOpenInvariant k) (hTS : TorusIdealStableOnWall k) (hTG : GoodUnderToricMapOnWall k)
    (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCG : ClosureExtensionOfIdeal k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WallTorification k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  by_cases hV0 : (wall A B i μ M a b Ξ).Nonempty
  · have hop := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).1
    obtain ⟨-, hSI, -, hCo⟩ := hTS A B i μ N M a b Ξ hc hM ha hb hΞ
    obtain ⟨I, d, hI, hnbl, hpull⟩ := hExtUp B Ξ (wall A B i μ M a b Ξ)
      (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M)) hΞ hop hV0 hSI hCo
    refine ⟨I, d + 1, d.succ_pos, hI, ?_, ?_⟩
    · intro R'' h
      rw [hnbl] at h
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h
      exact ⟨R0, hR0, hdom⟩
    · intro R' hR' hw
      have hRV : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hw⟩
      refine ⟨?_, ?_⟩
      · rw [hpull R' hRV, MulIdeals.mulIdeal_powIdeal_mulIdeal]
      · intro hgood R'' hR'' hdom
        refine hTG A B i μ N M a b Ξ hc hM ha hb hΞ R' hRV hgood R'' ?_
        have hXv : IsNormalSeparatedVariety B.space := B.F.var
        have hΞidl : IsCoherentIdeal B.space Ξ := hΞ.1.1
        have hW := hN.var hXv hΞidl
        obtain ⟨g, hg⟩ := hW.2.2.1 R' hR'
        rw [hnbl] at hR''
        exact MulIdeals.mem_normalizedBlowup_singleton_of_dominates hB hV hCG (pullback B.space Ξ) (torificIdeal i μ M) hW.1 hop hV0 hSI.1 hRV g hg _ rfl hR'' hdom
  · refine ⟨Ξ, 1, one_pos, hΞ, fun R'' h => ⟨R'', h, le_rfl, subset_rfl⟩, ?_⟩
    intro R' hR' hw
    exact absurd ⟨R', hR', hw⟩ hV0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WallTorificationExistence

end WallTorificationExistence

section WallQuotient

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsWallQuotient (hExtUp : StrictStableIdealExtends k) (hWP : WallIdealsPrincipal k) (hU : QuotientOpenLiesOver k) (hR : QuotientModelDescends k) (hWallIsBlowupOfPullback : WallIsBlowupOfPullback k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsWallQuotient k := by
  intro A B i μ N M a b Ξ hC hM ha hb hΞ
  by_cases hE : (wall A B i μ M a b Ξ).Nonempty
  · obtain ⟨hs0, hUo, hUw⟩ := hU A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨R1, hR1⟩ := hE
    obtain ⟨R₀, hR₀, -⟩ := hUw R1 hR1
    obtain ⟨r₀, hSI, hCo, hW⟩ := hR A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨I, d, hI, hIn, -⟩ :=
      hExtUp A (quotientCenterIdeal A N M a b) (quotientOpen A N M a b) r₀ hs0 hUo ⟨R₀, hR₀⟩ hSI hCo
    have hdown : ∀ R' ∈ wall A B i μ M a b Ξ, R'.comap i ∈ normalizedBlowup A.space I := by
      intro R' hR'
      rw [hIn]
      exact hW R' hR'
    refine ⟨I, hI, ?_⟩
    intro R' hR' hOW
    have hw : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hOW⟩
    obtain ⟨f, g, -, -, -, -, -, hfa, hgb⟩ := hWP A B i μ N M a b Ξ hC hM ha hb hΞ R' hw
    exact ⟨hdown R' hw, ⟨f, hfa⟩, ⟨g, hgb⟩,
      hWallIsBlowupOfPullback A B i μ N M a b Ξ hC hM ha hb hΞ I hI hdown R' hw⟩
  · refine ⟨a, ha, ?_⟩
    intro R' hR' hOW
    exact absurd ⟨R', hR', hOW⟩ hE

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WallQuotient

section PrincipalWallIdeals

section PrincipalPullbackGenerators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalPullbacks
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : spanIn R {x} = spanIn R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ spanIn R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ spanIn R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.mp h1
  obtain ⟨s, hs, he'⟩ := mem_spanIn_singleton.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have e : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [e]
    exact hr
  · have e : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [e]
    exact hs

lemma spanIn_eq_spanIn_singleton_of_mem {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ spanIn R {f}) : spanIn R S = spanIn R {f} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma inj (i : K →ₐ[k] K') : Function.Injective i := i.toRingHom.injective

lemma apply_mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← inj i he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, apply_mem_map_iff, apply_mem_map_iff, map_ne_zero]

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((apply_mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have hn : i x ∈ nonUnitsIn R' := h.2 ⟨(apply_mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id hn.1, fun h' => hn.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have hn : x ∈ nonUnitsIn (R'.comap i) := h.2 ⟨hx, fun h' => hu ((isUnitIn_map_iff i).mpr h')⟩
    exact ⟨id hn.1, fun h' => hn.2 ((isUnitIn_comap_iff i).mpr h')⟩

lemma pullback_comap_eq_spanIn_singleton (i : K →ₐ[k] K') (X : BirationalSpace k K) (a : IdealSheaf k K) (R' : Subalgebra k K') (f : K)
    (hf : f ≠ 0) (hmem : ∃ R ∈ X, Dominates R' (R.map i) ∧ f ∈ a R)
    (hspan : pullbackIdeal i X a R' = spanIn R' {i f}) :
    pullback X a (R'.comap i) = spanIn (R'.comap i) {f} := by
  unfold pullback
  obtain ⟨R, hR, hd, hfa⟩ := hmem
  refine spanIn_eq_spanIn_singleton_of_mem (f := f) ?_ ?_
  · exact ⟨R, hR, dominates_comap_of_dominates_map i hd, hfa⟩
  rintro h ⟨R1, hR1, hd1, hh⟩
  have hm : i h ∈ spanIn R' {i f} := by
    rw [← hspan]
    exact Submodule.subset_span ⟨R1, hR1, dominates_map_of_dominates_comap i hd1, h, hh, rfl⟩
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.mp hm
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf
  rw [mem_spanIn_singleton]
  refine ⟨h / f, ?_, (div_mul_cancel₀ h hf).symm⟩
  rw [Subalgebra.mem_comap, map_div₀, he, mul_div_cancel_right₀ r hif]
  exact hr

lemma exists_generator_of_pullbackIdeal_eq_spanIn_singleton {k : Type u} [Field k] (hB : SubalgebraSpecProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {X : BirationalSpace k K} {a : IdealSheaf k K} {R' : Subalgebra k K'} {f' : K'}
    (hl : IsLocalSubalgebra R') (hf' : f' ≠ 0) (h : pullbackIdeal i X a R' = spanIn R' {f'}) :
    ∃ f : K, f ≠ 0 ∧ (∃ R ∈ X, Dominates R' (R.map i) ∧ f ∈ a R) ∧
      pullbackIdeal i X a R' = spanIn R' {i f} ∧ IsUnitIn R' (i f / f') := by
  unfold pullbackIdeal at h ⊢
  obtain ⟨t, ⟨R, hR, hd, f, hfa, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  have hf0 : f ≠ 0 := fun h0 => ht0 (by rw [h0, map_zero])
  exact ⟨f, hf0, ⟨R, hR, hd, hfa⟩, hts, isUnitIn_div_of_spanIn_eq ht0 hf' (hts.symm.trans h)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalPullbacks

end PrincipalPullbackGenerators

section PrincipalWallIdeals

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallIdealsPrincipal (hB : SubalgebraSpecProperties k) : WallIdealsPrincipal k := by
  intro A B i μ N M a b Ξ _ _ _ _ _ R' hR'
  obtain ⟨hnbl, f', g', hf, hg, hu⟩ := hR'
  have hl : IsLocalSubalgebra R' := by
    obtain ⟨R, _, j, _, _, affineChart, _, hsp, _⟩ := hnbl
    exact (hB.spec_iff.mp hsp).1
  have hf'0 : f' ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, div_zero]
  have hg'0 : g' ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, mul_zero, zero_div]
  obtain ⟨f, hf0, hfm, hfs, hfu⟩ := PrincipalPullbacks.exists_generator_of_pullbackIdeal_eq_spanIn_singleton hB hl hf'0 hf
  obtain ⟨g, hg0, hgm, hgs, hgu⟩ := PrincipalPullbacks.exists_generator_of_pullbackIdeal_eq_spanIn_singleton hB hl hg'0 hg
  refine ⟨f, g, hf0, hg0, hfs, hgs, ?_, PrincipalPullbacks.pullback_comap_eq_spanIn_singleton i _ _ _ f hf0 hfm hfs,
    PrincipalPullbacks.pullback_comap_eq_spanIn_singleton i _ _ _ g hg0 hgm hgs⟩
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have e : μ ^ M * i g / i f = (μ ^ M * g' / f') * (i g / g') * (i f / f')⁻¹ := by
    rw [inv_div]
    field_simp
  rw [e]
  exact PrincipalPullbacks.isUnitIn_mul (PrincipalPullbacks.isUnitIn_mul hu hgu) (PrincipalPullbacks.isUnitIn_inv hfu)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end PrincipalWallIdeals

end PrincipalWallIdeals

section WallTorsorLocalization

section AdjoinRangeOfUnit

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev adjoinRangeUnit (i : K →ₐ[k] K') (R' : Subalgebra k K') (v : K') : Subalgebra k K' :=
  Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {v, v⁻¹})

theorem zpow_mem_of_inv_mem {S : Subalgebra k K'} {v : K'} (h1 : v ∈ S) (h2 : v⁻¹ ∈ S) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact S.pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact S.pow_mem h2 m

theorem pow_mul_zpow_neg_eq (y c μ : K') (M : ℕ) (e : ℤ) (hμ : μ ≠ 0) :
    y ^ M * c ^ (-e) = (μ ^ M * c) ^ (-e) * (y * μ ^ e) ^ M := by
  rw [mul_zpow, mul_pow, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul]
  have hone : μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ)) = 1 := by
    rw [← zpow_add₀ hμ]
    ring_nf
    simp
  calc y ^ M * c ^ (-e)
        = (μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ))) * (c ^ (-e) * y ^ M) := by
          rw [hone]
          ring
    _ = _ := by ring

theorem isIntegral_adjoinRangeUnit_of_hasWeight (i : K →ₐ[k] K') (μ : K') (M : ℕ) (hM : 0 < M) (c : K) (R' : Subalgebra k K')
    (v : K') (hv : v = μ ^ M * i c) (hu : IsUnitIn R' v) (h : K') (hh : h ∈ R') (e : ℤ) (hw : HasWeight i μ e h) :
    IsIntegral (adjoinRangeUnit i R' v) h := by
  obtain ⟨y, rfl⟩ := hw
  have hv0 : v ≠ 0 := hu.2.1
  have hμ : μ ≠ 0 := by
    rintro rfl
    apply hv0
    rw [hv, zero_pow hM.ne', zero_mul]
  have hid : i (y ^ M * c ^ (-e)) = v ^ (-e) * (i y * μ ^ e) ^ M := by
    rw [map_mul, map_pow, map_zpow₀, hv]
    exact pow_mul_zpow_neg_eq (i y) (i c) μ M e hμ
  have hz : y ^ M * c ^ (-e) ∈ R'.comap i := by
    rw [Subalgebra.mem_comap, hid]
    exact R'.mul_mem (zpow_mem_of_inv_mem hu.1 hu.2.2 _) (R'.pow_mem hh M)
  have h1 : v ∈ adjoinRangeUnit i R' v := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have h2 : v⁻¹ ∈ adjoinRangeUnit i R' v := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have h3 : i (y ^ M * c ^ (-e)) ∈ adjoinRangeUnit i R' v := Algebra.subset_adjoin (Or.inl ⟨_, hz, rfl⟩)
  have hpow : (i y * μ ^ e) ^ M = v ^ e * i (y ^ M * c ^ (-e)) := by
    rw [hid, ← mul_assoc, ← zpow_add₀ hv0, add_neg_cancel, zpow_zero, one_mul]
  have hmem : (i y * μ ^ e) ^ M ∈ adjoinRangeUnit i R' v := by
    rw [hpow]
    exact (adjoinRangeUnit i R' v).mul_mem (zpow_mem_of_inv_mem h1 h2 e) h3
  have hI : IsIntegral (adjoinRangeUnit i R' v) ((i y * μ ^ e) ^ M) :=
    isIntegral_algebraMap (R := adjoinRangeUnit i R' v) (A := K') (x := ⟨_, hmem⟩)
  exact IsIntegral.of_pow hM hI

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnit

end AdjoinRangeOfUnit

section WallTorsorLocalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallPointIsTorsorLocalization (hBase : SubalgebraSpecProperties k) (hGrad : GradedSubalgebraProperties k) (hMu : WeightGradingExists k) (hWO : WallIsOpenInvariant k) : WallPointIsTorsorLocalization k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' f g _ _ hu
  obtain ⟨-, hinv⟩ := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨E, hEc, hEi, hRE, -⟩ := hinv R' hR'
  obtain ⟨_, -, hwt⟩ := hMu A B i μ N hc
  obtain ⟨hloc, hnorm, -⟩ := hBase.pt (⟨E, hEc, hRE⟩ : IsPoint R')
  obtain ⟨-, hEle, hfrac⟩ := hBase.spec_iff.mp hRE
  have hv : μ ^ M * i g / i f = μ ^ M * i (g / f) := by
    rw [map_div₀, mul_div_assoc]
  have hTle : AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f) ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    · exact hz
    · exact hu.1
    · exact hu.2.2
  have hNle : GlobalPresentations.normalization (AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f)) ≤ R' := by
    refine Algebra.adjoin_le ?_
    intro x hx
    have hx' : IsIntegral (AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f)) x := hx
    apply hnorm
    rw [hBase.normal_val] at hx' ⊢
    exact fun O hO hRO => hx' O hO (hTle.trans hRO)
  have hEN : E ≤ GlobalPresentations.normalization (AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f)) := by
    intro x hx
    obtain ⟨s, c, hc', rfl⟩ := hGrad.decomp hEi hx
    refine Subalgebra.sum_mem _ fun l _ => ?_
    obtain ⟨e, he⟩ := hwt _ _ (hc' l).1
    exact Algebra.subset_adjoin
      (AdjoinUnit.isIntegral_adjoinRangeUnit_of_hasWeight i μ M hM (g / f) R' _ hv hu _ (hEle (hc' l).2) e he)
  rw [hBase.spec_iff]
  refine ⟨hloc, hNle, fun x hx => ?_⟩
  obtain ⟨a', ha', b', hb', hU, rfl⟩ := hfrac x hx
  exact ⟨a', hEN ha', b', hEN hb', hU, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WallTorsorLocalization

end WallTorsorLocalization

section QuotientModelDescent

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem quotientModelDescends (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCG : ClosureExtensionOfIdeal k) (hQU : QuotientOpenLiesOver k)
    (h1 : DescentIdeals.DescentIdealIsCoherent k) (h2 : DescentIdeals.DescentIdealPreserved k) (h3 : DescentIdeals.DescentIdealCosupported k) (h4 : DescentIdeals.QuotientPointMemBlowup k) : QuotientModelDescends k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, hq⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hrI := h1 A B i μ N M a b Ξ hc hM ha hb hΞ
  refine ⟨DescentIdeals.descentIdeal A B i μ M a b Ξ, ⟨hrI, h2 A B i μ N M a b Ξ hc hM ha hb hΞ⟩,
    h3 A B i μ N M a b Ξ hc hM ha hb hΞ, ?_⟩
  intro R' hR'
  obtain ⟨R₀, hR₀, hdom⟩ := hq R' hR'
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b) := hs.1.1
  have hWv : IsNormalSeparatedVariety (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) := (hN.var hXv hsI).1
  have hUv : IsNormalSeparatedVariety (quotientOpen A N M a b) := hV.openVar A.K _ _ hWv hUo ⟨R₀, hR₀⟩
  obtain ⟨hJ, hJeq, -⟩ := hCG hWv hUv hrI
  have hUU : IsOpenIn (quotientOpen A N M a b) (quotientOpen A N M a b) := ⟨subset_rfl, fun R hR => hUo.2 R hR⟩
  have hsp := (hI.at_pt hUU hrI hR₀).2.1
  obtain ⟨s, hsm, hs0, hspec⟩ := h4 A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' R₀ hR₀ hdom
  have hJR : extendFromOpen (quotientOpen A N M a b) (DescentIdeals.descentIdeal A B i μ M a b Ξ) R₀ =
      spanIn R₀ (DescentIdeals.descentIdeal A B i μ M a b Ξ R₀) := by rw [hJeq R₀ hR₀, hsp]
  exact ((hN.at_pt hWv hJ (hUo.1 hR₀) hJR).mpr ⟨s, hsm, hs0, hspec⟩).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end QuotientModelDescent

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallTorification_of_torusPresentationProperties (hExtUp : StrictStableIdealExtends k) (hTG : GoodUnderToricMapOnWall k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k)
    (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : CubeProperties k) (hChF : ChainProperties k) (hStab : StabilityProperties k) (hK : PreservationProperties k) (hTor : TorusPresentationProperties k)
    (hS : PowerSeriesMapProperties k) (hIcl : IntegralClosureProperties k) (hCG : ClosureExtensionOfIdeal k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WallTorification k := by
  have hWO := wallIsOpenInvariant k hB hV hG hI hN
  have hTS := torusIdealStableOnWall k (weightGradingExists k) (invariantChartDescends k hB) hWO (wallIdealsPrincipal k hB)
    hCF hChF hStab hK hTor hB hV hG hI hN hS hIcl
  exact wallTorification k hExtUp hWO hTS hTG hB hV hN hCG

theorem existsWallQuotient_of_cubeProperties (hExtUp : StrictStableIdealExtends k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hIc : IntegralClosureProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hCG : ClosureExtensionOfIdeal k) (hSO : StableUnderIdealOps k) (hChF : ChainProperties k)
    (hSt : StabilityProperties k) (hCF : CubeProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsWallQuotient k := by
  have hMu := weightGradingExists k
  have hGL := invariantChartDescends k hB
  have hWO := wallIsOpenInvariant k hB hV hG hI hN
  have hWP := wallIdealsPrincipal k hB
  have hQU := quotientOpenLiesOver k hWP hSO hB hV hI hN
  have hTP := wallPointIsTorsorLocalization k hB hG hMu hWO
  have hWallIsBlowupOfPullback := wallIsBlowupOfPullback_of_wallIdealsPrincipal k hWP hTP hCF hB hV hI hN
  have h1 := descentIdealIsCoherent k hB hV hI hN hIc hG hNF hNI hMu hGL hQU
  have h2 := descentIdealPreserved_of_chainProperties hB hV hI hN hIc hChF hSt hCF hQU
  have h3 := descentIdealCosupported k hB hV hI
  have h4 := quotientPointMemBlowup_of_wallPrincipal k hB hI hV hN hG hNF hNI hMu hGL hWP hQU
  have hR := quotientModelDescends k hV hI hN hCG hQU h1 h2 h3 h4
  exact existsWallQuotient k hExtUp hWP hQU hR hWallIsBlowupOfPullback

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
