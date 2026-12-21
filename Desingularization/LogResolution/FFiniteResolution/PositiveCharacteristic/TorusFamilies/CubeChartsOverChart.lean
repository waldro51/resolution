module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions

@[expose] public section

section CubeChartNormalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_le_of_isNormal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalSubalgebras.IsNormal R) :
    GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_mono (hB : SubalgebraSpecProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization A' := by
  unfold GlobalPresentations.normalization
  apply Algebra.adjoin_mono
  intro x hx
  change IsIntegral A x at hx
  change IsIntegral A' x
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, ?_, ?_⟩
    · intro h0; apply h1.2.1; simp [h0]
    · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h1.2.2
  · right
    refine ⟨?_, ?_, ?_⟩
    · show i (1 - x) ∈ R'; rw [map_sub, map_one]; exact h1.1
    · intro h0; apply h1.2.1; rw [← map_one i, ← map_sub, h0, map_zero]
    · show i (1 - x)⁻¹ ∈ R'; rw [map_inv₀, map_sub, map_one]; exact h1.2.2

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : IsUnitIn R' (i x)) :
    IsUnitIn (R'.comap i) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; apply h.2.1; simp [h0]
  · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2

theorem dominates_comap (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hxU⟩
  refine ⟨h.1 ⟨x, hxR, rfl⟩, ?_⟩
  intro hU
  have h2 : i x ∈ nonUnitsIn (R.map i) := by
    refine ⟨⟨x, hxR, rfl⟩, ?_⟩
    rintro ⟨_, hx0, ⟨y, hy, hyx⟩⟩
    apply hxU
    refine ⟨hxR, ?_, ?_⟩
    · intro h0; apply hx0; simp [h0]
    · have : y = x⁻¹ := by
        apply i.toRingHom.injective
        show i y = i x⁻¹
        rw [map_inv₀]; exact hyx
      rw [← this]; exact hy
  exact (h.2 h2).2 ⟨hU.1, by intro h0; apply hU.2.1; exact (map_eq_zero_iff i i.toRingHom.injective).mp h0,
    by rw [← map_inv₀]; exact hU.2.2⟩

theorem dominates_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    refine ⟨h.1 hx, ?_⟩
    intro hU
    have hn : x ∈ nonUnitsIn R := ⟨hx, fun hu => hxU (isUnitIn_map i hu)⟩
    exact (h.2 hn).2 (isUnitIn_comap i hU)

theorem mem_powIdeal_iff {π : IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : π R = spanIn R {g}) (n : ℕ) (f : K) :
    f ∈ powIdeal π n R ↔ ∃ r ∈ R, f = r * g ^ n := by
  unfold powIdeal
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  show f ∈ Submodule.span R {g ^ n} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem cubeChart_eq_cubeChartOfGenerator {ι : Type} (i : K →ₐ[k] K') (R : Subalgebra k K) (π : IdealSheaf k K) (v : ι → K') (N : ι → ℕ) (g : K)
    (h : π R = spanIn R {g}) : cubeChart i R π v N = cubeChartOfGenerator i R g v N := by
  unfold cubeChart cubeChartOfGenerator
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · simp only [Set.mem_iUnion, Set.mem_image] at hx
      obtain ⟨a, f, hf, rfl⟩ := hx
      obtain ⟨r, hr, rfl⟩ := (mem_powIdeal_iff h (N a) f).mp hf
      have e : i (r * g ^ N a) / v a = i r * (i g ^ N a / v a) := by
        rw [map_mul, map_pow, mul_div_assoc]
      rw [e]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, hr, rfl⟩)))
        (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · obtain ⟨a, rfl⟩ := hx
      apply Algebra.subset_adjoin
      right
      simp only [Set.mem_iUnion, Set.mem_image]
      refine ⟨a, g ^ N a, (mem_powIdeal_iff h (N a) _).mpr ⟨1, R.one_mem, by ring⟩, by rw [map_pow]⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart

end CubeChartNormalization

section AdjoinChartAlgebra

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def adjoinChartAlgebra (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalization (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = GlobalPresentations.normalization (adjoinChartAlgebra i A g v N) := rfl

theorem adjoinChartAlgebra_eq_adjoin (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
    (hT : Algebra.adjoin k T = A) :
    adjoinChartAlgebra i A g v N = Algebra.adjoin k (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
  unfold adjoinChartAlgebra
  rw [← hT, AlgHom.map_adjoin]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · apply Algebra.adjoin_mono
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (Algebra.subset_adjoin hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem adjoinChartAlgebra_fg [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hA : A.FG) : (adjoinChartAlgebra i A g v N).FG := by
  obtain ⟨T, hTf, hT⟩ := Subalgebra.fg_def.mp hA
  rw [Subalgebra.fg_def]
  exact ⟨_, ((hTf.image _).union (Set.finite_range _)).union (Set.finite_range _),
    (adjoinChartAlgebra_eq_adjoin i A g v N T hT).symm⟩

def fractionSubalgebra (B : Subalgebra k K') : Subalgebra k K' where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' := by
    intro c
    exact ⟨algebraMap k K' c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero, by rw [div_one]⟩

theorem inv_mem_fractionSubalgebra (B : Subalgebra k K') {x : K'} (hx : x ∈ fractionSubalgebra B) : x⁻¹ ∈ fractionSubalgebra B := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
  · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem isFractionSubalgebra_adjoinChartAlgebra (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra (adjoinChartAlgebra i A g v N) := by
  intro x
  let F := (fractionSubalgebra (adjoinChartAlgebra i A g v N)).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
      refine ⟨i p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)), i q,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), ?_, by rw [map_div₀]⟩
      intro h0
      exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (adjoinChartAlgebra i A g v N).one_mem,
        one_ne_zero, by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart

end AdjoinChartAlgebra

section CubeChartOfGeneratorAffine

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem adjoinChartAlgebra_mono (i : K →ₐ[k] K') {A A' : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ) (h : A ≤ A') :
    adjoinChartAlgebra i A g v N ≤ adjoinChartAlgebra i A' g v N := by
  unfold adjoinChartAlgebra
  apply Algebra.adjoin_mono
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Subalgebra.map_mono h hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem isAffineChart_cubeChartOfGenerator (hNF : NormalizationFinite k) [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K')
    (N : ι → ℕ) (hQ : IsCubeVariables i v N) (hA : GlobalPresentations.IsAffineChart A) : GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A g v N) :=
  (hNF (adjoinChartAlgebra_fg i A g v N hA.1) (isFractionSubalgebra_adjoinChartAlgebra i A g v N hQ hA.2.1)).1

theorem isUnitIn_mono {R S : Subalgebra k K'} (h : R ≤ S) {x : K'} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem adjoinChartAlgebra_le_of_dominates (i : K →ₐ[k] K') {A R : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ)
    {R₁ R' : Subalgebra k K'} (hAR : IsLocalizationOf A R) (hC : cubeChartOfGenerator i A g v N ≤ R₁) (hR' : R.map i ≤ R')
    (hd : Dominates R' R₁) : adjoinChartAlgebra i R g v N ≤ R₁ := by
  have hB0 : adjoinChartAlgebra i A g v N ≤ R₁ := le_trans (le_normalization _) hC
  unfold adjoinChartAlgebra
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨x, hx, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hAR.2 x hx
    have hp1 : i p ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    have hq1 : i q ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    have hqU' : IsUnitIn R' (i q) := isUnitIn_mono hR' (isUnitIn_map i hqU)
    have hqU1 : IsUnitIn R₁ (i q) := by
      by_contra hn
      exact (hd.2 ⟨hq1, hn⟩).2 hqU'
    show i (p / q) ∈ R₁
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem hp1 hqU1.2.2
  · exact hB0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)))
  · exact hB0 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))

theorem spec_cubeChartOfGenerator (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hNF : NormalizationFinite k) [Finite ι] (i : K →ₐ[k] K') (v : ι → K')
    (N : ι → ℕ) (X : BirationalSpace k K) (π : IdealSheaf k K) (A₀ : Subalgebra k K) (g : K) (hQ : IsCubeVariables i v N)
    (hX : IsNormalSeparatedVariety X) (hA : GlobalPresentations.IsAffineChart A₀) (hAX : spec A₀ ⊆ X) (hπ : ∀ R ∈ spec A₀, π R = spanIn R {g}) :
    spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ monomialCube i X π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map i)} := by
  have hC := isAffineChart_cubeChartOfGenerator hNF i A₀ g v N hQ hA
  ext R'
  constructor
  · intro hR'
    obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR'
    have hCR : cubeChartOfGenerator i A₀ g v N ≤ R' := hlocof.1
    have hAS : A₀ ≤ R'.comap i := fun x hx =>
      hCR (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
    obtain ⟨R, ⟨hRA, hdS⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hloc) hAS
    have hdom : Dominates R' (R.map i) := dominates_map i hdS
    have hAR : A₀ ≤ R := (hB.spec_iff.mp hRA).2.1
    have hnorm : BirationalSubalgebras.IsNormal R' := (hB.pt ⟨_, hC, hR'⟩).2.1
    have hQR : R' ∈ spec (cubeChart i R π v N) := by
      rw [cubeChart_eq_cubeChartOfGenerator i R π v N g (hπ R hRA), cubeChartOfGenerator_eq_normalization]
      refine hB.mid hR' (normalization_mono hB (adjoinChartAlgebra_mono i g v N hAR)) (normalization_le_of_isNormal hB ?_ hnorm)
      unfold adjoinChartAlgebra
      rw [Algebra.adjoin_le_iff]
      rintro y ((hy | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact hdom.1 hy
      · exact hCR (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
      · exact hCR (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
    exact ⟨⟨R, hAX hRA, hdom, hQR⟩, R, hRA, hdom⟩
  · rintro ⟨⟨R, hRX, hdomR, hspec⟩, R₀, hR₀A, hdom₀⟩
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    have hRR : R = R₀ :=
      hV.dom_eq hX hRX (hAX hR₀A) (isLocalSubalgebra_comap i hloc) (dominates_comap i hdomR) (dominates_comap i hdom₀)
    subst hRR
    change R' ∈ spec (cubeChart i R π v N) at hspec
    rw [cubeChart_eq_cubeChartOfGenerator i R π v N g (hπ R hR₀A), cubeChartOfGenerator_eq_normalization] at hspec
    have hQR' : GlobalPresentations.normalization (adjoinChartAlgebra i R g v N) ≤ R' := (hB.spec_iff.mp hspec).2.1
    have hAR : IsLocalizationOf A₀ R := (hB.spec_iff.mp hR₀A).2
    have hCQ : cubeChartOfGenerator i A₀ g v N ≤ GlobalPresentations.normalization (adjoinChartAlgebra i R g v N) :=
      normalization_mono hB (adjoinChartAlgebra_mono i g v N hAR.1)
    obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hloc (le_trans hCQ hQR')
    have hCR₁ : cubeChartOfGenerator i A₀ g v N ≤ R₁ := (hB.spec_iff.mp hR₁).2.1
    have hR₁Q : R₁ ∈ spec (GlobalPresentations.normalization (adjoinChartAlgebra i R g v N)) :=
      hB.mid hR₁ hCQ (normalization_le_of_isNormal hB (adjoinChartAlgebra_le_of_dominates i g v N hAR hCR₁ hdomR.1 hd₁)
        (hB.pt ⟨_, hC, hR₁⟩).2.1)
    obtain ⟨R₂, -, hu⟩ := hB.centre hloc hQR'
    have e1 := hu R' ⟨hspec, le_rfl, subset_rfl⟩
    have e2 := hu R₁ ⟨hR₁Q, hd₁⟩
    rw [e1, ← e2]
    exact hR₁

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart

end CubeChartOfGeneratorAffine

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace CubeChartsOverChart
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isGradedSubalgebra_bot {j : ℕ} (G : TorusGrading k K' j) : G.IsGradedSubalgebra (⊥ : Subalgebra k K') := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k K') := hx
  rw [Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  apply le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra k K')) 0
  refine ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem c G.one

theorem isHomogeneous_pow {j : ℕ} (G : TorusGrading k K' j) {x : K'} (h : IsHomogeneous G x) (n : ℕ) : IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero]; exact G.one⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := h
    exact ⟨l + m, by rw [pow_succ]; exact G.mul _ _ _ _ hl hm⟩

theorem isHomogeneous_div {j : ℕ} (G : TorusGrading k K' j) {x y : K'} (hx : IsHomogeneous G x) (hy : IsHomogeneous G y) : IsHomogeneous G (x / y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨l + -m, by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hm)⟩

theorem cubeChartOfGenerator_isInvariant (hGr : GradedSubalgebraProperties k) (hNI : NormalizationInvariant k) [Finite ι] (i : K →ₐ[k] K')
    (v : ι → K') (N : ι → ℕ) (A₀ : Subalgebra k K) (g : K) (hQ : IsCubeVariables i v N) (hA : GlobalPresentations.IsAffineChart A₀)
    {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j') (hGA : G.IsGradedSubalgebra A₀) (hg : IsHomogeneous G g)
    (hi : ∀ f, IsHomogeneous G f → IsHomogeneous G' (i f)) (hv : ∀ a, IsHomogeneous G' (v a)) : G'.IsGradedSubalgebra (cubeChartOfGenerator i A₀ g v N) := by
  obtain ⟨T, -, hTh, hT⟩ := hGr.gens hGA hA.1
  have hBeq := adjoinChartAlgebra_eq_adjoin i A₀ g v N T hT.symm
  have hInvB : G'.IsGradedSubalgebra (adjoinChartAlgebra i A₀ g v N) := by
    have h1 := hGr.adjoin (A := (⊥ : Subalgebra k K'))
      (S := i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) (isGradedSubalgebra_bot G') (by
        rintro f ((⟨t, ht, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        · exact hi t (hTh t ht)
        · exact hv a
        · exact isHomogeneous_div G' (isHomogeneous_pow G' (hi g hg) _) (hv a))
    have e : Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪
        (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))) =
        Algebra.adjoin k (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro x (hx | hx)
        · have hx' : x ∈ (⊥ : Subalgebra k K') := hx
          rw [Algebra.mem_bot] at hx'
          obtain ⟨c, rfl⟩ := hx'
          exact Subalgebra.algebraMap_mem _ c
        · exact Algebra.subset_adjoin hx
      · exact Algebra.adjoin_mono Set.subset_union_right
    rw [hBeq, ← e]
    exact h1
  exact hNI hInvB (adjoinChartAlgebra_fg i A₀ g v N hA.1) (isFractionSubalgebra_adjoinChartAlgebra i A₀ g v N hQ hA.2.1)

end CubeChartsOverChart

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChartsOverChart in
theorem cubeChartsOverChart_of_normalizationFinite (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) : CubeChartsOverChart k := by
  intro K K' _ _ _ _ i ι _ v N X π A₀ g hQ hX _ hA hAX _ _ hπ
  exact ⟨isAffineChart_cubeChartOfGenerator hNF i A₀ g v N hQ hA, spec_cubeChartOfGenerator hB hV hNF i v N X π A₀ g hQ hX hA hAX hπ,
    fun G G' hGA hg hi hv => cubeChartOfGenerator_isInvariant hGr hNI i v N A₀ g hQ hA G G' hGA hg hi hv⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
