module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily

@[expose] public section

section SpanInComapMap

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : i f ∈ R.map i ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [apply_mem_map_iff, ← map_inv₀, apply_mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (f : K) : IsUnitIn (R'.comap i) f ↔ IsUnitIn R' (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, map_ne_zero]

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonUnitsIn R' :=
    h.2 ⟨(apply_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_comap_of_dominates_of_dominates_map (i : K →ₐ[k] K') {O R' : Subalgebra k K'} {R : Subalgebra k K}
    (hO : Dominates O R') (h : Dominates R' (R.map i)) : Dominates (O.comap i) R := by
  have h' : Dominates O (R.map i) := ⟨h.1.trans hO.1, h.2.trans hO.2⟩
  exact dominates_comap_of_dominates_map i h'

theorem mem_comap_or_inv_mem_comap (i : K →ₐ[k] K') {O : Subalgebra k K'} (hO : ∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) :
    ∀ x : K, x ∈ O.comap i ∨ x⁻¹ ∈ O.comap i := by
  intro x
  rcases hO (i x) with h | h
  · exact Or.inl h
  · right
    show i x⁻¹ ∈ O
    rw [map_inv₀]
    exact h

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {L : Type u} [Field L] [Algebra k L] {A R : Subalgebra k L} (h : R ∈ spec A) :
    A ≤ R := (hB.spec_iff.1 h).2.1

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    (S : Set K) : spanIn R' (i '' spanIn R S) = spanIn R' (i '' S) := by
  apply Set.Subset.antisymm
  · intro y hy
    refine (Submodule.span_le (p := Submodule.span R' (i '' S))).2 ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have hr : i r ∈ R' := hR ((apply_mem_map_iff i R r).2 r.2)
      have hm := Submodule.smul_mem (Submodule.span R' (i '' S)) (⟨i r, hr⟩ : R') hx
      rwa [Subalgebra.smul_def] at hm
  · intro y hy
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx)) hy

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    (g : K) : spanIn R' (i '' spanIn R {g}) = spanIn R' {i g} := by
  rw [spanIn_image_spanIn i hR, Set.image_singleton]

def idealOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan {R : Subalgebra k K} {T : Set K} (x : R) : x ∈ idealOfSpan R T ↔ (x : K) ∈ spanIn R T := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} (x : R) : (x : K) ∈ radicalIn R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_idealOfSpan] at hn; simpa using hn⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : spanIn R S ⊆ radicalIn R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_radicalIn_iff (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_radicalIn_iff (T := T) ⟨y, hy.1⟩).1 hy
    have hs := (mem_radicalIn_iff (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using hs
  | smul r x _ hx =>
    have hx' := (mem_radicalIn_iff (T := T) ⟨x, hx.1⟩).1 hx
    have hs := (mem_radicalIn_iff (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]
    simpa using hs

theorem apply_mem_radicalIn_spanIn_image (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    {T : Set K} {f : K} (hf : f ∈ radicalIn R T) : i f ∈ radicalIn R' (spanIn R' (i '' T)) := by
  obtain ⟨hfR, n, hn⟩ := hf
  refine ⟨hR ((apply_mem_map_iff i R f).2 hfR), n, ?_⟩
  have h1 : i (f ^ n) ∈ i '' spanIn R T := ⟨_, hn, rfl⟩
  rw [map_pow] at h1
  have h2 : i f ^ n ∈ spanIn R' (i '' spanIn R T) := Submodule.subset_span h1
  rw [spanIn_image_spanIn i hR T] at h2
  change _ ∈ spanIn R' (spanIn R' (i '' T))
  unfold spanIn at h2 ⊢
  rw [Submodule.span_eq]
  exact h2

theorem ne_zero_of_spanIn_eq_spanIn_singleton {R : Subalgebra k K} {S : Set K} {g : K} (h : spanIn R S = spanIn R {g})
    (hS : ∃ f ∈ S, f ≠ 0) : g ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := hS
  have hmem : f ∈ spanIn R S := Submodule.subset_span hf
  rw [h] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {(0:K)} from hmem)
  exact hf0 (by rw [← ha]; simp)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts

end SpanInComapMap

section HomogeneousPrincipalChart

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure HomogeneousPrincipalChart {j : ℕ} (F : TorusVarietyWithBoundary k K j) (A₀ : Subalgebra k K) (g : K) : Prop where
  chart : GlobalPresentations.IsAffineChart A₀
  inv : F.G.IsGradedSubalgebra A₀
  sub : spec A₀ ⊆ F.X
  mem : g ∈ A₀
  ne : g ≠ 0
  hom : IsHomogeneous F.G g
  gen : ∀ R ∈ spec A₀, F.π R = spanIn R {g}

theorem isHomogeneous_div {j} (G : TorusGrading k K j) {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a / b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  refine ⟨l + -l', ?_⟩
  rw [div_eq_mul_inv]
  exact G.mul _ _ _ _ hl (G.inv _ _ hl')

theorem exists_homogeneousPrincipalChart_mem_spec (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) {j} (F : TorusVarietyWithBoundary k K j) (hP : BoundaryIdealPrincipal F)
    {R : Subalgebra k K} (hR : R ∈ F.X) : ∃ A₀ g, HomogeneousPrincipalChart F A₀ g ∧ R ∈ spec A₀ := by
  obtain ⟨A, hA, hAi, hRA, hAX⟩ := F.inv R hR
  obtain ⟨S, hSf, ⟨hSA, hSg⟩, hSh, hS0, hSne⟩ := hI.inv_fin F.idl F.πinv hA hAi hAX
  obtain ⟨g0, hg0⟩ := hP R hR
  have hloc : IsLocalSubalgebra R := (hB.spec_iff.1 hRA).1
  have hπR := hSg R hRA
  have hg00 : g0 ≠ 0 := ne_zero_of_spanIn_eq_spanIn_singleton (hπR.symm.trans hg0)
    (by obtain ⟨f, hf⟩ := hSne; exact ⟨f, hf, hS0 f hf⟩)
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hloc hg00 (hπR.symm.trans hg0)
  set T : Set K := (fun s => s / t) '' S with hTdef
  have hTf : T.Finite := hSf.image _
  have hAR : A ≤ R := le_of_mem_spec hB hRA
  have hTR : T ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ spanIn R {t} := hSt ▸ Submodule.subset_span hs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    show s / t ∈ R
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  have hBi : F.G.IsGradedSubalgebra (Algebra.adjoin k ((A : Set K) ∪ T)) :=
    hG.adjoin hAi (by rintro _ ⟨s, hs, rfl⟩; exact isHomogeneous_div _ (hSh s hs) (hSh t htS))
  have hBfg : (Algebra.adjoin k ((A : Set K) ∪ T)).FG := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA.1.sup (Subalgebra.fg_def.2 ⟨T, hTf, rfl⟩)
  have hBR : Algebra.adjoin k ((A : Set K) ∪ T) ≤ R :=
    Algebra.adjoin_le (Set.union_subset hAR hTR)
  obtain ⟨f, hfA, hfh, hfu, hBf⟩ := hG.spread hAi hBi hBfg hRA hBR
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hch, hsp⟩ := hB.away_chart hA hfA hf0
  refine ⟨localizationAway A f, t, ⟨hch, ?_, ?_, ?_, ht0, hSh t htS, ?_⟩, ?_⟩
  · exact hG.adjoin hAi (by rintro _ rfl; obtain ⟨l, hl⟩ := hfh; exact ⟨-l, F.G.inv _ _ hl⟩)
  · rw [hsp]
    exact fun R' hR' => hAX hR'.1
  · exact Algebra.subset_adjoin (Or.inl (hSA htS))
  · intro R' hR'
    have hR'A : R' ∈ spec A := by rw [hsp] at hR'; exact hR'.1
    rw [hSg R' hR'A]
    have hle : localizationAway A f ≤ R' := le_of_mem_spec hB hR'
    apply Set.Subset.antisymm
    · intro y hy
      refine (Submodule.span_le (p := Submodule.span R' {t})).2 ?_ hy
      intro s hs
      have hsT : s / t ∈ R' := hle (hBf (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨s / t, hsT⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ s ht0⟩
    · intro y hy
      exact Submodule.span_mono (Set.singleton_subset_iff.2 htS) hy
  · rw [hsp]
    exact ⟨hRA, hfu⟩

theorem exists_finite_homogeneousPrincipalChart_cover (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) {j} (F : TorusVarietyWithBoundary k K j) (hP : BoundaryIdealPrincipal F) :
    ∃ s : Set (Subalgebra k K × K), s.Finite ∧ s.Nonempty ∧ (∀ p ∈ s, HomogeneousPrincipalChart F p.1 p.2) ∧
      ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1 := by
  let U : {p : Subalgebra k K × K // HomogeneousPrincipalChart F p.1 p.2} → BirationalSpace k K := fun p => spec p.1.1
  have hU : ∀ p, IsOpenIn (U p) F.X :=
    fun p => ⟨p.2.sub, fun R hR => ⟨p.1.1, p.2.chart, hR, subset_rfl⟩⟩
  obtain ⟨s, hsf, hs⟩ := hV.subcover U F.var hU
  have hcov : ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1.1 := by
    intro R hR
    obtain ⟨A₀, g, hgp, hRA⟩ := exists_homogeneousPrincipalChart_mem_spec hB hI hG F hP hR
    have : R ∈ ⋃ p, U p := Set.mem_iUnion.2 ⟨⟨(A₀, g), hgp⟩, hRA⟩
    rw [hs] at this
    simp only [Set.mem_iUnion] at this
    obtain ⟨p, hp, hRp⟩ := this
    exact ⟨p, hp, hRp⟩
  refine ⟨Subtype.val '' s, hsf.image _, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, -⟩ := hcov ⊤ (hV.top F.var)
    exact ⟨p.1, p, hp, rfl⟩
  · rintro _ ⟨p, -, rfl⟩
    exact p.2
  · intro R hR
    obtain ⟨p, hp, hRp⟩ := hcov R hR
    exact ⟨p.1, ⟨p, hp, rfl⟩, hRp⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts

end HomogeneousPrincipalChart

section MonomialCubeNormalSeparated

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isAffineChart_and_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) :
    GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₀ g v N) ∧
    spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ monomialCube i F.X F.π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map i)} ∧
    ∀ {j' : ℕ} (G' : TorusGrading k K' j'), (∀ f, IsHomogeneous F.G f → IsHomogeneous G' (i f)) → (∀ a, IsHomogeneous G' (v a)) →
      G'.IsGradedSubalgebra (cubeChartOfGenerator i A₀ g v N) := by
  obtain ⟨hc, hs, hinv⟩ :=
    hCh i ι v N F.X F.π A₀ g hQ F.var F.idl hg.chart hg.sub hg.mem hg.ne hg.gen
  refine ⟨hc, hs, ?_⟩
  intro j' G' hi hv
  exact hinv F.G G' hg.inv hg.hom hi hv

theorem spec_cubeChartOfGenerator_subset (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) :
    spec (cubeChartOfGenerator i A₀ g v N) ⊆ monomialCube i F.X F.π v N := by
  rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1]
  intro _ h
  exact h.1

theorem mem_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g)
    {R' : Subalgebra k K'} (hR' : R' ∈ monomialCube i F.X F.π v N) {R : Subalgebra k K} (hR : R ∈ spec A₀)
    (hd : Dominates R' (R.map i)) : R' ∈ spec (cubeChartOfGenerator i A₀ g v N) := by
  rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1]
  exact ⟨hR', R, hR, hd⟩

theorem exists_mem_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {s : Set (Subalgebra k K × K)}
    (hs : ∀ p ∈ s, HomogeneousPrincipalChart F p.1 p.2) (hcov : ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1) {R' : Subalgebra k K'}
    (hR' : R' ∈ monomialCube i F.X F.π v N) : ∃ p ∈ s, R' ∈ spec (cubeChartOfGenerator i p.1 p.2 v N) := by
  obtain ⟨R, hR, hd, -⟩ := id hR'
  obtain ⟨p, hp, hRp⟩ := hcov R hR
  exact ⟨p, hp, mem_spec_cubeChartOfGenerator hCh hQ (hs p hp) hR' hRp hd⟩

theorem isNormalSeparatedVariety_monomialCube (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) (hCh : CubeChartsOverChart k)
    (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F) : IsNormalSeparatedVariety (monomialCube i F.X F.π v N) := by
  obtain ⟨s, hsf, hsne, hgp, hcov⟩ := exists_finite_homogeneousPrincipalChart_cover hB hI hG hV F hP
  refine ⟨⟨(fun p => cubeChartOfGenerator i p.1 p.2 v N) '' s, hsf.image _, hsne.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hR'
      obtain ⟨p, hp, h⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
      exact ⟨_, ⟨p, hp, rfl⟩, h⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp) h
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨S₁, hS₁, hdd₁, -⟩ := id h₁
    obtain ⟨S₂, hS₂, hdd₂, -⟩ := id h₂
    have e : S₁ = S₂ := F.var.2 S₁ hS₁ S₂ hS₂ (O.comap i) (mem_comap_or_inv_mem_comap i hO)
      (dominates_comap_of_dominates_of_dominates_map i hd₁ hdd₁) (dominates_comap_of_dominates_of_dominates_map i hd₂ hdd₂)
    subst e
    obtain ⟨p, hp, hRp⟩ := hcov S₁ hS₁
    have m1 := mem_spec_cubeChartOfGenerator hCh hQ (hgp p hp) h₁ hRp hdd₁
    have m2 := mem_spec_cubeChartOfGenerator hCh hQ (hgp p hp) h₂ hRp hdd₂
    have hloc : IsLocalSubalgebra O := (hB.val hO).1
    obtain ⟨R, -, huniq⟩ := hB.centre hloc ((le_of_mem_spec hB m1).trans hd₁.1)
    exact (huniq R₁ ⟨m1, hd₁⟩).trans (huniq R₂ ⟨m2, hd₂⟩).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts

end MonomialCubeNormalSeparated

section PullbackIdealGeneration

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem exists_unique_dominated_pullbackIdeal_eq (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F) {R' : Subalgebra k K'}
    (hR' : R' ∈ monomialCube i F.X F.π v N) :
    ∃ R ∈ F.X, Dominates R' (R.map i) ∧ (∀ R₁ ∈ F.X, Dominates R' (R₁.map i) → R₁ = R) ∧
      ∀ J : IdealSheaf k K, pullbackIdeal i F.X J R' = spanIn R' (i '' J R) := by
  obtain ⟨R, hR, hd, -, hu, -, -, hpull, -⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
  exact ⟨R, hR, hd, hu, hpull⟩

theorem isGeneratedOn_pullbackIdeal (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F)
    {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) {J : IdealSheaf k K} {S : Set K} (hJ : IsGeneratedOn A₀ J S) :
    IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullbackIdeal i F.X J) (i '' S) := by
  refine ⟨?_, fun R'' hR'' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact le_normalization _
      (Algebra.subset_adjoin (Or.inl (Or.inl ((Subalgebra.mem_map).2 ⟨s, hJ.1 hs, rfl⟩))))
  · have hmc := spec_cubeChartOfGenerator_subset hCh hQ hg hR''
    rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1] at hR''
    obtain ⟨-, R, hRA, hd⟩ := hR''
    obtain ⟨R1, hR1, hd1, hu, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hmc
    have e : R = R1 := hu R (hg.sub hRA) hd
    subst e
    rw [hpull, hJ.2 R hRA, spanIn_image_spanIn i hd.1]

theorem idealSheaf_apply_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ : IsCoherentIdeal X π) {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts

end PullbackIdealGeneration

section CubeFrame

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePullbackIdeals_of_cubeChartsOverChart (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) :
    CubePullbackIdeals k := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP
  obtain ⟨s, -, -, hgp, hcov⟩ := exists_finite_homogeneousPrincipalChart_cover hB hI hG hV F hP
  refine ⟨isNormalSeparatedVariety_monomialCube hB hI hG hV hCh hQ hP, fun J hJ => ⟨?_, ?_, fun G' hi hv => ⟨?_, fun hJi => ?_⟩⟩⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
    obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hJ p.1 (hgp p hp).chart (hgp p hp).sub
    exact ⟨_, i '' S, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1, hRp, isGeneratedOn_pullbackIdeal hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩,
      ⟨i f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩⟩
  · intro π₀ hcos R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    rw [hpull, hpull]
    exact spanIn_subset_radicalIn (by rintro _ ⟨f, hf, rfl⟩; exact apply_mem_radicalIn_spanIn_image i hd.1 (hcos R hR hf))
  · intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
    exact ⟨_, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).2.2 G' hi hv, hRp,
      spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp)⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
    obtain ⟨S, hSA, hSh, hS⟩ := hJi p.1 (hgp p hp).chart (hgp p hp).inv (hgp p hp).sub
    exact ⟨_, i '' S, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).2.2 G' hi hv, hRp,
      isGeneratedOn_pullbackIdeal hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩, by rintro _ ⟨f, hf, rfl⟩; exact hi f (hSh f hf)⟩

theorem cubeFrameExists_of_cubeChartsOverChart (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hGood : CubePointGoodOfGood k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k)
    (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) : CubeFrameExists k := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP j' G' hi hv
  obtain ⟨hvar, hJ⟩ := cubePullbackIdeals_of_cubeChartsOverChart k hCen hCh hB hV hI hG i ι v N F hQ hP
  obtain ⟨hidl, -, hinv⟩ := hJ F.π F.idl
  obtain ⟨hsp, hπinv⟩ := hinv G' hi hv
  refine ⟨TorusVarietyWithBoundary.mk (monomialCube i F.X F.π v N) G' (pullbackIdeal i F.X F.π) hvar hsp hidl (hπinv F.πinv) ?_, rfl, rfl, rfl, ?_⟩
  · intro R' hR' h1
    obtain ⟨R, hR, hd, hsp', -, -, -, hpullf, hqg, hone⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
    obtain ⟨h1R, -⟩ := hone h1
    obtain ⟨g, hg⟩ := hP R hR
    have hgood := F.reg R hR h1R
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hg] at h1R
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {(0 : K)} from h1R)
      simp at ha
    have hgR : g ∈ R := idealSheaf_apply_subset hB hV F.var F.idl hR (by rw [hg]; exact Submodule.subset_span rfl)
    obtain ⟨hqe, -⟩ := hqg g hg
    have hR'q : R' ∈ spec (cubeChartOfGenerator i R g v N) := hqe ▸ hsp'
    have hπ' : pullbackIdeal i F.X F.π R' = spanIn R' {i g} := by rw [hpullf, hg, spanIn_image_spanIn_singleton i hd.1]
    have hpt : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt F.var hR
      exact ⟨A, hA, hRA⟩
    exact hGood i ι v N R F.π g (pullbackIdeal i F.X F.π) hQ hpt hgR hg0 hg hgood R' hR'q hd hπ'
  · intro R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    obtain ⟨g, hg⟩ := hP R hR
    exact ⟨i g, by show pullbackIdeal i F.X F.π R' = _; rw [hpull, hg, spanIn_image_spanIn_singleton i hd.1]⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeFrame
