module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ToricWallGoodness
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

section PullbackIdealDomination

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall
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

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra R') : BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 h1)
  · right
    rw [isUnitIn_comap_iff, map_sub, map_one]
    exact h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonUnitsIn R' :=
    h.2 ⟨(apply_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map (hV : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R R₁ : Subalgebra k K} (hR : R ∈ X)
    (hR₁ : R₁ ∈ X) {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (h : Dominates R' (R.map i))
    (h₁ : Dominates R' (R₁.map i)) : R₁ = R :=
  hV.dom_eq hX hR₁ hR (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h)

theorem pullbackIdeal_eq_spanIn_image (hV : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (h : Dominates R' (R.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J R' = spanIn R' (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₀, h0, hd, f, hf, rfl⟩
    obtain rfl := eq_of_dominates_map hV i hX hR h0 hl h hd
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : BirationalSubalgebras.IsLocalSubalgebra R :=
  ((hB.spec_iff).1 h).1

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn S (spanIn R T) = spanIn S T := by
  unfold spanIn
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span S T)
      (fun s hs => Submodule.subset_span hs)
      (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ hx' => ?_) hx
    have : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx'
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_spanIn_singleton (R : Subalgebra k K) (g : K) : g ∈ spanIn R {g} :=
  Submodule.subset_span rfl

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {x : Subalgebra k K} {R : Subalgebra k K'} (h : x.map i ≤ R) (g : K) :
    spanIn R (i '' spanIn x {g}) = spanIn R {i g} := by
  unfold spanIn
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have e : i (a • g) = (⟨i a, h ((apply_mem_map_iff i x a).2 a.2)⟩ : R) • i g := by
      simp [Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.span_le.2
      (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨g, mem_spanIn_singleton x g, rfl⟩))

theorem isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : IsLogRegular π R ↔ IsLogRegular π' R := by
  unfold IsLogRegular
  rw [h]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall

end PullbackIdealDomination

section WeightHomogeneousCharts

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasWeight_inv {i : K →ₐ[k] K'} {μ : K'} {l : ℤ} {f : K'} (h : HasWeight i μ l f) : HasWeight i μ (-l) f⁻¹ := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [map_inv₀, zpow_neg, mul_inv]⟩

theorem isHomogeneous_of_hasWeight {G : TorusGrading k K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {e : ℤ} {x : K'} (h : HasWeight i μ e x) : IsHomogeneous G x := by
  refine ⟨fun _ => e, ?_⟩
  rw [← SetLike.mem_coe, hpc]
  exact h

theorem torusStable_of_component_hasWeight (hG : GradedSubalgebraProperties k) {j : ℕ} {GB : TorusGrading k K' j} {G : TorusGrading k K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (hComponentHasWeight : ∀ L (x : K'), x ∈ GB.pc L → ∃ e : ℤ, HasWeight i μ e x)
    {A : Subalgebra k K'} (hA : GB.IsGradedSubalgebra A) : G.IsGradedSubalgebra A := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA hx
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨e, he⟩ := hComponentHasWeight l (c l) (hc l).1
  have h1 : c l ∈ G.pc (fun _ => e) := by
    rw [← SetLike.mem_coe, hpc]
    exact he
  exact Submodule.mem_iSup_of_mem (fun _ => e) ⟨h1, (hc l).2⟩

theorem isWeightInvariant_of_isGradedSubalgebra {G : TorusGrading k K' 1} {i : K →ₐ[k] K'} {μ : K'}
    (hpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {A : Subalgebra k K'} (hA : G.IsGradedSubalgebra A) : IsWeightInvariant i μ A := by
  intro f hf
  have h1 := hA hf
  refine (iSup_le fun l => ?_ : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤
    Submodule.span k {g | g ∈ A ∧ IsWeightHomogeneous i μ g}) h1
  rintro y ⟨hy1, hy2⟩
  refine Submodule.subset_span ⟨hy2, l 0, ?_⟩
  rw [hpc] at hy1
  exact hy1

theorem exists_isAffineChart_le_mem_of_isHomogeneous (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) {j : ℕ} (G : TorusGrading k K' j) {E₁ R' : Subalgebra k K'}
    (hE₁ : GlobalPresentations.IsAffineChart E₁) (hinv : G.IsGradedSubalgebra E₁) (hR' : R' ∈ spec E₁) {x : K'} (hx : x ∈ R') (hhx : IsHomogeneous G x) :
    ∃ E₂, GlobalPresentations.IsAffineChart E₂ ∧ G.IsGradedSubalgebra E₂ ∧ R' ∈ spec E₂ ∧ E₁ ≤ E₂ ∧ x ∈ E₂ := by
  have hx1 : x ∈ spanIn R' {1} := Submodule.mem_span_singleton.2 ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩
  have h1 : ∀ f ∈ ({1} : Set K'), IsHomogeneous G f := by
    rintro f rfl
    exact ⟨0, G.one⟩
  obtain ⟨h, hhE, hhH, hhU, hhx'⟩ := hG.denom hinv hR' h1 hhx hx1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hhx'
  have hhxE : h * x ∈ E₁ := by
    rw [← ha]
    simp [Subalgebra.smul_def]
  have h0 : h ≠ 0 := hhU.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hE₁ hhE h0
  refine ⟨localizationAway E₁ h, hc, ?_, ?_, ?_, ?_⟩
  · refine hG.adjoin (S := {h⁻¹}) hinv ?_
    rintro f rfl
    obtain ⟨l, hl⟩ := hhH
    exact ⟨-l, G.inv l h hl⟩
  · rw [hsp]
    exact ⟨hR', hhU⟩
  · intro y hy
    exact Algebra.subset_adjoin (Or.inl hy)
  · exact (hB.mem_away hhE h0).2 ⟨1, by rw [pow_one]; exact hhxE⟩

theorem exists_isAffineChart_le_forall_mem_of_isHomogeneous (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) {j : ℕ} (G : TorusGrading k K' j) {R' : Subalgebra k K'} :
    ∀ (L : List K') (E₁ : Subalgebra k K'), GlobalPresentations.IsAffineChart E₁ → G.IsGradedSubalgebra E₁ → R' ∈ spec E₁ →
      (∀ x ∈ L, x ∈ R' ∧ IsHomogeneous G x) →
      ∃ E₂, GlobalPresentations.IsAffineChart E₂ ∧ G.IsGradedSubalgebra E₂ ∧ R' ∈ spec E₂ ∧ E₁ ≤ E₂ ∧ ∀ x ∈ L, x ∈ E₂
  | [], E₁, hc, hi, hR, _ => ⟨E₁, hc, hi, hR, le_rfl, by simp⟩
  | x :: L, E₁, hc, hi, hR, hL => by
    obtain ⟨E₂, hc2, hi2, hR2, hle2, hx2⟩ :=
      exists_isAffineChart_le_mem_of_isHomogeneous hB hG G hc hi hR (hL x List.mem_cons_self).1 (hL x List.mem_cons_self).2
    obtain ⟨E₃, hc3, hi3, hRefined, hle3, hx3⟩ :=
      exists_isAffineChart_le_forall_mem_of_isHomogeneous hB hG G L E₂ hc2 hi2 hR2 (fun y hy => hL y (List.mem_cons_of_mem x hy))
    refine ⟨E₃, hc3, hi3, hRefined, hle2.trans hle3, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hle3 hx2
    · exact hx3 y hy

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall

end WeightHomogeneousCharts

section GoodLocusUnderToricMap

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem goodUnderToricMapOnWall (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hMu : WeightGradingExists k)
    (hWP : WallIdealsPrincipal k) (hWO : WallIsOpenInvariant k) (hTG : GoodUnderToricMap k) : GoodUnderToricMapOnWall k := by
  intro A B i μ N M a b Ξ hC hM ha hb hΞ R' hR' hgood R'' hR''
  have hR''0 := hR''
  obtain ⟨R₁, hR₁X, -, -, -, A₁, -, hR'A₁, hdom₁⟩ := hR'.1
  have hlocR' : BirationalSubalgebras.IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_spec hB hR'A₁
  obtain ⟨R₀, hR₀, -, -, -, A₂, -, hR''A₂, hdom₂⟩ := hR''
  rw [Set.mem_singleton_iff] at hR₀
  rw [hR₀] at hdom₂
  have hlocR'' : BirationalSubalgebras.IsLocalSubalgebra R'' := isLocalSubalgebra_of_mem_spec hB hR''A₂
  have hR₁m : R₁ ∈ monomialCube i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N) := hC.X_eq ▸ hR₁X
  obtain ⟨x, hxX, hdomx, hR₁spec⟩ := hR₁m
  have hlocR₁ : BirationalSubalgebras.IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem_spec hB hR₁spec
  obtain ⟨g, hg⟩ := A.pp x hxX
  have hopen : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt A.F.var hR⟩
  obtain ⟨hπx, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hopen A.F.idl hxX
  have hgπ : g ∈ A.F.π x := by rw [hg]; exact mem_spanIn_singleton x g
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf : f ∈ A.F.π x := by rw [hT]; exact Submodule.subset_span hfT
    rw [hg] at hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
    exact hf0 (by rw [← hc, smul_zero])
  have hπB : ∀ S : Subalgebra k B.K, BirationalSubalgebras.IsLocalSubalgebra S → Dominates S R₁ → B.boundaryIdeal S = spanIn S {i g} := by
    intro S hS hd
    show pullback B.F.X B.F.π S = _
    rw [hI.pull_at B.F.var hR₁X hS hd, hC.π_eq R₁ hR₁X, pullbackIdeal_eq_spanIn_image hV i A.F.var hxX hlocR₁ hdomx, hg,
      spanIn_image_spanIn_singleton i hdomx.1 g, spanIn_spanIn_of_le hd.1]
  have hdx'' : Dominates (R''.comap i) x :=
    dominates_comap_of_dominates_map i (dominates_trans hdom₂ (dominates_trans hdom₁ hdomx))
  have hπA : A.boundaryIdeal (R''.comap i) = spanIn (R''.comap i) {g} := by
    show pullback A.F.X A.F.π _ = _
    rw [hI.pull_at A.F.var hxX (isLocalSubalgebra_comap i hlocR'') hdx'', hg, spanIn_spanIn_of_le hdx''.1]
  have hle₁ := (le_normalization _).trans (le_of_mem_spec hB hR₁spec)
  have hμR₁ : μ ∈ R₁ := hle₁ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  have hgN : g ^ N ∈ powIdeal A.F.π N x := by
    show g ^ N ∈ ((Submodule.span x (A.F.π x)) ^ N : Submodule x A.K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hgπ) N
  have hyR₁ : i (g ^ N) / μ ∈ R₁ :=
    hle₁ (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨(), ⟨g ^ N, hgN, rfl⟩⟩)))
  have hgR₁ : i g ∈ R₁ := hdomx.1 ((apply_mem_map_iff i x g).2 (hπx hgπ))
  obtain ⟨G, hpc, hComponentHasWeight⟩ := hMu A B i μ N hC
  obtain ⟨E₁, hE₁, hinvB, hR'E₁, -⟩ := (hWO A B i μ N M a b Ξ hC hM ha hb hΞ).2 R' hR'
  have hinv₁ : G.IsGradedSubalgebra E₁ := torusStable_of_component_hasWeight hG hpc hComponentHasWeight hinvB
  obtain ⟨f₁, g₁, -, -, -, -, hu, -, -⟩ := hWP A B i μ N M a b Ξ hC hM ha hb hΞ R' hR'
  have hu' : IsUnitIn R' (μ ^ M * i (g₁ / f₁)) := by rwa [map_div₀, ← mul_div_assoc]
  have htr : Transcendental i.fieldRange μ := hC.indep.transcendental ()
  have hμ0 : μ ≠ 0 := by
    rintro rfl; exact htr isAlgebraic_zero
  have hwu : HasWeight i μ (M : ℤ) (μ ^ M * i (g₁ / f₁)) := ⟨g₁ / f₁, by rw [zpow_natCast, mul_comm]⟩
  have hwg : HasWeight i μ 0 (i g) := ⟨g, by rw [zpow_zero, mul_one]⟩
  have hwμ : HasWeight i μ 1 μ := ⟨1, by rw [map_one, one_mul, zpow_one]⟩
  have hwy : HasWeight i μ (-1) (i (g ^ N) / μ) := ⟨g ^ N, by rw [zpow_neg_one, div_eq_mul_inv]⟩
  have hR₁R' : R₁ ≤ R' := hdom₁.1
  obtain ⟨E, hE, hinvE, hR'E, -, hmem⟩ := exists_isAffineChart_le_forall_mem_of_isHomogeneous hB hG G
    [μ ^ M * i (g₁ / f₁), (μ ^ M * i (g₁ / f₁))⁻¹, i g, μ, i (g ^ N) / μ] E₁ hE₁ hinv₁ hR'E₁ (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hu'.1, isHomogeneous_of_hasWeight hpc hwu⟩
      · exact ⟨hu'.2.2, isHomogeneous_of_hasWeight hpc (hasWeight_inv hwu)⟩
      · exact ⟨hR₁R' hgR₁, isHomogeneous_of_hasWeight hpc hwg⟩
      · exact ⟨hR₁R' hμR₁, isHomogeneous_of_hasWeight hpc hwμ⟩
      · exact ⟨hR₁R' hyR₁, isHomogeneous_of_hasWeight hpc hwy⟩)
  have huE := hmem (μ ^ M * i (g₁ / f₁)) (by simp only [List.mem_cons, true_or])
  have huiE := hmem (μ ^ M * i (g₁ / f₁))⁻¹ (by simp only [List.mem_cons, true_or, or_true])
  have hgE := hmem (i g) (by simp only [List.mem_cons, true_or, or_true])
  have hμE := hmem μ (by simp only [List.mem_cons, true_or, or_true])
  have hyE := hmem (i (g ^ N) / μ) (by simp only [List.mem_cons, true_or, or_true])
  have htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have h := hC.gen
    rwa [Set.range_const] at h
  have hrad : i g ∈ radicalIn E {μ} := by
    refine ⟨hgE, N, ?_⟩
    have e : i g ^ N = (⟨i (g ^ N) / μ, hyE⟩ : E) • μ := by
      show i g ^ N = i (g ^ N) / μ * μ
      rw [map_pow, div_mul_cancel₀ _ hμ0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hTS : IsInvariantWeightedChart i μ E M (g₁ / f₁) g :=
    ⟨htr, htop, hM, hE, isWeightInvariant_of_isGradedSubalgebra hpc hinvE, ⟨huE, hu'.2.1, huiE⟩, hgE, hg0, hμE, hrad⟩
  have hgood' : IsLogRegular (principalIdeal (i g)) R' :=
    (isLogRegular_congr (π' := principalIdeal (i g)) (hπB R' hlocR' hdom₁)).1 hgood
  obtain ⟨h1, h2⟩ := hTG i μ E M (g₁ / f₁) g hTS R' hR'E hgood' R'' hR''0
  exact ⟨(isLogRegular_congr (π' := principalIdeal (i g)) (hπB R'' hlocR'' (dominates_trans hdom₂ hdom₁))).2 h1,
    (isLogRegular_congr (π' := principalIdeal g) hπA).2 h2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end GoodLocusUnderToricMap
