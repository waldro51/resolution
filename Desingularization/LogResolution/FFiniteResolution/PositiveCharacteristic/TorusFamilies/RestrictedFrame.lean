module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

@[expose] public section

section ImageGrading

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def imageGradingPiece {j : ℕ} (G : TorusGrading k K j) (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (l : Fin j → ℤ) : Submodule k K' :=
  Submodule.map ρ.toLinearMap (Submodule.comap ξ.val.toLinearMap (G.pc l))

theorem mem_imageGradingPiece {j : ℕ} {G : TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {l : Fin j → ℤ} {x : K'} :
    x ∈ imageGradingPiece G ξ ρ l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x := by
  simp [imageGradingPiece]

theorem isUnitIn_of_residueMap_ne_zero {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : ρ f ≠ 0) :
    IsUnitIn ξ (f : K) := by
  by_contra hc
  exact h ((hρ.2 f).2 hc)

theorem residueMap_ne_zero_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : IsUnitIn ξ (f : K)) :
    ρ f ≠ 0 := fun h0 => (hρ.2 f).1 h0 h

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem inv_mem_imageGradingPiece_neg {j : ℕ} {G : TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ)
    (l : Fin j → ℤ) (x : K') (hx : x ∈ imageGradingPiece G ξ ρ l) : x⁻¹ ∈ imageGradingPiece G ξ ρ (-l) := by
  rcases mem_imageGradingPiece.1 hx with ⟨f, hf, rfl⟩
  by_cases h0 : ρ f = 0
  · rw [h0, inv_zero]
    exact Submodule.zero_mem _
  have hu := isUnitIn_of_residueMap_ne_zero hρ h0
  refine mem_imageGradingPiece.2 ⟨⟨(f : K)⁻¹, hu.2.2⟩, G.inv l _ hf, ?_⟩
  have h1 : (⟨(f : K)⁻¹, hu.2.2⟩ : ξ) * f = 1 := by
    apply Subtype.ext
    simp [inv_mul_cancel₀ hu.2.1]
  have h2 : ρ ⟨(f : K)⁻¹, hu.2.2⟩ * ρ f = 1 := by rw [← map_mul, h1, map_one]
  exact eq_inv_of_mul_eq_one_left h2

theorem mul_mem_imageGradingPiece_add {j : ℕ} {G : TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (l l' : Fin j → ℤ) (x y : K')
    (hx : x ∈ imageGradingPiece G ξ ρ l) (hy : y ∈ imageGradingPiece G ξ ρ l') : x * y ∈ imageGradingPiece G ξ ρ (l + l') := by
  rcases mem_imageGradingPiece.1 hx with ⟨f, hf, rfl⟩
  rcases mem_imageGradingPiece.1 hy with ⟨g, hg, rfl⟩
  exact mem_imageGradingPiece.2 ⟨f * g, by simpa using G.mul l l' _ _ hf hg, by simp⟩

def imageGrading {j : ℕ} (G : TorusGrading k K j) (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hρ : IsResidueMap ξ ρ)
    (hind : iSupIndep (imageGradingPiece G ξ ρ))
    (hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b) : TorusGrading k K' j where
  pc := imageGradingPiece G ξ ρ
  one := mem_imageGradingPiece.2 ⟨1, G.one, by simp⟩
  mul := mul_mem_imageGradingPiece_add
  inv := inv_mem_imageGradingPiece_neg hρ
  indep := hind
  frac := hfr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end ImageGrading

section HomogeneousCommonDenominator

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_one_iff {R : Subalgebra k K} {x : K} : x ∈ spanIn R {(1 : K)} ↔ x ∈ R := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Subalgebra.smul_def]
  · intro h
    exact ⟨⟨x, h⟩, by simp [Subalgebra.smul_def]⟩

theorem mul_mem_nonUnitsIn {R : Subalgebra k K} {a x : K} (ha : a ∈ R) (hx : x ∈ nonUnitsIn R) : a * x ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem ha hx.1, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl
    exact hu.2.1 (mul_zero a)
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact hu.2.1 (zero_mul x)
    have e : x⁻¹ = a * (a * x)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [e]
    exact R.mul_mem ha hu.2.2

theorem exists_homogeneous_common_denominator (hG : GradedSubalgebraProperties k) {j : ℕ} {G : TorusGrading k K j} {O ξ : Subalgebra k K} (hO : G.IsGradedSubalgebra O)
    (hξ : ξ ∈ spec O) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ) (hc : ∀ l, (c l : K) ∈ G.pc l) :
    ∃ h ∈ O, IsHomogeneous G h ∧ IsUnitIn ξ h ∧ ∀ l ∈ s, h * (c l : K) ∈ O := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, O.one_mem, ⟨0, G.one⟩, isUnitIn_one ξ, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, hO', hH, hU, hs⟩ := ih
    obtain ⟨h', hO'', hH', hU', ha'⟩ := hG.denom (S := {(1 : K)}) (x := (c a : K)) hO hξ
      (by rintro f rfl; exact ⟨0, G.one⟩) ⟨a, hc a⟩ (mem_spanIn_one_iff.2 (c a).2)
    refine ⟨h * h', O.mul_mem hO' hO'', ?_, isUnitIn_mul hU hU', ?_⟩
    · obtain ⟨m, hm⟩ := hH
      obtain ⟨m', hm'⟩ := hH'
      exact ⟨m + m', G.mul _ _ _ _ hm hm'⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [mul_assoc]
        exact O.mul_mem hO' (mem_spanIn_one_iff.1 ha')
      · rw [mul_comm h h', mul_assoc]
        exact O.mul_mem hO'' (hs l hl)

theorem spanIn_nonUnitsIn_inter_eq (hB : SubalgebraSpecProperties k) {O ξ : Subalgebra k K} (hOξ : O ≤ ξ) (hloc : BirationalSubalgebras.IsLocalSubalgebra ξ) :
    spanIn O {f | f ∈ O ∧ f ∈ nonUnitsIn ξ} = {f | f ∈ O ∧ f ∈ nonUnitsIn ξ} := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨O.zero_mem, ξ.zero_mem, fun h => h.2.1 rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨O.add_mem hx.1 hy.1, ?_⟩
      rw [← hB.nonU_add hloc]
      exact Submodule.add_mem _ (Submodule.subset_span hx.2) (Submodule.subset_span hy.2)
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨O.mul_mem a.2 hx.1, mul_mem_nonUnitsIn (hOξ a.2) hx.2⟩
  · intro x hx
    exact Submodule.subset_span hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end HomogeneousCommonDenominator

section ResiduePieces

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueMap_eq_zero_of_sum_eq_zero (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hT : TorusPresentationProperties k) {j : ℕ} {G : TorusGrading k K j} {O ξ : Subalgebra k K}
    {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hO : G.IsGradedSubalgebra O) (hξ : ξ ∈ spec O) {p : LocalPresentation k K}
    (hp : IsTorusPresentation G p) (hkeep : Preserves p.τ (nonUnitsIn ξ)) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ)
    (hc : ∀ l, (c l : K) ∈ G.pc l) (hsum : ∑ l ∈ s, ρ (c l) = 0) : ∀ l ∈ s, ρ (c l) = 0 := by
  classical
  obtain ⟨hloc, hOξ, -⟩ := hB.spec_iff.1 hξ
  obtain ⟨h, hhO, ⟨m, hm⟩, hU, hs⟩ := exists_homogeneous_common_denominator hG hO hξ s c hc
  have hIO : {f | f ∈ O ∧ f ∈ nonUnitsIn ξ} ⊆ (O : Set K) := fun f hf => hf.1
  have hIs := spanIn_nonUnitsIn_inter_eq hB hOξ hloc
  have hKO : Preserves p.τ (O : Set K) :=
    hT.keeps hp hO ⟨le_rfl, fun x hx => ⟨x, hx, 1, O.one_mem, isUnitIn_one O, by simp⟩⟩
  have hKI : Preserves p.τ {f | f ∈ O ∧ f ∈ nonUnitsIn ξ} := fun f hf d => ⟨hKO f hf.1 d, hkeep f hf.2 d⟩
  have hhom := hT.hom_of_keeps hp hO hIO hIs hKI
  let hh : ξ := ⟨h, hOξ hhO⟩
  have hne : ρ hh ≠ 0 := residueMap_ne_zero_of_isUnitIn hρ hU
  have hcl : ∀ l', h * (c (l' - m) : K) ∈ G.pc l' := by
    intro l'
    have := G.mul _ _ _ _ hm (hc (l' - m))
    have e : m + (l' - m) = l' := by abel
    rwa [e] at this
  have hY : ∑ l' ∈ s.map (addRightEmbedding m), h * (c (l' - m) : K) ∈
      spanIn O {f | f ∈ {f | f ∈ O ∧ f ∈ nonUnitsIn ξ} ∧ IsHomogeneous G f} := by
    rw [← hhom, Finset.sum_map]
    simp only [addRightEmbedding_apply, add_sub_cancel_right]
    refine ⟨sum_mem fun l hl => hs l hl, ?_⟩
    have e : (↑(hh * ∑ l ∈ s, c l) : K) = ∑ l ∈ s, h * (c l : K) := by
      simp [hh, Finset.mul_sum]
    rw [← e]
    refine ⟨(hh * ∑ l ∈ s, c l).2, (hρ.2 _).1 ?_⟩
    rw [map_mul, map_sum, hsum, mul_zero]
  have hcomp := hG.comp (S := {f | f ∈ {f | f ∈ O ∧ f ∈ nonUnitsIn ξ} ∧ IsHomogeneous G f})
    (s.map (addRightEmbedding m)) (fun l' => h * (c (l' - m) : K)) hO
    (fun f hf => hf.2) hcl hY
  intro l hl
  have := hcomp (l + m) (Finset.mem_map_of_mem _ hl)
  rw [← hhom] at this
  simp only [add_sub_cancel_right] at this
  have e : (↑(hh * c l) : K) = h * (c l : K) := rfl
  have h0 : ρ (hh * c l) = 0 := (hρ.2 _).2 (by rw [e]; exact this.2.2)
  rw [map_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left hne

theorem iSupIndep_imageGradingPiece_of_sum_eq_zero {j : ℕ} {G : TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hkey : ∀ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ), (∀ l, (c l : K) ∈ G.pc l) →
      ∑ l ∈ s, ρ (c l) = 0 → ∀ l ∈ s, ρ (c l) = 0) :
    iSupIndep (imageGradingPiece G ξ ρ) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hc : ∀ l, ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = (v l : K') := fun l => mem_imageGradingPiece.1 (v l).2
  choose c hc1 hc2 using hc
  have hsum : ∑ l ∈ v.support, ρ (c l) = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hv
    simpa [DFinsupp.sum, hc2] using hv
  ext l
  by_cases hl : l ∈ v.support
  · have := hkey _ c hc1 hsum l hl
    rw [hc2] at this; simp [this]
  · simpa using hl

theorem residueMap_mem_iSup_residuePiece_inf_residueImage (hG : GradedSubalgebraProperties k) {j : ℕ} {G : TorusGrading k K j} {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hO : G.IsGradedSubalgebra O) (hOξ : O ≤ ξ) (f : ξ) (hf : (f : K) ∈ O) :
    ρ f ∈ ⨆ l, imageGradingPiece G ξ ρ l ⊓ Subalgebra.toSubmodule (residueImage ρ O) := by
  obtain ⟨s, c, hc, he⟩ := hG.decomp hO hf
  have hf' : f = ∑ l ∈ s, (⟨c l, hOξ (hc l).2⟩ : ξ) := by apply Subtype.ext; simp [he]
  rw [hf', map_sum]
  refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l ⟨mem_imageGradingPiece.2 ⟨_, (hc l).1, rfl⟩, ?_⟩
  exact Subalgebra.mem_map.2 ⟨⟨c l, hOξ (hc l).2⟩, (hc l).2, rfl⟩

theorem exists_eq_div_of_mem_iSup_residuePiece (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) {j : ℕ} {G : TorusGrading k K j} {O ξ : Subalgebra k K}
    {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hO : G.IsGradedSubalgebra O) (hξ : ξ ∈ spec O) (x : K') :
    ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b := by
  obtain ⟨-, hOξ, hfr⟩ := hB.spec_iff.1 hξ
  obtain ⟨g, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hfr g g.2
  have mono : ∀ y, y ∈ ⨆ l, imageGradingPiece G ξ ρ l ⊓ Subalgebra.toSubmodule (residueImage ρ O) → y ∈ ⨆ l, imageGradingPiece G ξ ρ l :=
    fun y hy => SetLike.le_def.1 (iSup_mono fun l => (inf_le_left : imageGradingPiece G ξ ρ l ⊓ Subalgebra.toSubmodule (residueImage ρ O) ≤ imageGradingPiece G ξ ρ l)) hy
  have hb0 : ρ ⟨b, hOξ hb⟩ ≠ 0 := residueMap_ne_zero_of_isUnitIn hρ hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, mono _ (residueMap_mem_iSup_residuePiece_inf_residueImage hG hO hOξ _ ha), ρ ⟨b, hOξ hb⟩, mono _ (residueMap_mem_iSup_residuePiece_inf_residueImage hG hO hOξ _ hb),
    hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1; apply Subtype.ext; simp [he, div_mul_cancel₀ _ hbu.2.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end ResiduePieces

section ResidueImage

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueImage_fg {ξ O : Subalgebra k K} (ρ : ξ →ₐ[k] K') (hOξ : O ≤ ξ) (hO : O.FG) : (residueImage ρ O).FG := by
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ ξ.val Subtype.val_injective
  rw [Subalgebra.map_comap_eq_self (by rw [Subalgebra.range_val]; exact hOξ)]
  exact hO

theorem isFractionSubalgebra_residueImage (hB : SubalgebraSpecProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hξ : ξ ∈ spec O) :
    IsFractionSubalgebra (residueImage ρ O) := by
  obtain ⟨-, hOξ, hfr⟩ := hB.spec_iff.1 hξ
  intro x
  obtain ⟨g, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hfr g g.2
  have hb0 : ρ ⟨b, hOξ hb⟩ ≠ 0 := residueMap_ne_zero_of_isUnitIn hρ hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, Subalgebra.mem_map.2 ⟨_, ha, rfl⟩, ρ ⟨b, hOξ hb⟩, Subalgebra.mem_map.2 ⟨_, hb, rfl⟩,
    hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1; apply Subtype.ext; simp [he, div_mul_cancel₀ _ hbu.2.1]

theorem exists_mem_residueImageSet_ne_zero (hB : SubalgebraSpecProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hξ : ξ ∈ spec O)
    {J : IdealSheaf k K} {S : Set K} (hS : IsGeneratedOn O J S) (h1 : (1 : K) ∈ J ξ) : ∃ f ∈ residueImageSet ρ S, f ≠ 0 := by
  obtain ⟨hloc, hOξ, -⟩ := hB.spec_iff.1 hξ
  by_contra hc
  push Not at hc
  have hsub : S ⊆ nonUnitsIn ξ := fun s hs =>
    ⟨hOξ (hS.1 hs), fun hu => residueMap_ne_zero_of_isUnitIn hρ (f := ⟨s, hOξ (hS.1 hs)⟩) hu (hc _ ⟨_, hs, rfl⟩)⟩
  have : (1 : K) ∈ nonUnitsIn ξ := by
    rw [← hB.nonU_add hloc]
    rw [hS.2 ξ hξ] at h1
    exact Submodule.span_mono hsub h1
  exact this.2 (isUnitIn_one ξ)

theorem isHomogeneous_of_mem_residueImageSet {j : ℕ} {G : TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {hρ : IsResidueMap ξ ρ}
    {hind : iSupIndep (imageGradingPiece G ξ ρ)}
    {hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b}
    {S : Set K} (hS : ∀ f ∈ S, IsHomogeneous G f) : ∀ z ∈ residueImageSet ρ S, IsHomogeneous (imageGrading G ξ ρ hρ hind hfr) z := by
  rintro z ⟨f, hf, rfl⟩
  obtain ⟨l, hl⟩ := hS _ hf
  exact ⟨l, mem_imageGradingPiece.2 ⟨f, hl, rfl⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end ResidueImage

section RestrictIdealChart

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem isOpenIn_self (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hX : IsNormalSeparatedVariety W) :
    IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem radicalIn_eq_of_one_mem {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {S T : Set K} (hS : (1 : K) ∈ S)
    (hT : (1 : K) ∈ T) : radicalIn R S = radicalIn R T := by
  have key : ∀ U : Set K, (1 : K) ∈ U → ∀ f, f ∈ radicalIn R U ↔ f ∈ R := by
    intro U hU f
    refine ⟨fun h => h.1, fun h => ⟨h, 1, ?_⟩⟩
    have hm : (⟨f, h⟩ : R) • (1 : K) ∈ Submodule.span R U :=
      Submodule.smul_mem _ _ (Submodule.subset_span hU)
    simpa [spanIn, Subalgebra.smul_def] using hm
  ext f
  rw [key S hS, key T hT]

def logCoordOfRadEq {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {π₁ π₂ : Set K} (C : LogCoordinates R π₁)
    (h : radicalIn R π₂ = radicalIn R π₁) : LogCoordinates R π₂ :=
  { C with bdry := by obtain ⟨a₀, ha, hb, hr⟩ := C.bdry; exact ⟨a₀, ha, hb, h.trans hr⟩ }

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isAffineChart_isGeneratedOn_restrictIdeal (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hNI : NormalizationInvariant k) (hRB : ClosureNormalizationProperties k)
    (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStable φ) (h1 : (1 : A.K) ∈ φ ξ) {hind : iSupIndep (imageGradingPiece A.F.G ξ ρ)}
    {hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, b ≠ 0 ∧ x = a / b}
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) :
    ∃ A' S', GlobalPresentations.IsAffineChart A' ∧ (imageGrading A.F.G ξ ρ hρ hind hfr).IsGradedSubalgebra A' ∧ R' ∈ spec A' ∧ spec A' ⊆ restrictSpace A.space ρ ∧
      IsGeneratedOn A' (restrictIdeal A.space ρ φ) S' ∧ (∀ f ∈ S', IsHomogeneous (imageGrading A.F.G ξ ρ hρ hind hfr) f) ∧ ∃ f ∈ S', f ≠ 0 := by
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hOi, hRO, hOX⟩ := A.F.inv R hRX
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hOξ : O ≤ ξ := hOR.trans hRξ
  obtain ⟨-, -, -, hch, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  obtain ⟨hξO, hNc, hspec, hgen⟩ := hch O hOc hOX hOξ
  obtain ⟨S, -, hSg, hSh, -, -⟩ := hI.inv_fin hφ.1.1 hφ.1.2.1 hOc hOi hOX
  refine ⟨_, residueImageSet ρ S, hNc, ?_, (hspec R').2 ⟨hR', R, hRO, hBel⟩, fun R'' h => ((hspec R'').1 h).1,
    hgen φ S hSg, isHomogeneous_of_mem_residueImageSet hSh, exists_mem_residueImageSet_ne_zero hB hρ hξO hSg h1⟩
  apply hNI
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hz
    exact residueMap_mem_iSup_residuePiece_inf_residueImage hG hOi hOξ f hf
  · exact residueImage_fg ρ hOξ hOc.1
  · exact isFractionSubalgebra_residueImage hB hρ hξO

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end RestrictIdealChart

section RestrictIdealPrincipal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isPrincipalAt_restrictIdeal (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k)
    (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStable φ) (hφP : ∀ R ∈ A.space, IsPrincipalAt φ R) (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) :
    IsPrincipalAt (restrictIdeal A.space ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  unfold IsPrincipalAt
  rw [hform φ R' R hloc hBel]
  obtain ⟨g, hg⟩ := hφP R hBel.1
  have hgφ : g ∈ φ R := by rw [hg]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := (hI.at_pt (isOpenIn_self hV A.F.var) hφ.1.1 hBel.1).1 hgφ
  have hgξ : g ∈ ξ := hBel.2.1 hgR
  refine ⟨ρ ⟨g, hgξ⟩, ?_⟩
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨f, hf, rfl⟩
    rw [hg] at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
    have haξ : (a : A.K) ∈ ξ := hBel.2.1 a.2
    have e : f = ⟨a, haξ⟩ * ⟨g, hgξ⟩ := by
      apply Subtype.ext; rw [← ha]; simp [Subalgebra.smul_def]
    have hmem : ρ ⟨a, haξ⟩ ∈ R' := hBel.2.2.1 (Subalgebra.mem_map.2 ⟨⟨a, haξ⟩, a.2, rfl⟩)
    rw [e, map_mul]
    have := Submodule.smul_mem (Submodule.span R' {ρ ⟨g, hgξ⟩}) (⟨_, hmem⟩ : R')
      (Submodule.subset_span (Set.mem_singleton _))
    simpa [Subalgebra.smul_def] using this
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨⟨g, hgξ⟩, hgφ, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end RestrictIdealPrincipal

section RestrictIdealLogRegular

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] [Desingularization.LogResolution.FFiniteCharPos k]

theorem one_mem_of_one_mem_restrictIdeal (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k)
    (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStable φ) (R' : Subalgebra k K') (R : Subalgebra k A.K) (hBel : LiesOverInClosure A.space ρ R' R)
    (hloc : BirationalSubalgebras.IsLocalSubalgebra R') (h1' : (1 : K') ∈ restrictIdeal A.space ρ φ R') : (1 : A.K) ∈ φ R := by
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  rw [hform φ R' R hloc hBel] at h1'
  obtain ⟨hRX, hRξ, hdom⟩ := hBel
  by_contra hn
  have hat := hI.at_pt (isOpenIn_self hV A.F.var) hφ.1.1 hRX
  obtain ⟨O, -, hRO, -⟩ := hV.pt A.F.var hRX
  have hRloc : BirationalSubalgebras.IsLocalSubalgebra R := (hB.spec_iff.1 hRO).1
  have hsubNonU : φ R ⊆ nonUnitsIn R := by
    intro f hf
    refine ⟨hat.1 hf, fun hu => hn ?_⟩
    have := Submodule.smul_mem (Submodule.span R (φ R)) (⟨f⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hf)
    rw [← hat.2.1]
    simpa [spanIn, Subalgebra.smul_def, inv_mul_cancel₀ hu.2.1] using this
  have himg : residueImageSet ρ (φ R) ⊆ nonUnitsIn R' := by
    rintro z ⟨f, hf, rfl⟩
    apply hdom.2
    refine ⟨Subalgebra.mem_map.2 ⟨f, hat.1 hf, rfl⟩, fun hu => ?_⟩
    obtain ⟨hh, hhR, hhe⟩ := Subalgebra.mem_map.1 hu.2.2
    have hhR' : (hh : A.K) ∈ R := hhR
    have h1 : ρ (f * hh - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      change ρ f * ρ hh - 1 = 0
      rw [hhe, mul_inv_cancel₀ hu.2.1, sub_self]
    have hnu : ¬ IsUnitIn ξ ((f * hh - 1 : ξ) : A.K) := (hρ.2 _).1 h1
    have hmemR : ((f * hh - 1 : ξ) : A.K) ∈ R := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
      exact R.sub_mem (R.mul_mem (hat.1 hf) hhR') R.one_mem
    have hnR : ((f * hh - 1 : ξ) : A.K) ∈ nonUnitsIn R :=
      ⟨hmemR, fun hu' => hnu ⟨(f * hh - 1).2, hu'.2.1, hRξ hu'.2.2⟩⟩
    have hfh : (f : A.K) * hh ∈ nonUnitsIn R := by rw [mul_comm]; exact mul_mem_nonUnitsIn hhR' (hsubNonU hf)
    have : (1 : A.K) ∈ nonUnitsIn R := by
      rw [← hB.nonU_add hRloc]
      have e : (1 : A.K) = (f : A.K) * hh - ((f * hh - 1 : ξ) : A.K) := by simp
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span hfh) (Submodule.subset_span hnR)
    exact this.2 (isUnitIn_one R)
  have : (1 : K') ∈ nonUnitsIn R' := by
    rw [← hB.nonU_add hloc]; exact Submodule.span_mono himg h1'
  exact this.2 (isUnitIn_one R')

theorem isLogRegular_restrictIdeal (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k) (hCB : TransverseCutProperties k)
    (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : IdealSheaf k A.K} {r c : ℕ} (hξX : ξ ∈ A.space)
    (hρ : IsResidueMap ξ ρ) (hφ : A.IsStable φ)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c)
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) (h1' : (1 : K') ∈ restrictIdeal A.space ρ φ R') :
    IsLogRegular (restrictIdeal A.space ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  have h1R := one_mem_of_one_mem_restrictIdeal hB hI hV hRB A hξX hρ hφ R' R hBel hloc h1'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hRO, -⟩ := hV.pt A.F.var hRX
  have hess : IsEssentiallyFiniteType R := ⟨O, hOc.1, hOc.2.1, hRO⟩
  have hξR : ξ ∈ spec R := (hV.gen A.F.var hRX).2 ⟨hξX, hRξ⟩
  obtain ⟨-, -, hnorm, ⟨C, -⟩, -⟩ := hCB A.F.π ξ R ρ r c hess hξR hρ (hcut R hRX hRξ h1R)
  obtain ⟨-, -, hpts, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  have he : R' = residueImage ρ R := ((hpts R hRX hRξ).2.2.2.1 hnorm R').1 ⟨hR', hBel⟩
  subst he
  exact ⟨logCoordOfRadEq C (radicalIn_eq_of_one_mem h1' rfl)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

end RestrictIdealLogRegular

section RestrictedFrame

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsRestrictedFrame_of_properties (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k)
    (hNI : BirationalSubalgebras.NormalizationInvariant k) (hT : TorusPresentationProperties k) (hRB : GaussPointCharts.ClosureNormalizationProperties k) (hCB : GaussPointCharts.TransverseCutProperties k) : ExistsRestrictedFrame k := by
  intro A ξ K' _ _ ρ φ r c hξX hρ hSSt hφ h1 hcut
  obtain ⟨O, -, hOi, hξO, -⟩ := A.F.inv ξ hξX
  have hkeep : Preserves A.c.tor.τ (nonUnitsIn ξ) := by
    have h0 := hSSt ξ hξX A.c.tor (Or.inl rfl)
    have e : closureIdeal ξ ξ = nonUnitsIn ξ := by
      ext f
      exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
    rwa [e] at h0
  have hind := iSupIndep_imageGradingPiece_of_sum_eq_zero (residueMap_eq_zero_of_sum_eq_zero hB hG hT hρ hOi hξO A.c.isTor hkeep)
  have hfr := exists_eq_div_of_mem_iSup_residuePiece hB hG hρ hOi hξO
  refine ⟨{ X := restrictSpace A.space ρ, G := imageGrading A.F.G ξ ρ hρ hind hfr, π := restrictIdeal A.space ρ φ,
            var := (hRB A.space ξ ρ A.F.var hξX hρ).1, inv := ?_, idl := ?_, πinv := ?_, reg := ?_ },
    ?_, rfl, rfl, fun l x => mem_imageGradingPiece⟩
  · intro R' hR'
    obtain ⟨A', S', hc, hi, hs, hsub, -⟩ :=
      exists_isAffineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', hc, hi, hs, hsub⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨A', S', hc, -, hs, -, hg, -, hne⟩ :=
      exists_isAffineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hs, hg, hne⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨A', S', hc, hi, hs, -, hg, hh, -⟩ :=
      exists_isAffineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hi, hs, hg, hh⟩
  · intro R' hR' h1'
    exact isLogRegular_restrictIdeal hB hI hV hRB hCB A hξX hρ hφ.1 hcut R' hR' h1'
  · intro R' hR'
    exact isPrincipalAt_restrictIdeal hB hI hV hRB A hξX hρ hφ.1 hφ.2 R' hR'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end RestrictedFrame
