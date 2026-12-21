module

public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms

@[expose] public section

namespace Desingularization.LogResolution.BirationalAlgebra.VarietyProperties
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_isAffineChart_mem_spec {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA⟩

theorem isLocalSubring_of_mem (hb : LocalizationAxioms k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubring R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_isAffineChart_mem_spec hW hR
  exact (hb.pt ⟨A, hA, hRA⟩).1

theorem eq_of_dominates (hb : LocalizationAxioms k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R R' S : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (hS : IsLocalSubring S) (h1 : Desingularization.LogRegularModels.Dominates S R) (h2 : Desingularization.LogRegularModels.Dominates S R') : R = R' := by
  obtain ⟨O, hO, hOS⟩ := hb.val_ex hS
  exact hW.2 R hR R' hR' O hO (dominates_trans hOS h1) (dominates_trans hOS h2)

theorem mem_spec_of_spec_subset_of_le (hb : LocalizationAxioms k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {A R : Subalgebra k K}
    (hA : Desingularization.LogRegularModels.spec A ⊆ W) (hR : R ∈ W) (hAR : A ≤ R) : R ∈ Desingularization.LogRegularModels.spec A := by
  have hL := isLocalSubring_of_mem hb hW hR
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hb.centre hL hAR
  have := eq_of_dominates hb hW (hA h1) hR hL h2 (dominates_refl R)
  rw [← this]; exact h1

theorem mem_spec_iff (hb : LocalizationAxioms k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R R' : Subalgebra k K} (hR : R ∈ W) :
    R' ∈ Desingularization.LogRegularModels.spec R ↔ R' ∈ W ∧ R ≤ R' := by
  obtain ⟨A, -, hRA, hAW⟩ := exists_isAffineChart_mem_spec hW hR
  constructor
  · intro h
    exact ⟨hAW (hb.trans hRA h), le_of_mem_spec h⟩
  · rintro ⟨h1, h2⟩
    have : R' ∈ Desingularization.LogRegularModels.spec A := mem_spec_of_spec_subset_of_le hb hW hAW h1 ((le_of_mem_spec hRA).trans h2)
    exact hb.mid this (le_of_mem_spec hRA) h2

theorem isNormalVariety_spec (hb : LocalizationAxioms k) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.spec A) := by
  refine ⟨⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A, by simpa using hA, by simp⟩, ?_⟩
  intro R hR R' hR' O hO h1 h2
  have hL := (hb.val (O := O) hO).1
  exact (hb.centre hL ((le_of_mem_spec hR).trans h1.1)).unique ⟨hR, h1⟩ ⟨hR', h2⟩

end Desingularization.LogResolution.BirationalAlgebra.VarietyProperties
