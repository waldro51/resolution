module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyCharts

@[expose] public section

section FiniteAffineCover

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_finite_subcover_of_isOpenIn (hb : SubalgebraSpecProperties k) {W : BirationalSpace k K} {ι : Type u} (U : ι → BirationalSpace k K) (hW : IsNormalSeparatedVariety W)
    (hU : ∀ i, IsOpenIn (U i) W) : ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i := by
  obtain ⟨⟨sA, hsA, -, hcs, hWeq⟩, -⟩ := hW
  have key : ∀ A ∈ sA, ∃ t : Set ι, t.Finite ∧ ∀ R ∈ spec A, ∀ i, R ∈ U i → ∃ i' ∈ t, R ∈ U i' := by
    intro A hA
    obtain ⟨T', hT'T, hT'f, hT'⟩ := hb.qc (hcs A hA)
      (T := {f | f ∈ A ∧ f ≠ 0 ∧ ∃ i, spec (localizationAway A f) ⊆ U i}) (fun f hf => hf.1)
    have hch : ∀ f ∈ T', ∃ i, spec (localizationAway A f) ⊆ U i := fun f hf => (hT'T hf).2.2
    choose c hc using hch
    have := hT'f.to_subtype
    refine ⟨Set.range (fun x : T' => c x.1 x.2), Set.finite_range _, ?_⟩
    intro R hR i hRi
    obtain ⟨f, hf, hfR, hfU⟩ := exists_isUnitIn_spec_localizationAway_subset hb (hU i) hRi (hcs A hA) hR
    obtain ⟨f', hf', hf'R⟩ := hT' R hR ⟨f, ⟨hf, hfR.2.1, i, hfU⟩, hfR⟩
    refine ⟨c f' hf', ⟨⟨f', hf'⟩, rfl⟩, hc f' hf' ?_⟩
    rw [(hb.away_chart (hcs A hA) (hT'T hf').1 (hT'T hf').2.1).2]
    exact ⟨hR, hf'R⟩
  choose! t ht using key
  refine ⟨⋃ A ∈ sA, t A, hsA.biUnion fun A hA => (ht A hA).1, ?_⟩
  apply Set.Subset.antisymm
  · intro R hR
    obtain ⟨i, hRi⟩ := Set.mem_iUnion.mp hR
    have hRW := (hU i).1 hRi
    rw [hWeq] at hRW
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hRW
    obtain ⟨i', hi', hRi'⟩ := (ht A hA).2 R hRA i hRi
    exact Set.mem_iUnion₂.mpr ⟨i', Set.mem_biUnion hA hi', hRi'⟩
  · exact Set.iUnion₂_subset fun i _ => Set.subset_iUnion U i

theorem exists_finite_affine_cover (hb : SubalgebraSpecProperties k) {W V : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (P : Subalgebra k K → Prop) (hP : ∀ R ∈ V, ∃ A, IsAffineChart A ∧ P A ∧ R ∈ spec A ∧ spec A ⊆ V) :
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, IsAffineChart A ∧ P A) ∧ V = ⋃ A ∈ s, spec A := by
  classical
  let U : Subalgebra k K → BirationalSpace k K := fun A => if IsAffineChart A ∧ P A ∧ spec A ⊆ V then spec A else ∅
  have hU : ∀ A, IsOpenIn (U A) W := by
    intro A
    by_cases h : IsAffineChart A ∧ P A ∧ spec A ⊆ V
    · simp only [U, if_pos h]
      exact ⟨h.2.2.trans hVW, fun R hR => ⟨A, h.1, hR, le_rfl⟩⟩
    · simp only [U, if_neg h]
      exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨s, hs, heq⟩ := exists_finite_subcover_of_isOpenIn hb U hW hU
  refine ⟨{A ∈ s | IsAffineChart A ∧ P A ∧ spec A ⊆ V}, hs.subset (Set.sep_subset _ _),
    fun A hA => ⟨hA.2.1, hA.2.2.1⟩, ?_⟩
  apply Set.Subset.antisymm
  · intro R hR
    obtain ⟨A, hA, hPA, hRA, hAV⟩ := hP R hR
    have h3 : IsAffineChart A ∧ P A ∧ spec A ⊆ V := ⟨hA, hPA, hAV⟩
    have : R ∈ ⋃ A, U A := Set.mem_iUnion.mpr ⟨A, by simp only [U, if_pos h3]; exact hRA⟩
    rw [heq] at this
    obtain ⟨B, hBs, hRB⟩ := Set.mem_iUnion₂.mp this
    by_cases h : IsAffineChart B ∧ P B ∧ spec B ⊆ V
    · simp only [U, if_pos h] at hRB
      exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBs, h⟩, hRB⟩
    · simp only [U, if_neg h] at hRB
      exact absurd hRB (Set.notMem_empty R)
  · exact Set.iUnion₂_subset fun A hA => hA.2.2.2

theorem openSubsetIsVariety (hb : SubalgebraSpecProperties k) : OpenSubsetIsVariety k := by
  intro K _ _ V W hW hV hne
  obtain ⟨s, hs, hsc, heq⟩ := exists_finite_affine_cover hb hW hV.1 (fun _ => True)
    (fun R hR => let ⟨A, h1, h2, h3⟩ := hV.2 R hR; ⟨A, h1, trivial, h2, h3⟩)
  refine ⟨⟨s, hs, ?_, fun A hA => (hsc A hA).1, heq⟩,
    fun R hR R' hR' => hW.2 R (hV.1 hR) R' (hV.1 hR')⟩
  obtain ⟨R, hR⟩ := hne
  rw [heq] at hR
  obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hA⟩

theorem exists_finite_graded_affine_cover (hb : SubalgebraSpecProperties k) {j : ℕ} {G : TorusGrading k K j} {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    (hG : G.IsCoveredByGradedCharts W) : ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, IsAffineChart A ∧ G.IsGradedSubalgebra A) ∧
      W = ⋃ A ∈ s, spec A :=
  exists_finite_affine_cover hb hW le_rfl G.IsGradedSubalgebra hG

theorem exists_le_localizationAway (hb : SubalgebraSpecProperties k) {A B R : Subalgebra k K} (hRA : R ∈ spec A) (hBf : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ B ≤ localizationAway A f := by
  obtain ⟨t, rfl⟩ := hBf
  obtain ⟨f, hf, hfR, htf⟩ := hb.spread hRA t.finite_toSet
    (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hfR, Algebra.adjoin_le htf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties

end FiniteAffineCover

section DominationOpenSets

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_and_torusInvariant_setOf_le_of_fg (hb : SubalgebraSpecProperties k) (hg : GradedSubalgebraProperties k) {W : BirationalSpace k K} {A : Subalgebra k K} (hW : IsNormalSeparatedVariety W)
    (hA : A.FG) : IsOpenIn {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsGradedSubalgebra A →
      G.IsCoveredByGradedCharts {R ∈ W | A ≤ R} := by
  refine ⟨⟨Set.sep_subset _ _, ?_⟩, ?_⟩
  · rintro R ⟨hRW, hAR⟩
    obtain ⟨B, hBc, hRB, hBW⟩ := exists_isAffineChart_mem_spec hW hRW
    obtain ⟨f, hf, hfR, hAf⟩ := exists_le_localizationAway hb hRB hA hAR
    have hc := hb.away_chart hBc hf hfR.2.1
    refine ⟨localizationAway B f, hc.1, by rw [hc.2]; exact ⟨hRB, hfR⟩, fun S hS => ?_⟩
    have hS' := hS
    rw [hc.2] at hS'
    exact ⟨hBW hS'.1, hAf.trans (le_of_mem_spec hS)⟩
  · intro j G hGW hGA R hR
    obtain ⟨hRW, hAR⟩ := hR
    obtain ⟨B, hBc, hBLeG, hRB, hBW⟩ := hGW R hRW
    obtain ⟨f, hf, hfh, hfR, hAf⟩ := hg.spread hBLeG hGA hA hRB hAR
    have hc := hb.away_chart hBc hf hfR.2.1
    refine ⟨localizationAway B f, hc.1, isHomogeneousSubalgebra_localizationAway hg hBLeG hfh, by rw [hc.2]; exact ⟨hRB, hfR⟩, fun S hS => ?_⟩
    have hS' := hS
    rw [hc.2] at hS'
    exact ⟨hBW hS'.1, hAf.trans (le_of_mem_spec hS)⟩

theorem isOpenIn_preimage_dominates (hb : SubalgebraSpecProperties k) (hg : GradedSubalgebraProperties k) {W' V W : BirationalSpace k K} (hW' : IsNormalSeparatedVariety W')
    (hV : IsOpenIn V W) :
    IsOpenIn {R' ∈ W' | ∃ R ∈ V, Dominates R' R} W' ∧ ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W' →
      G.IsCoveredByGradedCharts V → G.IsCoveredByGradedCharts {R' ∈ W' | ∃ R ∈ V, Dominates R' R} := by
  have key : ∀ {B C : Subalgebra k K}, spec C ⊆ W' → spec B ⊆ V → B ≤ C →
      spec C ⊆ {R' ∈ W' | ∃ R ∈ V, Dominates R' R} := by
    intro B C hCW hBV hBC S hS
    have hSW := hCW hS
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hb.centre (isLocalSubalgebra_of_mem hb hW' hSW) (hBC.trans (le_of_mem_spec hS))
    exact ⟨hSW, R, hBV hR, hdom⟩
  refine ⟨⟨Set.sep_subset _ _, ?_⟩, ?_⟩
  · rintro R' ⟨hR'W, R, hRV, hdom⟩
    obtain ⟨B, hBc, hRB, hBV⟩ := hV.2 R hRV
    obtain ⟨A, hAc, hR'A, hAW⟩ := exists_isAffineChart_mem_spec hW' hR'W
    obtain ⟨f, hf, hfR, hBf⟩ := exists_le_localizationAway hb hR'A hBc.1 ((le_of_mem_spec hRB).trans hdom.1)
    have hc := hb.away_chart hAc hf hfR.2.1
    refine ⟨localizationAway A f, hc.1, by rw [hc.2]; exact ⟨hR'A, hfR⟩, key (fun S hS => ?_) hBV hBf⟩
    rw [hc.2] at hS
    exact hAW hS.1
  · intro j G hGW hGV R' hR'
    obtain ⟨hR'W, R, hRV, hdom⟩ := hR'
    obtain ⟨B, hBc, hBLeG, hRB, hBV⟩ := hGV R hRV
    obtain ⟨A, hAc, hAG, hR'A, hAW⟩ := hGW R' hR'W
    obtain ⟨f, hf, hfh, hfR, hBf⟩ := hg.spread hAG hBLeG hBc.1 hR'A ((le_of_mem_spec hRB).trans hdom.1)
    have hc := hb.away_chart hAc hf hfR.2.1
    refine ⟨localizationAway A f, hc.1, isHomogeneousSubalgebra_localizationAway hg hAG hfh, by rw [hc.2]; exact ⟨hR'A, hfR⟩,
      key (fun S hS => ?_) hBV hBf⟩
    rw [hc.2] at hS
    exact hAW hS.1

theorem wellFounded_isOpenIn (hb : SubalgebraSpecProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    WellFounded (fun V V' : {V // IsOpenIn V W} => V'.1 ⊂ V.1) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hS
  by_contra hcon
  push Not at hcon
  choose! g hgS hg using hcon
  obtain ⟨x0, hx0⟩ := hS
  let f : ℕ → {V // IsOpenIn V W} := fun n => g^[n] x0
  have hfS : ∀ n, f n ∈ S := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      simp only [f, Function.iterate_succ_apply']
      exact hgS _ ih
  have hf : ∀ n, (f n).1 ⊂ (f (n + 1)).1 := fun n => by
    simp only [f, Function.iterate_succ_apply']
    exact hg _ (hfS n)
  obtain ⟨s, hs, heq⟩ := exists_finite_subcover_of_isOpenIn hb (fun n : ULift.{u} ℕ => (f n.down).1) hW (fun n => (f n.down).2)
  have hmono : Monotone fun n => (f n).1 := monotone_nat_of_le_succ fun n => (hf n).subset
  obtain ⟨N, hN⟩ := (hs.image ULift.down).bddAbove
  apply (hf N).not_superset
  intro x hx
  have hx' : x ∈ ⋃ n : ULift.{u} ℕ, (f n.down).1 := Set.mem_iUnion.mpr ⟨⟨N + 1⟩, hx⟩
  rw [heq] at hx'
  obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx'
  exact hmono (hN ⟨n, hn, rfl⟩) hxn

theorem eq_of_forall_dominates (hb : SubalgebraSpecProperties k) {W W' : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hW' : IsNormalSeparatedVariety W')
    (h1 : ∀ R ∈ W, ∃ R' ∈ W', Dominates R R') (h2 : ∀ R ∈ W', ∃ R' ∈ W, Dominates R R') : W = W' := by
  have aux : ∀ {W W' : BirationalSpace k K}, IsNormalSeparatedVariety W → (∀ R ∈ W, ∃ R' ∈ W', Dominates R R') →
      (∀ R ∈ W', ∃ R' ∈ W, Dominates R R') → W ⊆ W' := by
    intro W W' hW h1 h2 R hR
    obtain ⟨R1, hR1, hd1⟩ := h1 R hR
    obtain ⟨R2, hR2, hd2⟩ := h2 R1 hR1
    have hL := isLocalSubalgebra_of_mem hb hW hR
    have h := eq_of_dominates_of_mem hb hW hR hR2 hL (dominates_refl R) (dominates_trans hd1 hd2)
    rw [← h] at hd2
    have : R1 = R := le_antisymm hd1.1 hd2.1
    rw [← this]; exact hR1
  exact Set.Subset.antisymm (aux hW h1 h2) (aux hW' h2 h1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties

end DominationOpenSets

section VarietyProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties
universe u
variable (k : Type u) [Field k]

theorem varietyProperties_of_subalgebraSpecProperties (hb : SubalgebraSpecProperties k) (hg : GradedSubalgebraProperties k) : VarietyProperties k where
  pt := fun hW hR => exists_isAffineChart_mem_spec hW hR
  dom_eq := fun hW hR hR' hS h1 h2 => eq_of_dominates_of_mem hb hW hR hR' hS h1 h2
  gen := fun hW hR => mem_spec_iff_mem_variety_and_le hb hW hR
  chart_mem := fun hW hA hR hAR => mem_spec_of_le_of_spec_subset hb hW hA hR hAR
  top := fun hW => top_mem_of_isNormalSeparatedVariety hb hW
  spec_var := fun hA => isNormalSeparatedVariety_spec hb hA
  basis := fun hV hR hA hRA => exists_isUnitIn_spec_localizationAway_subset hb hV hR hA hRA
  basis_inv := fun hV hR hA hGA hRA => exists_homogeneous_spec_localizationAway_subset hb hg hV hR hA hGA hRA
  inter := fun hV hV' => isOpenIn_inter_of_isOpenIn hb hV hV'
  subcover := fun U hW hU => exists_finite_subcover_of_isOpenIn hb U hW hU
  openVar := openSubsetIsVariety hb
  inv_cover := fun hW hG => exists_finite_graded_affine_cover hb hW hG
  above := fun hW hA => isOpenIn_and_torusInvariant_setOf_le_of_fg hb hg hW hA
  preim := fun hW' _ _ hV => isOpenIn_preimage_dominates hb hg hW' hV
  noeth := fun hW => wellFounded_isOpenIn hb hW
  eq_of_over := fun hW hW' h1 h2 => eq_of_forall_dominates hb hW hW' h1 h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end VarietyProperties
