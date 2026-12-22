module

public import Desingularization.LogResolution.HahnFieldEmbeddings.PointClassOver
public import Desingularization.HahnEmbedding.AdditiveMoves
public import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianPresentation
public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints

@[expose] public section

section IsometricAutomorphismMoves

open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.GenericFamilyEvaluation
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {N : ℕ}

theorem isometricAut_inv_apply_apply (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    ((g⁻¹ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl

theorem isometricAut_apply_inv_apply (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (((g⁻¹ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

theorem algebraicIndependent_elim_add_add_mul {L₀ : IntermediateField k κ} (hfin : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (L₀ : Set κ))
    {a' a'' cb : Fin N → κ} (hind : AlgebraicIndependent L₀ (Sum.elim a' a''))
    (hcb : ∀ i, cb i ∈ L₀) :
    AlgebraicIndependent L₀ (Sum.elim a' fun i => a' i + a'' i + cb i * a' i * a'' i) := by
  set m := fun i => a' i + a'' i + cb i * a' i * a'' i with hm
  have hu : ∀ i, 1 + cb i * a' i ≠ 0 := fun i h0 => by
    have hc : cb i ≠ 0 := fun hc => by rw [hc, zero_mul, add_zero] at h0; exact one_ne_zero h0
    have e : a' i = algebraMap L₀ κ (-(⟨cb i, hcb i⟩ : L₀)⁻¹) := by
      change a' i = -(cb i)⁻¹
      field_simp
      linear_combination h0
    exact hind.transcendental (Sum.inl i) (by simp only [Sum.elim_inl]; rw [e]; exact isAlgebraic_algebraMap _)
  have hmem : ∀ {x : κ} (B : Set κ), x ∈ L₀ → x ∈ adjoin k ((L₀ : Set κ) ∪ B) :=
    fun B hx => subset_adjoin k _ (Or.inl hx)
  have hr : ∀ {J : Type} (f : J → κ) (j : J), f j ∈ adjoin k ((L₀ : Set κ) ∪ range f) :=
    fun f j => subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
  rw [← Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent] at hind ⊢
  refine Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_of_mem_adjoin hfin hind (fun j => ?_) (fun j => ?_)
  · rcases j with i | i
    · exact hr _ (Sum.inl i)
    · have h1 := hr (Sum.elim a' a'') (Sum.inl i)
      have h2 := hr (Sum.elim a' a'') (Sum.inr i)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      exact add_mem (add_mem h1 h2) (mul_mem (mul_mem (hmem _ (hcb i)) h1) h2)
  · rcases j with i | i
    · exact hr _ (Sum.inl i)
    · have h1 := hr (Sum.elim a' m) (Sum.inl i)
      have h2 := hr (Sum.elim a' m) (Sum.inr i)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      have e : a'' i = (m i - a' i) / (1 + cb i * a' i) := by
        rw [eq_div_iff (hu i), hm]; ring
      rw [e]
      exact div_mem (sub_mem h2 h1) (add_mem (one_mem _) (mul_mem (hmem _ (hcb i)) h1))

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding

end IsometricAutomorphismMoves

section GenericTupleTranslation

open Set

namespace Desingularization.LogResolution.AdditiveWords.GenericTupleMoves
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n) (i₀ : I) (j₀ : Fin N)

theorem range_single_subset_union (L : Set κ) (h0 : (0 : κ) ∈ L) {X : Set κ} {s : κ} (hs : s ∈ X) :
    range (Pi.single j₀ s : Fin N → κ) ⊆ L ∪ X := by
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = j₀
  · subst hj; exact Or.inr (by simpa using hs)
  · exact Or.inl (by simpa [Pi.single_apply, hj] using h0)

theorem zero_mem_defField_index (y : Y) : (0 : κ) ∈ (S.L (S.xi y) : Set κ) := zero_mem _

variable (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)

noncomputable def genericTuple (s : κ) (y : Y) : Fin N → κ :=
  (Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y (X := {s}) (Matroid.isRkFinite_of_finite _ (finite_singleton s))).choose

theorem isGenericOver_genericTuple (s : κ) (y : Y) : Desingularization.AbsorbingWords.IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ {s}) (genericTuple S hinf s y) :=
  (Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y (X := {s}) (Matroid.isRkFinite_of_finite _ (finite_singleton s))).choose_spec

noncomputable def rhoMove (s : κ) (y : Y) : Y :=
  S.mv (i₀, true) (Pi.single j₀ s + genericTuple S hinf s y) (S.mv (i₀, false) (genericTuple S hinf s y) y)

variable {S i₀ j₀}

theorem isLegal_genericTuple (s : κ) (y : Y) : S.IsLegal y (genericTuple S hinf s y) :=
  Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S (Matroid.isRkFinite_of_finite _ (finite_singleton s)) (isGenericOver_genericTuple S hinf s y)

theorem isLegal_single_add_genericTuple (s : κ) (y : Y) : S.IsLegal y (Pi.single j₀ s + genericTuple S hinf s y) :=
  S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y (Matroid.isRkFinite_of_finite _ (finite_singleton s)))
    (isGenericOver_genericTuple S hinf s y) (range_single_subset_union j₀ _ (zero_mem_defField_index S y) rfl) subset_union_left)

variable (hT : S.MovePreservesIndex i₀) (hA : Desingularization.AbsorbingWords.GenericFamilyEvaluation.IsAdditiveAlong S i₀ j₀)
include hT hA

theorem move_move_eq_translationAction {y : Y} {x u : Fin N → κ} {s : κ} (hx : S.IsLegal y x) (hu : S.IsLegal y u)
    (e : x j₀ = s + u j₀) :
    S.mv (i₀, true) x (S.mv (i₀, false) u y) = rhoMove S i₀ j₀ hinf s y := by
  have hg := isLegal_genericTuple (S := S) hinf s y
  have hg' := isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y
  have hX : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (range x ∪ range u ∪ range (genericTuple S hinf s y) ∪ {s}) :=
    (((Desingularization.AbsorbingWords.isRkFinite_range _ x).union (Desingularization.AbsorbingWords.isRkFinite_range _ u)).union (Desingularization.AbsorbingWords.isRkFinite_range _ (genericTuple S hinf s y))).union
      (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨G, hG⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y hX
  have fB := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y hX
  have hGl := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S hX hG
  have hG'l : S.IsLegal y (Pi.single j₀ s + G) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset fB hG
    (range_single_subset_union j₀ _ (zero_mem_defField_index S y) (Or.inr rfl)) subset_union_left)
  have huG : S.IsLegal y (u - G) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_sub_of_subset fB hG
    (fun _ h => Or.inr (Or.inl (Or.inl (Or.inr h)))) subset_union_left)
  have hgG : S.IsLegal y (genericTuple S hinf s y - G) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_sub_of_subset fB hG
    (fun _ h => Or.inr (Or.inl (Or.inr h))) subset_union_left)
  have r1 := Desingularization.AbsorbingWords.GenericFamilyEvaluation.move_true_move_false_eq_of_add S hinf hT hA hx hu hGl hG'l huG (by simp) (by simp [e]; ring)
  have r2 := Desingularization.AbsorbingWords.GenericFamilyEvaluation.move_true_move_false_eq_of_add S hinf hT hA hg' hg hGl hG'l hgG (by simp) (by simp; ring)
  exact r1.trans r2.symm

theorem move_eq_rhoMove_of_isLegal {y : Y} {a : Fin N → κ} (ha : S.IsLegal y a) :
    S.mv (i₀, true) a y = rhoMove S i₀ j₀ hinf (a j₀) y := by
  obtain ⟨c, hc⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y (Desingularization.AbsorbingWords.isRkFinite_range _ a)
  have hcl := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S (Desingularization.AbsorbingWords.isRkFinite_range _ a) hc
  have hac : S.IsLegal y (a + c) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y (Desingularization.AbsorbingWords.isRkFinite_range _ a)) hc
    subset_union_right subset_union_left)
  set w := S.mv (i₀, false) c y
  have hw : S.xi w = S.xi y := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT hcl
  have c2 : S.mv (i₀, true) c w = y := by
    have := S.move_move_not i₀ true hcl
    simpa using this
  calc S.mv (i₀, true) a y = S.mv (i₀, true) a (S.mv (i₀, true) c w) := by rw [c2]
    _ = S.mv (i₀, true) (a + c) w :=
      Desingularization.AbsorbingWords.GenericFamilyEvaluation.move_true_move_true_eq_of_add S hinf hT hA (hcl.of_index_eq hw) (ha.of_index_eq hw) (hac.of_index_eq hw) (by simp [add_comm])
    _ = rhoMove S i₀ j₀ hinf (a j₀) y := move_move_eq_translationAction hinf hT hA hac hcl (by simp)

theorem index_rhoMove (s : κ) (y : Y) : S.xi (rhoMove S i₀ j₀ hinf s y) = S.xi y := by
  have hw := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT (isLegal_genericTuple (S := S) hinf s y)
  exact (hT _ _ ((isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y).of_index_eq hw)).trans hw

theorem rhoMove_zero (y : Y) : rhoMove S i₀ j₀ hinf 0 y = y := by
  have hg := isLegal_genericTuple (S := S) hinf 0 y
  rw [← move_move_eq_translationAction hinf hT hA hg hg (by simp)]
  have := S.move_move_not i₀ true hg
  simpa using this

theorem translationAction_add (s t : κ) (y : Y) :
    rhoMove S i₀ j₀ hinf (s + t) y = rhoMove S i₀ j₀ hinf s (rhoMove S i₀ j₀ hinf t y) := by
  have hX : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite ({s, t} : Set κ) :=
    Matroid.isRkFinite_of_finite _ ((finite_singleton t).insert s)
  obtain ⟨c, hc⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y hX
  have fB := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y hX
  have hcl := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S hX hc
  have hxB : Desingularization.AbsorbingWords.IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ {s, t}) (Pi.single j₀ t + c) :=
    Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset fB hc (range_single_subset_union j₀ _ (zero_mem_defField_index S y) (by simp)) subset_rfl
  have hx : S.IsLegal y (Pi.single j₀ t + c) := S.isLegal_iff_isGenericOver.2 (hxB.mono fB subset_union_left)
  have hx' : S.IsLegal y (Pi.single j₀ s + (Pi.single j₀ t + c)) := S.isLegal_iff_isGenericOver.2
    (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset fB hxB (range_single_subset_union j₀ _ (zero_mem_defField_index S y) (by simp)) subset_union_left)
  set w := S.mv (i₀, false) c y
  have hw : S.xi w = S.xi y := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT hcl
  have e1 : S.mv (i₀, true) (Pi.single j₀ t + c) w = rhoMove S i₀ j₀ hinf t y :=
    move_move_eq_translationAction hinf hT hA hx hcl (by simp)
  have hy1 : S.xi (S.mv (i₀, true) (Pi.single j₀ t + c) w) = S.xi y :=
    (hT w _ (hx.of_index_eq hw)).trans hw
  have e2 := move_move_eq_translationAction hinf hT hA (hx'.of_index_eq hy1) (hx.of_index_eq hy1) (s := s) (by simp)
  have e3 : S.mv (i₀, false) (Pi.single j₀ t + c) (S.mv (i₀, true) (Pi.single j₀ t + c) w) = w := by
    have := S.move_not_move i₀ true (hx.of_index_eq hw)
    simpa using this
  rw [e3, e1] at e2
  rw [← e2]
  exact (move_move_eq_translationAction hinf hT hA hx' hcl (by simp; ring)).symm

theorem smul_rhoMove (g : 𝒜) (s : κ) (y : Y) :
    g • rhoMove S i₀ j₀ hinf s y = rhoMove S i₀ j₀ hinf (S.res g s) (g • y) := by
  have hu := isLegal_genericTuple (S := S) hinf s y
  have hx := isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y
  have hw := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT hu
  unfold rhoMove
  rw [S.mv_smul g _ _ _ (hx.of_index_eq hw), S.mv_smul g _ _ _ hu]
  exact move_move_eq_translationAction hinf hT hA (hx.smul g) (hu.smul g) (by simp)

end Desingularization.LogResolution.AdditiveWords.GenericTupleMoves

namespace Desingularization.LogResolution.AdditiveWords
universe u v w x

theorem nonemptyAdditiveFamilyOfResiduallyTrivial : NonemptyAdditiveFamilyOfResiduallyTrivial.{u, v, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ _ _ N n S hinf i₀ j₀ hT hA hne
  exact ⟨{
    rho := GenericTupleMoves.rhoMove S i₀ j₀ hinf
    rho_mv := fun y a ha => GenericTupleMoves.move_eq_rhoMove_of_isLegal hinf hT hA ha
    rho_xi := GenericTupleMoves.index_rhoMove hinf hT hA
    rho_zero := GenericTupleMoves.rhoMove_zero hinf hT hA
    rho_add := GenericTupleMoves.translationAction_add hinf hT hA
    rho_smul := GenericTupleMoves.smul_rhoMove hinf hT hA
    rho_ne := by
      obtain ⟨y, a, ha, hne⟩ := hne
      exact ⟨a j₀, y, by rw [← GenericTupleMoves.move_eq_rhoMove_of_isLegal hinf hT hA ha]; exact hne⟩ }⟩

end Desingularization.LogResolution.AdditiveWords

end GenericTupleTranslation

open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.GenericTupleMoves Desingularization.AbsorbingWords.GenericFamilyEvaluation
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem isIsometricPoint_of_mem_pointsOver {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P :=
  fun f => NNReal.eq (by rw [coe_nnnorm]; exact h f)

theorem mem_pointsOver_of_isIsometricPoint {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P) : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    rw [coe_nnnorm] at this
    exact this

theorem preservesValuation_of_mem_pointsOver {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P :=
  fun f => NNReal.eq (by change ‖P f‖ = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖; exact h f)

theorem mem_pointsOver_of_preservesValuation {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P) : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    exact this

theorem val_mem_pointsOver : (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := fun _ => rfl

theorem act_mem_pointsOver [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    {s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ l, ‖s l‖ ≤ 1) : ℓ.act P s ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  mem_pointsOver_of_isIsometricPoint (PointExtension.isIsometricPoint_act ℓ (isIsometricPoint_of_mem_pointsOver hP) hs)

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
