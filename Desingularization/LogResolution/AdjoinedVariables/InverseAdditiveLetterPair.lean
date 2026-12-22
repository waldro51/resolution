module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundedLetters
public import Desingularization.LogResolution.AdjoinedVariables.WordActionPointConstants
public import Desingularization.LogResolution.AdjoinedVariables.CommutingAdditiveActions
public import Desingularization.LogResolution.HahnFieldEmbeddings.BalancedWords
public import Desingularization.HahnEmbedding.AdditiveCoverExistence
public import Desingularization.HahnEmbedding.CoverGraphZeroLocus
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundedLetterExtension
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationFamilies

@[expose] public section

section InverseLetterPairOfCommutingAction

namespace Desingularization.LogResolution.AdditiveActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
universe u

theorem existsInverseAdditiveLetterPair_of_commutingAction (hCommutingAction : ExistsAdditiveActionCommutingWithMoves.{u, u, 0}) (hS : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.ExistsExtensionWithGroundedLetters.{u, 0})
    (hP : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.FamiliesHaveHenselPresentation.{u}) (hL : LettersEquivariantLipschitzComposable.{u}) (hB : HahnFieldIsLargeComplete.{u}) : ExistsInverseAdditiveLetterPair.{u} :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.existsInverseAdditiveLetterPair_of_familiesHaveHenselPresentation hCommutingAction hL hB hS hP

end Desingularization.LogResolution.AdditiveActions

end InverseLetterPairOfCommutingAction

section AdditiveCoverValueWord

open Set

namespace Desingularization.LogResolution.AdditiveActions.WordActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FiberGroupWords
universe u w x

theorem exists_isAdditiveCover_valueWord (hAdditiveCover : Desingularization.AbsorbingWords.ExistsAdditiveCover.{u, u, w}) {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x}
    [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
    (k₀ : Type u) [Field k₀] [Infinite k₀] (ι : ∀ y : Y, k₀ →+* S.L (S.xi y))
    (hιf : ∀ y y' c, S.xi y = S.xi y' → (ι y c : κ) = ι y' c)
    (hιs : ∀ (g : 𝒜) y c, S.res g (ι y c : κ) = ι (g • y) c)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : ExtendsToOpenParameters S R sh u h)
    (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    (hne : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∃ s, S.evalShape R sh α s y ≠ y)
    (hcomm : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ β s t, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) β →
      S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y)) (y₀ : Y) :
    ∃ (e : ℕ) (α : Fin e → Fin (M * N) → k₀), 1 ≤ e ∧
      (∀ w j, MvPolynomial.aeval (fun i => (ι w (α j i) : κ)) (u w) ≠ 0) ∧
      ∀ w, Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w)
        (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (fun j i => (ι w (α j i) : κ)) s) := by
  set L := S.L (S.xi y₀) with hLdef
  letI : Algebra k₀ L := (ι y₀).toAlgebra
  have hinfL : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ :=
    fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
  obtain ⟨e, α, he, hu0, hF0⟩ := hAdditiveCover k₀ L κ p hinfL (FiberGroupOver S y₀ L le_rfl) n (hasBoundedRankSupport_fiberGroupOver y₀) (M * N)
    (fun α s => toFiberGroupOver le_rfl (h y₀ α s)) (u y₀) (E.ne y₀)
    (fun σ α s hu => smul_toFiberGroupOver_eq_of_aeval_ne_zero E le_rfl σ α s hu)
    (fun α hα => by
      have hα' := (isGenericTupleOver_empty_iff L).1 hα
      refine ⟨fun s t => congrArg (toFiberGroupOver le_rfl) (family_add_of_evalShape_add hxi E hadd hα' s t), ?_,
        fun β s t hβ => commute_of_evalShape_comm hxi E hcomm hα' ((isGenericTupleOver_empty_iff L).1 hβ) s t⟩
      obtain ⟨s, hs⟩ := exists_ne_one_of_evalShape_ne E hne hα'
      exact ⟨s, fun e' => hs e'⟩)
    (fun m ε α α' s s' h1 h2 h3 h4 => E.spec y₀ m ε α α' s s' h1 h2 h3 h4)
  set c : Y → Fin e → Fin (M * N) → κ := fun w j i => (ι w (α j i) : κ) with hcdef
  have hc : ∀ (g : 𝒜) y j i, S.res g (c y j i) = c (g • y) j i :=
    fun g y j i => hιs g y (α j i)
  have hcf : ∀ y y', S.xi y = S.xi y' → c y = c y' :=
    fun y y' hy => funext fun j => funext fun i => hιf y y' (α j i) hy
  have hu1 : ∀ j, MvPolynomial.aeval (c y₀ j) (u y₀) ≠ 0 := fun j => hu0 j
  have hu : ∀ w j, MvPolynomial.aeval (c w j) (u w) ≠ 0 := by
    intro w j
    obtain ⟨g, rfl⟩ := S.trans y₀ w
    have := E.u_smul g y₀ _ (hu1 j)
    simpa only [hc] using this
  refine ⟨e, α, he, hu, ?_⟩
  have hF : Desingularization.AbsorbingWords.IsAdditiveCover p L (h y₀) (fun s => Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (c y₀) s) := hF0
  intro w
  obtain ⟨g, rfl⟩ := S.trans y₀ w
  refine isAdditiveCover_of_equiv p (S.res g) (S.defField_index_smul g y₀) (S.L_fin _) (conjFiberGroup S g y₀)
    (conjFiberGroup_injective S g y₀) (fun α s hα => ?_) (fun z => ?_) hF
  · apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
    apply Subtype.ext
    rw [conjFiberGroup_apply_fiberBasePoint]
    exact wordAtBasePoint_toAut_smul E g α s (aeval_ne_zero_of_algebraicIndependent ((isGenericTupleOver_empty_iff _).1 hα) (E.ne y₀))
  · apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
    apply Subtype.ext
    rw [conjFiberGroup_apply_fiberBasePoint, valueWord_apply_eq_wordActWithPointConstants E e c _ (fun y hy => hcf y _ hy) (fun j => hu _ j),
      valueWord_apply_eq_wordActWithPointConstants E e c _ (fun y hy => hcf y _ hy) (fun j => hu _ j)]
    exact wordActWithPointConstants_smul E g e c z y₀ (hc g) (fun j w => hu w j)

end Desingularization.LogResolution.AdditiveActions.WordActions

end AdditiveCoverValueWord

section WordProduct

open Set

namespace Desingularization.LogResolution.AdditiveActions.WordActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FiberGroupWords
universe u w x

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem index_wordAtBasePoint (α : Fin (M * N) → κ) (s : κ) (w : Y) : S.xi (wordAtBasePoint h α s w) = S.xi w :=
  ((h w α s).1 (S.fiberBasePoint w)).2

theorem index_wordProduct : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ) (w : Y),
    S.xi (wordProduct h m α s w) = S.xi w
  | 0, _, _, _ => rfl
  | m + 1, α, s, w => by
    change S.xi (wordAtBasePoint h (α 0) (s 0) (wordProduct h m (fun j => α j.succ) (fun j => s j.succ) w)) = _
    rw [index_wordAtBasePoint, index_wordProduct m]

theorem wordProduct_smul_of_aeval_ne_zero_on_fiber (E : ExtendsToOpenParameters S R sh u h) (g : 𝒜) : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) (w : Y), (∀ j i, S.res g (α j i) = α j i) →
    (∀ j w', S.xi w' = S.xi w → MvPolynomial.aeval (α j) (u w') ≠ 0) →
    wordProduct h m α (fun j => S.res g (s j)) (g • w) = g • wordProduct h m α s w
  | 0, α, s, w, _, _ => rfl
  | m + 1, α, s, w, hc, hu => by
    have ih := wordProduct_smul_of_aeval_ne_zero_on_fiber E g m (fun j => α j.succ) (fun j => s j.succ) w (fun j => hc j.succ)
      (fun j => hu j.succ)
    have h1 := wordAtBasePoint_toAut_smul E g (α 0) (s 0)
      (hu 0 (wordProduct h m (fun j => α j.succ) (fun j => s j.succ) w) (index_wordProduct _ _ _ _))
    simp only [hc] at h1
    change wordAtBasePoint h (α 0) (S.res g (s 0)) (wordProduct h m _ (fun j => S.res g (s j.succ)) (g • w)) = _
    rw [ih, h1]
    rfl

theorem smul_toFiberGroupOver_valueWord_of_mem_defField (E : ExtendsToOpenParameters S R sh u h) {w : Y} {L' : IntermediateField k κ}
    (hL : S.L (S.xi w) ≤ L') (σ : κ ≃ₐ[L'] κ) {e : ℕ} (α : Fin e → Fin (M * N) → κ)
    (hcL : ∀ j i, α j i ∈ S.L (S.xi w))
    (hu : ∀ j w', S.xi w' = S.xi w → MvPolynomial.aeval (α j) (u w') ≠ 0) (s : Fin e → κ) :
    σ • toFiberGroupOver hL (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s) =
      toFiberGroupOver hL (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α fun i => σ (s i)) := by
  apply ofFiberGroupOver_injective
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  rw [ofFiberGroupOver_smul_apply_fiberBasePoint]
  simp only [ofFiberGroupOver_toFiberGroupOver]
  rw [valueWord_apply_eq_wordProduct E e α s (fun j => hu j w rfl), valueWord_apply_eq_wordProduct E e α _ (fun j => hu j w rfl)]
  have hfix : ∀ j i, S.res (stabilizerLift hL σ).val (α j i) = α j i := fun j i => by
    rw [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul]
    exact σ.commutes (⟨α j i, hL (hcL j i)⟩ : L')
  have h1 := wordProduct_smul_of_aeval_ne_zero_on_fiber E (stabilizerLift hL σ).val e α s w hfix hu
  rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq] at h1
  simp only [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul] at h1
  exact h1.symm

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n} {M : ℕ}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem wordActWithPointConstants_eq_wordProduct : ∀ (m : ℕ) (c : Y → Fin m → Fin (M * N) → κ),
    (∀ w w', S.xi w = S.xi w' → c w = c w') → ∀ (s : Fin m → κ) (w : Y),
    wordActWithPointConstants h m c s w = wordProduct h m (c w) s w
  | 0, _, _, _, _ => rfl
  | m + 1, c, hcf, s, w => by
    have ih := wordActWithPointConstants_eq_wordProduct m (fun y j => c y j.succ)
      (fun w w' e => by rw [hcf w w' e]) (fun j => s j.succ) w
    change wordAtBasePoint h (c (wordActWithPointConstants h m (fun y j => c y j.succ) (fun j => s j.succ) w) 0) (s 0)
        (wordActWithPointConstants h m (fun y j => c y j.succ) (fun j => s j.succ) w) =
      wordAtBasePoint h (c w 0) (s 0) (wordProduct h m (fun j => c w j.succ) (fun j => s j.succ) w)
    rw [ih, hcf _ w (index_wordProduct _ _ _ _)]

end

section
variable {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x} [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ]
  {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem genericWordSubgroup_eq_range_valueWord (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) (E : ExtendsToOpenParameters S R sh u h) {e : ℕ}
    (w : Y) (α : Fin e → Fin (M * N) → κ) (hcL : ∀ j i, α j i ∈ S.L (S.xi w))
    (hu : ∀ j w', S.xi w' = S.xi w → MvPolynomial.aeval (α j) (u w') ≠ 0)
    (hF : Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s))
    {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B) :
    (genericWordSubgroup (S.L (S.xi w)) B (h w) : Set (S.finiteRankSupportSubgroup w)) =
      range (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s) := by
  have hinfw : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (S.L (S.xi w)) κ).IsRkFinite univ :=
    fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
  exact genericWordSubgroup_eq_range_of_isAdditiveCover (G := FiberGroupOver S w (S.L (S.xi w)) le_rfl) p hinfw
    (h := fun α s => toFiberGroupOver le_rfl (h w α s))
    (Θ := fun s => toFiberGroupOver le_rfl (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s))
    (fun σ α s hα => smul_toFiberGroupOver_eq_of_aeval_ne_zero E le_rfl σ α s
      (aeval_ne_zero_of_algebraicIndependent ((isGenericTupleOver_empty_iff _).1 hα) (E.ne w)))
    (fun σ s => smul_toFiberGroupOver_valueWord_of_mem_defField E le_rfl σ α hcL hu s) hF ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).2 fB)

theorem exists_connected_zeroLocus_wordProduct_comm_move (hComponentZeroLocus : Desingularization.AbsorbingWords.ComponentOfCoverGraphZeroLocus.{u, u, w}) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)
    (E : ExtendsToOpenParameters S R sh u h)
    (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {e : ℕ} (c : Y → Fin e → Fin (M * N) → κ) (hcL : ∀ w j i, c w j i ∈ S.L (S.xi w))
    (hcf : ∀ w w', S.xi w = S.xi w' → c w = c w')
    (hu : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0)
    (hF : ∀ w, Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (c w) s))
    (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)
    (hW1 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α → ∃ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    (hW2 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y'')) :
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
      (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
      (∀ l j, Desingularization.AbsorbingWords.CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
        IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
      (∀ l j, (ψ l j).natDegree ≤ D l) ∧
      (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
        (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
      Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
      (∀ z, (∀ l, Desingularization.AbsorbingWords.characterEval p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
      ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
        wordProduct h e (c (S.mv (i, true) b y')) (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
          S.mv (i, true) b (wordProduct h e (c y') (fun j => z (Sum.inr j)) y') := by
  have huF : ∀ w j w', S.xi w' = S.xi w → MvPolynomial.aeval (c w j) (u w') ≠ 0 :=
    fun w j w' e' => by rw [hcf w w' e'.symm]; exact hu j w'
  set L := S.L (S.xi y) with hLdef
  set y' := S.mv (i, true) b y with hy'def
  set L' := S.L (S.xi y') with hL'def
  set L₀ : IntermediateField k κ := L ⊔ IntermediateField.adjoin k (range b) with hL₀def
  have fL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L := S.L_fin _
  have fL' : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L' := S.L_fin _
  have fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀ :=
    ((fL.union (Desingularization.AbsorbingWords.isRkFinite_range _ b)).closure).subset (Desingularization.AbsorbingWords.sup_adjoin_subset_closure_union _ _)
  have hLL₀ : L ≤ L₀ := le_sup_left
  have hL'L₀ : L' ≤ L₀ := S.L_mv (i, true) b y hb
  have hbL₀ : range b ⊆ (L₀ : Set κ) := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k (range b) ≤ L₀)
      (IntermediateField.subset_adjoin k _ hx)
  have hinfL₀ : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).IsRkFinite univ := fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL₀).1 hf)
  have FΘ : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (h y) (fun s => Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s) := by
    refine isAdditiveCover_of_le_of_range_eq p fL fL₀ hLL₀ (hF y) ?_
    rw [genericValuesSubgroup_eq_genericWordSubgroup fL fL₀ hLL₀, genericWordSubgroup_eq_range_valueWord p hinf E y (c y) (hcL y) (huF y) (hF y) fL₀]
  have FΘ' : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (h y) (fun s => conjMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s)) := by
    refine ⟨fun s t => by rw [(hF y').add, map_mul], ?_, fun s hs j => ?_,
      characterDegreeCondition_conjMove_of_isAdditiveCover p hinf hb E hW2 (hF y')⟩
    · have e1 : range (fun s => conjMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s)) =
          conjMove S i hb '' range (fun s => Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s) := by
        rw [← range_comp]; rfl
      rw [e1, ← genericWordSubgroup_eq_range_valueWord p hinf E y' (c y') (hcL y') (huF y') (hF y') fL₀,
        ← Subgroup.coe_map, genericWordSubgroup, MonoidHom.map_closure, Desingularization.AbsorbingWords.genericValuesSubgroup]
      congr 2
      ext g
      constructor
      · rintro ⟨_, ⟨α, t, hα, rfl⟩, rfl⟩
        have hαB : Desingularization.AbsorbingWords.IsGenericFamilyOver k (L₀ : Set κ) (fun i j => α (finProdFinEquiv (i, j))) :=
          (isGenericFamilyOver_curry_iff_algebraicIndependent L₀ α).2 ((isGenericTupleOver_iff_algebraicIndependent fL' fL₀ hL'L₀).1 hα)
        obtain ⟨α'c, hα'c, hrel⟩ := hW1 _ fL₀ hLL₀ hbL₀ _ hαB
        rw [← uncurryBlock_finProdFinEquiv α'c] at hα'c hrel
        exact ⟨uncurryBlock α'c, t, (isGenericTupleOver_empty_iff _).2 ((isGenericFamilyOver_curry_iff_algebraicIndependent L₀ _).1 hα'c),
          conjMove_eq_of_evalShape_move hb E fL₀ hLL₀ hbL₀ hαB hα'c hrel t⟩
      · rintro ⟨α', t, hα', rfl⟩
        have hα'B : Desingularization.AbsorbingWords.IsGenericFamilyOver k (L₀ : Set κ) (fun i j => α' (finProdFinEquiv (i, j))) :=
          (isGenericFamilyOver_curry_iff_algebraicIndependent L₀ α').2 ((isGenericTupleOver_empty_iff _).1 hα')
        obtain ⟨αcc, hαcc, hrel⟩ := hW2 _ fL₀ hLL₀ hbL₀ _ hα'B
        rw [← uncurryBlock_finProdFinEquiv αcc] at hαcc hrel
        exact ⟨_, ⟨uncurryBlock αcc, t, (isGenericTupleOver_iff_algebraicIndependent fL' fL₀ hL'L₀).2
          ((isGenericFamilyOver_curry_iff_algebraicIndependent L₀ _).1 hαcc), rfl⟩, conjMove_eq_of_evalShape_move hb E fL₀ hLL₀ hbL₀ hαcc hα'B hrel t⟩
    · have h1 : Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s = 1 :=
        conjMove_injective S i hb (by rw [hs, map_one])
      exact isAlgebraic_of_le hL'L₀ ((hF y').ker s h1 j)
  have huL : ∀ α : Fin (M * N) → κ, Desingularization.AbsorbingWords.IsGenericTupleOver L₀ ∅ α → AlgebraicIndependent L α := fun α hα =>
    (isGenericTupleOver_empty_iff _).1 (isGenericTupleOver_empty_of_finiteRank _ ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL).2 fL₀)
      ((isGenericTupleOver_iff_algebraicIndependent fL fL₀ hLL₀).2 ((isGenericTupleOver_empty_iff _).1 hα)))
  let Θ₁ : (Fin e → κ) → FiberGroupOver S y L₀ hLL₀ :=
    fun s => toFiberGroupOver hLL₀ (Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s)
  let Θ₂ : (Fin e → κ) → FiberGroupOver S y L₀ hLL₀ :=
    fun s => toFiberGroupOver hLL₀ (conjMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s))
  have F₁ : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (fun α s => toFiberGroupOver hLL₀ (h y α s)) Θ₁ := FΘ
  have F₂ : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (fun α s => toFiberGroupOver hLL₀ (h y α s)) Θ₂ := FΘ'
  let T₁ : Multiplicative (Fin e ⊕ Fin e → κ) →* FiberGroupOver S y L₀ hLL₀ :=
    { toFun := fun z => Θ₂ fun j => z.toAdd (Sum.inl j)
      map_one' := map_zero_of_map_add F₂.add
      map_mul' := fun x y => F₂.add _ _ }
  let T₂ : Multiplicative (Fin e ⊕ Fin e → κ) →* FiberGroupOver S y L₀ hLL₀ :=
    { toFun := fun z => Θ₁ fun j => z.toAdd (Sum.inr j)
      map_one' := map_zero_of_map_add F₁.add
      map_mul' := fun x y => F₁.add _ _ }
  obtain ⟨ψ, D, a₁, a₂, hψ, ha₁, ha₂, hdeg, hlead, hiff⟩ := hComponentZeroLocus L₀ κ p hinfL₀
    (FiberGroupOver S y L₀ hLL₀) (M * N) e (fun α s => toFiberGroupOver hLL₀ (h y α s)) Θ₁ Θ₂
    (fun σ α s hα => smul_toFiberGroupOver_eq_of_aeval_ne_zero E hLL₀ σ α s (aeval_ne_zero_of_algebraicIndependent (huL α hα) (E.ne y)))
    (fun α hα s t => congrArg (toFiberGroupOver hLL₀) (family_add_of_evalShape_add hxi E hadd (huL α hα) s t))
    (fun σ s => smul_toFiberGroupOver_valueWord_of_mem_defField E hLL₀ σ (c y) (hcL y) (huF y) s)
    (fun σ s => by
      change σ • toFiberGroupOver hLL₀ (conjMove S i hb _) = _
      rw [smul_toFiberGroupOver_conjMove hb hLL₀ hL'L₀ (fun j => hbL₀ ⟨j, rfl⟩) σ,
        smul_toFiberGroupOver_valueWord_of_mem_defField E hL'L₀ σ (c y') (hcL y') (huF y') s]
      rfl)
    F₁ F₂ (MonoidHom.eqLocus T₁ T₂) (fun z => Iff.rfl)
  refine ⟨ψ, D, a₁, a₂, Desingularization.AbsorbingWords.identityComponent (κ ≃ₐ[L₀] κ) (AlgebraicIndependent.matroid L₀ κ)
    (MonoidHom.eqLocus T₁ T₂), fun l j n => ?_, ha₁, ha₂, hdeg, hlead,
    isConnected_restrictScalars fL₀ (Desingularization.AbsorbingWords.isConnected_identityComponent (Desingularization.AbsorbingWords.algebraicMatroidGeometry L₀ κ hinfL₀) Desingularization.AbsorbingWords.hasBoundedRankSupport_pi _), hiff, ?_⟩
  · obtain ⟨x, hx⟩ := hψ l j n
    rw [← hx]
    exact x.2
  · intro z w hz hw
    have hS := Desingularization.AbsorbingWords.identityComponent_le _ hz
    have hS' : conjMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') fun j => z (Sum.inl j)) =
        Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) fun j => z (Sum.inr j) := hS
    have h1 := conjMove_apply S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') fun j => z (Sum.inl j)) ⟨w, hw⟩
    rw [hS', valueWord_apply_eq_wordProduct E e (c y') _ (fun j => hu j y') ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩),
      valueWord_apply_eq_wordProduct E e (c y) _ (fun j => hu j y) ⟨w, hw⟩] at h1
    have ew : c w = c y := hcf w y hw
    have ew' : c ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩).1 = c y' :=
      hcf _ _ ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩).2
    rw [ew]
    rw [← ew'] at h1
    exact h1

theorem exists_isConnected_move_comm_wordActWithPointConstants (hComponentZeroLocus : Desingularization.AbsorbingWords.ComponentOfCoverGraphZeroLocus.{u, u, w}) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)
    (E : ExtendsToOpenParameters S R sh u h)
    (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {e : ℕ} (c : Y → Fin e → Fin (M * N) → κ) (hcL : ∀ w j i, c w j i ∈ S.L (S.xi w))
    (hcf : ∀ w w', S.xi w = S.xi w' → c w = c w')
    (hu : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0)
    (hF : ∀ w, Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (c w) s))
    (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)
    (hW1 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α → ∃ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    (hW2 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y'')) :
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
      (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
      (∀ l j, Desingularization.AbsorbingWords.CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
        IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
      (∀ l j, (ψ l j).natDegree ≤ D l) ∧
      (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
        (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
      Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
      (∀ z, (∀ l, Desingularization.AbsorbingWords.characterEval p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
      ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
        wordActWithPointConstants h e c (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
          S.mv (i, true) b (wordActWithPointConstants h e c (fun j => z (Sum.inr j)) y') := by
  obtain ⟨ψ, D, a₁, a₂, C, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_connected_zeroLocus_wordProduct_comm_move p hComponentZeroLocus hinf E hxi hadd c hcL hcf hu hF i hb hW1 hW2
  refine ⟨ψ, D, a₁, a₂, C, h1, h2, h3, h4, h5, h6, h7, fun z y' hz hy' => ?_⟩
  rw [wordActWithPointConstants_eq_wordProduct e c hcf, wordActWithPointConstants_eq_wordProduct e c hcf]
  exact h8 z y' hz hy'

end

end Desingularization.LogResolution.AdditiveActions.WordActions

end WordProduct

section CommutingActionOfBalancedWord

open Set

namespace Desingularization.LogResolution.AdditiveActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FiberGroupWords Desingularization.LogResolution.AdditiveActions.WordActions
universe u w x

theorem existsAdditiveActionCommutingWithMoves_of_balancedWord (hW : ExistsBalancedAdditiveWord.{u, u, w, x}) (hAdditiveCover : Desingularization.AbsorbingWords.ExistsAdditiveCover.{u, u, w}) (hComponentZeroLocus : Desingularization.AbsorbingWords.ComponentOfCoverGraphZeroLocus.{u, u, w}) :
    ExistsAdditiveActionCommutingWithMoves.{u, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ p _ _ _ _ _ _ N n S k₀ _ _ ι hιf hιs hinf hgrp hnil i₀ j₀ R X hext
  obtain ⟨M, sh, hbal, hP1, hP2⟩ := hW k κ 𝒜 Y Ξ I N n S hinf hgrp hnil i₀ j₀ R
  obtain ⟨u, h, E, hX⟩ := hext M sh hbal fun y α hα => ⟨(hP1 y α hα).1, (hP1 y α hα).2.1⟩
  have hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y :=
    fun y α hα s => ((hP1 y α hα).1 s).2
  have hadd := fun y α hα => (hP1 y α hα).2.1
  have hne := fun y α hα => (hP1 y α hα).2.2.1
  have hcomm := fun y α hα => (hP1 y α hα).2.2.2.1
  have hgr := fun y α hα => (hP1 y α hα).2.2.2.2
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨e, α, he, hu, hF⟩ :=
    exists_isAdditiveCover_valueWord hAdditiveCover p k₀ ι hιf hιs hinf E hxi hadd hne hcomm y₀
  set c : Y → Fin e → Fin (M * N) → κ := fun w j i => (ι w (α j i) : κ) with hcdef
  have hcf : ∀ y y', S.xi y = S.xi y' → c y = c y' :=
    fun y y' hy => funext fun j => funext fun i => hιf y y' (α j i) hy
  have hcL : ∀ w j i, c w j i ∈ S.L (S.xi w) := fun w j i => (ι w (α j i)).2
  have hu' : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0 := fun j w => hu w j
  have happ : ∀ (y₁ : Y) (s : Fin e → κ) (y : S.Fiber y₁),
      ((Desingularization.AbsorbingWords.valueWord (h y₁) (fun _ => 1) (c y₁) s).1 y).1 = wordActWithPointConstants h e c s y.1 :=
    fun y₁ s y => valueWord_apply_eq_wordActWithPointConstants E e c s (fun y hy => hcf y y₁ hy) (fun j => hu y₁ j) y
  refine ⟨M, sh, u, h, E, e, α, wordActWithPointConstants h e c, hX, he, fun y₀ j => hu y₀ j,
    fun y₀ s y => (happ y₀ s y).symm, ?_, ?_, ?_, ?_⟩
  · intro s t y
    have hadd' : Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) (s + t) =
        Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s * Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) t := (hF y).add s t
    have h1 := happ y (s + t) (S.fiberBasePoint y)
    rw [hadd', Subgroup.coe_mul, Equiv.Perm.mul_apply, happ y s, happ y t] at h1
    exact h1.symm
  · intro y
    have hinfL : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (S.L (S.xi y)) κ).IsRkFinite univ :=
      fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
    obtain ⟨β, hβ⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_isGenericTupleOver (L := S.L (S.xi y)) hinfL
      ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (S.L (S.xi y)) κ).isRkFinite_of_finite finite_empty) (M * N)
    have hβ' := (Desingularization.LogResolution.AdditiveWords.FiberGroupWords.isGenericTupleOver_empty_iff _).1 hβ
    obtain ⟨t, ht⟩ := Desingularization.LogResolution.AdditiveWords.FiberGroupWords.exists_ne_one_of_evalShape_ne E hne hβ'
    have hmem : h y β t ∈ range (fun s => Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s) := by
      rw [(hF y).onto]; exact Subgroup.subset_closure ⟨β, t, hβ, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    have hs' : Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s = h y β t := hs
    refine ⟨s, fun e' => ht ?_⟩
    rw [← hs']
    apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
    apply Subtype.ext
    rw [happ y s]
    exact e'
  · intro i b s y hi hb
    exact wordActWithPointConstants_move_comm_of_preservesIndex p E hgr c hcf hu' (hF y) i s hi hb
  · intro i y b hb
    exact exists_isConnected_move_comm_wordActWithPointConstants p hComponentZeroLocus hinf E hxi hadd c hcL hcf hu' hF i hb
      (fun B fB hFieldSubset hbB => (hP2 i y b B hb fB hFieldSubset hbB).1)
      (fun B fB hFieldSubset hbB => (hP2 i y b B hb fB hFieldSubset hbB).2)

theorem existsAdditiveActionCommutingWithMoves : ExistsAdditiveActionCommutingWithMoves.{u, w, x} := existsAdditiveActionCommutingWithMoves_of_balancedWord existsBalancedAdditiveWord Desingularization.AbsorbingWords.existsAdditiveCover Desingularization.AbsorbingWords.componentOfCoverGraphZeroLocus

end Desingularization.LogResolution.AdditiveActions

end CommutingActionOfBalancedWord

namespace Desingularization.LogResolution.AdditiveActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
universe u

theorem existsInverseAdditiveLetterPair : ExistsInverseAdditiveLetterPair.{u} :=
  existsInverseAdditiveLetterPair_of_commutingAction existsAdditiveActionCommutingWithMoves Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.existsExtensionWithGroundedLetters Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift.familiesHaveHenselPresentation
    lettersEquivariantLipschitzComposable hahnFieldIsLargeComplete

end Desingularization.LogResolution.AdditiveActions
