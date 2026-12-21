import Desingularization.LogResolution.HahnFieldEmbeddings.GenericClassMap

section FiberPermutation

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordSetup

include hsh hinf hn in
theorem classMap_neg_classMap {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (hz : S.xi z = S.xi y₀) : St.classMap hc α (-s) (St.classMap hc α s z) = z := by
  have hα' : aeval α (St.reducedDenominator hc z) ≠ 0 := by rw [St.aeval_reducedDenominator_of_index_eq hc hz]; exact hα
  rw [← St.classMap_add hc hsh hinf hn z α hα', neg_add_cancel, St.classMap_zero_apply hc hsh hinf hn z α hα']

noncomputable def fiberPerm {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : Equiv.Perm (S.Fiber y₀) where
  toFun y := ⟨St.classMap hc α s y.1, (St.index_classMap hc α s y.1).trans y.2⟩
  invFun y := ⟨St.classMap hc α (-s) y.1, (St.index_classMap hc α (-s) y.1).trans y.2⟩
  left_inv y := Subtype.ext (St.classMap_neg_classMap hc hsh hinf hn hα s y.1 y.2)
  right_inv y := Subtype.ext (by
    have := St.classMap_neg_classMap hc hsh hinf hn hα (-s) y.1 y.2
    rwa [neg_neg] at this)

theorem fiberPerm_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (St.fiberPerm hc hsh hinf hn hα s y).1 = St.classMap hc α s y.1 := rfl

theorem fiberPerm_symm_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : ((St.fiberPerm hc hsh hinf hn hα s).symm y).1 = St.classMap hc α (-s) y.1 := rfl

theorem fiberPerm_mem_finiteRankSupportSubgroup {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : St.fiberPerm hc hsh hinf hn hα s ∈ S.finiteRankSupportSubgroup y₀ := by
  refine ⟨fun g hg y y' e => ?_, range α ∪ {s}, ?_, fun g hg y => ?_⟩
  · have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_of_index_eq hc y.2]; exact hα
    have := St.classMap_smul hc g y.1 α s hu
    rw [S.Gp_res g hg] at this
    rw [fiberPerm_apply, fiberPerm_apply, e]
    exact this
  · exact (Desingularization.AbsorbingWords.isRkFinite_range _ α).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  · apply Subtype.ext
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_of_index_eq hc y.2]; exact hα
    have h1 : (fun i => S.res g.val (α i)) = α := funext fun i => hg _ (Or.inl ⟨i, rfl⟩)
    have h2 : S.res g.val s = s := hg _ (Or.inr rfl)
    have := St.classMap_smul hc g.val y.1 α s hu
    rw [h1, h2] at this
    rw [fiberPerm_apply, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, this, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, fiberPerm_apply]

open Classical in
noncomputable def fiberPermElem (y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) (s : κ) : S.finiteRankSupportSubgroup y₀ :=
  if hα : aeval α (St.reducedDenominator hc y₀) ≠ 0 then ⟨_, St.fiberPerm_mem_finiteRankSupportSubgroup hc hsh hinf hn hα s⟩ else 1

theorem fiberPermElem_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (y : S.Fiber y₀) : ((St.fiberPermElem hc hsh hinf hn y₀ α s).1 y).1 = St.classMap hc α s y.1 := by
  rw [fiberPermElem, dif_pos hα]; rfl

theorem fiberPermElem_inv_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (((St.fiberPermElem hc hsh hinf hn y₀ α s)⁻¹).1 y).1 = St.classMap hc α (-s) y.1 := by
  rw [fiberPermElem, dif_pos hα]; rfl

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end FiberPermutation

section WordLetters

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordSetup

theorem classComposite_append {ι : Type} (A B : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    St.classComposite hc (A ++ B) x y = St.classComposite hc A x (St.classComposite hc B x y) := List.foldr_append ..

theorem classComposite_replicate {ι : Type} (k' : ℕ) (l : Letter ι (M * N)) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    St.classComposite hc (List.replicate k' l) x y = (St.classMap hc (x ∘ l.1) (aeval x l.2))^[k'] y := by
  induction k' with
  | zero => rfl
  | succ k' ih => rw [List.replicate_succ, classComposite_cons, ih, Function.iterate_succ_apply']

theorem fiberPermElem_pow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    (((St.fiberPermElem hc hsh hinf hn y₀ α s) ^ k').1 y).1 = (St.classMap hc α s)^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.fiberPermElem_apply hc hsh hinf hn hα,
      Function.iterate_succ_apply]

theorem fiberPermElem_inv_pow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    ((((St.fiberPermElem hc hsh hinf hn y₀ α s)⁻¹) ^ k').1 y).1 = (St.classMap hc α (-s))^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.fiberPermElem_inv_apply hc hsh hinf hn hα,
      Function.iterate_succ_apply]

theorem fiberPermElem_zpow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (n : ℤ) (y : S.Fiber y₀) :
    (((St.fiberPermElem hc hsh hinf hn y₀ α s) ^ n).1 y).1 =
      (St.classMap hc α (if n < 0 then -s else s))^[n.natAbs] y.1 := by
  rcases n with k' | k'
  · rw [Int.ofNat_eq_natCast, zpow_natCast, St.fiberPermElem_pow_apply hc hsh hinf hn hα, if_neg (by omega)]
    rfl
  · rw [zpow_negSucc, ← inv_pow, St.fiberPermElem_inv_pow_apply hc hsh hinf hn hα,
      if_pos (Int.negSucc_lt_zero k')]
    rfl

variable {m : ℕ} (ε : Fin m → ℤ)

noncomputable def factorLetter (j : Fin m) : Letter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N) :=
  ((fun i => Sum.inl (j, i)), if ε j < 0 then -X (Sum.inr j) else X (Sum.inr j))

noncomputable def wordLetters (js : List (Fin m)) : List (Letter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)) :=
  js.flatMap fun j => List.replicate (ε j).natAbs (factorLetter ε j)

theorem exists_eq_factorLetter_of_mem_wordLetters {js : List (Fin m)} {l : Letter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)}
    (h : l ∈ wordLetters ε js) : ∃ j, l = factorLetter ε j := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
  exact ⟨j, List.eq_of_mem_replicate hj⟩

theorem prod_map_fiberPermElem_pow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ)
    (hu : ∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) (js : List (Fin m)) (y : S.Fiber y₀) :
    (((js.map fun j => St.fiberPermElem hc hsh hinf hn y₀ (α j) (s j) ^ ε j).prod).1 y).1 =
      St.classComposite hc (wordLetters ε js) (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have e : wordLetters (M := M) (N := N) ε (j :: js) =
        List.replicate (ε j).natAbs (factorLetter ε j) ++ wordLetters ε js := List.flatMap_cons ..
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      St.fiberPermElem_zpow_apply hc hsh hinf hn (hu j), ih, e, classComposite_append, classComposite_replicate]
    congr 2
    simp only [factorLetter]
    split_ifs <;> simp [Desingularization.AbsorbingWords.affinePoint]

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end WordLetters
