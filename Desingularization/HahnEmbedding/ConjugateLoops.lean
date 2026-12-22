module

public import Desingularization.HahnEmbedding.FiberGroupAction
public import Desingularization.HahnEmbedding.MoveSystem
public import Desingularization.HahnEmbedding.AlgebraicMatroidClosureField
public import Desingularization.HahnEmbedding.RelativeIndependence

@[expose] public section

section WordGroupGeneric

open Set

namespace Desingularization.AbsorbingWords.GenericWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe v
variable {k : Type*} {κ : Type v} [Field k] [Field κ] [Algebra k κ] {B B' : Set κ}
  {ι ι' ι'' : Type*}

variable (k) in
def IsGenericOver (B : Set κ) (a : ι → κ) : Prop := AlgebraicIndependent (IntermediateField.adjoin k B) a

lemma isGenericOver_intermediateField_iff (L : IntermediateField k κ) (a : ι → κ) :
    IsGenericOver k (L : Set κ) a ↔ AlgebraicIndependent L a := by
  rw [IsGenericOver, IntermediateField.adjoin_self]

lemma adjoin_subset_closure (B : Set κ) : (IntermediateField.adjoin k B : Set κ) ⊆
    (AlgebraicIndependent.matroid k κ).closure B := by
  rw [← coe_closureField]
  refine (IntermediateField.adjoin_le_iff (T := closureField k B)).2 ?_
  rw [coe_closureField]
  exact subset_closure_of_subset rfl subset_rfl

lemma sup_adjoin_subset_closure (L : IntermediateField k κ) (T : Set κ) :
    ((L ⊔ IntermediateField.adjoin k T : IntermediateField k κ) : Set κ) ⊆
      (AlgebraicIndependent.matroid k κ).closure (L ∪ T) := by
  refine subset_trans ?_ (adjoin_subset_closure _)
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]

lemma closure_matroid_intermediateField (L : IntermediateField k κ) (s : Set κ) :
    (AlgebraicIndependent.matroid L κ).closure s =
      (AlgebraicIndependent.matroid k κ).closure (L ∪ s) := by
  have := closure_eq_closure_union_range_algebraMap (K := k) (L := L) (P := κ) s
  rwa [show range (algebraMap L κ) = (L : Set κ) from Subtype.range_coe] at this

lemma eRk_union_intermediateField (L : IntermediateField k κ) (s : Set κ) :
    (AlgebraicIndependent.matroid k κ).eRk (L ∪ s) =
      (AlgebraicIndependent.matroid k κ).eRk L + (AlgebraicIndependent.matroid L κ).eRk s :=
  eRk_union_eq_eRk_add_of_closure_eq _ _ rfl rfl _ (closure_matroid_intermediateField L) s

lemma isRkFinite_matroid_intermediateField_iff {L : IntermediateField k κ}
    (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L) {s : Set κ} :
    (AlgebraicIndependent.matroid L κ).IsRkFinite s ↔
      (AlgebraicIndependent.matroid k κ).IsRkFinite s := by
  have h := eRk_union_intermediateField L s
  constructor
  · intro hs
    have : (AlgebraicIndependent.matroid k κ).IsRkFinite (L ∪ s) := by
      rw [← Matroid.eRk_ne_top_iff, h]
      exact WithTop.add_ne_top.2 ⟨hL.eRk_lt_top.ne, hs.eRk_lt_top.ne⟩
    exact this.subset subset_union_right
  · intro hs
    have := (hL.union hs).eRk_lt_top.ne
    rw [h] at this
    exact Matroid.eRk_ne_top_iff.1 (WithTop.add_ne_top.1 this).2

lemma rkNat_matroid_intermediateField {L : IntermediateField k κ}
    (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L) {s : Set κ}
    (hs : (AlgebraicIndependent.matroid k κ).IsRkFinite s) :
    rkNat (AlgebraicIndependent.matroid L κ) s = relRkNat (AlgebraicIndependent.matroid k κ) s L := by
  have h := eRk_union_intermediateField L s
  rw [← cast_rkNat hL, ← cast_rkNat (hL.union hs), ← cast_rkNat ((isRkFinite_matroid_intermediateField_iff hL).2 hs)] at h
  have h' : rkNat (AlgebraicIndependent.matroid k κ) (L ∪ s) =
      rkNat (AlgebraicIndependent.matroid k κ) L + rkNat (AlgebraicIndependent.matroid L κ) s := by
    exact_mod_cast h
  rw [relRkNat, union_comm, h']; omega

lemma relRkNat_matroid_intermediateField {L : IntermediateField k κ}
    (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L) {s t : Set κ}
    (hs : (AlgebraicIndependent.matroid k κ).IsRkFinite s)
    (ht : (AlgebraicIndependent.matroid k κ).IsRkFinite t) :
    relRkNat (AlgebraicIndependent.matroid L κ) s t =
      relRkNat (AlgebraicIndependent.matroid k κ) s (L ∪ t) := by
  rw [relRkNat, rkNat_matroid_intermediateField hL (hs.union ht), rkNat_matroid_intermediateField hL ht, relRkNat_union_eq_add hs ht hL]; omega

lemma isRkFinite_range [Finite ι] (a : ι → κ) :
    (AlgebraicIndependent.matroid k κ).IsRkFinite (range a) :=
  (AlgebraicIndependent.matroid k κ).isRkFinite_of_finite (finite_range a)

lemma rkNat_range_le_card [Fintype ι] (a : ι → κ) :
    rkNat (AlgebraicIndependent.matroid k κ) (range a) ≤ Fintype.card ι := by
  have h : (AlgebraicIndependent.matroid k κ).eRk (range a) ≤ Fintype.card ι := by
    refine ((AlgebraicIndependent.matroid k κ).eRk_le_encard _).trans ?_
    rw [← image_univ]
    exact (encard_image_le _ _).trans (by simp)
  rw [← cast_rkNat (isRkFinite_range a)] at h
  exact_mod_cast h

lemma relRkNat_range_le_card [Fintype ι] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (a : ι → κ) :
    relRkNat (AlgebraicIndependent.matroid k κ) (range a) B ≤ Fintype.card ι :=
  (relRkNat_le_rkNat (isRkFinite_range a) hB).trans (rkNat_range_le_card a)

lemma algebraicIndependent_iff_rkNat_range_eq_card [Fintype ι] (a : ι → κ) :
    AlgebraicIndependent k a ↔
      rkNat (AlgebraicIndependent.matroid k κ) (range a) = Fintype.card ι := by
  constructor
  · intro h
    have hi : (AlgebraicIndependent.matroid k κ).Indep (range a) :=
      AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range
    rw [rkNat, hi.eRk_eq_encard, ← image_univ, h.injective.encard_image]
    simp
  · intro h
    have h1 : (AlgebraicIndependent.matroid k κ).eRk (range a) = Fintype.card ι := by
      rw [← cast_rkNat (isRkFinite_range a), h]
    have h2 : (range a).encard ≤ Fintype.card ι := by
      rw [← image_univ]
      exact (encard_image_le _ _).trans (by simp)
    have h3 := (AlgebraicIndependent.matroid k κ).eRk_le_encard (range a)
    have hi : (AlgebraicIndependent.matroid k κ).Indep (range a) :=
      (Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range a)).2 (le_antisymm h3 (h1 ▸ h2))
    have inj : Function.Injective a := by
      rw [← injOn_univ]
      refine finite_univ.injOn_of_encard_image_eq ?_
      rw [image_univ]
      refine le_antisymm (by simpa using h2) ?_
      rw [h1] at h3; simpa using h3
    exact (algebraicIndependent_subtype_range inj).1 (AlgebraicIndependent.matroid_indep_iff.1 hi)

lemma isGenericOver_iff_relRkNat_eq_card [Fintype ι] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (a : ι → κ) :
    IsGenericOver k B a ↔ relRkNat (AlgebraicIndependent.matroid k κ) (range a) B = Fintype.card ι := by
  have hL := isRkFinite_of_subset_closure hB (adjoin_subset_closure (k := k) B)
  rw [IsGenericOver, algebraicIndependent_iff_rkNat_range_eq_card, rkNat_matroid_intermediateField hL (isRkFinite_range a)]
  have h1 : relRkNat (AlgebraicIndependent.matroid k κ) (range a) B ≤
      relRkNat (AlgebraicIndependent.matroid k κ) (range a) (IntermediateField.adjoin k B) :=
    relRkNat_le_relRkNat_of_subset_closure (isRkFinite_range a) hB (adjoin_subset_closure B) (subset_closure_of_subset rfl subset_union_left)
  have h2 := relRkNat_anti_right rfl (isRkFinite_range (k := k) a) hL (IntermediateField.subset_adjoin k B)
  rw [le_antisymm h1 h2]

lemma IsGenericOver.of_subset_closure [Finite ι] {a : ι → κ} (h : IsGenericOver k B a)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hB' : B' ⊆ (AlgebraicIndependent.matroid k κ).closure B) : IsGenericOver k B' a := by
  have := Fintype.ofFinite ι
  have f := isRkFinite_of_subset_closure hB hB'
  rw [isGenericOver_iff_relRkNat_eq_card hB] at h
  rw [isGenericOver_iff_relRkNat_eq_card f]
  exact le_antisymm (relRkNat_range_le_card f a)
    (h ▸ relRkNat_le_relRkNat_of_subset_closure (isRkFinite_range a) hB hB' (subset_closure_of_subset rfl subset_union_left))

lemma IsGenericOver.of_range_eq_union [Fintype ι] [Fintype ι'] [Fintype ι''] {a : ι → κ} {b : ι' → κ} {c : ι'' → κ}
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (ha : IsGenericOver k B a)
    (hb : IsGenericOver k (B ∪ range a) b)
    (hc : range c = range a ∪ range b)
    (hn : Fintype.card ι'' = Fintype.card ι + Fintype.card ι') : IsGenericOver k B c := by
  rw [isGenericOver_iff_relRkNat_eq_card hB] at ha ⊢
  rw [isGenericOver_iff_relRkNat_eq_card (hB.union (isRkFinite_range a))] at hb
  rw [hc, union_comm, relRkNat_union_eq_add (isRkFinite_range b) (isRkFinite_range a) hB, ha, hb, hn, add_comm]

lemma IsGenericOver.and_of_range_subset_closure [Fintype ι] [Fintype ι'] [Fintype ι''] {a : ι → κ} {b : ι' → κ} {c : ι'' → κ}
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (h : IsGenericOver k B c)
    (hc : range c ⊆ (AlgebraicIndependent.matroid k κ).closure (range b ∪ range a ∪ B))
    (hn : Fintype.card ι'' = Fintype.card ι + Fintype.card ι') :
    IsGenericOver k B a ∧ IsGenericOver k (B ∪ range a) b := by
  rw [isGenericOver_iff_relRkNat_eq_card hB] at h ⊢
  rw [isGenericOver_iff_relRkNat_eq_card (hB.union (isRkFinite_range a))]
  have h1 := relRkNat_le_relRkNat_of_subset_closure ((isRkFinite_range b).union (isRkFinite_range a)) hB (subset_closure_of_subset rfl subset_rfl) hc
  rw [relRkNat_union_eq_add (isRkFinite_range b) (isRkFinite_range a) hB] at h1
  have h2 := relRkNat_range_le_card hB a
  have h3 := relRkNat_range_le_card (hB.union (isRkFinite_range a)) b
  omega

lemma IsGenericOver.symm [Finite ι] [Finite ι'] {a : ι → κ} {b : ι' → κ}
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (ha : IsGenericOver k B a)
    (hb : IsGenericOver k (B ∪ range a) b) :
    IsGenericOver k B b ∧ IsGenericOver k (B ∪ range b) a := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  refine (ha.of_range_eq_union hB hb (c := Sum.elim a b) (Sum.elim_range _ _) (by simp)).and_of_range_subset_closure hB
    (subset_closure_of_subset rfl ?_) (by simp [add_comm])
  rw [Sum.elim_range]; exact subset_union_left

lemma IsGenericOver.range_subset_closure_of_range_subset_closure [Fintype ι] {a b : ι → κ} (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : IsGenericOver k B a)
    (hc : range a ⊆ (AlgebraicIndependent.matroid k κ).closure (range b ∪ B)) :
    range b ⊆ (AlgebraicIndependent.matroid k κ).closure (B ∪ range a) := by
  rw [isGenericOver_iff_relRkNat_eq_card hB] at h
  have h1 : relRkNat (AlgebraicIndependent.matroid k κ) (range b ∪ range a) B ≤
      relRkNat (AlgebraicIndependent.matroid k κ) (range b) B :=
    relRkNat_le_relRkNat_of_subset_closure (isRkFinite_range b) hB (subset_closure_of_subset rfl subset_rfl)
      (union_subset (subset_closure_of_subset rfl subset_union_left) hc)
  rw [relRkNat_union_eq_add (isRkFinite_range b) (isRkFinite_range a) hB] at h1
  have h2 := relRkNat_range_le_card hB b
  rw [← relRkNat_eq_zero_iff rfl (isRkFinite_range b) (hB.union (isRkFinite_range a))]
  omega

lemma IsGenericOver.map_algEquiv [Finite ι] {a : ι → κ} (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : IsGenericOver k B a) (τ : κ ≃ₐ[k] κ) :
    IsGenericOver k (τ '' B) fun i => τ (a i) := by
  have := Fintype.ofFinite ι
  have e : ∀ s, (AlgebraicIndependent.matroid k κ).eRk (τ '' s) =
      (AlgebraicIndependent.matroid k κ).eRk s := eRk_image_of_injective τ.toAlgHom τ.injective
  have f : (AlgebraicIndependent.matroid k κ).IsRkFinite (τ '' B) := by
    rw [← Matroid.eRk_ne_top_iff, e]; exact hB.eRk_lt_top.ne
  rw [isGenericOver_iff_relRkNat_eq_card hB] at h
  rw [isGenericOver_iff_relRkNat_eq_card f, ← h, show (range fun i => τ (a i)) = τ '' range a from range_comp τ a]
  simp only [relRkNat, rkNat, ← image_union, e]

lemma exists_isGenericOver_fin (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (r : ℕ) :
    ∃ a : Fin r → κ, IsGenericOver k B a := by
  induction r with
  | zero => exact ⟨Fin.elim0, by rw [isGenericOver_iff_relRkNat_eq_card hB]; simp [relRkNat]⟩
  | succ r ih =>
    obtain ⟨a, ha⟩ := ih
    have f := hB.union (isRkFinite_range a)
    obtain ⟨t, ht⟩ : ∃ t, t ∉ (AlgebraicIndependent.matroid k κ).closure (B ∪ range a) := by
      by_contra h
      push Not at h
      exact hinf (isRkFinite_of_subset_closure f fun x _ => h x)
    have hb : IsGenericOver k (B ∪ range a) fun _ : Unit => t := by
      rw [isGenericOver_iff_relRkNat_eq_card f]
      have h1 := relRkNat_range_le_card f fun _ : Unit => t
      have h2 := (relRkNat_eq_zero_iff rfl (isRkFinite_range fun _ : Unit => t) f).not.2
        fun h => ht (h ⟨(), rfl⟩)
      simp only [Fintype.card_unique] at h1 ⊢
      omega
    refine ⟨Fin.cons t a, ha.of_range_eq_union hB hb ?_ (by simp)⟩
    rw [Fin.range_cons, range_const, union_singleton]

lemma exists_isGenericOver [Finite ι] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) :
    ∃ a : ι → κ, IsGenericOver k B a := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a, ha⟩ := exists_isGenericOver_fin hinf hB r
  exact ⟨a ∘ e, AlgebraicIndependent.comp ha e e.injective⟩

lemma IsGenericOver.exists_algEquiv_fixing_apply_eq [IsAlgClosed κ] {ι : Type} [Finite ι] {a a' : ι → κ} (h : IsGenericOver k B a)
    (h' : IsGenericOver k B a') : ∃ τ : κ ≃ₐ[k] κ, (∀ c ∈ B, τ c = c) ∧ ∀ i, τ (a i) = a' i := by
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq (K := IntermediateField.adjoin k B)
    (R := MvPolynomial ι (IntermediateField.adjoin k B))
    (by rw [MvPolynomial.trdeg_of_isDomain]; simpa using Cardinal.lt_aleph0_of_finite ι)
    (MvPolynomial.aeval a) (MvPolynomial.aeval a') h h'
  refine ⟨τ.restrictScalars k, fun c hc => τ.commutes ⟨c, IntermediateField.subset_adjoin k B hc⟩,
    fun i => by simpa using hτ (MvPolynomial.X i)⟩

end Desingularization.AbsorbingWords.GenericWords

end WordGroupGeneric

section LegalWord

open Set

namespace Desingularization.AbsorbingWords.GenericWords
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

abbrev Letter (I κ : Type*) (N : ℕ) := ((I × Bool) × (Fin N → κ)) ⊕ κ

def applyLetter (R : S.AdditiveFamily i₀ j₀) : Letter I κ N → Y → Y
  | .inl (l, c), y => S.mv l c y
  | .inr s, y => R.rho s y

def IsLegalLetter (S : MoveSystem k κ 𝒜 Y Ξ I N n) : Letter I κ N → Y → Prop
  | .inl (_, c), y => S.IsLegal y c
  | .inr _, _ => True

def runWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Y
  | [], y => y
  | t :: w, y => runWord R w (applyLetter R t y)

def IsLegalWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Prop
  | [], _ => True
  | t :: w, y => IsLegalLetter S t y ∧ IsLegalWord R w (applyLetter R t y)

def letterInv : Letter I κ N → Letter I κ N
  | .inl ((i, b), c) => .inl ((i, !b), c)
  | .inr s => .inr (-s)

def wordInv (w : List (Letter I κ N)) : List (Letter I κ N) := (w.map letterInv).reverse

def mapLetter (τ : κ ≃ₐ[k] κ) : Letter I κ N → Letter I κ N
  | .inl (l, c) => .inl (l, fun j => τ (c j))
  | .inr s => .inr (τ s)

variable {R : S.AdditiveFamily i₀ j₀} {w w' u : List (Letter I κ N)} {y y' y₀ : Y} {t : Letter I κ N} {x : Ξ}
  {γ γ' P : Equiv.Perm Y}

lemma runWord_append (w w' : List (Letter I κ N)) (y : Y) : runWord R (w ++ w') y = runWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons t w ih => exact ih _

lemma isLegalWord_append : IsLegalWord R (w ++ w') y ↔ IsLegalWord R w y ∧ IsLegalWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => simp [IsLegalWord, runWord]
  | cons t w ih => simp [IsLegalWord, runWord, ih, and_assoc]

lemma letterInv_letterInv (t : Letter I κ N) : letterInv (letterInv t) = t := by
  rcases t with ⟨⟨i, b⟩, c⟩ | s <;> simp [letterInv]

lemma wordInv_wordInv (w : List (Letter I κ N)) : wordInv (wordInv w) = w := by
  simp [wordInv, List.map_reverse, Function.comp_def, letterInv_letterInv]

lemma wordInv_cons (t : Letter I κ N) (w : List (Letter I κ N)) : wordInv (t :: w) = wordInv w ++ [letterInv t] := by
  simp [wordInv]

lemma mapLetter_letterInv (τ : κ ≃ₐ[k] κ) (t : Letter I κ N) : mapLetter τ (letterInv t) = letterInv (mapLetter τ t) := by
  rcases t with ⟨⟨i, b⟩, c⟩ | s <;> simp [letterInv, mapLetter]

lemma map_wordInv (τ : κ ≃ₐ[k] κ) (w : List (Letter I κ N)) :
    (wordInv w).map (mapLetter τ) = wordInv (w.map (mapLetter τ)) := by
  simp [wordInv, List.map_reverse, Function.comp_def, mapLetter_letterInv]

lemma mapLetter_one (t : Letter I κ N) : mapLetter (1 : κ ≃ₐ[k] κ) t = t := by
  rcases t with ⟨l, c⟩ | s <;> simp [mapLetter]

lemma defField_smul_subset_image (S : MoveSystem k κ 𝒜 Y Ξ I N n) (g : 𝒜) (x : Ξ) :
    (S.L (g • x) : Set κ) ⊆ S.res g '' S.L x := by
  intro c hc
  have := S.L_smul g⁻¹ _ c hc
  rw [inv_smul_smul] at this
  refine ⟨_, this, ?_⟩
  rw [← AlgEquiv.mul_apply, ← map_mul]; simp

lemma isGenericOver_smul {ι : Type*} [Finite ι] {a : ι → κ} (g : 𝒜) (h : IsGenericOver k (S.L x : Set κ) a) :
    IsGenericOver k (S.L (g • x) : Set κ) fun j => S.res g (a j) := by
  refine (h.map_algEquiv (S.L_fin x) (S.res g)).of_subset_closure ?_ (subset_closure_of_subset rfl (defField_smul_subset_image S g x))
  rw [← Matroid.eRk_ne_top_iff]
  exact (AlgebraicClosureMatroid.eRk_image_of_injective (S.res g).toAlgHom (S.res g).injective _).trans_ne
    (S.L_fin x).eRk_lt_top.ne

lemma applyLetter_smul (g : 𝒜) (h : IsLegalLetter S t y) :
    IsLegalLetter S (mapLetter (S.res g) t) (g • y) ∧ g • applyLetter R t y = applyLetter R (mapLetter (S.res g) t) (g • y) := by
  rcases t with ⟨l, c⟩ | s
  · refine ⟨?_, S.mv_smul g l c y h⟩
    change AlgebraicIndependent _ _
    rw [S.xi_smul, ← isGenericOver_intermediateField_iff]
    exact isGenericOver_smul g ((isGenericOver_intermediateField_iff _ _).2 h)
  · exact ⟨trivial, R.rho_smul g s y⟩

lemma IsLegalWord.smul (g : 𝒜) (h : IsLegalWord R w y) : IsLegalWord R (w.map (mapLetter (S.res g))) (g • y) ∧
    g • runWord R w y = runWord R (w.map (mapLetter (S.res g))) (g • y) := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := applyLetter_smul (R := R) g h.1
    obtain ⟨h3, h4⟩ := ih h.2
    simp only [List.map_cons, IsLegalWord, runWord, ← h2]
    exact ⟨⟨h1, h3⟩, h4⟩

lemma IsLegalWord.smul_of_mem_fiberGroup {g : 𝒜} (hg : g ∈ S.Gp) (h : IsLegalWord R w y) : IsLegalWord R w (g • y) ∧
    g • runWord R w y = runWord R w (g • y) := by
  have := h.smul g
  rwa [S.Gp_res g hg, show mapLetter (1 : κ ≃ₐ[k] κ) = id from funext mapLetter_one, List.map_id] at this

lemma IsLegalWord.of_index_eq (h : IsLegalWord R w y) (e : S.xi y' = S.xi y) :
    IsLegalWord R w y' ∧ S.xi (runWord R w y') = S.xi (runWord R w y) := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' e.symm
  obtain ⟨h1, h2⟩ := h.smul_of_mem_fiberGroup hg
  exact ⟨h1, by rw [← h2, S.xi_smul, S.Gp_xi g hg]⟩

lemma applyLetter_letterInv (h : IsLegalLetter S t y) :
    IsLegalLetter S (letterInv t) (applyLetter R t y) ∧ applyLetter R (letterInv t) (applyLetter R t y) = y := by
  rcases t with ⟨⟨i, b⟩, c⟩ | s
  · exact ⟨S.legal_mv _ c y h, S.mv_inv i b c y h⟩
  · refine ⟨trivial, ?_⟩
    change R.rho (-s) (R.rho s y) = y
    rw [← R.rho_add, neg_add_cancel, R.rho_zero]

lemma IsLegalWord.wordInv (h : IsLegalWord R w y) :
    IsLegalWord R (Desingularization.AbsorbingWords.GenericWords.wordInv w) (runWord R w y) ∧ runWord R (Desingularization.AbsorbingWords.GenericWords.wordInv w) (runWord R w y) = y := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := applyLetter_letterInv (R := R) h.1
    obtain ⟨h3, h4⟩ := ih h.2
    simp only [wordInv_cons, isLegalWord_append, runWord_append, IsLegalWord, runWord, h4]
    exact ⟨⟨h3, h1, trivial⟩, h2⟩

lemma IsLegalWord.wordInv_of_index_eq (h : IsLegalWord R w y) (e : S.xi y' = S.xi (runWord R w y)) :
    IsLegalWord R (Desingularization.AbsorbingWords.GenericWords.wordInv w) y' ∧ S.xi (runWord R (Desingularization.AbsorbingWords.GenericWords.wordInv w) y') = S.xi y ∧
      runWord R w (runWord R (Desingularization.AbsorbingWords.GenericWords.wordInv w) y') = y' := by
  obtain ⟨h1, h2⟩ := h.wordInv.1.of_index_eq e
  have := h1.wordInv.2
  rw [wordInv_wordInv] at this
  exact ⟨h1, by rw [h2, h.wordInv.2], this⟩

def AgreesOnFiber (R : S.AdditiveFamily i₀ j₀) (w : List (Letter I κ N)) (y₀ : Y) (P : Equiv.Perm Y) : Prop :=
  ∀ y, S.xi y = S.xi y₀ → P y = runWord R w y

lemma exists_agreesOnFiber (h : IsLegalWord R w y₀) : ∃ P, AgreesOnFiber R w y₀ P ∧
    ∀ y, S.xi y ≠ S.xi y₀ → S.xi y ≠ S.xi (runWord R w y₀) → P y = y := by
  classical
  refine ⟨⟨fun y => if S.xi y = S.xi y₀ then runWord R w y else
      if S.xi y = S.xi (runWord R w y₀) then runWord R (wordInv w) y else y,
    fun y => if S.xi y = S.xi (runWord R w y₀) then runWord R (wordInv w) y else
      if S.xi y = S.xi y₀ then runWord R w y else y, fun y => ?_, fun y => ?_⟩,
    fun y e => if_pos e, fun y e e' => (if_neg e).trans (if_neg e')⟩
  · by_cases e : S.xi y = S.xi y₀
    · simp only [if_pos e, if_pos (h.of_index_eq e).2, (h.of_index_eq e).1.wordInv.2]
    · by_cases e' : S.xi y = S.xi (runWord R w y₀)
      · obtain ⟨-, h2, h3⟩ := h.wordInv_of_index_eq e'
        have : ¬ S.xi (runWord R (wordInv w) y) = S.xi (runWord R w y₀) := fun q => e (by rw [e', ← q, h2])
        simp only [if_neg e, if_pos e', if_neg this, if_pos h2, h3]
      · simp only [if_neg e, if_neg e']
  · by_cases e' : S.xi y = S.xi (runWord R w y₀)
    · obtain ⟨-, h2, h3⟩ := h.wordInv_of_index_eq e'
      simp only [if_pos e', if_pos h2, h3]
    · by_cases e : S.xi y = S.xi y₀
      · have : ¬ S.xi (runWord R w y) = S.xi y₀ := fun q => e' (by rw [e, ← q, (h.of_index_eq e).2])
        simp only [if_neg e', if_pos e, if_neg this, if_pos (h.of_index_eq e).2, (h.of_index_eq e).1.wordInv.2]
      · simp only [if_neg e, if_neg e']

lemma AgreesOnFiber.wordInv (h : IsLegalWord R w y₀) (hP : AgreesOnFiber R w y₀ P) : AgreesOnFiber R (Desingularization.AbsorbingWords.GenericWords.wordInv w) (runWord R w y₀) P⁻¹ := by
  intro y e
  obtain ⟨-, h2, h3⟩ := h.wordInv_of_index_eq e
  rw [Equiv.Perm.inv_eq_iff_eq, hP _ h2, h3]

def IsLegalLoop (R : S.AdditiveFamily i₀ j₀) (x : Ξ) (w : List (Letter I κ N)) (γ : Equiv.Perm Y) : Prop :=
  (∀ y, S.xi y = x → IsLegalWord R w y ∧ γ y = runWord R w y) ∧ ∀ y, S.xi y ≠ x → γ y = y

lemma IsLegalLoop.index_apply (h : IsLegalLoop R x w γ) (e : S.xi y = x) : S.xi (γ y) = x := by
  by_contra q
  exact q (by rw [γ.injective (h.2 _ q), e])

lemma exists_isLegalLoop (h : IsLegalWord R w y₀) (e : S.xi (runWord R w y₀) = S.xi y₀) :
    ∃ γ, IsLegalLoop R (S.xi y₀) w γ := by
  obtain ⟨P, h1, h2⟩ := exists_agreesOnFiber h
  exact ⟨P, fun y q => ⟨(h.of_index_eq q).1, h1 y q⟩, fun y q => h2 y q (e ▸ q)⟩

lemma IsLegalLoop.eq_of_runWord_eq (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ')
    (e : ∀ y, S.xi y = x → runWord R w y = runWord R w' y) : γ = γ' := by
  ext y
  by_cases q : S.xi y = x
  · rw [(h.1 y q).2, (h'.1 y q).2, e y q]
  · rw [h.2 y q, h'.2 y q]

lemma IsLegalLoop.append (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ') : IsLegalLoop R x (w ++ w') (γ' * γ) := by
  refine ⟨fun y q => ?_, fun y q => by rw [Equiv.Perm.mul_apply, h.2 y q, h'.2 y q]⟩
  obtain ⟨h1, h2⟩ := h.1 y q
  obtain ⟨h3, h4⟩ := h'.1 _ (h.index_apply q)
  rw [isLegalWord_append, runWord_append, ← h2]
  exact ⟨⟨h1, h3⟩, h4⟩

lemma IsLegalLoop.inv (h : IsLegalLoop R x w γ) : IsLegalLoop R x (wordInv w) γ⁻¹ := by
  refine ⟨fun y q => ?_, fun y q => by rw [Equiv.Perm.inv_eq_iff_eq, h.2 y q]⟩
  obtain ⟨h1, h2⟩ := h.1 y q
  have e : S.xi y = S.xi (runWord R w y) := by rw [← h2, h.index_apply q, q]
  refine ⟨(h1.wordInv_of_index_eq e).1, AgreesOnFiber.wordInv h1 (fun z hz => (h.1 z (hz.trans q)).2) y e⟩

lemma IsLegalLoop.conj (hu : IsLegalWord R u y₀) (hP : AgreesOnFiber R u y₀ P) (h : IsLegalLoop R (S.xi (runWord R u y₀)) w γ) :
    IsLegalLoop R (S.xi y₀) (u ++ (w ++ wordInv u)) (P⁻¹ * γ * P) := by
  refine ⟨fun y q => ?_, fun y q => ?_⟩
  · obtain ⟨h1, h2⟩ := hu.of_index_eq q
    obtain ⟨h3, h4⟩ := h.1 _ h2
    have h5 := h.index_apply h2
    simp only [isLegalWord_append, runWord_append, Equiv.Perm.mul_apply, hP y q, ← h4]
    exact ⟨⟨h1, h3, (hu.wordInv_of_index_eq h5).1⟩, hP.wordInv hu _ h5⟩
  · have : S.xi (P y) ≠ S.xi (runWord R u y₀) := fun e => q (by
      have := hP.wordInv hu _ e
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
      rw [this, (hu.wordInv_of_index_eq e).2.1])
    simp [h.2 _ this]

def permConj (g : 𝒜) : Equiv.Perm Y ≃* Equiv.Perm Y := MulAut.conj (MulAction.toPermHom 𝒜 Y g)

lemma permConj_apply (g : 𝒜) (γ : Equiv.Perm Y) (y : Y) : permConj g γ y = g • γ (g⁻¹ • y) := rfl

lemma permConj_permConj_inv (g : 𝒜) (γ : Equiv.Perm Y) : permConj g (permConj g⁻¹ γ) = γ := by
  ext y; simp [permConj_apply]

lemma IsLegalLoop.eq_of_runWord_base_eq (h : IsLegalLoop R (S.xi y₀) w γ) (h' : IsLegalLoop R (S.xi y₀) w' γ')
    (e : runWord R w y₀ = runWord R w' y₀) : γ = γ' := by
  refine h.eq_of_runWord_eq h' fun y q => ?_
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y₀ y q.symm
  rw [← ((h.1 y₀ rfl).1.smul_of_mem_fiberGroup hg).2, ← ((h'.1 y₀ rfl).1.smul_of_mem_fiberGroup hg).2, e]

lemma IsLegalLoop.smul (g : 𝒜) (h : IsLegalLoop R x w γ) : IsLegalLoop R (g • x) (w.map (mapLetter (S.res g)))
    (permConj g γ) := by
  have e : ∀ y : Y, permConj g γ y = g • γ (g⁻¹ • y) := fun y => rfl
  refine ⟨fun y q => ?_, fun y q => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 (g⁻¹ • y) (by rw [S.xi_smul, q, inv_smul_smul])
    have := h1.smul g
    rw [smul_inv_smul] at this
    rw [e, h2]
    exact this
  · rw [e, h.2, smul_inv_smul]
    intro q'
    exact q (by rw [← q', ← S.xi_smul, smul_inv_smul])

end Desingularization.AbsorbingWords.GenericWords

end LegalWord

open Set

namespace Desingularization.AbsorbingWords.GenericWords
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I}

lemma isGenericFamilyOver_iff_isGenericOver {J : Type*} {α : J → Fin N → κ} :
    IsGenericFamilyOver k B α ↔ IsGenericOver k B fun x : J × Fin N => α x.1 x.2 := Iff.rfl

lemma isRkFinite_blockCoordinateRange {J : Type*} [Finite J] (α : J → Fin N → κ) :
    (AlgebraicIndependent.matroid k κ).IsRkFinite (blockCoordinateRange α) := isRkFinite_range _

def conjugatingWord (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) : List (Letter I κ N) :=
  List.ofFn fun j => .inl (ℓ j, a j)

lemma conjugatingWord_succ (ℓ : Fin (r + 1) → I × Bool) (a : Fin (r + 1) → Fin N → κ) :
    conjugatingWord ℓ a = .inl (ℓ 0, a 0) :: conjugatingWord (fun j => ℓ j.succ) fun j => a j.succ := by
  simp [conjugatingWord, List.ofFn_succ]

lemma map_mapLetter_conjugatingWord (τ : κ ≃ₐ[k] κ) (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) :
    (conjugatingWord ℓ a).map (mapLetter τ) = conjugatingWord ℓ fun j m => τ (a j m) := by
  simp [conjugatingWord, List.map_ofFn, Function.comp_def, mapLetter]

lemma isLegalWord_conjugatingWord (h : IsGenericFamilyOver k (S.L (S.xi y)) a) : IsLegalWord R (conjugatingWord ℓ a) y ∧
    (S.L (S.xi (runWord R (conjugatingWord ℓ a) y)) : Set κ) ⊆
      (AlgebraicIndependent.matroid k κ).closure (S.L (S.xi y) ∪ blockCoordinateRange a) := by
  induction r generalizing y with
  | zero => exact ⟨trivial, subset_closure_of_subset rfl subset_union_left⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := S.isLegal_and_isGenericFamilyOver_tail (ℓ 0) h
    obtain ⟨h3, h4⟩ := ih (ℓ := fun j => ℓ j.succ) h2
    rw [conjugatingWord_succ]
    refine ⟨⟨h1, h3⟩, subset_closure_trans h4 (union_subset (subset_closure_mono (S.defField_move_subset_closure _ h1) ?_)
      (subset_closure_of_subset rfl ?_))⟩
    · exact union_subset_union_right _ (range_subset_blockCoordinateRange a 0)
    · rintro _ ⟨p, rfl⟩
      exact Or.inr (mem_blockCoordinateRange a _ _)

def conjugateWord (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) (t : Letter I κ N) : List (Letter I κ N) :=
  conjugatingWord ℓ a ++ ([t] ++ wordInv (conjugatingWord ℓ a))

lemma map_mapLetter_conjugateWord (τ : κ ≃ₐ[k] κ) (t : Letter I κ N) :
    (conjugateWord ℓ a t).map (mapLetter τ) = conjugateWord ℓ (fun j m => τ (a j m)) (mapLetter τ t) := by
  simp [conjugateWord, map_wordInv, map_mapLetter_conjugatingWord]

lemma runWord_conjugateWord (t : Letter I κ N) (y : Y) :
    runWord R (conjugateWord ℓ a t) y = runWord R (wordInv (conjugatingWord ℓ a)) (applyLetter R t (runWord R (conjugatingWord ℓ a) y)) := by
  simp only [conjugateWord, runWord_append, runWord]

lemma exists_isLegalLoop_conjugateWord {t : Letter I κ N} (h : IsGenericFamilyOver k (S.L (S.xi y₀)) a) (ht : IsLegalLetter S t (runWord R (conjugatingWord ℓ a) y₀))
    (e : S.xi (applyLetter R t (runWord R (conjugatingWord ℓ a) y₀)) = S.xi (runWord R (conjugatingWord ℓ a) y₀)) :
    ∃ γ, IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t) γ := by
  have hu := (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) h).1
  obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
  obtain ⟨γ, hγ⟩ := exists_isLegalLoop (R := R) (w := [t]) ⟨ht, trivial⟩ e
  exact ⟨_, hγ.conj hu hP⟩

lemma mul_eq_of_isLegalLoop_conjugateWord {t t' t'' : Letter I κ N} {γ'' : Equiv.Perm Y} (h : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t) γ)
    (h' : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t') γ') (h'' : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t'') γ'')
    (e : S.xi (applyLetter R t' (runWord R (conjugatingWord ℓ a) y₀)) = S.xi (runWord R (conjugatingWord ℓ a) y₀))
    (e' : applyLetter R t (applyLetter R t' (runWord R (conjugatingWord ℓ a) y₀)) = applyLetter R t'' (runWord R (conjugatingWord ℓ a) y₀)) :
    γ * γ' = γ'' := by
  refine (h'.append h).eq_of_runWord_base_eq h'' ?_
  have hu : IsLegalWord R (conjugatingWord ℓ a) y₀ := (isLegalWord_append.1 (h.1 y₀ rfl).1).1
  rw [runWord_append, runWord_conjugateWord, runWord_conjugateWord, runWord_conjugateWord, (hu.wordInv_of_index_eq e).2.2, e']

variable (R) in
def genericConjugateLoops (x : Ξ) (B : Set κ) (ℓ : Fin r → I × Bool) (i : I) : Set (Equiv.Perm Y) :=
  {γ | ∃ a b, IsGenericFamilyOver k B a ∧ IsGenericOver k (B ∪ blockCoordinateRange a) b ∧ IsLegalLoop R x (conjugateWord ℓ a (.inl ((i, true), b))) γ}

lemma genericConjugateLoops_subset_of_subset_closure (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : B' ⊆ (AlgebraicIndependent.matroid k κ).closure B) :
    genericConjugateLoops R x B ℓ i ⊆ genericConjugateLoops R x B' ℓ i := by
  rintro γ ⟨a, b, h1, h2, h3⟩
  exact ⟨a, b, IsGenericOver.of_subset_closure h1 hB h, h2.of_subset_closure (hB.union (isRkFinite_blockCoordinateRange a))
    (union_subset (subset_closure_mono h subset_union_left) (subset_closure_of_subset rfl subset_union_right)), h3⟩

lemma permConj_mem_genericConjugateLoops_smul (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (g : 𝒜)
    (h : γ ∈ genericConjugateLoops R x B ℓ i) :
    permConj g γ ∈ genericConjugateLoops R (g • x) (S.res g '' B) ℓ i := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨fun j m => S.res g (a j m), fun m => S.res g (b m), IsGenericOver.map_algEquiv hB h1 _, ?_, ?_⟩
  · have := h2.map_algEquiv (hB.union (isRkFinite_blockCoordinateRange a)) (S.res g)
    rwa [image_union, blockCoordinateRange, ← range_comp] at this
  · have := h3.smul g
    rwa [map_mapLetter_conjugateWord] at this

lemma algebraicIndependent_defField_runWord_conjugatingWord (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B)
    (h1 : IsGenericFamilyOver k B a) {ι : Type*} [Finite ι] {c : ι → κ} (h2 : IsGenericOver k (B ∪ blockCoordinateRange a) c) :
    AlgebraicIndependent (S.L (S.xi (runWord R (conjugatingWord ℓ a) y₀))) c := by
  rw [← isGenericOver_intermediateField_iff]
  exact h2.of_subset_closure (hB.union (isRkFinite_blockCoordinateRange a)) (subset_closure_trans (isLegalWord_conjugatingWord (IsGenericOver.of_subset_closure h1 hB hL)).2
    (union_subset (subset_closure_mono hL subset_union_left) (subset_closure_of_subset rfl subset_union_right)))

lemma exists_isLegalLoop_conjugateWord_of_isGenericOver (hi : S.MovePreservesIndex i) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B)
    (h1 : IsGenericFamilyOver k B a) (h2 : IsGenericOver k (B ∪ blockCoordinateRange a) b) :
    ∃ γ, IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a (.inl ((i, true), b))) γ :=
  exists_isLegalLoop_conjugateWord (IsGenericOver.of_subset_closure h1 hB hL) (algebraicIndependent_defField_runWord_conjugatingWord hB hL h1 h2) (hi _ _ (algebraicIndependent_defField_runWord_conjugatingWord hB hL h1 h2))

lemma genericConjugateLoops_nonempty (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B) :
    (genericConjugateLoops R (S.xi y₀) B ℓ i).Nonempty := by
  obtain ⟨c, hc⟩ := exists_isGenericOver (ι := Fin r × Fin N) hinf hB
  have h1 : IsGenericFamilyOver k B fun j m => c (j, m) := hc
  obtain ⟨b, hb⟩ := exists_isGenericOver (ι := Fin N) hinf (hB.union (isRkFinite_blockCoordinateRange fun j m => c (j, m)))
  obtain ⟨γ, h⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hB hL h1 hb
  exact ⟨γ, _, _, h1, hb, h⟩

lemma exists_smul_eq_permConj_of_mem_genericConjugateLoops [IsAlgClosed κ] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B)
    (h : γ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) (h' : γ' ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    ∃ g : 𝒜, g • y₀ = y₀ ∧ (∀ c ∈ B, S.res g c = c) ∧ permConj g γ = γ' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  obtain ⟨τ, e1, e2⟩ := (IsGenericOver.of_range_eq_union hB h1 h2 (Sum.elim_range _ _) (by simp)).exists_algEquiv_fixing_apply_eq
    (IsGenericOver.of_range_eq_union hB h1' h2' (Sum.elim_range _ _) (by simp))
  obtain ⟨g, hg, rfl⟩ := S.lift y₀ τ fun c hc => e1 c (hL hc)
  refine ⟨g, hg, e1, ?_⟩
  have := h3.smul g
  rw [map_mapLetter_conjugateWord, ← S.xi_smul, hg] at this
  refine this.eq_of_runWord_eq h3' fun y _ => ?_
  rw [show (fun j m => S.res g (a j m)) = a' from funext₂ fun j m => e2 (.inl (j, m)), mapLetter,
    show (fun m => S.res g (b m)) = b' from funext fun m => e2 (.inr m)]

lemma exists_eq_mul_inv_of_mem_genericConjugateLoops (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hG : S.MovesCompose i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B)
    (h : γ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    ∃ γ₁ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i, ∃ γ₂ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i, γ = γ₁ * γ₂⁻¹ := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have f1 := hB.union (isRkFinite_blockCoordinateRange a)
  obtain ⟨c, hc⟩ := exists_isGenericOver (ι := Fin N) hinf (f1.union (isRkFinite_range b))
  obtain ⟨hc1, hb⟩ := h2.symm f1 hc
  have hcb : IsGenericOver k (B ∪ blockCoordinateRange a) (Sum.elim c b) := hc1.of_range_eq_union f1 hb (Sum.elim_range _ _) (by simp)
  obtain ⟨m, m1, m2, m3⟩ := hG (runWord R (conjugatingWord ℓ a) y₀) c b (algebraicIndependent_defField_runWord_conjugatingWord hB hL h1 hcb)
  have hL' := subset_closure_trans (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) (IsGenericOver.of_subset_closure h1 hB hL)).2
    (union_subset (subset_closure_mono hL subset_union_left) (subset_closure_of_subset rfl subset_union_right) :
      _ ⊆ (AlgebraicIndependent.matroid k κ).closure (B ∪ blockCoordinateRange a))
  have ex := ((isGenericOver_intermediateField_iff _ _).2 m2).range_subset_closure_of_range_subset_closure (b := Sum.elim c b) (S.L_fin _) (by
    rw [Sum.elim_range, Sum.elim_range]
    refine union_subset (subset_closure_of_subset rfl (subset_union_left.trans subset_union_left)) ?_
    rintro _ ⟨j, rfl⟩
    rw [union_comm]
    exact sup_adjoin_subset_closure _ _ (m1 j))
  have hm : IsGenericOver k (B ∪ blockCoordinateRange a) m := (hcb.and_of_range_subset_closure (a := m) (b := c) f1 (subset_closure_trans ex
    (union_subset (subset_closure_mono hL' subset_union_right)
      (subset_closure_of_subset rfl (by rw [Sum.elim_range]; exact subset_union_left)))) (by simp)).1
  obtain ⟨γ₁, g1⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hB hL h1 hm
  obtain ⟨γ₂, g2⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hB hL h1 hc1
  refine ⟨γ₁, ⟨a, m, h1, hm, g1⟩, γ₂, ⟨a, c, h1, hc1, g2⟩, ?_⟩
  rw [← mul_eq_of_isLegalLoop_conjugateWord h3 g2 g1 (hi _ _ (algebraicIndependent_defField_runWord_conjugatingWord hB hL h1 hc1)) m3, mul_inv_cancel_right]

end Desingularization.AbsorbingWords.GenericWords
