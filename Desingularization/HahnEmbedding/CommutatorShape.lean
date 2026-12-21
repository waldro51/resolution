module

public import Desingularization.HahnEmbedding.GenericConjugateSubgroup
public import Desingularization.HahnEmbedding.CentralIteratedCommutator

@[expose] public section

section GenericConjugateSubgroupMembership

open Set

namespace Desingularization.AbsorbingWords.GenericWords
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I} {T : Set I}

lemma permConj_mem_genericConjugateSubgroup_smul (g : 𝒜) (h : γ ∈ genericConjugateSubgroup R T x) : permConj g γ ∈ genericConjugateSubgroup R T (g • x) := by
  have : genericConjugateSubgroup R T x ≤ (genericConjugateSubgroup R T (g • x)).comap (permConj g).toMonoidHom := by
    rw [genericConjugateSubgroup, Subgroup.closure_le]
    rintro γ ⟨r, ℓ, i, hi, h⟩
    have := permConj_mem_genericConjugateLoops_smul (S.L_fin x) g h
    rw [← S.defField_smul] at this
    exact Subgroup.subset_closure ⟨r, ℓ, i, hi, this⟩
  exact this h

lemma mem_genericConjugateSubgroup_iff_permConj_mem_smul (g : 𝒜) : γ ∈ genericConjugateSubgroup R T x ↔ permConj g γ ∈ genericConjugateSubgroup R T (g • x) := by
  refine ⟨permConj_mem_genericConjugateSubgroup_smul g, fun h => ?_⟩
  have := permConj_mem_genericConjugateSubgroup_smul g⁻¹ h
  have e := permConj_permConj_inv g⁻¹ γ
  rw [inv_inv] at e
  rwa [inv_smul_smul, e] at this

lemma genericConjugateSubgroup_mono {T' : Set I} (h : T ⊆ T') : genericConjugateSubgroup R T x ≤ genericConjugateSubgroup R T' x :=
  Subgroup.closure_mono fun _ ⟨r, ℓ, i, hi, hz⟩ => ⟨r, ℓ, i, h hi, hz⟩

lemma inv_mul_mul_mem_genericConjugateSubgroup_nil (hP : AgreesOnFiber R [] y₀ P) (h : γ ∈ genericConjugateSubgroup R T (S.xi y₀)) :
    P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.xi y₀) := by
  refine conj_mem_of_mem_closure ?_ h
  rintro γ ⟨r, ℓ, i, hi, a, b, h1, h2, h3⟩
  refine Subgroup.subset_closure ⟨r, ℓ, i, hi, a, b, h1, h2, ?_⟩
  simpa [wordInv] using IsLegalLoop.conj (u := []) trivial hP h3

def AllMoves (w : List (Letter I κ N)) : Prop := ∀ t ∈ w, t.isLeft

lemma AllMoves.wordInv {w : List (Letter I κ N)} (h : AllMoves w) : AllMoves (Desingularization.AbsorbingWords.GenericWords.wordInv w) := by
  intro t ht
  simp only [Desingularization.AbsorbingWords.GenericWords.wordInv, List.mem_reverse, List.mem_map] at ht
  obtain ⟨t, ht, rfl⟩ := ht
  have := h t ht
  rcases t with ⟨⟨i, b⟩, c⟩ | s
  · rfl
  · simp at this

lemma allMoves_conjugatingWord : AllMoves (conjugatingWord ℓ a) := by
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
  rfl

lemma allMoves_conjugateWord_inl {p : (I × Bool) × (Fin N → κ)} : AllMoves (conjugateWord ℓ a (.inl p)) := by
  intro t ht
  simp only [conjugateWord, List.mem_append, List.mem_singleton] at ht
  rcases ht with h | rfl | h
  exacts [allMoves_conjugatingWord t h, rfl, allMoves_conjugatingWord.wordInv t h]

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
  (hG : ∀ i, S.MovesCompose i)
include hinf hG

lemma inv_mul_mul_mem_genericConjugateSubgroup_move (hT : ∀ i ∈ T, S.MovePreservesIndex i) {l : I × Bool} {c : Fin N → κ}
    (hc : S.IsLegal y₀ c) (hP : AgreesOnFiber R [.inl (l, c)] y₀ P) (h : γ ∈ genericConjugateSubgroup R T (S.xi (S.mv l c y₀))) :
    P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.xi y₀) := by
  have fL := S.L_fin (S.xi y₀)
  have f1 := fL.union (isRkFinite_range c)
  have fB := (S.L_fin (S.xi (S.mv l c y₀))).union f1
  rw [genericConjugateSubgroup_eq_closure hinf hT hG fB subset_union_left] at h
  refine conj_mem_of_mem_closure ?_ h
  rintro γ ⟨r, ℓ, i, hi, a, b, h1, h2, h3⟩
  refine Subgroup.subset_closure ⟨r + 1, Fin.cons l ℓ, i, hi, Fin.cons c a, b, ?_, ?_, ?_⟩
  · exact (isGenericFamilyOver_succ_iff fL).2 ⟨(isGenericOver_intermediateField_iff _ _).2 hc, IsGenericOver.of_subset_closure h1 fB (subset_closure_of_subset rfl subset_union_right)⟩
  · refine h2.of_subset_closure (fB.union (isRkFinite_blockCoordinateRange a)) (subset_closure_of_subset rfl (union_subset
      (fun z hz => .inl (.inr (.inl hz))) ?_))
    rintro _ ⟨⟨j, m⟩, rfl⟩
    induction j using Fin.cases with
    | zero => exact .inl (.inr (.inr ⟨m, rfl⟩))
    | succ j => exact .inr (mem_blockCoordinateRange a j m)
  · have := IsLegalLoop.conj (u := [.inl (l, c)]) ⟨hc, trivial⟩ hP h3
    convert this using 1
    simp [conjugateWord, conjugatingWord_succ, wordInv]

lemma inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord (hT : ∀ i ∈ T, S.MovePreservesIndex i) {u : List (Letter I κ N)} (hl : AllMoves u) (hu : IsLegalWord R u y₀)
    (hP : AgreesOnFiber R u y₀ P) (h : γ ∈ genericConjugateSubgroup R T (S.xi (runWord R u y₀))) : P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.xi y₀) := by
  induction u generalizing y₀ P with
  | nil => exact inv_mul_mul_mem_genericConjugateSubgroup_nil hP h
  | cons t u ih =>
    have h1 : IsLegalWord R [t] y₀ := ⟨hu.1, trivial⟩
    obtain ⟨Q, hQ, -⟩ := exists_agreesOnFiber h1
    have h2 : AgreesOnFiber R u (applyLetter R t y₀) (P * Q⁻¹) := fun z hz => by
      obtain ⟨-, e1, e2⟩ := h1.wordInv_of_index_eq (y' := z) hz
      rw [Equiv.Perm.mul_apply, hQ.wordInv h1 z hz, hP _ e1]
      exact congrArg (runWord R u) e2
    have h3 := ih (fun t ht => hl t (by simp [ht])) hu.2 h2 h
    obtain ⟨⟨l, c⟩, rfl⟩ := Sum.isLeft_iff.1 (hl t (by simp))
    have := inv_mul_mul_mem_genericConjugateSubgroup_move hinf hG hT hu.1 hQ h3
    simpa [mul_assoc] using this

lemma mul_mul_inv_mem_genericConjugateSubgroup {T' : Set I} (hT : ∀ i ∈ T, S.MovePreservesIndex i) (h' : γ' ∈ genericConjugateSubgroup R T' (S.xi y₀))
    (h : γ ∈ genericConjugateSubgroup R T (S.xi y₀)) : γ' * γ * γ'⁻¹ ∈ genericConjugateSubgroup R T (S.xi y₀) := by
  have key : ∀ {w P}, AllMoves w → IsLegalLoop R (S.xi y₀) w P → ∀ γ ∈ genericConjugateSubgroup R T (S.xi y₀),
      P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.xi y₀) := fun {w P} hw hP γ h =>
    inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord hinf hG hT hw (hP.1 _ rfl).1 (fun y hy => (hP.1 y hy).2)
      (by rwa [← (hP.1 _ rfl).2, hP.index_apply rfl])
  have : genericConjugateSubgroup R T' (S.xi y₀) ≤ Subgroup.normalizer (genericConjugateSubgroup R T (S.xi y₀)) := by
    rw [genericConjugateSubgroup, Subgroup.closure_le]
    rintro P ⟨r, ℓ, i, hi, a, b, -, -, h3⟩
    refine Subgroup.mem_normalizer_iff.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · simpa using key allMoves_conjugateWord_inl.wordInv h3.inv z hz
    · simpa [mul_assoc] using key allMoves_conjugateWord_inl h3 _ hz
  exact (Subgroup.mem_normalizer_iff.1 (this h') γ).1 h

omit [IsAlgClosed κ] hinf hG in
lemma movePreservesIndex_of_additiveFamily (R : S.AdditiveFamily i₀ j₀) : S.MovePreservesIndex i₀ := fun y a h => by rw [R.rho_mv y a h, R.rho_xi]

omit [IsAlgClosed κ] hG in
lemma mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord {s : κ} (h1 : IsGenericFamilyOver k (S.L (S.xi y₀)) a) (h : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a (.inr s)) γ) :
    γ ∈ genericConjugateSubgroup R {i₀} (S.xi y₀) := by
  have fL := S.L_fin (S.xi y₀)
  have f1 := fL.union (isRkFinite_blockCoordinateRange a)
  have f2 := f1.union ((AlgebraicIndependent.matroid k κ).isRkFinite_of_finite
    (finite_singleton s))
  obtain ⟨b, hb⟩ := exists_isGenericOver (ι := Fin N) hinf f2
  have hb' : IsGenericOver k (S.L (S.xi y₀) ∪ blockCoordinateRange a ∪ {s}) fun j => s + b j := by
    refine (hb.and_of_range_subset_closure (a := fun j => s + b j) (b := (Fin.elim0 : Fin 0 → κ)) f2 ?_ (by simp)).1
    rintro _ ⟨j, rfl⟩
    refine adjoin_subset_closure _ ?_
    rw [show b j = (s + b j) - s by ring]
    exact sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨j, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr (.inr rfl)))
  replace hb := hb.of_subset_closure f2 (subset_closure_of_subset rfl subset_union_left)
  replace hb' := hb'.of_subset_closure f2 (subset_closure_of_subset rfl subset_union_left)
  have hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure (S.L (S.xi y₀)) :=
    subset_closure_of_subset rfl subset_rfl
  obtain ⟨γ₁, g1⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) (movePreservesIndex_of_additiveFamily R) fL hL h1 hb'
  obtain ⟨γ₂, g2⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) (movePreservesIndex_of_additiveFamily R) fL hL h1 hb
  have e := mul_eq_of_isLegalLoop_conjugateWord h g2 g1 (movePreservesIndex_of_additiveFamily R _ _ (algebraicIndependent_defField_runWord_conjugatingWord fL hL h1 hb)) (by
    simp only [applyLetter]
    rw [R.rho_mv _ _ (algebraicIndependent_defField_runWord_conjugatingWord fL hL h1 hb), R.rho_mv _ _ (algebraicIndependent_defField_runWord_conjugatingWord fL hL h1 hb'), R.rho_add])
  rw [eq_mul_inv_of_mul_eq e]
  exact mul_mem (Subgroup.subset_closure ⟨r, ℓ, i₀, rfl, a, _, h1, hb', g1⟩)
    (inv_mem (Subgroup.subset_closure ⟨r, ℓ, i₀, rfl, a, _, h1, hb, g2⟩))

omit [IsAlgClosed κ] hG in
lemma genericConjugateSubgroup_singleton_ne_bot (y₀ : Y) : genericConjugateSubgroup R {i₀} (S.xi y₀) ≠ ⊥ := by
  obtain ⟨s, y, hs⟩ := R.rho_ne
  obtain ⟨g, rfl⟩ := S.trans y y₀
  have h1 : IsGenericFamilyOver k (S.L (S.xi (g • y))) (Fin.elim0 : Fin 0 → Fin N → κ) :=
    algebraicIndependent_empty_type
  obtain ⟨γ, hγ⟩ := exists_isLegalLoop_conjugateWord (R := R) (ℓ := Fin.elim0) (t := .inr (S.res g s)) h1 trivial
    (R.rho_xi _ _)
  intro h
  have := mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord hinf h1 hγ
  rw [h, Subgroup.mem_bot] at this
  have e := (hγ.1 _ rfl).2
  rw [this] at e
  change g • y = R.rho (S.res g s) (g • y) at e
  rw [← R.rho_smul] at e
  exact hs (MulAction.injective g e).symm

lemma exists_hasCentralIteratedCommutators_genericConjugateSubgroup (hN : S.ConnectedNilpotent) (y₀ : Y) : ∃ m,
    (∀ y, HasCentralIteratedCommutators (genericConjugateSubgroup R {i₀} (S.xi y)) (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y)) m) ∧
    ¬ genericConjugateSubgroup R {i₀} (S.xi y₀) ≤ upperCentralSeriesMap (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y₀)) m := by
  have h0 : ∀ i ∈ ({i₀} : Set I), S.MovePreservesIndex i := by rintro _ rfl; exact movePreservesIndex_of_additiveFamily R
  obtain ⟨m, h1, h2⟩ := exists_hasCentralIteratedCommutators_not_le (N := genericConjugateSubgroup R {i₀} (S.xi y₀))
    (W := genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y₀)) rfl rfl (genericConjugateSubgroup_mono h0)
    (fun w hw z hz => mul_mul_inv_mem_genericConjugateSubgroup hinf hG h0 hw hz) (isNilpotent_genericConjugateSubgroup hinf (fun _ h => h) hG hN y₀)
    (genericConjugateSubgroup_singleton_ne_bot hinf y₀)
  refine ⟨m, fun y => ?_, h2⟩
  obtain ⟨g, rfl⟩ := S.trans y y₀
  rw [S.xi_smul] at h1
  exact h1.of_mulAut (permConj g) (fun _ h => permConj_mem_genericConjugateSubgroup_smul g h) fun _ => mem_genericConjugateSubgroup_iff_permConj_mem_smul g

end Desingularization.AbsorbingWords.GenericWords

end GenericConjugateSubgroupMembership

section CommutatorShape

open Set
open scoped commutatorElement

namespace Desingularization.AbsorbingWords.GenericWords
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I} {J J' : Type}

abbrev ShapeLetter (I : Type*) (J : Type) := ((I × Bool) × J) ⊕ Bool

def instantiate (α : J → Fin N → κ) (s : κ) : ShapeLetter I J → Letter I κ N
  | .inl (l, j) => .inl (l, α j)
  | .inr b => .inr (if b then s else -s)

def shapeLetterInv : ShapeLetter I J → ShapeLetter I J
  | .inl ((i, b), j) => .inl ((i, !b), j)
  | .inr b => .inr !b

def shapeInv (sh : List (ShapeLetter I J)) : List (ShapeLetter I J) := (sh.map shapeLetterInv).reverse

def reindex (f : J → J') : ShapeLetter I J → ShapeLetter I J'
  | .inl (l, j) => .inl (l, f j)
  | .inr b => .inr b

def blockWord (ℓ : Fin r → I × Bool) (f : Fin r → J) : List (ShapeLetter I J) :=
  List.ofFn fun j => .inl (ℓ j, f j)

lemma instantiate_shapeInv (α : J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (shapeInv sh).map (instantiate α s) = wordInv (sh.map (instantiate α s)) := by
  have : ∀ t : ShapeLetter I J, instantiate α s (shapeLetterInv t) = letterInv (instantiate α s t) := by
    rintro (⟨⟨i, b⟩, j⟩ | _ | _) <;> simp [instantiate, shapeLetterInv, letterInv]
  simp [shapeInv, wordInv, List.map_reverse, Function.comp_def, this]

lemma instantiate_reindex (α : J' → Fin N → κ) (s : κ) (f : J → J') (sh : List (ShapeLetter I J)) :
    (sh.map (reindex f)).map (instantiate α s) = sh.map (instantiate (fun j => α (f j)) s) := by
  rw [List.map_map]
  congr 1
  funext t
  rcases t with ⟨l, j⟩ | b <;> rfl

lemma instantiate_blockWord (α : J → Fin N → κ) (s : κ) (f : Fin r → J) :
    (blockWord ℓ f).map (instantiate α s) = conjugatingWord ℓ fun j => α (f j) := by
  simp [blockWord, conjugatingWord, List.map_ofFn, Function.comp_def, instantiate]

lemma map_mapLetter_instantiate (τ : κ ≃ₐ[k] κ) (α : J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (sh.map (instantiate α s)).map (mapLetter τ) = sh.map (instantiate (fun j m => τ (α j m)) (τ s)) := by
  rw [List.map_map]
  congr 1
  funext t
  rcases t with ⟨l, j⟩ | _ | _ <;> simp [instantiate, mapLetter]

def conjugateShape (ℓ : Fin r → I × Bool) (sh : List (ShapeLetter I J)) : List (ShapeLetter I (Fin r ⊕ J)) :=
  blockWord ℓ Sum.inl ++ (sh.map (reindex Sum.inr) ++ shapeInv (blockWord ℓ Sum.inl))

lemma instantiate_conjugateShape (α : Fin r ⊕ J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (conjugateShape ℓ sh).map (instantiate α s) = conjugatingWord ℓ (fun j => α (.inl j)) ++
      (sh.map (instantiate (fun j => α (.inr j)) s) ++ wordInv (conjugatingWord ℓ fun j => α (.inl j))) := by
  simp only [conjugateShape, List.map_append, instantiate_shapeInv, instantiate_reindex, instantiate_blockWord]

lemma blockCoordinateRange_sum (α : J ⊕ J' → Fin N → κ) :
    blockCoordinateRange α = blockCoordinateRange (fun j => α (.inl j)) ∪ blockCoordinateRange fun j => α (.inr j) := by
  apply subset_antisymm
  · rintro _ ⟨⟨j | j, m⟩, rfl⟩
    exacts [.inl ⟨(j, m), rfl⟩, .inr ⟨(j, m), rfl⟩]
  · rintro _ (⟨⟨j, m⟩, rfl⟩ | ⟨⟨j, m⟩, rfl⟩) <;> exact mem_blockCoordinateRange α _ _

lemma isGenericFamilyOver_sum_iff [Fintype J] [Fintype J'] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    {α : J ⊕ J' → Fin N → κ} :
    IsGenericFamilyOver k B α ↔ IsGenericFamilyOver k B (fun j => α (.inl j)) ∧
      IsGenericFamilyOver k (B ∪ blockCoordinateRange fun j => α (.inl j)) fun j => α (.inr j) := by
  refine ⟨fun h => IsGenericOver.and_of_range_subset_closure hB h (subset_closure_of_subset rfl ?_) (by simp [add_mul]),
    fun h => IsGenericOver.of_range_eq_union hB h.1 h.2 (blockCoordinateRange_sum α) (by simp [add_mul])⟩
  change blockCoordinateRange α ⊆ _
  rw [blockCoordinateRange_sum, union_comm]
  exact subset_union_left

lemma isGenericFamilyOver_unit_iff : IsGenericFamilyOver k B (fun _ : Unit => b) ↔ IsGenericOver k B b :=
  ⟨fun h => h.isGenericOver_apply (), fun h => AlgebraicIndependent.comp h Prod.snd
    fun _ _ e => Prod.ext rfl e⟩

lemma isGenericFamilyOver_comp {α : J' → Fin N → κ} (h : IsGenericFamilyOver k B α) {f : J → J'} (hf : Function.Injective f) :
    IsGenericFamilyOver k B fun j => α (f j) :=
  AlgebraicIndependent.comp h (Prod.map f id) (hf.prodMap Function.injective_id)

lemma iteratedCommutator_mem {G : Type*} [Group G] {W : Subgroup G} {z : G} {l : List G} (hz : z ∈ W)
    (hl : ∀ y ∈ l, y ∈ W) : iteratedCommutator z l ∈ W := by
  induction l generalizing z with
  | nil => exact hz
  | cons y l ih => exact ih (commutatorElement_mem hz (hl y (by simp))) fun y hy => hl y (by simp [hy])

variable (R) in
def IsCommutatorShape (sh : List (ShapeLetter I J)) (j : ℕ) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericFamilyOver k (S.L (S.xi y)) α →
    ∃ (ν : κ → Equiv.Perm Y) (l : List (Equiv.Perm Y)), l.length = j ∧
      (∀ z ∈ l, z ∈ genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y)) ∧ (∀ s, ν s ∈ genericConjugateSubgroup R {i₀} (S.xi y)) ∧
      (∀ s t, ν (s + t) = ν s * ν t) ∧ ∀ s, IsLegalLoop R (S.xi y) (sh.map (instantiate α s)) (iteratedCommutator (ν s) l)

variable (R) in
def HasNontrivialLoop (sh : List (ShapeLetter I J)) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericFamilyOver k (S.L (S.xi y)) α →
    ∃ s γ, IsLegalLoop R (S.xi y) (sh.map (instantiate α s)) γ ∧ γ ≠ 1

lemma genericConjugateSubgroup_singleton_le : genericConjugateSubgroup R {i₀} x ≤ genericConjugateSubgroup R {i | S.MovePreservesIndex i} x :=
  genericConjugateSubgroup_mono (by rintro _ rfl; exact movePreservesIndex_of_additiveFamily R)

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
  (hG : ∀ i, S.MovesCompose i)

lemma hasNontrivialLoop_of_ne_one [Finite J] {sh : List (ShapeLetter I J)} {α : J → Fin N → κ} {s : κ}
    (h : IsGenericFamilyOver k (S.L (S.xi y₀)) α) (hγ : IsLegalLoop R (S.xi y₀) (sh.map (instantiate α s)) γ) (hne : γ ≠ 1) :
    HasNontrivialLoop R sh := by
  intro y β hβ
  obtain ⟨g, rfl⟩ := S.trans y₀ y
  have h1 := isGenericOver_smul g h
  rw [← S.xi_smul] at h1
  obtain ⟨τ, e1, e2⟩ := h1.exists_algEquiv_fixing_apply_eq hβ
  obtain ⟨g', hg, rfl⟩ := S.lift _ τ e1
  have := (hγ.smul g).smul g'
  rw [map_mapLetter_instantiate, map_mapLetter_instantiate, ← S.xi_smul, ← S.xi_smul, hg,
    show (fun j m => S.res g' (S.res g (α j m))) = β from funext₂ fun j m => e2 (j, m)] at this
  exact ⟨_, _, this, by simpa using hne⟩

include hinf

omit [IsAlgClosed κ] in
lemma isCommutatorShape_zero_blockWord (ℓ : Fin r → I × Bool) :
    IsCommutatorShape R (blockWord ℓ id ++ ([.inr true] ++ shapeInv (blockWord ℓ id))) 0 := by
  intro y α h
  choose ν hν using fun s => exists_isLegalLoop_conjugateWord (R := R) (ℓ := ℓ) (t := .inr s) h trivial (R.rho_xi _ _)
  refine ⟨ν, [], rfl, by simp, fun s => mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord hinf h (hν s), fun s t => ?_, fun s => ?_⟩
  · exact (mul_eq_of_isLegalLoop_conjugateWord (hν s) (hν t) (hν (s + t)) (R.rho_xi _ _) (R.rho_add _ _ _).symm).symm
  · simp only [List.map_append, instantiate_shapeInv, instantiate_blockWord]
    exact hν s

omit hinf [IsAlgClosed κ] in
lemma IsLegalLoop.commutator {w w' : List (Letter I κ N)} (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ') :
    IsLegalLoop R x (wordInv w' ++ wordInv w ++ w' ++ w) ⁅γ, γ'⁆ := by
  have := ((h'.inv.append h.inv).append h').append h
  rwa [commutatorElement_def, mul_assoc, mul_assoc]

def commutatorShape (sh : List (ShapeLetter I J)) (ℓ : Fin r → I × Bool) (i : I) : List (ShapeLetter I (J ⊕ Fin r ⊕ Unit)) :=
  shapeInv ((conjugateShape ℓ [.inl ((i, true), ())]).map (reindex .inr)) ++ shapeInv (sh.map (reindex .inl)) ++
    (conjugateShape ℓ [.inl ((i, true), ())]).map (reindex .inr) ++ sh.map (reindex .inl)

omit hinf [IsAlgClosed κ] in
lemma isLegalLoop_commutatorShape {sh : List (ShapeLetter I J)} {α : J ⊕ Fin r ⊕ Unit → Fin N → κ} {s : κ}
    (h : IsLegalLoop R x (sh.map (instantiate (fun j => α (.inl j)) s)) γ)
    (h' : IsLegalLoop R x (conjugateWord ℓ (fun j => α (.inr (.inl j))) (.inl ((i, true), α (.inr (.inr ()))))) γ') :
    IsLegalLoop R x ((commutatorShape sh ℓ i).map (instantiate α s)) ⁅γ, γ'⁆ := by
  simp only [commutatorShape, List.map_append, instantiate_shapeInv, instantiate_reindex, instantiate_conjugateShape]
  exact h.commutator h'

omit hinf [IsAlgClosed κ] in
lemma isCommutatorShape_commutatorShape_succ [Fintype J] {sh : List (ShapeLetter I J)} {j : ℕ} (h : IsCommutatorShape R sh j) (hi : S.MovePreservesIndex i) :
    IsCommutatorShape R (commutatorShape sh ℓ i) (j + 1) := by
  intro y α hα
  have fL := S.L_fin (S.xi y)
  obtain ⟨ν, l, h1, h2, h3, h4, h5⟩ := h y _ (isGenericFamilyOver_comp hα Sum.inl_injective)
  obtain ⟨ha, hb⟩ := (isGenericFamilyOver_sum_iff fL).1 (isGenericFamilyOver_comp hα Sum.inr_injective)
  obtain ⟨δ, hδ⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi fL (subset_closure_of_subset rfl subset_rfl) ha (hb.isGenericOver_apply ())
  refine ⟨ν, l ++ [δ], by simp [h1], fun z hz => ?_, h3, h4, fun s => ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    · exact h2 z hz
    · rw [List.mem_singleton.1 hz]
      exact Subgroup.subset_closure ⟨r, ℓ, i, hi, _, _, ha, hb.isGenericOver_apply (), hδ⟩
  · rw [iteratedCommutator_concat]
    exact isLegalLoop_commutatorShape (h5 s) hδ

include hG

lemma isCommutatorShape_conjugateShape [Fintype J] {sh : List (ShapeLetter I J)} {j : ℕ} (h : IsCommutatorShape R sh j) (h' : HasNontrivialLoop R sh)
    (ℓ : Fin r → I × Bool) : IsCommutatorShape R (conjugateShape ℓ sh) j ∧ HasNontrivialLoop R (conjugateShape ℓ sh) := by
  have key : ∀ y (α : Fin r ⊕ J → Fin N → κ), IsGenericFamilyOver k (S.L (S.xi y)) α →
      IsLegalWord R (conjugatingWord ℓ fun j => α (.inl j)) y ∧
      IsGenericFamilyOver k (S.L (S.xi (runWord R (conjugatingWord ℓ fun j => α (.inl j)) y))) fun j => α (.inr j) := by
    intro y α hα
    have fL := S.L_fin (S.xi y)
    obtain ⟨ha, hb⟩ := (isGenericFamilyOver_sum_iff fL).1 hα
    exact ⟨(isLegalWord_conjugatingWord ha).1, IsGenericOver.of_subset_closure hb (fL.union (isRkFinite_blockCoordinateRange _)) (isLegalWord_conjugatingWord ha).2⟩
  refine ⟨fun y α hα => ?_, fun y α hα => ?_⟩
  · obtain ⟨hu, hb⟩ := key y α hα
    obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
    obtain ⟨ν, l, h1, h2, h3, h4, h5⟩ := h _ _ hb
    have e : ∀ z, MulAut.conj P⁻¹ z = P⁻¹ * z * P := fun z => by simp
    refine ⟨fun s => MulAut.conj P⁻¹ (ν s), l.map (MulAut.conj P⁻¹), by simp [h1],
      fun z hz => ?_, fun s => ?_, fun s t => by beta_reduce; rw [h4, map_mul], fun s => ?_⟩
    · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      rw [e]
      exact inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord hinf hG (fun _ h => h) allMoves_conjugatingWord hu hP (h2 z' hz')
    · beta_reduce
      rw [e]
      exact inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord hinf hG (by rintro _ rfl; exact movePreservesIndex_of_additiveFamily R) allMoves_conjugatingWord hu hP (h3 s)
    · rw [← map_iteratedCommutator, e, instantiate_conjugateShape]
      exact (h5 s).conj hu hP
  · obtain ⟨hu, hb⟩ := key y α hα
    obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
    obtain ⟨s, γ, h1, h2⟩ := h' _ _ hb
    refine ⟨s, _, instantiate_conjugateShape α s sh ▸ h1.conj hu hP, fun e => h2 ?_⟩
    rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at e

end Desingularization.AbsorbingWords.GenericWords

end CommutatorShape
