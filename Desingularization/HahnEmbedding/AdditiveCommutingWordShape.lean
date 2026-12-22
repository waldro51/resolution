module

public import Desingularization.HahnEmbedding.ConjugateLoops
public import Desingularization.HahnEmbedding.ConnectedSubgroupSup
public import Desingularization.HahnEmbedding.CentralIteratedCommutator
public import Desingularization.HahnEmbedding.AbsorbingWord

@[expose] public section

section GenericConjugateSubgroup

open Set

namespace Desingularization.AbsorbingWords.GenericWords
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I}

open Classical in
variable (S) in
noncomputable def permExtendHom (y₀ : Y) : S.finiteRankSupportSubgroup y₀ →* Equiv.Perm Y :=
  (Equiv.Perm.ofSubtype (p := fun y => S.xi y = S.xi y₀)).comp (S.finiteRankSupportSubgroup y₀).subtype

lemma permExtendHom_apply_of_index_eq (g : S.finiteRankSupportSubgroup y₀) (h : S.xi y = S.xi y₀) : permExtendHom S y₀ g y = (g.1 ⟨y, h⟩).1 := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => S.xi y = S.xi y₀) g.1 h

lemma permExtendHom_apply_of_index_ne (g : S.finiteRankSupportSubgroup y₀) (h : ¬ S.xi y = S.xi y₀) : permExtendHom S y₀ g y = y := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => S.xi y = S.xi y₀) g.1 h

lemma permExtendHom_injective (y₀ : Y) : Function.Injective (permExtendHom S y₀) := fun g g' h =>
  MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S (Subtype.ext (by
    have := congrArg (· y₀) h
    simp only [permExtendHom_apply_of_index_eq (y := y₀) _ rfl] at this
    exact this))

lemma stabilizer_smul_index (σ : S.Stabilizer y₀) : σ.val • S.xi y₀ = S.xi y₀ := by rw [← S.xi_smul, σ.val_smul_eq]

lemma permExtendHom_smul (σ : S.Stabilizer y₀) (g : S.finiteRankSupportSubgroup y₀) : permExtendHom S y₀ (σ • g) = permConj σ.val (permExtendHom S y₀ g) := by
  ext y
  rw [permConj_apply]
  by_cases h : S.xi y = S.xi y₀
  · have h' : S.xi (σ.val⁻¹ • y) = S.xi y₀ := by rw [S.xi_smul, h, inv_smul_eq_iff, stabilizer_smul_index]
    rw [permExtendHom_apply_of_index_eq _ h, permExtendHom_apply_of_index_eq _ h']
    rfl
  · have h' : ¬ S.xi (σ.val⁻¹ • y) = S.xi y₀ := by rwa [S.xi_smul, inv_smul_eq_iff, stabilizer_smul_index]
    rw [permExtendHom_apply_of_index_ne _ h, permExtendHom_apply_of_index_ne _ h', smul_inv_smul]

lemma exists_permExtendHom_eq_supports_of_isLegalLoop {w : List (Letter I κ N)} (h : IsLegalLoop R (S.xi y₀) w γ) {T : Set κ}
    (hT : (AlgebraicIndependent.matroid k κ).IsRkFinite T)
    (hw : ∀ τ : κ ≃ₐ[k] κ, (∀ c ∈ T, τ c = c) → w.map (mapLetter τ) = w) :
    ∃ g : S.finiteRankSupportSubgroup y₀, permExtendHom S y₀ g = γ ∧ MulAction.Supports (S.Stabilizer y₀) T g := by
  have hp : ∀ y, S.xi (γ y) = S.xi y₀ ↔ S.xi y = S.xi y₀ := fun y =>
    ⟨fun e => by simpa using h.inv.index_apply e, h.index_apply⟩
  have key : ∀ σ : S.Stabilizer y₀, (∀ c ∈ T, σ • c = c) → permConj σ.val γ = γ := fun σ hσ => by
    have := h.smul σ.val
    rw [hw _ hσ, stabilizer_smul_index] at this
    exact this.eq_of_runWord_eq h fun _ _ => rfl
  let g : S.finiteRankSupportSubgroup y₀ := ⟨γ.subtypePerm hp, fun g hg y y' e => ?_, T, hT, fun σ hσ y => ?_⟩
  · have e : permExtendHom S y₀ g = γ := by
      ext y
      by_cases q : S.xi y = S.xi y₀
      · rw [permExtendHom_apply_of_index_eq _ q]; rfl
      · rw [permExtendHom_apply_of_index_ne _ q, h.2 y q]
    refine ⟨g, e, fun σ hσ => permExtendHom_injective y₀ ?_⟩
    rw [permExtendHom_smul, e, key σ fun c hc => hσ hc]
  · change γ y'.1 = g • γ y.1
    rw [(h.1 _ y'.2).2, (h.1 _ y.2).2, e, ((h.1 _ y.2).1.smul_of_mem_fiberGroup hg).2]
  · refine Subtype.ext ?_
    change γ (σ.val • y.1) = σ.val • γ y.1
    conv_lhs => rw [← key σ hσ, permConj_apply, inv_smul_smul]

lemma isFiniteRankFlat_closure {L : IntermediateField k κ} (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : (L : Set κ) ⊆ B) :
    IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) ((AlgebraicIndependent.matroid k κ).closure B) := by
  have := Desingularization.AbsorbingWords.isFiniteRankFlat_closure ((isRkFinite_matroid_intermediateField_iff hL).2 hB)
  rwa [closure_matroid_intermediateField, union_eq_self_of_subset_left h] at this

variable [IsAlgClosed κ]

lemma exists_permExtendHom_eq_indepOver_leastSupport (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) (h : γ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    ∃ g : S.finiteRankSupportSubgroup y₀, permExtendHom S y₀ g = γ ∧ IndepOver (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (leastSupport (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) g)
      ((AlgebraicIndependent.matroid k κ).closure (S.L (S.xi y₀)))
      ((AlgebraicIndependent.matroid k κ).closure B) := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have fL := S.L_fin (S.xi y₀)
  have hc := IsGenericOver.of_range_eq_union hB h1 h2 (Sum.elim_range _ _) (by simp)
  set c := Sum.elim (fun x : Fin r × Fin N => a x.1 x.2) b with hcd
  obtain ⟨g, e, hs⟩ := exists_permExtendHom_eq_supports_of_isLegalLoop h3 (isRkFinite_range (k := k) c) fun τ hτ => by
    rw [map_mapLetter_conjugateWord, mapLetter, show (fun j m => τ (a j m)) = a from
      funext₂ fun j m => hτ _ ⟨.inl (j, m), rfl⟩,
      show (fun m => τ (b m)) = b from funext fun m => hτ _ ⟨.inr m, rfl⟩]
  refine ⟨g, e, ?_⟩
  have fA := (isRkFinite_matroid_intermediateField_iff fL).2 fL.closure
  have fB := (isRkFinite_matroid_intermediateField_iff fL).2 hB.closure
  refine IndepOver.mono_left rfl (isRkFinite_range c) fA fB ?_ (subset_closure_mono
    (leastSupport_subset_closure (S.isHomogeneousMatroidAction_stabilizer hinf y₀) (S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀) (isRkFinite_range c) hs)
    subset_union_right)
  rw [indepOver_iff_relRkNat_le rfl (isRkFinite_range c) fA fB, relRkNat_matroid_intermediateField fL (isRkFinite_range c) (fL.closure.union hB.closure),
    (isGenericOver_iff_relRkNat_eq_card (fL.union (fL.closure.union hB.closure)) c).1 (hc.of_subset_closure hB
      (union_subset (subset_closure_of_subset rfl hL)
        (union_subset ((AlgebraicIndependent.matroid k κ).closure_subset_closure hL)
          subset_rfl)))]
  exact relRkNat_range_le_card fA c

lemma exists_mem_fixingOrbit_permExtendHom_eq (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) {g : S.finiteRankSupportSubgroup y₀}
    (h : permExtendHom S y₀ g ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) (h' : γ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    ∃ g' ∈ fixingOrbit (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g,
      permExtendHom S y₀ g' = γ := by
  obtain ⟨σ, e1, e2, e3⟩ := exists_smul_eq_permConj_of_mem_genericConjugateLoops hB.closure (subset_closure_of_subset rfl hL) (genericConjugateLoops_subset_of_subset_closure hB subset_rfl h)
    (genericConjugateLoops_subset_of_subset_closure hB subset_rfl h')
  exact ⟨_, ⟨MoveSystem.Stabilizer.ofSmulEq S σ e1, mem_fixingSubgroup_iff.2 e2, rfl⟩, (permExtendHom_smul _ _).trans e3⟩

lemma map_typeRatioSubgroup_permExtendHom (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hG : S.MovesCompose i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) {g : S.finiteRankSupportSubgroup y₀}
    (h : permExtendHom S y₀ g ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    (typeRatioSubgroup (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g).map (permExtendHom S y₀) =
      Subgroup.closure (genericConjugateLoops R (S.xi y₀) B ℓ i) := by
  apply le_antisymm
  · have key : ∀ z ∈ fixingOrbit (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g,
        permExtendHom S y₀ z ∈ Subgroup.closure (genericConjugateLoops R (S.xi y₀) B ℓ i) := by
      rintro _ ⟨σ, hσ, rfl⟩
      have := permConj_mem_genericConjugateLoops_smul hB σ.val h
      rw [stabilizer_smul_index, ← permExtendHom_smul, show S.res σ.val '' B = B from
        smul_eq_self_of_mem_fixingSubgroup (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl))] at this
      exact Subgroup.subset_closure this
    rw [Subgroup.map_le_iff_le_comap]
    refine typeRatioSubgroup_le fun z hz z' hz' => ?_
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact mul_mem (key z hz) (inv_mem (key z' hz'))
  · rw [Subgroup.closure_le]
    intro γ hγ
    obtain ⟨γ₁, h1, γ₂, h2, rfl⟩ := exists_eq_mul_inv_of_mem_genericConjugateLoops hinf hi hG hB (subset_closure_of_subset rfl hL) hγ
    obtain ⟨g₁, o1, rfl⟩ := exists_mem_fixingOrbit_permExtendHom_eq hB hL h h1
    obtain ⟨g₂, o2, rfl⟩ := exists_mem_fixingOrbit_permExtendHom_eq hB hL h h2
    exact ⟨_, mul_inv_mem_typeRatioSubgroup o1 o2, by simp⟩

lemma exists_isConnected_map_permExtendHom_eq_closure (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hG : S.MovesCompose i) (y₀ : Y)
    (ℓ : Fin r → I × Bool) : ∃ H : Subgroup (S.finiteRankSupportSubgroup y₀),
    IsConnected (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) H ∧
    ∀ B, (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y₀) : Set κ) ⊆ B →
      H.map (permExtendHom S y₀) = Subgroup.closure (genericConjugateLoops R (S.xi y₀) B ℓ i) := by
  have fL := S.L_fin (S.xi y₀)
  obtain ⟨γ₀, h0⟩ := genericConjugateLoops_nonempty (R := R) (ℓ := ℓ) (y₀ := y₀) hinf hi fL (subset_closure_of_subset rfl subset_rfl)
  obtain ⟨g₀, rfl, -⟩ := exists_permExtendHom_eq_indepOver_leastSupport hinf fL subset_rfl h0
  have bA := isFiniteRankFlat_closure fL fL subset_rfl
  refine ⟨_, ⟨_, g₀, bA, rfl⟩, fun B hB hL => ?_⟩
  obtain ⟨γ₁, h1⟩ := genericConjugateLoops_nonempty (R := R) (ℓ := ℓ) (y₀ := y₀) hinf hi hB (subset_closure_of_subset rfl hL)
  obtain ⟨g₁, rfl, hI⟩ := exists_permExtendHom_eq_indepOver_leastSupport hinf hB hL h1
  obtain ⟨g', o, e⟩ := exists_mem_fixingOrbit_permExtendHom_eq fL subset_rfl h0 (genericConjugateLoops_subset_of_subset_closure hB (subset_closure_of_subset rfl hL) h1)
  obtain rfl := permExtendHom_injective y₀ e
  rw [← ((connectedHullGenericProperties κ _ _ (S.isHomogeneousMatroidAction_stabilizer hinf y₀) _ n (S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀) _ g₀ bA).2 _
    (isFiniteRankFlat_closure fL hB hL)
      ((AlgebraicIndependent.matroid k κ).closure_subset_closure hL)).2.2.2.2.2 g' o hI]
  exact map_typeRatioSubgroup_permExtendHom hinf hi hG hB hL h1

variable (R) in
def genericConjugateGenerators (T : Set I) (x : Ξ) (B : Set κ) : Set (Equiv.Perm Y) :=
  {γ | ∃ (r : ℕ) (ℓ : Fin r → I × Bool), ∃ i ∈ T, γ ∈ genericConjugateLoops R x B ℓ i}

variable (R) in
def genericConjugateSubgroup (T : Set I) (x : Ξ) : Subgroup (Equiv.Perm Y) := Subgroup.closure (genericConjugateGenerators R T x (S.L x))

variable {T : Set I}

lemma genericConjugateSubgroup_eq_closure (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hT : ∀ i ∈ T, S.MovePreservesIndex i) (hG : ∀ i, S.MovesCompose i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) :
    genericConjugateSubgroup R T (S.xi y₀) = Subgroup.closure (genericConjugateGenerators R T (S.xi y₀) B) := by
  apply le_antisymm
  · rw [genericConjugateSubgroup, Subgroup.closure_le]
    rintro γ ⟨r, ℓ, i, hi, h⟩
    obtain ⟨H, -, e⟩ := exists_isConnected_map_permExtendHom_eq_closure (R := R) hinf (hT i hi) (hG i) y₀ ℓ
    have := Subgroup.subset_closure h
    rw [← e _ (S.L_fin _) subset_rfl, e B hB hL] at this
    exact Subgroup.closure_mono (k := genericConjugateGenerators R T _ B) (fun z hz => ⟨r, ℓ, i, hi, hz⟩) this
  · refine Subgroup.closure_mono ?_
    rintro γ ⟨r, ℓ, i, hi, h⟩
    exact ⟨r, ℓ, i, hi, genericConjugateLoops_subset_of_subset_closure hB (subset_closure_of_subset rfl hL) h⟩

lemma isNilpotent_genericConjugateSubgroup (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hT : ∀ i ∈ T, S.MovePreservesIndex i) (hG : ∀ i, S.MovesCompose i)
    (hN : S.ConnectedNilpotent) (y₀ : Y) : Group.IsNilpotent (genericConjugateSubgroup R T (S.xi y₀)) := by
  let 𝒮 : Set (Subgroup (S.finiteRankSupportSubgroup y₀)) :=
    {H | IsConnected (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) H ∧
      H.map (permExtendHom S y₀) ≤ genericConjugateSubgroup R T (S.xi y₀)}
  have hK := hN y₀ _ (sSupConnectedSubgroups κ _ _ (S.isHomogeneousMatroidAction_stabilizer hinf y₀) _ n (S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀) 𝒮
    fun _ h => h.1).1
  have e : genericConjugateSubgroup R T (S.xi y₀) = (sSup 𝒮).map (permExtendHom S y₀) := by
    apply le_antisymm
    · rw [genericConjugateSubgroup, Subgroup.closure_le]
      rintro γ ⟨r, ℓ, i, hi, h⟩
      obtain ⟨H, hH, e⟩ := exists_isConnected_map_permExtendHom_eq_closure (R := R) hinf (hT i hi) (hG i) y₀ ℓ
      have := Subgroup.subset_closure h
      rw [← e _ (S.L_fin _) subset_rfl] at this
      refine Subgroup.map_mono (le_sSup (s := 𝒮) ⟨hH, ?_⟩) this
      rw [e _ (S.L_fin _) subset_rfl]
      exact Subgroup.closure_mono fun z hz => ⟨r, ℓ, i, hi, hz⟩
    · rw [Subgroup.map_le_iff_le_comap]
      exact sSup_le fun H hH => Subgroup.map_le_iff_le_comap.1 hH.2
  rw [e]
  exact Group.nilpotent_of_surjective _ ((permExtendHom S y₀).subgroupMap_surjective _)

end Desingularization.AbsorbingWords.GenericWords

end GenericConjugateSubgroup

section CommutatorShape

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

end CommutatorShape

open Set

namespace Desingularization.AbsorbingWords
namespace GenericWords
section
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y : Y} {B : Set κ} {r m : ℕ} {ℓ : Fin r → I × Bool} {J J' : Type}

lemma evalWord_eq_runWord_conjugatingWord (R : S.AdditiveFamily i₀ j₀) (u : List (I × Bool)) (a : Fin u.length → Fin N → κ) (y : Y) :
    S.evalWord u a y = runWord R (conjugatingWord u.get a) y := by
  induction u generalizing y with
  | nil => rfl
  | cons l u ih =>
    rw [MoveSystem.evalWord_cons, ih, conjugatingWord_succ (r := u.length)]
    rfl

lemma evalShape_eq_runWord (sh : List (ShapeLetter I (Fin m))) (α : Fin m → Fin N → κ) (s : κ) (y : Y) :
    S.evalShape R sh α s y = runWord R (sh.map (instantiate α s)) y := by
  induction sh generalizing y with
  | nil => rfl
  | cons t sh ih =>
    rcases t with ⟨l, j⟩ | b
    · exact ih _
    · exact ih _

lemma isLegalShape_of_isLegalWord {sh : List (ShapeLetter I (Fin m))} {α : Fin m → Fin N → κ} {s : κ}
    (h : IsLegalWord R (sh.map (instantiate α s)) y) : S.IsLegalShape R sh α s y := by
  rintro p q l j rfl
  rw [List.map_append, isLegalWord_append] at h
  rw [evalShape_eq_runWord]
  exact h.2.1

lemma isGenericFamilyOver_sum_iff_inr_and_inl_union [Fintype J] [Fintype J']
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) {α : J ⊕ J' → Fin N → κ} :
    IsGenericFamilyOver k B α ↔ IsGenericFamilyOver k B (fun j => α (.inr j)) ∧
      IsGenericFamilyOver k (B ∪ blockCoordinateRange fun j => α (.inr j)) fun j => α (.inl j) := by
  rw [isGenericFamilyOver_sum_iff hB]
  exact ⟨fun h => IsGenericOver.symm hB h.1 h.2, fun h => IsGenericOver.symm hB h.1 h.2⟩

lemma runWord_wordInv_conjugatingWord_move [Finite J] {sh : List (ShapeLetter I J)} (hP : IsCommutatorShape R sh m) {l : I × Bool} {c : Fin N → κ}
    (hc : S.IsLegal y c) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y) : Set κ) ⊆ B) (hcB : range c ⊆ B)
    {a a' : Fin r → Fin N → κ} {β : J → Fin N → κ} (a0 : IsGenericFamilyOver k B a) (a1 : IsGenericFamilyOver k B a')
    (a2 : IsGenericFamilyOver k (B ∪ blockCoordinateRange a') β)
    (h : ∀ y', S.xi y' = S.xi y → runWord R (conjugatingWord ℓ a') y' = runWord R (conjugatingWord ℓ a) (S.mv l c y'))
    (s : κ) (y' : Y) (hy : S.xi y' = S.xi y) :
    runWord R (wordInv (conjugatingWord ℓ a)) (runWord R (sh.map (instantiate β s)) (runWord R (conjugatingWord ℓ a) (S.mv l c y'))) =
      S.mv l c (runWord R (wordInv (conjugatingWord ℓ a')) (runWord R (sh.map (instantiate β s)) (runWord R (conjugatingWord ℓ a') y'))) := by
  have hL' : (S.L (S.xi y') : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B := by
    rw [hy]; exact subset_closure_of_subset rfl hL
  have u1 : IsLegalWord R (conjugatingWord ℓ a') y' := (isLegalWord_conjugatingWord (IsGenericOver.of_subset_closure a1 hB hL')).1
  have a3 : IsGenericFamilyOver k (S.L (S.xi (runWord R (conjugatingWord ℓ a') y'))) β :=
    isGenericFamilyOver_iff_isGenericOver.2 ((isGenericOver_intermediateField_iff _ _).2 (algebraicIndependent_defField_runWord_conjugatingWord hB hL' a1 (isGenericFamilyOver_iff_isGenericOver.1 a2)))
  obtain ⟨ν, l', -, -, -, -, p⟩ := hP _ β a3
  have hz := (p s).index_apply rfl
  rw [((p s).1 _ rfl).2] at hz
  obtain ⟨-, v2, v3⟩ := u1.wordInv_of_index_eq hz
  rw [← h y' hy]
  generalize runWord R (wordInv (conjugatingWord ℓ a')) _ = y'' at v2 v3 ⊢
  have hc' := hc.of_index_eq (v2.trans hy)
  rw [← v2] at hL'
  have u2 : IsLegalWord R (conjugatingWord ℓ a) (S.mv l c y'') := (isLegalWord_conjugatingWord (IsGenericOver.of_subset_closure a0 hB
    (subset_closure_trans (S.defField_move_subset_closure l hc') (union_subset hL' (subset_closure_of_subset rfl hcB))))).1
  rw [← v3, h y'' (v2.trans hy), u2.wordInv.2]

lemma runWord_conjugateShape_move [Fintype J] {sh : List (ShapeLetter I J)} (hP : IsCommutatorShape R sh m) {l : I × Bool} {c : Fin N → κ}
    (hc : S.IsLegal y c) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y) : Set κ) ⊆ B) (hcB : range c ⊆ B)
    {α α' : Fin r ⊕ J → Fin N → κ} (hα : IsGenericFamilyOver k B α) (hα' : IsGenericFamilyOver k B α')
    (e : (fun j => α (.inr j)) = fun j => α' (.inr j))
    (h : ∀ y', S.xi y' = S.xi y → runWord R (conjugatingWord ℓ fun j => α' (.inl j)) y' =
      runWord R (conjugatingWord ℓ fun j => α (.inl j)) (S.mv l c y')) (s : κ) (y' : Y) (hy : S.xi y' = S.xi y) :
    runWord R ((conjugateShape ℓ sh).map (instantiate α s)) (S.mv l c y') =
      S.mv l c (runWord R ((conjugateShape ℓ sh).map (instantiate α' s)) y') := by
  obtain ⟨a1, a2⟩ := (isGenericFamilyOver_sum_iff hB).1 hα'
  simp only [instantiate_conjugateShape, runWord_append]
  rw [e]
  exact runWord_wordInv_conjugatingWord_move hP hc hB hL hcB ((isGenericFamilyOver_sum_iff hB).1 hα).1 a1 a2 h s y' hy

lemma isCommutatorShape_and_hasNontrivialLoop_reindex {sh : List (ShapeLetter I J)} (h : IsCommutatorShape R sh m) (h' : HasNontrivialLoop R sh) (e : J ≃ J') :
    IsCommutatorShape R (sh.map (reindex e)) m ∧ HasNontrivialLoop R (sh.map (reindex e)) := by
  refine ⟨fun y α hα => ?_, fun y α hα => ?_⟩ <;> simp only [instantiate_reindex]
  exacts [h y _ (isGenericFamilyOver_comp hα e.injective), h' y _ (isGenericFamilyOver_comp hα e.injective)]

end
end GenericWords

end Desingularization.AbsorbingWords
