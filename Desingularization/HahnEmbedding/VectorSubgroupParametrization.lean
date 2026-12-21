module

public import Desingularization.HahnEmbedding.IdentityComponent
public import Desingularization.HahnEmbedding.AdditiveCharacter

@[expose] public section

section CharacterRelations

open Set Polynomial

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v

namespace VectorGroupCharacters
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {B : Set κ} {H : Subgroup G}

def genericFilter (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hB : IsFiniteRankFlat M B) (o : IsConnectedOver Γ B H) :
    Filter (Additive H) where
  sets := {U | ∃ D, IsFiniteRankFlat M D ∧ B ⊆ D ∧ ∀ a : Additive H, IsGeneric Γ M D H a.toMul.1 → a ∈ U}
  univ_sets := ⟨B, hB, subset_rfl, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨D, h1, h2, h3⟩ h => ⟨D, h1, h2, fun a ha => h (h3 a ha)⟩
  inter_sets := fun ⟨_, h1, h2, h3⟩ ⟨_, h1', h2', h3'⟩ =>
    have f := (h1.isRkFinite.union h1'.isRkFinite).closure
    ⟨_, isFiniteRankFlat_closure (h1.isRkFinite.union h1'.isRkFinite), h2.trans (subset_closure_of_subset hG.ground subset_union_left),
      fun a ha => ⟨h3 a ((o.mono hG hF hB h1 h2).isGeneric_of_subset hG hF h1 f
        (subset_closure_of_subset hG.ground subset_union_left) ha), h3' a ((o.mono hG hF hB h1' h2').isGeneric_of_subset hG hF
        h1' f (subset_closure_of_subset hG.ground subset_union_right) ha)⟩⟩

lemma genericFilter_neBot (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hB : IsFiniteRankFlat M B) (o : IsConnectedOver Γ B H) :
    (genericFilter hG hF hB o).NeBot := Filter.forall_mem_nonempty_iff_neBot.1 fun _ ⟨D, h1, h2, h3⟩ => by
  obtain ⟨x, hx⟩ := (o.mono hG hF hB h1 h2).exists_isGeneric hG hF h1
  exact ⟨Additive.ofMul ⟨x, hx.1⟩, h3 _ hx⟩

lemma tendsto_add_genericFilter (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hB : IsFiniteRankFlat M B) (o : IsConnectedOver Γ B H)
    (c : Additive H) : Filter.Tendsto (· + c) (genericFilter hG hF hB o) (genericFilter hG hF hB o) := by
  rintro U ⟨D, h1, h2, h3⟩
  have f := h1.isRkFinite.union (isRkFinite_leastSupport hG hF c.toMul.1)
  have s : D ⊆ M.closure (D ∪ leastSupport Γ M c.toMul.1) := subset_closure_of_subset hG.ground subset_union_left
  refine ⟨_, isFiniteRankFlat_closure f, h2.trans s, fun a ha => h3 _
    ((o.mono hG hF hB h1 h2).isGeneric_of_subset hG hF h1 f.closure s ⟨(a + c).toMul.2, ?_⟩)⟩
  exact (relRank_mul_right hG hF f.closure (subset_closure_of_subset hG.ground (subset_closure_of_subset hG.ground subset_union_right))
    a.toMul.1).trans ha.2

end VectorGroupCharacters

open Desingularization.AbsorbingWords.VectorGroupCharacters Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type*} [Fintype ι]
  {C : Subgroup (Multiplicative (ι → κ))}

theorem exists_characterEval_eq_zero_of_not_algebraicIndependent (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {B : Set κ}
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) (o : IsConnectedOver (κ ≃ₐ[L] κ) B C)
    {x : Multiplicative (ι → κ)}
    (hx : IsGeneric (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B C x) {σ : Type*} [Fintype σ]
    (e : σ → ι)
    (hd : ¬ AlgebraicIndependent (closureField L B) fun j => x.toAdd (e j)) :
    ∃ χ : σ → κ[X], χ ≠ 0 ∧ ∀ c ∈ C, characterEval p χ (fun j => c.toAdd (e j)) = 0 := by
  have hG := algebraicMatroidGeometry L κ hinf
  have hF := hasBoundedRankSupport_pi (L := L) (κ := κ) (ι := ι)
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨P, hP, P0⟩ := hd
  have := genericFilter_neBot hG hF hB o
  obtain ⟨χ, h0, h⟩ := exists_characterEval_eq_zero_of_eventually_eval_eq_zero p (A := Additive C) (σ := σ)
    (AddMonoidHom.mk' (fun a j => a.toMul.1.toAdd (e j)) fun _ _ => rfl) (genericFilter hG hF hB o)
    (tendsto_add_genericFilter hG hF hB o) (P₀ := MvPolynomial.map (algebraMap (closureField L B) κ) P)
    (fun h => P0 (MvPolynomial.map_injective _ (algebraMap _ κ).injective (by simpa using h)))
    ⟨B, hB, subset_rfl, fun a ha => by
      obtain ⟨τ, hτ, e'⟩ := o.mem_fixingOrbit_of_isGeneric hG hF hB hx ha
      have key : ∀ Q : MvPolynomial σ (closureField L B),
          MvPolynomial.aeval (fun j => τ (x.toAdd (e j))) Q =
            τ (MvPolynomial.aeval (fun j => x.toAdd (e j)) Q) := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C a =>
          simp only [MvPolynomial.algHom_C]
          refine (mem_fixingSubgroup_iff.1 hτ _ ?_).symm
          exact ((coe_closureField B).trans hB.closure_eq).subset a.2
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a j ha => simp only [map_mul, ha, MvPolynomial.aeval_X]
      change MvPolynomial.eval (fun j => a.toMul.1.toAdd (e j)) _ = 0
      rw [← e', MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact (key P).trans (by rw [hP, map_zero])⟩
  exact ⟨χ, h0, fun c hc => h (Additive.ofMul ⟨c, hc⟩)⟩

lemma eRk_union_range_of_algebraicIndependent {B : Set κ} {σ : Type*} [Fintype σ] {y : σ → κ}
    (h : AlgebraicIndependent (closureField L B) y) :
    (AlgebraicIndependent.matroid L κ).eRk (B ∪ range y) =
      (AlgebraicIndependent.matroid L κ).eRk B + Fintype.card σ := by
  rw [eRk_union_eq_add_eRk_closureField, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard,
    ← image_univ, h.injective.encard_image]
  simp

theorem exists_characterEval_comp_eq_zero_of_dim_lt (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {σ : Type*}
    [Fintype σ] (e : σ → ι)
    (hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card σ) :
    ∃ χ : σ → κ[X], χ ≠ 0 ∧ ∀ c ∈ C, characterEval p χ (fun j => c.toAdd (e j)) = 0 := by
  have hG := algebraicMatroidGeometry L κ hinf
  have hF := hasBoundedRankSupport_pi (L := L) (κ := κ) (ι := ι)
  obtain ⟨B, hB, -, o⟩ := exists_isConnectedOver_superset hG hF hC (.empty _)
  obtain ⟨x, hx⟩ := o.exists_isGeneric hG hF hB
  refine exists_characterEval_eq_zero_of_not_algebraicIndependent p hinf hB o hx e fun h => hd.not_ge ?_
  rw [← hx.2, relRank_pi_eq]
  refine ENat.le_sub_of_add_le_left hB.isRkFinite.eRk_lt_top.ne ?_
  rw [← eRk_union_range_of_algebraicIndependent h, union_comm]
  exact (AlgebraicIndependent.matroid L κ).eRk_mono
    (union_subset_union_left _ (by rintro _ ⟨j, rfl⟩; exact ⟨e j, rfl⟩))

theorem exists_characterEval_toAdd_eq_zero_of_dim_lt_card (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card ι) :
    ∃ χ : ι → κ[X], χ ≠ 0 ∧ ∀ c ∈ C, characterEval p χ c.toAdd = 0 := exists_characterEval_comp_eq_zero_of_dim_lt p hinf hC id hd

lemma additivePolyMatrixHom_smul {ι' : Type*} {S : Set κ} {Φ : ι' → ι → κ[X]} (h : ∀ l i, CoeffsMem S (Φ l i))
    {σ : κ ≃ₐ[L] κ} (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S) (z : Multiplicative (ι → κ)) :
    additivePolyMatrixHom p Φ (σ • z) = σ • additivePolyMatrixHom p Φ z :=
  ext_of_toAdd_apply fun l => (map_characterEval_of_coeffsMem p (h l) (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) z.toAdd).symm

theorem IsConnected.map_additivePolyMatrixHom (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {ι' : Type*}
    [Finite ι'] (Φ : ι' → ι → κ[X]) :
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (C.map (additivePolyMatrixHom p Φ)) := by
  obtain ⟨S, fS, h⟩ := exists_isRkFinite_coeffsMem (L := L) fun x : ι' × ι => Φ x.1 x.2
  exact hC.map (algebraicMatroidGeometry L κ hinf) hasBoundedRankSupport_pi fS _
    fun σ hσ => additivePolyMatrixHom_smul p (fun l i => h (l, i)) hσ

theorem IsConnected.characterEval_eq_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) (χ : ι → κ[X])
    (h : {t | ∃ c ∈ C, characterEval p χ c.toAdd = t}.Finite) : ∀ c ∈ C, characterEval p χ c.toAdd = 0 := by
  intro c hc
  have h1 := (connectedSubgroupDimStrictMono κ (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
    (algebraicMatroidGeometry L κ hinf) _ _ hasBoundedRankSupport_pi _
    (hC.map_additivePolyMatrixHom p hinf fun _ : Unit => χ)).2.2
    ((h.image fun t => Multiplicative.ofAdd fun _ : Unit => t).subset (by
      rintro _ ⟨d, hd, rfl⟩; exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩))
  have h2 : additivePolyMatrixHom p (fun _ : Unit => χ) c = 1 := by
    rw [← Subgroup.mem_bot, ← h1]; exact ⟨c, hc, rfl⟩
  exact congrArg (fun z => z.toAdd ()) h2

end

end Desingularization.AbsorbingWords

end CharacterRelations

section ConnectedVectorSubgroup

open Set Polynomial

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.ConnectedSubgroups Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

namespace VectorGroupCharacters
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def elementaryMatrix (i j : ι) (q : κ[X]) : ι → ι → κ[X] :=
  fun l => Pi.single l 1 + if l = i then Pi.single j q else 0

lemma additivePolyMatrixHom_elementaryMatrix_apply (i j : ι) (q : κ[X]) (z : Multiplicative (ι → κ)) :
    (additivePolyMatrixHom p (elementaryMatrix i j q) z).toAdd = z.toAdd + Pi.single i (additivePolyEval p q (z.toAdd j)) := by
  funext l
  by_cases h : l = i
  · subst h; simp [elementaryMatrix, characterEval_add_left, characterEval_single_left]
  · simp [elementaryMatrix, characterEval_single_left, h]

lemma characterEval_elementaryMatrix (i j : ι) (q : κ[X]) (ψ : ι → κ[X]) (z : Multiplicative (ι → κ)) :
    characterEval p ψ (additivePolyMatrixHom p (elementaryMatrix i j q) z).toAdd =
      characterEval p (ψ + Pi.single j (additiveComp p (ψ i) q)) z.toAdd := by
  rw [additivePolyMatrixHom_elementaryMatrix_apply, characterEval_add_right, characterEval_add_left, characterEval_single_left, characterEval_single_right, additivePolyEval_additiveComp]

lemma additivePolyMatrixHom_elementaryMatrix_injective {i j : ι} (h : i ≠ j) (q : κ[X]) :
    Function.Injective (additivePolyMatrixHom p (elementaryMatrix i j q) : Multiplicative (ι → κ) → _) := by
  intro x y e
  have e := congrArg Multiplicative.toAdd e
  rw [additivePolyMatrixHom_elementaryMatrix_apply, additivePolyMatrixHom_elementaryMatrix_apply] at e
  have ej : x.toAdd j = y.toAdd j := by simpa [h.symm] using congrFun e j
  rw [ej] at e
  exact Multiplicative.toAdd.injective (add_right_cancel e)

variable (L κ) in
def MemOfCharactersVanishOnSupport (s : Finset ι) : Prop :=
  ∀ C : Subgroup (Multiplicative (ι → κ)),
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C →
    (∀ c ∈ C, ∀ k ∉ s, c.toAdd k = 0) →
    ∀ z : Multiplicative (ι → κ),
      (∀ χ : ι → κ[X], (∀ c ∈ C, characterEval p χ c.toAdd = 0) → characterEval p χ z.toAdd = 0) → z ∈ C

lemma mem_of_forall_erase_memOfCharactersVanishOnSupport (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {s : Finset ι}
    (ih : ∀ i, i ∈ s → MemOfCharactersVanishOnSupport L κ p (s.erase i))
    (χ : ι → κ[X]) (h0 : χ ≠ 0) (hs : ∀ k ∉ s, χ k = 0)
    (C : Subgroup (Multiplicative (ι → κ)))
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hCs : ∀ c ∈ C, ∀ k ∉ s, c.toAdd k = 0) (hχ : ∀ c ∈ C, characterEval p χ c.toAdd = 0)
    (z : Multiplicative (ι → κ))
    (hz : ∀ χ : ι → κ[X], (∀ c ∈ C, characterEval p χ c.toAdd = 0) → characterEval p χ z.toAdd = 0) : z ∈ C := by
  classical
  generalize hn : ∑ k, (χ k).degree.succ = n
  induction n using Nat.strong_induction_on generalizing χ C z with
  | _ n ihn =>
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun k => χ k ≠ 0).exists_min_image
    (fun k => (χ k).degree) ⟨i₀, by simpa using hi₀⟩
  have hi : χ i ≠ 0 := by simpa using hi
  have his : i ∈ s := by by_contra h; exact hi (hs i h)
  by_cases hj : ∃ j, j ≠ i ∧ χ j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hj
    obtain ⟨q, r, -, -, e, hd⟩ := exists_additiveComp_right_div p (⊤ : Subfield κ) (fun _ _ => trivial)
      (f := χ j) (b := χ i) (fun _ => trivial) (fun _ => trivial) hi
    have hd' : r.degree < (χ j).degree := hd.trans_le (hmin j (by simpa using hj))
    have e1 : ∀ k, k ≠ j → (χ - Pi.single j (additiveComp p (χ i) q) : ι → κ[X]) k = χ k := fun k hk => by
      simp [hk]
    have e2 : (χ - Pi.single j (additiveComp p (χ i) q) : ι → κ[X]) j = r := by
      simp only [Pi.sub_apply, Pi.single_eq_same]; rw [e]; ring
    refine (Subgroup.mem_map_iff_mem (additivePolyMatrixHom_elementaryMatrix_injective p hji.symm q)).1
      (ihn _ ?_ (χ - Pi.single j (additiveComp p (χ i) q)) ?_ ?_ _ (hC.map_additivePolyMatrixHom p hinf _) ?_ ?_ _ ?_ rfl)
    · rw [← hn]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases hk : k = j
        · rw [hk, e2]; exact WithBot.succ_mono hd'.le
        · rw [e1 k hk]
      · rw [e2]; exact WithBot.succ_strictMono hd'
    · exact fun h => hi (by rw [← e1 i hji.symm, h]; rfl)
    · intro k hk
      rw [e1 k (by rintro rfl; exact hj (hs _ hk)), hs k hk]
    · rintro _ ⟨c, hc, rfl⟩ k hk
      have : k ≠ i := by rintro rfl; exact hk his
      simp only [additivePolyMatrixHom_elementaryMatrix_apply, Pi.add_apply, hCs c hc k hk, Pi.single_eq_of_ne this, add_zero]
    · rintro _ ⟨c, hc, rfl⟩
      rw [characterEval_elementaryMatrix, e1 i hji.symm, sub_add_cancel, hχ c hc]
    · intro ψ hψ
      rw [characterEval_elementaryMatrix]
      exact hz _ fun c hc => by rw [← characterEval_elementaryMatrix]; exact hψ _ ⟨c, hc, rfl⟩
  · push Not at hj
    have e : χ = Pi.single i (χ i) := funext fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hj k hk]
    have h1 := hC.characterEval_eq_zero p hinf (Pi.single i 1) ((finite_setOf_additivePolyEval_eq_zero p hi).subset (by
      rintro _ ⟨c, hc, rfl⟩
      have := hχ c hc
      rw [e, characterEval_single_left] at this
      simpa [characterEval_single_left] using this))
    refine ih i his C hC (fun c hc k hk => ?_) z hz
    by_cases h : k = i
    · simpa [characterEval_single_left, h] using h1 c hc
    · exact hCs c hc k fun h' => hk (Finset.mem_erase.2 ⟨h, h'⟩)

lemma memOfCharactersVanishOnSupport_of_not_isRkFinite (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (s : Finset ι) :
    MemOfCharactersVanishOnSupport L κ p s := by
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro C hC hCs z hz
  have hG := algebraicMatroidGeometry L κ hinf
  have hF := hasBoundedRankSupport_pi (L := L) (κ := κ) (ι := ι)
  obtain ⟨B, hB, hzB, o⟩ := exists_isConnectedOver_superset hG hF hC (isRkFinite_range_of_finite z.toAdd)
  obtain ⟨x, hx⟩ := o.exists_isGeneric hG hF hB
  have hK : (closureField L B : Set κ) = B := (coe_closureField B).trans hB.closure_eq
  by_cases h : AlgebraicIndependent (closureField L B) fun j : s => x.toAdd j
  · obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add (z := fun j : s => z.toAdd j) h
      fun j => hK.symm.subset (hzB ⟨j, rfl⟩)
    rw [hK] at hσ
    have : σ • x = x * z := ext_of_toAdd_apply fun k => by
      by_cases hk : k ∈ s
      · exact e ⟨k, hk⟩
      · have := hz (Pi.single k 1) fun c hc => by simp [characterEval_single_left, hCs c hc k hk]
        simp only [characterEval_single_left, additivePolyEval_one] at this
        simp [hCs x hx.1 k hk, this]
    exact (C.mul_mem_cancel_left hx.1).1 (this ▸ o.smul_mem hσ hx.1)
  · obtain ⟨χ, h0, hχ⟩ := exists_characterEval_eq_zero_of_not_algebraicIndependent p hinf hB o hx (fun j : s => j) h
    refine mem_of_forall_erase_memOfCharactersVanishOnSupport p hinf (fun i hi => ih _ (Finset.erase_ssubset hi))
      (fun k => if h : k ∈ s then χ ⟨k, h⟩ else 0) (fun h => h0 (funext fun j => ?_))
      (fun k hk => dif_neg hk) C hC hCs (fun c hc => ?_) z hz
    · simpa using congrFun h j
    · rw [← hχ c hc, characterEval, characterEval, ← Finset.sum_subset (Finset.subset_univ s)
        (fun k _ hk => by simp [hk]), ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ => by simp

end VectorGroupCharacters

theorem connectedVectorSubgroupEqZeroLocus : ConnectedVectorSubgroupEqZeroLocus.{u, v} := by
  intro L κ _ _ _ _ p _ _ hinf ι _ C hC z hz
  classical
  exact VectorGroupCharacters.memOfCharactersVanishOnSupport_of_not_isRkFinite p hinf Finset.univ C hC (by simp) _ hz

end Desingularization.AbsorbingWords

end ConnectedVectorSubgroup

section VectorSubgroupParametrization

open Set Polynomial

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.ConnectedSubgroups Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type*} [Fintype ι]
  {C : Subgroup (Multiplicative (ι → κ))} {S : Set κ}

lemma map_mem_charAnnihilator_of_stable (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C)
    {σ' : Type*} [Fintype σ']
    (e : σ' → ι) : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S,
      ∀ χ ∈ charAnnihilator p {y | ∃ c ∈ C, y = fun j => c.toAdd (e j)},
      (fun i => (χ i).map (σ : κ →+* κ)) ∈ charAnnihilator p {y | ∃ c ∈ C, y = fun j => c.toAdd (e j)} := by
  rintro σ hσ χ hχ _ ⟨c, hc, rfl⟩
  have h1 := characterEval_map p (σ : κ →+* κ) χ fun j => (σ⁻¹ • c).toAdd (e j)
  rw [hχ _ ⟨_, hS _ (inv_mem hσ) c hc, rfl⟩, map_zero] at h1
  convert h1 using 3 with j
  exact (σ.apply_symm_apply _).symm

theorem exists_characterEval_eq_zero_coeffsMem_autClosure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C)
    {σ' : Type*} [Fintype σ'] (e : σ' → ι)
    (hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card σ') :
    ∃ χ : σ' → κ[X], χ ≠ 0 ∧
      (∀ j, CoeffsMem (autClosure L S : Set κ) (χ j)) ∧ ∀ c ∈ C, characterEval p χ (fun j => c.toAdd (e j)) = 0 := by
  obtain ⟨χ, h0, h⟩ := exists_characterEval_comp_eq_zero_of_dim_lt p hinf hC e hd
  obtain ⟨ψ, h1, h2, h3⟩ := exists_ne_zero_coeffsMem_autClosure_of_invariant S _ (map_mem_charAnnihilator_of_stable p hS e)
    ((Submodule.ne_bot_iff _).2 ⟨χ, by rintro _ ⟨c, hc, rfl⟩; exact h c hc, h0⟩)
  exact ⟨ψ, h2, h3, fun c hc => h1 _ ⟨c, hc, rfl⟩⟩

theorem exists_param_of_surjective_coord (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C ≤ 1)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C) (i₀ : ι)
    (onto : ∀ t, ∃ c ∈ C, c.toAdd i₀ = t) :
    ∃ Q : ι → κ[X], Q i₀ ≠ 0 ∧ (∀ l, CoeffsMem (autClosure L S : Set κ) (Q l)) ∧
      ∀ z, z ∈ C ↔ ∃ t, ∀ l, z.toAdd l = additivePolyEval p (Q l) t := by
  have hG := algebraicMatroidGeometry L κ hinf
  have hF := hasBoundedRankSupport_pi (L := L) (κ := κ) (ι := ι)
  have key : ∀ l, ∃ a b : κ[X], CoeffsMem (autClosure L S : Set κ) a ∧ CoeffsMem (autClosure L S : Set κ) b ∧ b ≠ 0 ∧
      (∀ c ∈ C, additivePolyEval p a (c.toAdd i₀) = additivePolyEval p b (c.toAdd l)) ∧ (l = i₀ → a = 1 ∧ b = 1) := by
    intro l
    by_cases hl : l = i₀
    · exact ⟨1, 1, coeffsMem_one, coeffsMem_one, one_ne_zero, by simp [hl], fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨χ, h0, h1, h2⟩ := exists_characterEval_eq_zero_coeffsMem_autClosure p hinf hC hS ![i₀, l] (hd.trans_lt (by
      rw [Fintype.card_fin]; exact_mod_cast one_lt_two))
    simp only [characterEval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine ⟨-χ 0, χ 1, (h1 0).neg, h1 1, fun h => h0 ?_, fun c hc => ?_, fun h => (hl h).elim⟩
    · have : χ 0 = 0 := eq_zero_of_forall_additivePolyEval_eq_zero p fun t => by
        obtain ⟨c, hc, rfl⟩ := onto t
        simpa [h] using h2 c hc
      ext1 j; fin_cases j <;> simp [this, h]
    · rw [additivePolyEval_neg_left]; linear_combination -h2 c hc
  choose a b ha hb b0 hab h1 using key
  obtain ⟨u, Q, hu, hQ, u0, e⟩ := exists_additiveComp_right_ore_finite p (autClosure L S) (mem_autClosure_of_pow_mem p) a b ha hb b0
  have eu : Q i₀ = u := by simpa [(h1 i₀ rfl).1, (h1 i₀ rfl).2] using (e i₀).symm
  let f : Multiplicative (Unit → κ) →* Multiplicative (ι → κ) := additivePolyMatrixHom p fun l _ => Q l
  have hf : ∀ t l, (f t).toAdd l = additivePolyEval p (Q l) (t.toAdd ()) := fun t l => by simp [f, characterEval]
  have hfs : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (σ • x) = σ • f x :=
    fun σ hσ => additivePolyMatrixHom_smul p (fun l _ => hQ l) (mem_fixingSubgroup_autClosure_iff.2 hσ)
  have fF : {z : Multiplicative (ι → κ) | ∀ l, additivePolyEval p (b l) (z.toAdd l) = 0}.Finite :=
    Finite.pi' fun l => finite_setOf_additivePolyEval_eq_zero p (b0 l)
  have hk : ∀ c ∈ C, ∀ t, c.toAdd i₀ = (f t).toAdd i₀ →
      ∀ l, additivePolyEval p (b l) (c.toAdd l) = additivePolyEval p (b l) ((f t).toAdd l) := fun c hc t h l => by
    rw [← hab l c hc, h, hf, hf, eu, ← additivePolyEval_additiveComp, e, additivePolyEval_additiveComp]
  have e1 : C ≤ f.range := by
    refine hC.le_of_finite_cosets_cover hG hF fS ?_ fF fun c hc => ?_
    · rintro σ hσ _ ⟨x, rfl⟩
      exact ⟨σ • x, hfs σ hσ x⟩
    · obtain ⟨t, ht⟩ := additivePolyEval_surjective p u0 (c.toAdd i₀)
      refine ⟨f (Multiplicative.ofAdd fun _ => t), ⟨_, rfl⟩, _, fun l => ?_,
        (mul_inv_cancel_left _ c).symm⟩
      have := hk c hc (Multiplicative.ofAdd fun _ => t) (by rw [hf, eu]; exact ht.symm) l
      simp [additivePolyEval_add_right, additivePolyEval_neg_right, this]
  have e2 : f.range ≤ C := by
    refine (isConnected_range hinf fS f hfs).le_of_finite_cosets_cover hG hF fS hS fF ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc, h⟩ := onto ((f t).toAdd i₀)
    refine ⟨c, hc, _, fun l => ?_, (mul_inv_cancel_left c _).symm⟩
    simp [additivePolyEval_add_right, additivePolyEval_neg_right, hk c hc t h l]
  refine ⟨Q, eu ▸ u0, hQ, fun z => ⟨fun hz => ?_, fun ⟨t, ht⟩ => e2
    ⟨Multiplicative.ofAdd fun _ => t, ext_of_toAdd_apply fun l => by rw [hf, ht]; rfl⟩⟩⟩
  obtain ⟨t, rfl⟩ := e1 hz
  exact ⟨_, hf t⟩

theorem exists_param_option_of_surjective_none (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {C : Subgroup (Multiplicative (Option ι → κ))}
    (hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C ≤ 1)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C)
    (onto : ∀ t, ∃ c ∈ C, c.toAdd none = t) :
    ∃ (P : κ[X]) (Q : ι → κ[X]), P ≠ 0 ∧ CoeffsMem (autClosure L S : Set κ) P ∧
      (∀ l, CoeffsMem (autClosure L S : Set κ) (Q l)) ∧
      ∀ z, z ∈ C ↔ ∃ t, z.toAdd none = additivePolyEval p P t ∧ ∀ l, z.toAdd (some l) = additivePolyEval p (Q l) t := by
  obtain ⟨Q, h0, h1, h2⟩ := exists_param_of_surjective_coord p hinf hC hd fS hS none onto
  exact ⟨Q none, fun l => Q (some l), h0, h1 _, fun l => h1 _, fun z => by
    simp only [h2, Option.forall]⟩

include p in
theorem dim_top_pi (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) :
    infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) = Fintype.card ι := by
  refine le_antisymm (dim_le_of_isConnected (algebraicMatroidGeometry L κ hinf) hasBoundedRankSupport_pi (isConnected_top hinf))
    (not_lt.1 fun h => ?_)
  obtain ⟨χ, h0, h⟩ := exists_characterEval_toAdd_eq_zero_of_dim_lt_card p hinf (isConnected_top hinf) h
  exact h0 (eq_zero_of_characterEval_eq_zero p fun z => h (Multiplicative.ofAdd z) trivial)

end Desingularization.AbsorbingWords

end VectorSubgroupParametrization
