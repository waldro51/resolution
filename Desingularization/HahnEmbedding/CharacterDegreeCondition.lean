module

public import Desingularization.HahnEmbedding.GenericAdditiveFamily

@[expose] public section

section NonvanishingEvaluation

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

lemma isRkFinite_empty : (AlgebraicIndependent.matroid L κ).IsRkFinite (∅ : Set κ) :=
  (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty

lemma isGenericTupleOver_empty_of_isGenericTuple_family {J : Type*} [Fintype J] {S : Set κ}
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    {y : J → Fin N → κ} (hy : IsGenericTuple L S (fun x : J × Fin N => y x.1 x.2)) (j : J) :
    IsGenericTupleOver L ∅ (y j) := by
  have h1 := hy.comp fS (f := fun i : Fin N => (j, i)) fun a b hab => (Prod.ext_iff.1 hab).2
  exact isGenericTuple_iff_isGenericTupleOver.1 (isGenericTuple_of_subset isRkFinite_empty fS (empty_subset _) h1)

lemma aeval_ne_zero_of_isGenericTupleOver (H : GenericAdditiveFamily h u) {α : Fin N → κ} (hα : IsGenericTupleOver L ∅ α) :
    MvPolynomial.aeval α u ≠ 0 := by
  have h1 := (isGenericTuple_iff_isGenericTupleOver.2 hα).algebraicIndependent isRkFinite_empty
  have h2 := h1.restrictScalars (algebraMap L (closureField L (∅ : Set κ))).injective
  exact fun h0 => H.u0 (h2 (by rw [h0, map_zero]))

lemma valueWord_eq_one_of_algebraicIndependent (H : GenericAdditiveFamily h u) {J : Type} [Fintype J] {m : ℕ} (ε : Fin m → ℤ) (a : Fin m → J)
    (y y' : J → Fin N → κ) (s : Fin m → κ)
    (hy : AlgebraicIndependent (closureField L (range s)) (fun x : J × Fin N => y x.1 x.2))
    (hU : ∀ j, MvPolynomial.aeval (y j) u ≠ 0) (hU' : ∀ j, MvPolynomial.aeval (y' j) u ≠ 0)
    (h1 : valueWord h ε (fun k => y (a k)) s = 1) : valueWord h ε (fun k => y' (a k)) s = 1 := by
  set K := closureField L (range s)
  let Ψ : MvPolynomial (J × Fin N) K →+* κ :=
    (MvPolynomial.aeval fun x : J × Fin N => y x.1 x.2).toRingHom
  let Ψ' : MvPolynomial (J × Fin N) K →+* κ :=
    (MvPolynomial.aeval fun x : J × Fin N => y' x.1 x.2).toRingHom
  let ι₀ : L →+* MvPolynomial (J × Fin N) K := (algebraMap K _).comp (algebraMap L K)
  have hs : ∀ k, s k ∈ K := fun k => mem_closureField.2 (subset_closure_of_subset rfl subset_rfl ⟨k, rfl⟩)
  let x : (Fin m × Fin N) ⊕ Fin m → MvPolynomial (J × Fin N) K :=
    Sum.elim (fun q => MvPolynomial.X (a q.1, q.2)) (fun k => MvPolynomial.C ⟨s k, hs k⟩)
  refine H.spec m ε _ _ s s (fun k => hU (a k)) (fun k => hU' (a k)) (fun f hf => ?_) h1
  have e1 : affinePoint (fun k => y (a k)) s = fun i => Ψ (x i) := by
    funext i; rcases i with ⟨k, i⟩ | k <;> simp [affinePoint, x, Ψ]
  have e2 : affinePoint (fun k => y' (a k)) s = fun i => Ψ' (x i) := by
    funext i; rcases i with ⟨k, i⟩ | k <;> simp [affinePoint, x, Ψ']
  rw [e1] at hf
  rw [e2]
  exact aeval_eq_zero_of_injective_specialization Ψ Ψ' ι₀ hy (fun c => (IsScalarTower.algebraMap_apply L K κ c).symm ▸ by simp [Ψ, ι₀])
    (fun c => (IsScalarTower.algebraMap_apply L K κ c).symm ▸ by simp [Ψ', ι₀]) x f hf

lemma isAdditiveToMul_of_aeval_ne_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
    {α : Fin N → κ}
    (hα : MvPolynomial.aeval α u ≠ 0) : IsAdditiveToMul (h α) := by
  intro s t
  let v : Fin 3 → κ := ![s, t, s + t]
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite (range v) := isRkFinite_range_of_finite v
  obtain ⟨y, hy⟩ := exists_isGenericTuple hinf fS (Fin 1 × Fin N)
  let yy : Fin 1 → Fin N → κ := fun j i => y (j, i)
  have hg : IsGenericTupleOver L ∅ (yy 0) := isGenericTupleOver_empty_of_isGenericTuple_family fS (y := yy) hy 0
  have h1 : valueWord h ![1, 1, -1] (fun k => yy ((fun _ => (0 : Fin 1)) k)) v = 1 := by
    have := (H.gen _ hg).1 s t
    simp [valueWord, List.ofFn_succ, v, this]
  have := valueWord_eq_one_of_algebraicIndependent H ![1, 1, -1] (fun _ => (0 : Fin 1)) yy (fun _ => α) v (hy.algebraicIndependent fS)
    (fun j => by rw [Subsingleton.elim j 0]; exact aeval_ne_zero_of_isGenericTupleOver H hg) (fun _ => hα) h1
  simp [valueWord, List.ofFn_succ, v] at this
  rw [← mul_assoc] at this
  exact (mul_inv_eq_one.1 this).symm

lemma commute_of_aeval_ne_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
    {α β : Fin N → κ}
    (hα : MvPolynomial.aeval α u ≠ 0) (hβ : MvPolynomial.aeval β u ≠ 0) (s t : κ) :
    Commute (h α s) (h β t) := by
  let v : Fin 4 → κ := ![s, t, s, t]
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite (range v) := isRkFinite_range_of_finite v
  obtain ⟨y, hy⟩ := exists_isGenericTuple hinf fS (Fin 2 × Fin N)
  let yy : Fin 2 → Fin N → κ := fun j i => y (j, i)
  have hg : ∀ j, IsGenericTupleOver L ∅ (yy j) := isGenericTupleOver_empty_of_isGenericTuple_family fS (y := yy) hy
  have c := (H.gen _ (hg 0)).2.2 (yy 1) s t (hg 1)
  have key : h (yy 0) s * h (yy 1) t * (h (yy 0) s)⁻¹ * (h (yy 1) t)⁻¹ = 1 := by
    rw [c.eq]; group
  have h1 : valueWord h ![1, 1, -1, -1] (fun k => yy (![0, 1, 0, 1] k)) v = 1 := by
    simpa [valueWord, List.ofFn_succ, v, mul_assoc] using key
  have := valueWord_eq_one_of_algebraicIndependent H ![1, 1, -1, -1] ![0, 1, 0, 1] yy ![α, β] v (hy.algebraicIndependent fS)
    (fun j => aeval_ne_zero_of_isGenericTupleOver H (hg j)) (fun j => by fin_cases j <;> simpa) h1
  simp only [valueWord, List.ofFn_succ, v] at this
  simp at this
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact this

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end NonvanishingEvaluation

section JointlyGeneric

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

variable (L) in
def IsJointlyGeneric {ι : Type*} [Fintype ι] (S : Set κ) (β : ι → Fin N → κ) : Prop :=
  IsGenericTuple L S (fun x : ι × Fin N => β x.1 x.2)

section
variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {S : Set κ}

lemma IsJointlyGeneric.aeval_ne_zero (H : GenericAdditiveFamily h u) (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    {β : ι → Fin N → κ} (hβ : IsJointlyGeneric L S β) (j : ι) :
    MvPolynomial.aeval (β j) u ≠ 0 := aeval_ne_zero_of_isGenericTupleOver H (isGenericTupleOver_empty_of_isGenericTuple_family fS hβ j)

lemma IsJointlyGeneric.isGenericTupleOver_empty (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {β : ι → Fin N → κ}
    (hβ : IsJointlyGeneric L S β) (j : ι) :
    IsGenericTupleOver L ∅ (β j) := isGenericTupleOver_empty_of_isGenericTuple_family fS hβ j

lemma IsJointlyGeneric.comp_of_injective (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {β : ι → Fin N → κ}
    (hβ : IsJointlyGeneric L S β) {f : ι' → ι}
    (hf : Function.Injective f) : IsJointlyGeneric L S (fun j => β (f j)) :=
  IsGenericTuple.comp fS hβ (f := Prod.map f id) (hf.prodMap Function.injective_id)

lemma range_cons_uncurry {m : ℕ} (a : Fin N → κ) (b : Fin m → Fin N → κ) :
    range (fun x : Fin (m + 1) × Fin N => (Fin.cons a b : Fin (m + 1) → Fin N → κ) x.1 x.2) =
      range a ∪ range (fun x : Fin m × Fin N => b x.1 x.2) := by
  ext y
  constructor
  · rintro ⟨⟨j, i⟩, rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl ⟨i, by simp⟩
    | succ j => exact Or.inr ⟨(j, i), by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨⟨j, i⟩, rfl⟩)
    · exact ⟨(0, i), by simp⟩
    · exact ⟨(j.succ, i), by simp⟩

lemma card_fin_succ_prod (m : ℕ) : Fintype.card (Fin (m + 1) × Fin N) =
    Fintype.card (Fin N) + Fintype.card (Fin m × Fin N) := by
  simp [Fintype.card_prod]; ring

lemma isJointlyGeneric_cons {m : ℕ} {a : Fin N → κ} {b : Fin m → Fin N → κ} (ha : IsGenericTuple L S a)
    (hb : IsJointlyGeneric L (S ∪ range a) b) : IsJointlyGeneric L S (Fin.cons a b : Fin (m + 1) → Fin N → κ) :=
  isGenericTuple_of_union_range (range_cons_uncurry a b) (card_fin_succ_prod m) ha hb

lemma isGenericTuple_and_isJointlyGeneric_of_cons (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {m : ℕ}
    {a : Fin N → κ} {b : Fin m → Fin N → κ}
    (h : IsJointlyGeneric L S (Fin.cons a b : Fin (m + 1) → Fin N → κ)) : IsGenericTuple L S a ∧ IsJointlyGeneric L (S ∪ range a) b :=
  isGenericTuple_and_of_union_range fS (range_cons_uncurry a b) (card_fin_succ_prod m) h

lemma isRkFinite_range_family {m : ℕ} (β : Fin m → Fin N → κ) :
    (AlgebraicIndependent.matroid L κ).IsRkFinite
      (range fun x : Fin m × Fin N => β x.1 x.2) := isRkFinite_range_of_finite _

end

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
include hinf H

lemma isAdditiveToMul_wordProduct_of_aeval_ne_zero {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) :
    IsAdditiveToMul (wordProduct h β) := by
  have h1 : ∀ j, IsAdditiveToMul (h (β j)) := fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hU j)
  have h2 : ∀ i j s t, Commute (h (β i) s) (h (β j) t) := fun i j s t =>
    commute_of_aeval_ne_zero hinf H (hU i) (hU j) s t
  exact isAdditiveToMul_wordProduct_of_commute h1 h2

omit hinf H in
noncomputable def wordProductHom {m : ℕ} (β : Fin m → Fin N → κ) (hadd : IsAdditiveToMul (wordProduct h β)) :
    Multiplicative (Fin m → κ) →* G :=
  MonoidHom.mk' (fun z => wordProduct h β z.toAdd) fun a b => hadd a.toAdd b.toAdd

omit hinf in
lemma wordProduct_smul_of_mem_fixingSubgroup {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    {σ : κ ≃ₐ[L] κ}
    (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (range fun x : Fin m × Fin N => β x.1 x.2))
    (z : Fin m → κ) :
    σ • wordProduct h β z = wordProduct h β (fun j => σ (z j)) := by
  rw [smul_wordProduct σ (fun j s => H.eqv σ (β j) s (hU j))]
  congr 1
  funext j i
  exact mem_fixingSubgroup_iff.1 hσ _ ⟨(j, i), rfl⟩

lemma isConnected_range_wordProductHom {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) :
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (wordProductHom β (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU)).range := by
  refine isConnected_range hinf (isRkFinite_range_family β) _ fun σ hσ x => ?_
  exact (wordProduct_smul_of_mem_fixingSubgroup H hU hσ x.toAdd).symm

omit hinf H in
lemma wordProduct_mem {m : ℕ} {β : Fin m → Fin N → κ} {K : Subgroup G} (hK : ∀ j s, h (β j) s ∈ K)
    (z : Fin m → κ) : wordProduct h β z ∈ K := by
  unfold wordProduct valueWord
  refine K.list_prod_mem fun x hx => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  simpa using hK j (z j)

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end JointlyGeneric

section SubgroupOfImage

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

omit [IsAlgClosed κ] in
variable (h) in
noncomputable def subgroupOfImage {m : ℕ} (β : Fin m → Fin N → κ) : Subgroup G := Subgroup.closure (range (wordProduct h β))

omit [IsAlgClosed κ] in
lemma subgroupOfImage_eq_range {m : ℕ} {β : Fin m → Fin N → κ} (hadd : IsAdditiveToMul (wordProduct h β)) :
    subgroupOfImage h β = (wordProductHom β hadd).range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨Multiplicative.ofAdd z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact Subgroup.subset_closure ⟨z.toAdd, rfl⟩

omit [IsAlgClosed κ] in
lemma mem_subgroupOfImage {m : ℕ} {β : Fin m → Fin N → κ} (hadd : IsAdditiveToMul (wordProduct h β)) {x : G} :
    x ∈ subgroupOfImage h β ↔ ∃ z, wordProduct h β z = x := by
  rw [subgroupOfImage_eq_range hadd]
  exact ⟨fun ⟨z, hz⟩ => ⟨z.toAdd, hz⟩, fun ⟨z, hz⟩ => ⟨Multiplicative.ofAdd z, hz⟩⟩

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
include hinf H

lemma isConnected_subgroupOfImage {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) :
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β) := by
  rw [subgroupOfImage_eq_range (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU)]
  exact isConnected_range_wordProductHom hinf H hU

theorem exists_genericFrameLength {n : ℕ} (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) :
    ∃ e, 1 ≤ e ∧ (∀ β : Fin e → Fin N → κ, IsJointlyGeneric L ∅ β →
      (e : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β)) ∧
      ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
        IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, wordProduct h β z = h α s := by
  classical
  have hG := algebraicMatroidGeometry L κ hinf
  let P : ℕ → Prop := fun m =>
    ∀ β : Fin m → Fin N → κ, IsJointlyGeneric L ∅ β →
      (m : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β)
  have hP_le : ∀ m, P m → m ≤ n := by
    intro m hm
    obtain ⟨y, hy⟩ := exists_isGenericTuple hinf isRkFinite_empty (Fin m × Fin N)
    have hβ : IsJointlyGeneric L ∅ (fun j i => y (j, i) : Fin m → Fin N → κ) := hy
    have := (hm _ hβ).trans (dim_le_of_isConnected hG hF (isConnected_subgroupOfImage hinf H (hβ.aeval_ne_zero H isRkFinite_empty)))
    exact_mod_cast this
  have P1 : P 1 := by
    intro β hβ
    have hU := hβ.aeval_ne_zero H isRkFinite_empty
    by_contra hlt
    push Not at hlt
    have h0 : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β) = 0 := by
      simpa using hlt
    have hbot := (connectedSubgroupDimStrictMono κ (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) hG G n hF _
      (isConnected_subgroupOfImage hinf H hU)).2.1 h0
    obtain ⟨s, hs⟩ := (H.gen _ (hβ.isGenericTupleOver_empty isRkFinite_empty 0)).2.1
    refine hs ?_
    have : h (β 0) s ∈ subgroupOfImage h β := by
      rw [mem_subgroupOfImage (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU)]
      exact ⟨Pi.single 0 s, wordProduct_single (fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hU j)) 0 s⟩
    rw [hbot] at this
    exact this
  set e := Nat.findGreatest P n
  have he1 : 1 ≤ e := Nat.le_findGreatest (hP_le 1 P1) P1
  have hPe : P e := Nat.findGreatest_spec (hP_le 1 P1) P1
  have hnP : ¬ P (e + 1) := by
    by_cases hle : e + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e) hle
    · exact fun hP => hle (hP_le _ hP)
  refine ⟨e, he1, hPe, ?_⟩
  intro α β hαβ s
  simp only [P, not_forall, not_le] at hnP
  obtain ⟨γ, hγ, hlt⟩ := hnP
  have hUγ := hγ.aeval_ne_zero H isRkFinite_empty
  have hγt : IsJointlyGeneric L ∅ (Fin.tail γ) := hγ.comp_of_injective isRkFinite_empty (Fin.succ_injective _)
  have hUt := hγt.aeval_ne_zero H isRkFinite_empty
  have incl : subgroupOfImage h (Fin.tail γ) ≤ subgroupOfImage h γ := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨z, rfl⟩
    refine Subgroup.subset_closure ⟨Fin.cons 0 z, ?_⟩
    rw [wordProduct_succ, Fin.tail_cons, Fin.cons_zero, (isAdditiveToMul_of_aeval_ne_zero hinf H (hUγ 0)).map_zero, one_mul]
  have hd := dim_le_dim_and_eq_of_le hG hF (isConnected_subgroupOfImage hinf H hUγ) (isConnected_subgroupOfImage hinf H hUt) incl
  have hle : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h γ) ≤ e := by
    have hfin : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h γ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (dim_le_of_isConnected hG hF (isConnected_subgroupOfImage hinf H hUγ))
    lift infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h γ) to ℕ using hfin with d
    have : d < e + 1 := by exact_mod_cast hlt
    exact_mod_cast Nat.lt_succ_iff.1 this
  have heq := hd.2 (hle.trans (hPe _ hγt))
  obtain ⟨σ, -, hσ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hγ hαβ
  have hz : h (γ 0) (σ.symm s) ∈ subgroupOfImage h (Fin.tail γ) := by
    rw [heq, mem_subgroupOfImage (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUγ)]
    exact ⟨Pi.single 0 (σ.symm s), wordProduct_single (fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hUγ j)) 0 _⟩
  obtain ⟨z, hz⟩ := (mem_subgroupOfImage (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUt)).1 hz
  refine ⟨fun j => σ (z j), ?_⟩
  have e1 := H.eqv σ (γ 0) (σ.symm s) (hUγ 0)
  have e2 := smul_wordProduct σ (fun j s => H.eqv σ (Fin.tail γ j) s (hUt j)) z
  rw [← hz, e2] at e1
  rw [AlgEquiv.apply_symm_apply] at e1
  have e3 : (fun j i => σ (Fin.tail γ j i)) = β := by
    funext j i
    have := hσ (j.succ, i)
    simpa [Fin.tail] using this
  have e4 : (fun i => σ (γ 0 i)) = α := by
    funext i
    have := hσ (0, i)
    simpa using this
  rw [e3, e4] at e1
  exact e1

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end SubgroupOfImage

section GenericValuesSubgroup

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups Desingularization.AbsorbingWords.LeastSupportStabilizer
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

lemma exists_mem_le_relRankNat_of_le_dim {G' : Type*} [Group G'] [MulDistribMulAction (κ ≃ₐ[L] κ) G'] {n : ℕ}
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G' n)
    {H' : Subgroup G'} {e : ℕ}
    (hd : (e : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H') {B₀ : Set κ}
    (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀) :
    ∃ x ∈ H', e ≤ relRankNat (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ x := by
  have hG := algebraicMatroidGeometry L κ hinf
  obtain ⟨x, hx, hmax⟩ := exists_relRankNat_max_mem hG hF hB₀.isRkFinite H'
  refine ⟨x, hx, ?_⟩
  have : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H' ≤
      relRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ x :=
    iInf₂_le_of_le B₀ hB₀ (iSup₂_le fun y hy => by
      rw [← cast_relRankNat hG hF hB₀.isRkFinite, ← cast_relRankNat hG hF hB₀.isRkFinite]; exact_mod_cast hmax y hy)
  rw [← cast_relRankNat hG hF hB₀.isRkFinite] at this
  exact_mod_cast hd.trans this

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
include hinf H

lemma mem_closure_of_wordProduct_eq_one {n : ℕ} (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    {β : Fin e → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    (hd : (e : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β))
    {z : Fin e → κ} (hz : wordProduct h β z = 1) (i : Fin e) :
    z i ∈ (AlgebraicIndependent.matroid L κ).closure
      (range fun x : Fin e × Fin N => β x.1 x.2) := by
  set B₀ := (AlgebraicIndependent.matroid L κ).closure
    (range fun x : Fin e × Fin N => β x.1 x.2)
  have hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀ := isFiniteRankFlat_closure (isRkFinite_range_family β)
  have hadd := isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU
  obtain ⟨x, hx, hrk⟩ := exists_mem_le_relRankNat_of_le_dim hinf hF (H' := subgroupOfImage h β) hd hB₀
  obtain ⟨y, rfl⟩ := (mem_subgroupOfImage hadd).1 hx
  exact mem_of_eq_one_of_le_relRankNat hinf hF hadd hB₀
    (fun σ hσ z => wordProduct_smul_of_mem_fixingSubgroup H hU (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl)) z) hrk hz i

lemma subgroupOfImage_eq_genericValuesSubgroup {e : ℕ}
    (hL1 : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, wordProduct h β z = h α s)
    {β : Fin e → Fin N → κ} (hβ : IsJointlyGeneric L ∅ β) : subgroupOfImage h β = genericValuesSubgroup L h := by
  have hU := hβ.aeval_ne_zero H isRkFinite_empty
  have hadd := isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨z, rfl⟩
    exact wordProduct_mem (K := genericValuesSubgroup L h)
      (fun j s => Subgroup.subset_closure ⟨β j, s, hβ.isGenericTupleOver_empty isRkFinite_empty j, rfl⟩) z
  · rintro _ ⟨α, s, hα, rfl⟩
    set Sβ := range fun x : Fin e × Fin N => β x.1 x.2
    have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite (range α ∪ Sβ) :=
      (isRkFinite_range_of_finite α).union (isRkFinite_range_family β)
    obtain ⟨y, hy⟩ := exists_isGenericTuple hinf fS (Fin e × Fin N)
    set β' : Fin e → Fin N → κ := fun j i => y (j, i)
    have hβ' : IsJointlyGeneric L (range α ∪ Sβ) β' := hy
    have h1 : IsJointlyGeneric L ∅ (Fin.cons α β' : Fin (e + 1) → Fin N → κ) := by
      refine isJointlyGeneric_cons (isGenericTuple_iff_isGenericTupleOver.2 hα) ?_
      rw [empty_union]
      exact isGenericTuple_of_subset (isRkFinite_range_of_finite α) fS subset_union_left hβ'
    have hU' := h1.aeval_ne_zero H isRkFinite_empty
    have hadd' := isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H (fun j => hU' j.succ)
    obtain ⟨z, hz⟩ := hL1 α β' h1 s
    rw [← hz]
    refine wordProduct_mem (fun j t => ?_) z
    have h2 : IsJointlyGeneric L ∅ (Fin.cons (β' j) β : Fin (e + 1) → Fin N → κ) := by
      have g1 : IsGenericTuple L (range α ∪ Sβ) (β' j) := by
        exact IsGenericTuple.comp fS (hβ' : IsGenericTuple L _ _) (f := fun i : Fin N => (j, i))
          fun a b hab => (Prod.ext_iff.1 hab).2
      have g2 : IsGenericTuple L (∅ ∪ Sβ) (β' j) := by
        rw [empty_union]; exact isGenericTuple_of_subset (isRkFinite_range_family β) fS subset_union_right g1
      exact isGenericTuple_of_union_range ((range_cons_uncurry _ _).trans (union_comm _ _)) (by rw [card_fin_succ_prod, add_comm]) hβ g2
    obtain ⟨w, hw⟩ := hL1 (β' j) β h2 t
    rw [← hw]
    exact Subgroup.subset_closure ⟨w, rfl⟩

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end GenericValuesSubgroup

section WordProductParametrization

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u) {n : ℕ}
  (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
  (he : ∀ β : Fin e → Fin N → κ, IsJointlyGeneric L ∅ β → (e : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ)
    (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β))
  (hL1 : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
    IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, wordProduct h β z = h α s)
include hinf H hF he

lemma aeval_ne_zero_and_isJointlyGeneric_tail {α : Fin N → κ} {β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ)) :
    (∀ j, MvPolynomial.aeval (β j) u ≠ 0) ∧ MvPolynomial.aeval α u ≠ 0 ∧ IsJointlyGeneric L ∅ β := by
  refine ⟨fun j => by simpa using hab.aeval_ne_zero H isRkFinite_empty j.succ, by simpa using hab.aeval_ne_zero H isRkFinite_empty 0,
    ?_⟩
  have := (isGenericTuple_and_isJointlyGeneric_of_cons isRkFinite_empty hab).2
  rw [empty_union] at this
  exact isGenericTuple_of_subset isRkFinite_empty (isRkFinite_range_of_finite α) (empty_subset _) this

omit hinf H hF he in
lemma wordProduct_sub {m : ℕ} {β : Fin m → Fin N → κ} (hadd : IsAdditiveToMul (wordProduct h β)) (a b : Fin m → κ) :
    wordProduct h β (a - b) = wordProduct h β a * (wordProduct h β b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← hadd, sub_add_cancel]

lemma noPolynomialLineInKer_wordProduct {β : Fin e → Fin N → κ} (hβ : IsJointlyGeneric L ∅ β) : NoPolynomialLineInKer p (wordProduct h β) :=
  noPolynomialLineInKer_of_ker_subset_closure hinf p (isRkFinite_range_family β) fun _ hz i =>
    mem_closure_of_wordProduct_eq_one hinf H hF (hβ.aeval_ne_zero H isRkFinite_empty) (he β hβ) hz i

include hL1 in
lemma exists_isPolynomialParametrization_wordProduct {α : Fin N → κ} {β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ)) :
    ∃ P Q, IsPolynomialParametrization p (h α) (wordProduct h β) P Q ∧
      CoeffsMem (autClosure L (range α ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ) P ∧
      ∀ l, CoeffsMem (autClosure L (range α ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ) (Q l) := by
  obtain ⟨hUβ, hUα, hβ⟩ := aeval_ne_zero_and_isJointlyGeneric_tail hinf H hF he hab
  set S := range α ∪ range fun x : Fin e × Fin N => β x.1 x.2
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S :=
    (isRkFinite_range_of_finite α).union (isRkFinite_range_family β)
  refine exists_isPolynomialParametrization_coeffsMem p hinf (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUβ) fS
    (fun σ hσ z => wordProduct_smul_of_mem_fixingSubgroup H hUβ (mem_fixingSubgroup_of_subset hσ subset_union_right) z)
    (fun z hz i => (AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right
      (mem_closure_of_wordProduct_eq_one hinf H hF hUβ (he β hβ) hz i))
    (isAdditiveToMul_of_aeval_ne_zero hinf H hUα) (fun σ hσ s => ?_) (hL1 α β hab)
  rw [H.eqv σ α s hUα]
  congr 1
  funext i
  exact mem_fixingSubgroup_iff.1 hσ _ (Or.inl ⟨i, rfl⟩)

lemma natDegree_le_of_isPolynomialParametrization {α : Fin N → κ} {β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ)) {P : κ[X]} {Q : Fin e → κ[X]}
    (hpar : IsPolynomialParametrization p (h α) (wordProduct h β) P Q) (l : Fin e) : (Q l).natDegree ≤ P.natDegree := by
  classical
  obtain ⟨hUβ, hUα, hβ⟩ := aeval_ne_zero_and_isJointlyGeneric_tail hinf H hF he hab
  by_cases hq : Q l = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  set γ : Fin (e + 1) → Fin N → κ := Fin.cons α β
  set τ := Equiv.swap (0 : Fin (e + 1)) l.succ
  have hγ' : IsJointlyGeneric L ∅ (fun j => γ (τ j)) := hab.comp_of_injective isRkFinite_empty τ.injective
  obtain ⟨σ, -, hσ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hab hγ'
  have e4 : (fun i => σ (α i)) = β l := by
    funext i; have := hσ (0, i); simpa [γ, τ, Equiv.swap_apply_left] using this
  have e3 : (fun j i => σ (β j i)) = Function.update β l α := by
    funext j i
    have := hσ (j.succ, i)
    by_cases hj : j = l
    · subst hj; simpa [γ, τ, Equiv.swap_apply_right] using this
    · have hne : j.succ ≠ l.succ := fun h' => hj (Fin.succ_injective _ h')
      have h7 : σ (γ j.succ i) = γ (τ j.succ) i := this
      rw [show τ j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hne] at h7
      simpa [γ, hj] using h7
  have hUup : ∀ j, MvPolynomial.aeval (Function.update β l α j) u ≠ 0 := by
    intro j; by_cases hj : j = l
    · subst hj; simpa using hUα
    · simpa [hj] using hUβ j
  have hparσ := isPolynomialParametrization_map_of_smul (p := p) σ (f' := h (β l)) (Θ' := wordProduct h (Function.update β l α))
    (fun s => by rw [H.eqv σ α s hUα, e4]) (fun z => by
      rw [smul_wordProduct σ (fun j s => H.eqv σ (β j) s (hUβ j)), e3]) hpar
  have hadd := isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUβ
  let Qσ : Fin e → κ[X] := fun l' => (Q l').map (σ : κ →+* κ)
  let Pσ : κ[X] := P.map (σ : κ →+* κ)
  let R : Fin e → κ[X] := fun l' => if l' = l then Pσ else -Qσ l'
  have hpar2 : IsPolynomialParametrization p (h α) (wordProduct h β) (Qσ l) R := by
    refine ⟨(Polynomial.map_ne_zero_iff σ.injective).2 hq, fun t => ?_⟩
    have k := hparσ.2 t
    rw [wordProduct_update (fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hUβ j))
      (fun i j => commute_of_aeval_ne_zero hinf H (hUβ i) (hUβ j)) l α (isAdditiveToMul_of_aeval_ne_zero hinf H hUα)
      (fun i j => commute_of_aeval_ne_zero hinf H (hUup i) (hUup j))] at k
    have e5 : (fun l' => additivePolyEval p (R l') t) = Pi.single l (additivePolyEval p Pσ t) -
        Function.update (fun l' => additivePolyEval p (Qσ l') t) l 0 := by
      funext l'
      by_cases hl : l' = l
      · subst hl; simp [R]
      · simp [R, hl, additivePolyEval_neg_left]
    rw [e5, wordProduct_sub hadd, wordProduct_single (fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hUβ j)), k]
    exact (mul_inv_cancel_right _ _).symm
  have := natDegree_le_of_isPolynomialParametrization_swap (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUβ) (noPolynomialLineInKer_wordProduct hinf H hF he hβ) hpar hpar2 l
    (natDegree_map_eq_of_injective σ.injective _)
    (by simp only [R, if_pos rfl, Pσ]; exact natDegree_map_eq_of_injective σ.injective _)
  exact this

include hL1 in
theorem exists_isPolynomialParametrization_det_ne_zero {α β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (fun x : Fin e ⊕ Fin e => Sum.elim α β x)) :
    ∃ (P : Fin e → κ[X]) (Q : Fin e → Fin e → κ[X]),
      (∀ i, IsPolynomialParametrization p (h (α i)) (wordProduct h β) (P i) (Q i) ∧
        CoeffsMem (autClosure L (range (α i) ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ) (P i) ∧
        ∀ l, CoeffsMem (autClosure L (range (α i) ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ)
          (Q i l)) ∧
      (∀ i l, (Q i l).natDegree ≤ (P i).natDegree) ∧
      (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0 := by
  have c1 : ∀ i, IsJointlyGeneric L ∅ (Fin.cons (α i) β : Fin (e + 1) → Fin N → κ) := by
    intro i
    have := hab.comp_of_injective isRkFinite_empty
      (f := (Fin.cons (Sum.inl i) Sum.inr : Fin (e + 1) → Fin e ⊕ Fin e))
      (Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩)
    have eq : (Fin.cons (α i) β : Fin (e + 1) → Fin N → κ) =
        fun j => Sum.elim α β ((Fin.cons (Sum.inl i) Sum.inr : Fin (e + 1) → Fin e ⊕ Fin e) j) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [eq]; exact this
  have c2 : ∀ l, IsJointlyGeneric L ∅ (Fin.cons (β l) α : Fin (e + 1) → Fin N → κ) := by
    intro l
    have := hab.comp_of_injective isRkFinite_empty
      (f := (Fin.cons (Sum.inr l) Sum.inl : Fin (e + 1) → Fin e ⊕ Fin e))
      (Fin.cons_injective_iff.2 ⟨by simp, Sum.inl_injective⟩)
    have eq : (Fin.cons (β l) α : Fin (e + 1) → Fin N → κ) =
        fun j => Sum.elim α β ((Fin.cons (Sum.inr l) Sum.inl : Fin (e + 1) → Fin e ⊕ Fin e) j) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [eq]; exact this
  have hUα : ∀ i, MvPolynomial.aeval (α i) u ≠ 0 := fun i => hab.aeval_ne_zero H isRkFinite_empty (Sum.inl i)
  have hUβ : ∀ l, MvPolynomial.aeval (β l) u ≠ 0 := fun l => hab.aeval_ne_zero H isRkFinite_empty (Sum.inr l)
  have hβ : IsJointlyGeneric L ∅ β := hab.comp_of_injective isRkFinite_empty Sum.inr_injective
  choose P Q hPQ hP hQ using fun i => exists_isPolynomialParametrization_wordProduct hinf H hF he hL1 (p := p) (c1 i)
  choose P' Q' hPQ' _ _ using fun l => exists_isPolynomialParametrization_wordProduct hinf H hF he hL1 (p := p) (c2 l)
  have d1 := fun i l => natDegree_le_of_isPolynomialParametrization hinf H hF he (c1 i) (hPQ i) l
  have d2 := fun l i => natDegree_le_of_isPolynomialParametrization hinf H hF he (c2 l) (hPQ' l) i
  refine ⟨P, Q, fun i => ⟨hPQ i, hP i, hQ i⟩, d1, ?_⟩
  exact det_leadingCoeffMatrix_ne_zero (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUα) (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUβ) (noPolynomialLineInKer_wordProduct hinf H hF he hβ)
    (wordProduct_single fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hUα j)) (wordProduct_single fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hUβ j))
    hPQ hPQ' d1 d2

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end WordProductParametrization

section CharacterDegreeCondition

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

omit [IsAlgClosed κ] in
lemma additiveComp_map [IsAlgClosed κ] (σ : κ ≃ₐ[L] κ) (a b : κ[X]) :
    (additiveComp p a b).map (σ : κ →+* κ) = additiveComp p (a.map (σ : κ →+* κ)) (b.map (σ : κ →+* κ)) := by
  refine additivePolyEval_ext p fun x => ?_
  obtain ⟨x₀, rfl⟩ := σ.surjective x
  have e1 := additivePolyEval_map p (σ : κ →+* κ) (additiveComp p a b) x₀
  have e2 := additivePolyEval_map p (σ : κ →+* κ) b x₀
  have e3 := additivePolyEval_map p (σ : κ →+* κ) a (additivePolyEval p b x₀)
  simp only [RingHom.coe_coe] at e1 e2 e3
  rw [e1, additivePolyEval_additiveComp, additivePolyEval_additiveComp, e2, e3]

lemma sumSkewComp_map (σ : κ ≃ₐ[L] κ) {e : ℕ} {B : Set κ} {χ : Fin e → κ[X]} (hχ : ∀ i, CoeffsMem B (χ i))
    (hσ : ∀ x ∈ B, σ x = x) (Q : Fin e → κ[X]) :
    sumSkewComp p χ (fun l => (Q l).map (σ : κ →+* κ)) = (sumSkewComp p χ Q).map (σ : κ →+* κ) := by
  simp only [sumSkewComp, Polynomial.map_sum, additiveComp_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hχ l).map_eq (f := (σ : κ →+* κ)) hσ]

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u) {e : ℕ}
  {Θ : (Fin e → κ) → G} (hadd : IsAdditiveToMul Θ)
  (heqv : ∀ (σ : κ ≃ₐ[L] κ) z, σ • Θ z = Θ fun i => σ (z i))
  (hker : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure ∅)
  (hr : ∀ γ, IsGenericTupleOver L ∅ γ → ∀ s, ∃ z, Θ z = h γ s)
include hinf H hadd heqv hker hr

theorem characterDegreeCondition_of_det_ne_zero {α : Fin e → Fin N → κ} (hα : IsJointlyGeneric L ∅ α) {P : Fin e → κ[X]}
    {Q : Fin e → Fin e → κ[X]} (hpar : ∀ i, IsPolynomialParametrization p (h (α i)) Θ (P i) (Q i))
    (hdeg : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (hdet : (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0) : CharacterDegreeCondition p L h Θ := by
  intro B hB χ hχ0 hχB α₀ hα₀ B' hB' s z hs hz a b ha hb hb0 hmem
  have hG := algebraicMatroidGeometry L κ hinf
  have hα₀e : IsGenericTupleOver L ∅ α₀ := TwistedCharacterCombination.isGenericTupleOver_empty hB.isRkFinite hα₀
  have hU₀ := aeval_ne_zero_of_isGenericTupleOver H hα₀e
  have hN : NoPolynomialLineInKer p Θ := noPolynomialLineInKer_of_ker_subset_closure hinf p isRkFinite_empty hker
  set S₀ := range α₀
  have fS₀ : (AlgebraicIndependent.matroid L κ).IsRkFinite S₀ := isRkFinite_range_of_finite α₀
  obtain ⟨P₀, Q₀, hpar₀, hP₀, hQ₀⟩ := exists_isPolynomialParametrization_coeffsMem p hinf hadd fS₀
    (fun σ _ z => heqv σ z)
    (fun z hz i => (AlgebraicIndependent.matroid L κ).closure_subset_closure
      (empty_subset _) (hker z hz i))
    (isAdditiveToMul_of_aeval_ne_zero hinf H hU₀) (fun σ hσ s => by
      rw [H.eqv σ α₀ s hU₀]; congr 1; funext i; exact mem_fixingSubgroup_iff.1 hσ _ ⟨i, rfl⟩)
    (fun s => hr α₀ hα₀e s)
  have hdegχ : sumSkewComp p χ Q₀ ≠ 0 ∧ (sumSkewComp p χ Q₀).natDegree = characterDegree χ + P₀.natDegree := by
    obtain ⟨y, hy⟩ := exists_isGenericTuple hinf hB.isRkFinite (Fin e × Fin N)
    set γ : Fin e → Fin N → κ := fun j i => y (j, i)
    have hγB : IsJointlyGeneric L B γ := hy
    have hγ : IsJointlyGeneric L ∅ γ := isGenericTuple_of_subset isRkFinite_empty hB.isRkFinite (empty_subset _) hγB
    obtain ⟨σ₀, -, hσ₀⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hα hγ
    have hUα := hα.aeval_ne_zero H isRkFinite_empty
    have hparσ : ∀ i, IsPolynomialParametrization p (h (γ i)) Θ ((P i).map (σ₀ : κ →+* κ))
        (fun l => (Q i l).map (σ₀ : κ →+* κ)) := fun i =>
      isPolynomialParametrization_map_of_smul σ₀ (fun s => by
        rw [H.eqv σ₀ (α i) s (hUα i)]; congr 1; funext n; exact hσ₀ (i, n))
        (heqv σ₀) (hpar i)
    have iσ : Function.Injective (σ₀ : κ →+* κ) := σ₀.injective
    have hdegσ : ∀ i l, ((Q i l).map (σ₀ : κ →+* κ)).natDegree ≤
        ((P i).map (σ₀ : κ →+* κ)).natDegree := fun i l => by
      rw [natDegree_map_eq_of_injective iσ, natDegree_map_eq_of_injective iσ]
      exact hdeg i l
    have hdetσ : (Matrix.of fun i l => ((Q i l).map (σ₀ : κ →+* κ)).coeff
        ((P i).map (σ₀ : κ →+* κ)).natDegree).det ≠ 0 := by
      have : (Matrix.of fun i l => ((Q i l).map (σ₀ : κ →+* κ)).coeff
          ((P i).map (σ₀ : κ →+* κ)).natDegree) =
          (σ₀ : κ →+* κ).mapMatrix (Matrix.of fun i l => (Q i l).coeff (P i).natDegree) := by
        ext i l
        simp [natDegree_map_eq_of_injective iσ, coeff_map]
      rw [this, ← RingHom.map_det]
      exact (_root_.map_ne_zero _).2 hdet
    obtain ⟨i, hi0, hid⟩ := exists_sumSkewComp_natDegree_eq_of_det_ne_zero p _ _ hdegσ hdetσ hχ0
    have hγi : IsGenericTuple L B (γ i) := IsGenericTuple.comp hB.isRkFinite hγB (f := fun n : Fin N => (i, n))
      fun a b hab => (Prod.ext_iff.1 hab).2
    obtain ⟨τ, hτ, hτγ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple hB.isRkFinite hγi (isGenericTuple_iff_isGenericTupleOver.2 hα₀)
    rw [hB.closure_eq] at hτ
    have iτ : Function.Injective (τ : κ →+* κ) := τ.injective
    have hτB : ∀ x ∈ B, τ x = x := fun x hx => mem_fixingSubgroup_iff.1 hτ x hx
    have hUγ := hγ.aeval_ne_zero H isRkFinite_empty
    have hparτ := isPolynomialParametrization_map_of_smul τ (f' := h α₀) (fun s => by
        rw [H.eqv τ (γ i) s (hUγ i)]; congr 1; funext n; exact hτγ n)
        (heqv τ) (hparσ i)
    obtain ⟨c1, c2⟩ := sumSkewComp_eq_zero_iff_and_natDegree_add_eq hadd hN hpar₀ hparτ χ
    rw [sumSkewComp_map τ hχB hτB] at c1 c2
    have hv0 : sumSkewComp p χ Q₀ ≠ 0 := fun h0 =>
      hi0 (by
        have := c1.1 h0
        exact (Polynomial.map_eq_zero_iff τ.injective).1 this)
    refine ⟨hv0, ?_⟩
    have := c2 hv0
    simp only [natDegree_map_eq_of_injective iτ] at this
    rw [hid] at this
    omega
  set E := closureField L (B ∪ S₀)
  have hEB' : (E : Set κ) = B' := by rw [coe_closureField, hB']
  have hS₀E : (autClosure L S₀ : Set κ) ⊆ E := by
    rw [hEB', hB']
    exact (autClosure_subset_closure).trans
      ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right)
  have hBE : B ⊆ E := by rw [hEB', hB']; exact subset_closure_of_subset rfl subset_union_left
  have hP₀E : CoeffsMem (E : Set κ) P₀ := hP₀.mono hS₀E
  have hQ₀E : ∀ l, CoeffsMem (E : Set κ) (Q₀ l) := fun l => (hQ₀ l).mono hS₀E
  have hχE : ∀ l, CoeffsMem (E : Set κ) (χ l) := fun l => (hχB l).mono hBE
  rw [← hEB'] at hs hmem ha hb
  obtain ⟨t, rfl⟩ := additivePolyEval_surjective p hpar₀.1 s
  have ht : t ∉ (E : Set κ) := fun ht => hs (hP₀E.additivePolyEval_mem p ht)
  have hzQ : ∀ i, (z - fun l => additivePolyEval p (Q₀ l) t) i ∈ (E : Set κ) := by
    intro i
    have := hker _ (hadd.map_sub_eq_one_of_eq (hz.trans (hpar₀.2 t))) i
    rw [hEB', hB']
    exact (AlgebraicIndependent.matroid L κ).closure_subset_closure (empty_subset _) this
  have hw : characterEval p χ (z - fun l => additivePolyEval p (Q₀ l) t) ∈ (E : Set κ) :=
    sum_mem fun i _ => (hχE i).additivePolyEval_mem p (hzQ i)
  have hsplit : characterEval p χ z = additivePolyEval p (sumSkewComp p χ Q₀) t + characterEval p χ (z - fun l => additivePolyEval p (Q₀ l) t) := by
    rw [additivePolyEval_sumSkewComp, ← characterEval_add_right, add_sub_cancel]
  have hmem' : additivePolyEval p (additiveComp p a P₀ + additiveComp p b (sumSkewComp p χ Q₀)) t ∈ (E : Set κ) := by
    rw [hsplit, additivePolyEval_add_right] at hmem
    have := sub_mem hmem (hb.additivePolyEval_mem p hw)
    rw [additivePolyEval_add_left, additivePolyEval_additiveComp, additivePolyEval_additiveComp]
    rwa [add_sub_assoc, add_sub_cancel_right] at this
  have hcoef : CoeffsMem (E : Set κ) (additiveComp p a P₀ + additiveComp p b (sumSkewComp p χ Q₀)) :=
    (ha.additiveComp p hP₀E).add (hb.additiveComp p (by
      unfold sumSkewComp; exact CoeffsMem.sum fun l _ => (hχE l).additiveComp p (hQ₀E l)))
  rw [hEB', hB'] at hcoef hmem' ht
  have h0 := eq_zero_of_additivePolyEval_mem_closure p hcoef ht hmem'
  obtain ⟨hv0, hvd⟩ := hdegχ
  have hbv : additiveComp p b (sumSkewComp p χ Q₀) ≠ 0 := additiveComp_ne_zero p hb0 hv0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [additiveComp_zero_left, zero_add] at h0
    exact hbv h0
  refine ⟨ha0, ?_⟩
  have e1 : additiveComp p a P₀ = -additiveComp p b (sumSkewComp p χ Q₀) := eq_neg_of_add_eq_zero_left h0
  have e2 := congrArg natDegree e1
  rw [natDegree_neg, natDegree_additiveComp p ha0 hpar₀.1, natDegree_additiveComp p hb0 hv0, hvd] at e2
  omega

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end CharacterDegreeCondition
