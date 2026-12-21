module

public import Desingularization.HahnEmbedding.LeadingCoefficientDeterminant
public import Desingularization.HahnEmbedding.ClosureMembership

@[expose] public section

section GenericTuple

open Set Polynomial

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

variable (L) in
def IsGenericTuple {ι : Type*} [Fintype ι] (S : Set κ) (y : ι → κ) : Prop :=
  (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y) =
    (AlgebraicIndependent.matroid L κ).eRk S + Fintype.card ι

lemma isGenericTuple_iff_isGenericTupleOver {N : ℕ} {B : Set κ} {α : Fin N → κ} : IsGenericTuple L B α ↔ IsGenericTupleOver L B α := by
  simp [IsGenericTuple, IsGenericTupleOver]

lemma eq_add_and_eq_add_of_add_eq {x y w : ℕ∞} {a b : ℕ} (hx : x ≠ ⊤) (h1 : y ≤ x + a) (h2 : w ≤ y + b)
    (h : w = x + (a + b)) : y = x + a ∧ w = y + b := by
  lift x to ℕ using hx
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
  lift y to ℕ using hy
  have hw : w ≠ ⊤ := by rw [h]; simp
  lift w to ℕ using hw
  norm_cast at *
  omega

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {S T : Set κ}

lemma isGenericTuple_and_of_union_range (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {w : ι → κ}
    {y : ι₁ → κ} {z : ι₂ → κ}
    (hr : range w = range y ∪ range z)
    (hc : Fintype.card ι = Fintype.card ι₁ + Fintype.card ι₂) (h : IsGenericTuple L S w) :
    IsGenericTuple L S y ∧ IsGenericTuple L (S ∪ range y) z := by
  have e1 : (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y) ≤
      (AlgebraicIndependent.matroid L κ).eRk S + Fintype.card ι₁ :=
    ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
      (by gcongr; exact eRk_range_le_card y)
  have e2 : (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y ∪ range z) ≤
      (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y) + Fintype.card ι₂ :=
    ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
      (by gcongr; exact eRk_range_le_card z)
  rw [IsGenericTuple, hr, ← union_assoc, hc, Nat.cast_add] at h
  obtain ⟨h1, h2⟩ := eq_add_and_eq_add_of_add_eq fS.eRk_lt_top.ne e1 e2 h
  exact ⟨h1, h2⟩

lemma isGenericTuple_of_union_range {w : ι → κ} {y : ι₁ → κ} {z : ι₂ → κ} (hr : range w = range y ∪ range z)
    (hc : Fintype.card ι = Fintype.card ι₁ + Fintype.card ι₂) (h1 : IsGenericTuple L S y)
    (h2 : IsGenericTuple L (S ∪ range y) z) : IsGenericTuple L S w := by
  rw [IsGenericTuple, hr, ← union_assoc, h2, h1, hc, Nat.cast_add, add_assoc]

lemma isGenericTuple_of_subset (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T) (hST : S ⊆ T) {z : ι → κ}
    (h : IsGenericTuple L T z) : IsGenericTuple L S z := by
  have hs := (AlgebraicIndependent.matroid L κ).eRk_submod (S ∪ range z) T
  have h3 : (AlgebraicIndependent.matroid L κ).eRk S ≤
      (AlgebraicIndependent.matroid L κ).eRk ((S ∪ range z) ∩ T) :=
    (AlgebraicIndependent.matroid L κ).eRk_mono (subset_inter subset_union_left hST)
  have h4 : (S ∪ range z) ∪ T = T ∪ range z := by
    ext x; simp only [mem_union]; have := @hST x; tauto
  rw [h4, h] at hs
  have e1 : (AlgebraicIndependent.matroid L κ).eRk (S ∪ range z) ≤
      (AlgebraicIndependent.matroid L κ).eRk S + Fintype.card ι :=
    ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
      (by gcongr; exact eRk_range_le_card z)
  have h5 : (AlgebraicIndependent.matroid L κ).eRk ((S ∪ range z) ∩ T) ≤
      (AlgebraicIndependent.matroid L κ).eRk T :=
    (AlgebraicIndependent.matroid L κ).eRk_mono inter_subset_right
  have x1 := fS.eRk_lt_top.ne
  have x2 := fT.eRk_lt_top.ne
  unfold IsGenericTuple
  generalize (AlgebraicIndependent.matroid L κ).eRk S = x at *
  generalize (AlgebraicIndependent.matroid L κ).eRk T = t at *
  generalize (AlgebraicIndependent.matroid L κ).eRk (S ∪ range z) = y at *
  generalize (AlgebraicIndependent.matroid L κ).eRk ((S ∪ range z) ∩ T) = m at *
  lift x to ℕ using x1
  lift t to ℕ using x2
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top (by simp) e1
  have hm : m ≠ ⊤ := ne_top_of_le_ne_top (by simp) h5
  lift y to ℕ using hy
  lift m to ℕ using hm
  norm_cast at *
  omega

lemma IsGenericTuple.algebraicIndependent (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {y : ι → κ}
    (h : IsGenericTuple L S y) :
    AlgebraicIndependent (closureField L S) y := by
  classical
  rw [IsGenericTuple, eRk_union_eq_add_eRk_closureField] at h
  have hK : (AlgebraicIndependent.matroid (closureField L S) κ).eRk (range y) = Fintype.card ι := by
    exact WithTop.add_left_cancel fS.eRk_lt_top.ne h
  have h2 : (range y).encard = ((Finset.univ.image y).card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; simp
  have h1 := (AlgebraicIndependent.matroid (closureField L S) κ).eRk_le_encard (range y)
  rw [hK, h2] at h1
  have h3 : (Finset.univ.image y).card = (Finset.univ : Finset ι).card :=
    le_antisymm Finset.card_image_le (by rw [Finset.card_univ]; exact_mod_cast h1)
  have hinj : Function.Injective y := by
    have := Finset.card_image_iff.1 h3
    rw [Finset.coe_univ] at this
    exact injOn_univ.1 this
  have hI : (AlgebraicIndependent.matroid (closureField L S) κ).Indep (range y) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range y), hK, h2, h3,
      Finset.card_univ]
  exact (algebraicIndependent_subtype_range hinj).1
    (AlgebraicIndependent.matroid_indep_iff.1 hI)

lemma isGenericTuple_of_algebraicIndependent {y : ι → κ} (h : AlgebraicIndependent (closureField L S) y) : IsGenericTuple L S y :=
  eRk_union_range_of_algebraicIndependent h

lemma IsGenericTuple.comp (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {y : ι → κ}
    (h : IsGenericTuple L S y) {f : ι₁ → ι}
    (hf : Function.Injective f) : IsGenericTuple L S (y ∘ f) :=
  isGenericTuple_of_algebraicIndependent ((h.algebraicIndependent fS).comp f hf)

lemma exists_isGenericTuple (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) (ι : Type*) [Fintype ι] :
    ∃ y : ι → κ, IsGenericTuple L S y := by
  obtain ⟨α, h⟩ := TwistedCharacterCombination.exists_isGenericTupleOver hinf fS (Fintype.card ι)
  refine ⟨α ∘ Fintype.equivFin ι, ?_⟩
  rw [← isGenericTuple_iff_isGenericTupleOver, IsGenericTuple, Fintype.card_fin] at h
  rw [IsGenericTuple, EquivLike.range_comp, h]

lemma exists_mem_fixingSubgroup_map_eq_of_isGenericTuple (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {ι : Type}
    [Fintype ι] {x y : ι → κ}
    (hx : IsGenericTuple L S x) (hy : IsGenericTuple L S y) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) ((AlgebraicIndependent.matroid L κ).closure S),
      ∀ i, σ (x i) = y i := by
  obtain ⟨σ, hσ, h⟩ := exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent (hx.algebraicIndependent fS) (hy.algebraicIndependent fS)
  rw [coe_closureField] at hσ
  exact ⟨σ, hσ, h⟩

end

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end GenericTuple

section PolynomialLineInKernel

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

lemma mem_closureField {D : Set κ} {x : κ} :
    x ∈ closureField L D ↔ x ∈ (AlgebraicIndependent.matroid L κ).closure D := by
  rw [← SetLike.mem_coe, coe_closureField]

lemma eq_zero_of_eval_eq_zero_of_not_mem_closure {D : Set κ} {F : κ[X]}
    (hF : ∀ k, F.coeff k ∈ (AlgebraicIndependent.matroid L κ).closure D) {t : κ}
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure D) (h0 : F.eval t = 0) : F = 0 := by
  by_contra hF0
  have hl : F ∈ lifts (algebraMap (closureField L D) κ) :=
    (lifts_iff_coeff_lifts F).2 fun k => by rw [range_algebraMap_closureField]; exact hF k
  obtain ⟨q, hq⟩ := (mem_lifts F).1 hl
  have q0 : q ≠ 0 := by rintro rfl; exact hF0 (by rw [← hq, Polynomial.map_zero])
  exact transcendental_closureField_of_notMem_closure ht ⟨q, q0, by rw [aeval_def, eval₂_eq_eval_map, hq, h0]⟩

lemma eq_zero_of_additivePolyEval_mem_closure (p : ℕ) [hp : Fact p.Prime] {D : Set κ} {a : κ[X]}
    (ha : CoeffsMem ((AlgebraicIndependent.matroid L κ).closure D) a) {t : κ}
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure D)
    (h : additivePolyEval p a t ∈ (AlgebraicIndependent.matroid L κ).closure D) : a = 0 := by
  have hE : CoeffsMem ((closureField L D : IntermediateField L κ) : Set κ) a := by rwa [coe_closureField]
  have hA : CoeffsMem ((closureField L D : IntermediateField L κ) : Set κ)
      (additivePolyToPoly p a - C (additivePolyEval p a t)) := by
    refine CoeffsMem.sub ?_ (coeffsMem_C (mem_closureField.2 h))
    unfold additivePolyToPoly Polynomial.sum
    exact CoeffsMem.sum fun i _ => coeffsMem_monomial _ (hE i)
  rw [coe_closureField] at hA
  have hF := eq_zero_of_eval_eq_zero_of_not_mem_closure hA ht (by simp [eval_additivePolyToPoly])
  by_contra a0
  have := natDegree_additivePolyToPoly p a0
  rw [sub_eq_zero.1 hF, natDegree_C] at this
  exact pow_ne_zero _ hp.out.ne_zero this.symm

lemma noPolynomialLineInKer_of_ker_subset_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (p : ℕ)
    [Fact p.Prime] {G : Type*} [Group G]
    {e : ℕ} {Θ : (Fin e → κ) → G} {T : Set κ} (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T)
    (hk : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure T) :
    NoPolynomialLineInKer p Θ := by
  intro R hR
  obtain ⟨S, fS, hS⟩ : ∃ S : Set κ, (AlgebraicIndependent.matroid L κ).IsRkFinite S ∧
      ∀ i, CoeffsMem S (R i) :=
    exists_isRkFinite_coeffsMem R
  obtain ⟨t, ht⟩ := exists_notMem_closure hinf (fT.union fS)
  funext l
  refine eq_zero_of_additivePolyEval_mem_closure p (D := T ∪ S) (fun k => subset_closure_of_subset rfl subset_union_right (hS l k)) ht ?_
  exact (AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_left
    (hk _ (hR t) l)

variable {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {n : ℕ}

lemma leastSupport_subset_closure {e : ℕ} {Θ : (Fin e → κ) → G} {B₀ : Set κ}
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n)
    (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₀, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    (x : Fin e → κ) :
    leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x) ⊆
      (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) :=
  Desingularization.AbsorbingWords.leastSupport_subset_closure (algebraicMatroidGeometry L κ hinf) hF (hB₀.isRkFinite.union (isRkFinite_range_of_finite x))
    (supports_iff_forall_mem_fixingSubgroup.2 fun σ hσ => by
      rw [hΘ σ (mem_fixingSubgroup_of_subset hσ subset_union_left)]
      congr 1; funext j; exact mem_fixingSubgroup_iff.1 hσ _ (Or.inr ⟨j, rfl⟩))

lemma range_subset_closure_leastSupport (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    {Θ : (Fin e → κ) → G} {B₀ : Set κ} (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₀, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    {x : Fin e → κ} (hx : e ≤ relRankNat (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ x)) :
    range x ⊆ (AlgebraicIndependent.matroid L κ).closure
      (B₀ ∪ leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x)) := by
  have hG := algebraicMatroidGeometry L κ hinf
  set D := leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x)
  have fX : (AlgebraicIndependent.matroid L κ).IsRkFinite (range x) := isRkFinite_range_of_finite x
  have hDRkFinite : (AlgebraicIndependent.matroid L κ).IsRkFinite D := isRkFinite_leastSupport hG hF _
  have hD : D ⊆ (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) :=
    leastSupport_subset_closure hinf hF hB₀ hΘ x
  have h1 := relRkNat_union_eq_add fX hDRkFinite hB₀.isRkFinite
  have h2 : relRkNat (AlgebraicIndependent.matroid L κ) (range x ∪ D) B₀ ≤
      relRkNat (AlgebraicIndependent.matroid L κ) (range x) B₀ :=
    relRkNat_le_relRkNat_of_subset_closure fX hB₀.isRkFinite (subset_closure_of_subset rfl subset_rfl)
      (union_subset (subset_closure_of_subset rfl subset_union_left) (by rwa [union_comm]))
  have h3 : relRkNat (AlgebraicIndependent.matroid L κ) (range x) B₀ ≤ e := by
    refine (relRkNat_le_rkNat fX hB₀.isRkFinite).trans ?_
    have := eRk_range_le_card (L := L) x
    rw [← cast_rkNat fX, Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : relRkNat (AlgebraicIndependent.matroid L κ) (range x) (B₀ ∪ D) = 0 := by
    change e ≤ relRkNat (AlgebraicIndependent.matroid L κ) D B₀ at hx
    omega
  exact (relRkNat_eq_zero_iff rfl fX (hB₀.isRkFinite.union hDRkFinite)).1 h4

lemma mem_of_eq_one_of_le_relRankNat (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    {Θ : (Fin e → κ) → G} (hadd : IsAdditiveToMul Θ) {B₀ : Set κ}
    (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₀, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    {y : Fin e → κ} (hy : e ≤ relRankNat (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ y))
    {z : Fin e → κ} (hz : Θ z = 1) (i : Fin e) :
    z i ∈ B₀ := by
  have hG := algebraicMatroidGeometry L κ hinf
  obtain ⟨σ, hσ, hind⟩ := hG.free B₀ (range z) (range y) hB₀.isRkFinite (isRkFinite_range_of_finite z)
    (isRkFinite_range_of_finite y)
  set x : Fin e → κ := fun j => σ (y j)
  have hxs : σ • range y = range x := by
    rw [← image_smul, ← range_comp]; rfl
  rw [hxs] at hind
  have hΘx : Θ x = σ • Θ y := (hΘ σ hσ y).symm
  have hrk : e ≤ relRankNat (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ x) := by
    rw [hΘx, relRankNat_smul_of_mem_fixingSubgroup hG hσ]; exact hy
  have hxz : Θ (x + z) = Θ x := by rw [hadd, hz, mul_one]
  have hrk' : e ≤ relRankNat (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ (x + z)) := by
    rw [hxz]; exact hrk
  have a1 := range_subset_closure_leastSupport hinf hF hB₀ hΘ hrk
  have a2 := range_subset_closure_leastSupport hinf hF hB₀ hΘ hrk'
  rw [hxz] at a2
  have hC : (AlgebraicIndependent.matroid L κ).closure
      (B₀ ∪ leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x)) ⊆
      (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) :=
    Matroid.closure_subset_closure_of_subset_closure
      (union_subset (subset_closure_of_subset rfl subset_union_left) (leastSupport_subset_closure hinf hF hB₀ hΘ x))
  have hz' : range z ⊆ (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) := by
    rintro _ ⟨j, rfl⟩
    have e1 : z j = (x + z) j - x j := by simp
    rw [e1, ← mem_closureField]
    exact sub_mem (mem_closureField.2 (hC (a2 ⟨j, rfl⟩))) (mem_closureField.2 (hC (a1 ⟨j, rfl⟩)))
  have h5 := (hind.symm.mono_right rfl (isRkFinite_range_of_finite z) hB₀.isRkFinite (isRkFinite_range_of_finite x) hz')
  have h6 := h5.subset_closure_of_self rfl (isRkFinite_range_of_finite z) hB₀.isRkFinite
  rw [hB₀.closure_eq] at h6
  exact h6 ⟨i, rfl⟩

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end PolynomialLineInKernel

section PolynomialParametrization

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [Fact p.Prime] [CharP κ p]

variable {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {e : ℕ}

lemma IsAdditiveToMul.map_neg {A : Type*} [AddGroup A] {f : A → G} (h : IsAdditiveToMul f) (a : A) : f (-a) = (f a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h, neg_add_cancel, h.map_zero])

lemma isPolynomialParametrization_map_of_smul (σ : κ ≃ₐ[L] κ) {f f' : κ → G} {Θ Θ' : (Fin e → κ) → G}
    (hf : ∀ s, σ • f s = f' (σ s))
    (hΘ : ∀ z, σ • Θ z = Θ' fun i => σ (z i)) {P : κ[X]} {Q : Fin e → κ[X]} (h : IsPolynomialParametrization p f Θ P Q) :
    IsPolynomialParametrization p f' Θ' (P.map (σ : κ →+* κ)) (fun l => (Q l).map (σ : κ →+* κ)) := by
  refine ⟨(Polynomial.map_ne_zero_iff σ.injective).2 h.1, fun t => ?_⟩
  obtain ⟨t₀, rfl⟩ := σ.surjective t
  have e1 := additivePolyEval_map p (σ : κ →+* κ) P t₀
  simp only [RingHom.coe_coe] at e1
  rw [e1, ← hf, h.2, hΘ]
  congr 1
  funext l
  have h2 := additivePolyEval_map p (σ : κ →+* κ) (Q l) t₀
  simp only [RingHom.coe_coe] at h2
  exact h2.symm

variable (p) in
theorem exists_isPolynomialParametrization_coeffsMem (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {Θ : (Fin e → κ) → G} (hadd : IsAdditiveToMul Θ)
    {S : Set κ} (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    (hk : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure S)
    {f : κ → G} (hf : IsAdditiveToMul f) (hfσ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ s, σ • f s = f (σ s))
    (hr : ∀ s, ∃ z, Θ z = f s) :
    ∃ P Q, IsPolynomialParametrization p f Θ P Q ∧ CoeffsMem (autClosure L S : Set κ) P ∧ ∀ l, CoeffsMem (autClosure L S : Set κ) (Q l) := by
  have hG := algebraicMatroidGeometry L κ hinf
  let T : Subgroup (Multiplicative (Option (Fin e) → κ)) :=
    { carrier := {c | f (c.toAdd none) = Θ fun l => c.toAdd (some l)}
      mul_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, toAdd_mul, Pi.add_apply] at ha hb ⊢
        rw [hf, ha, hb, ← hadd]; rfl
      one_mem' := by
        simp only [mem_ofPred_eq, toAdd_one, Pi.zero_apply]
        rw [hf.map_zero]; exact hadd.map_zero.symm
      inv_mem' := fun {a} ha => by
        simp only [mem_ofPred_eq, toAdd_inv, Pi.neg_apply] at ha ⊢
        rw [hf.map_neg, ha, ← hadd.map_neg]; rfl }
  have hT : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ T, σ • c ∈ T := by
    intro σ hσ c hc
    change f (σ (c.toAdd none)) = Θ fun l => σ (c.toAdd (some l))
    rw [← hfσ σ hσ, ← hΘ σ hσ]
    exact congrArg (σ • ·) hc
  set B := (AlgebraicIndependent.matroid L κ).closure S
  have hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B := isFiniteRankFlat_closure fS
  have hFixingSubgroupSmulMem : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ c ∈ T, σ • c ∈ T := fun σ hσ =>
    hT σ (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl))
  have hC : IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) :=
    isConnected_identityComponent hG hasBoundedRankSupport_pi T
  have hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) ≤ 1 := by
    have := TwistedCharacterCombination.dim_le_card_of_forall_subset_closure (σ := Fin 1) hB
      (H := identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) fun c hc => by
      refine ⟨![c.toAdd none], ?_⟩
      have hcT : c ∈ T := identityComponent_le T hc
      set D := B ∪ range ![c.toAdd none]
      have hDRkFinite : (AlgebraicIndependent.matroid L κ).IsRkFinite D :=
        hB.isRkFinite.union (isRkFinite_range_of_finite _)
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact subset_closure_of_subset rfl subset_union_right ⟨0, rfl⟩
      | some l =>
        refine TwistedCharacterCombination.mem_closure_of_forall_sub_mem hinf hDRkFinite fun σ hσ => ?_
        have hσS : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
          mem_fixingSubgroup_of_subset hσ ((subset_closure_of_subset rfl subset_rfl : S ⊆ B).trans (subset_closure_of_subset rfl subset_union_left))
        have hs : σ (c.toAdd none) = c.toAdd none :=
          mem_fixingSubgroup_iff.1 hσ _ (subset_closure_of_subset rfl subset_union_right ⟨0, rfl⟩)
        have e1 : Θ (fun l => σ (c.toAdd (some l))) = Θ fun l => c.toAdd (some l) := by
          rw [← hΘ σ hσS, ← hcT, hfσ σ hσS, hs]
        have h3 := hk _ (hadd.map_sub_eq_one_of_eq e1) l
        exact subset_closure_of_subset rfl subset_union_left h3
    simpa using this
  have onto : ∀ t, ∃ c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T,
      c.toAdd none = t := by
    intro t
    have fS' : (AlgebraicIndependent.matroid L κ).IsRkFinite (B ∪ {t}) :=
      hB.isRkFinite.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton t))
    obtain ⟨s, hs⟩ := exists_notMem_closure hinf fS'
    obtain ⟨z, hz⟩ := hr s
    let c : Multiplicative (Option (Fin e) → κ) := Multiplicative.ofAdd fun o => o.elim s z
    have hc : c ∈ T := by
      change f s = Θ z
      exact hz.symm
    obtain ⟨σ, hσ, hσs⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental (L := L) (transcendental_closureField_of_notMem_closure hs)
      (mem_closureField.2 (subset_closure_of_subset rfl subset_union_right rfl))
    rw [coe_closureField] at hσ
    have hσB : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B := mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_union_left)
    refine ⟨σ • c * c⁻¹, smul_mul_inv_mem_identityComponent hB hFixingSubgroupSmulMem hc hσB, ?_⟩
    simp [c, hσs]
  have hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S,
      ∀ c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T,
      σ • c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T :=
    fun σ hσ c hc => smul_mem_identityComponent hG hasBoundedRankSupport_pi (hT σ hσ) hc
  obtain ⟨P, Q, P0, hP, hQ, hPQ⟩ := exists_param_option_of_surjective_none p hinf hC hd fS hS onto
  refine ⟨P, Q, ⟨P0, fun t => ?_⟩, hP, hQ⟩
  have h4 := identityComponent_le T ((hPQ (Multiplicative.ofAdd fun o => o.elim (additivePolyEval p P t)
    fun l => additivePolyEval p (Q l) t)).2 ⟨t, rfl, fun l => rfl⟩)
  exact h4

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end PolynomialParametrization

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v w

lemma aeval_eq_zero_of_injective_specialization {L κ R : Type*} [Field L] [Field κ] [Algebra L κ] [CommRing R] (Ψ Ψ' : R →+* κ)
    (ι₀ : L →+* R) (hΨ : Function.Injective Ψ) (h0 : ∀ c, Ψ (ι₀ c) = algebraMap L κ c)
    (h0' : ∀ c, Ψ' (ι₀ c) = algebraMap L κ c) {σ : Type*} (x : σ → R) (f : MvPolynomial σ L)
    (hf : MvPolynomial.aeval (fun i => Ψ (x i)) f = 0) :
    MvPolynomial.aeval (fun i => Ψ' (x i)) f = 0 := by
  have e1 : ∀ (Φ : R →+* κ), (∀ c, Φ (ι₀ c) = algebraMap L κ c) →
      MvPolynomial.aeval (fun i => Φ (x i)) f = Φ (MvPolynomial.eval₂ ι₀ x f) := by
    intro Φ hΦ
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext fun c => (hΦ c).symm
  rw [e1 Ψ h0] at hf
  rw [e1 Ψ' h0', (map_eq_zero_iff Ψ hΨ).1 hf, map_zero]

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}

structure GenericAdditiveFamily (h : (Fin N → κ) → κ → G) (u : MvPolynomial (Fin N) L) : Prop where
  u0 : u ≠ 0
  eqv : ∀ (σ : κ ≃ₐ[L] κ) α s, MvPolynomial.aeval α u ≠ 0 →
    σ • h α s = h (fun i => σ (α i)) (σ s)
  gen : ∀ α, IsGenericTupleOver L ∅ α → (∀ s t, h α (s + t) = h α s * h α t) ∧ (∃ s, h α s ≠ 1) ∧
    ∀ β s t, IsGenericTupleOver L ∅ β → Commute (h α s) (h β t)
  spec : ∀ (m : ℕ) (ε : Fin m → ℤ) (α α' : Fin m → Fin N → κ) (s s' : Fin m → κ),
    (∀ j, MvPolynomial.aeval (α j) u ≠ 0) → (∀ j, MvPolynomial.aeval (α' j) u ≠ 0) →
    (∀ f : MvPolynomial _ L, MvPolynomial.aeval (affinePoint α s) f = 0 →
      MvPolynomial.aeval (affinePoint α' s') f = 0) →
    valueWord h ε α s = 1 → valueWord h ε α' s' = 1

noncomputable def wordProduct (h : (Fin N → κ) → κ → G) {m : ℕ} (β : Fin m → Fin N → κ) (z : Fin m → κ) :
    G := valueWord h (fun _ => 1) β z

variable {h : (Fin N → κ) → κ → G}

@[simp] lemma wordProduct_of_fin_zero (β : Fin 0 → Fin N → κ) (z : Fin 0 → κ) : wordProduct h β z = 1 := by
  simp [wordProduct, valueWord]

lemma wordProduct_succ {m : ℕ} (β : Fin (m + 1) → Fin N → κ) (z : Fin (m + 1) → κ) :
    wordProduct h β z = h (β 0) (z 0) * wordProduct h (Fin.tail β) (Fin.tail z) := by
  simp [wordProduct, valueWord, List.ofFn_succ, Fin.tail]

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G}

lemma wordProduct_zero {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j))) :
    wordProduct h β 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordProduct_succ, Pi.zero_apply, (hA 0).map_zero, one_mul]
    exact ih (β := Fin.tail β) fun j => hA j.succ

lemma commute_wordProduct {m : ℕ} {β : Fin m → Fin N → κ} {z : Fin m → κ} {x : G}
    (hc : ∀ j, Commute x (h (β j) (z j))) : Commute x (wordProduct h β z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordProduct_succ]
    exact (hc 0).mul_right (ih (β := Fin.tail β) (z := Fin.tail z) fun j => hc j.succ)

lemma isAdditiveToMul_wordProduct_of_commute {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j)))
    (hC : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) : IsAdditiveToMul (wordProduct h β) := by
  induction m with
  | zero => intro s t; simp
  | succ m ih =>
    intro s t
    rw [wordProduct_succ, wordProduct_succ, wordProduct_succ, Pi.add_apply, hA 0,
      show Fin.tail (s + t) = Fin.tail s + Fin.tail t from rfl,
      ih (β := Fin.tail β) (fun j => hA j.succ) (fun i j => hC i.succ j.succ)]
    have hc : Commute (h (β 0) (t 0)) (wordProduct h (Fin.tail β) (Fin.tail s)) :=
      commute_wordProduct fun j => hC 0 j.succ _ _
    simp only [mul_assoc]
    rw [← mul_assoc (h _ (t 0)), hc.eq, mul_assoc]

lemma wordProduct_single {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j))) (j : Fin m)
    (s : κ) : wordProduct h β (Pi.single j s) = h (β j) s := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [wordProduct_succ]
    cases j using Fin.cases with
    | zero =>
      have e1 : Fin.tail (Pi.single (0 : Fin (m + 1)) s : Fin (m + 1) → κ) = 0 := by
        funext k; simp [Fin.tail, Pi.single_apply, Fin.succ_ne_zero]
      rw [e1, wordProduct_zero (β := Fin.tail β) (fun j => hA j.succ), mul_one, Pi.single_eq_same]
    | succ j =>
      have e1 : Fin.tail (Pi.single j.succ s : Fin (m + 1) → κ) = Pi.single j s := by
        funext k; simp [Fin.tail, Pi.single_apply]
      have e2 : (Pi.single j.succ s : Fin (m + 1) → κ) 0 = 0 := by
        simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
      rw [e1, e2, (hA 0).map_zero, one_mul, ih (β := Fin.tail β) (fun j => hA j.succ)]
      rfl

lemma smul_wordProduct (σ : κ ≃ₐ[L] κ) {m : ℕ} {β : Fin m → Fin N → κ}
    (hσ : ∀ j s, σ • h (β j) s = h (fun i => σ (β j i)) (σ s)) (z : Fin m → κ) :
    σ • wordProduct h β z = wordProduct h (fun j i => σ (β j i)) (fun j => σ (z j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordProduct_succ, wordProduct_succ, smul_mul', hσ, ih (β := Fin.tail β) (fun j => hσ j.succ)]
    rfl

lemma wordProduct_update {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j)))
    (hC : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) (l : Fin m) (a : Fin N → κ)
    (ha : IsAdditiveToMul (h a)) (hC' : ∀ i j s t, Commute (h (Function.update β l a i) s)
      (h (Function.update β l a j) t)) (z : Fin m → κ) :
    wordProduct h (Function.update β l a) z = h a (z l) * wordProduct h β (Function.update z l 0) := by
  classical
  have hA' : ∀ j, IsAdditiveToMul (h (Function.update β l a j)) := by
    intro j; by_cases hj : j = l
    · subst hj; simpa using ha
    · simpa [hj] using hA j
  have ez : z = Pi.single l (z l) + Function.update z l 0 := by
    funext i; by_cases hi : i = l
    · subst hi; simp
    · simp [hi]
  have hup : ∀ s t : Fin m → κ, Function.update (s + t) l 0 =
      Function.update s l 0 + Function.update t l 0 := by
    intro s t; funext i; by_cases hi : i = l
    · subst hi; simp
    · simp [hi]
  conv_lhs => rw [ez]
  rw [isAdditiveToMul_wordProduct_of_commute hA' hC', wordProduct_single hA', Function.update_self]
  congr 1
  refine isAdditiveToMul_ext (F := fun z => wordProduct h (Function.update β l a) (Function.update z l 0))
    (F' := fun z => wordProduct h β (Function.update z l 0)) ?_ ?_ ?_ z
  · intro s t; beta_reduce; rw [hup, isAdditiveToMul_wordProduct_of_commute hA' hC']
  · intro s t; beta_reduce; rw [hup, isAdditiveToMul_wordProduct_of_commute hA hC]
  · intro j s
    beta_reduce
    by_cases hj : j = l
    · subst hj
      have : Function.update (Pi.single j s : Fin m → κ) j 0 = 0 := by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [this, wordProduct_zero hA', wordProduct_zero hA]
    · have : Function.update (Pi.single j s : Fin m → κ) l 0 = Pi.single j s := by
        funext i; by_cases hi : i = l
        · subst hi; simp [Pi.single_apply, Ne.symm hj]
        · simp [hi]
      rw [this, wordProduct_single hA', wordProduct_single hA, Function.update_of_ne hj]

end

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords
