module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
public import Desingularization.HahnEmbedding.TensorProductDomain
public import Mathlib.FieldTheory.PurelyInseparable.Tower

@[expose] public section

section LinearDisjointTensorInclusion

open scoped TensorProduct
open Polynomial

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem linearDisjoint_adjoin_of_algebraicIndependent (B : Subalgebra k Ω) {ι : Type*} (y : ι → Ω) (hy : AlgebraicIndependent B y) :
    (Algebra.adjoin k (Set.range y)).LinearDisjoint B := by
  have hk : AlgebraicIndependent k y := hy.restrictScalars (R := k) (K := B) (by
    intro a b h; simpa using congrArg Subtype.val h)
  let a := (MvPolynomial.basisMonomials ι k).map hk.aevalEquiv.toLinearEquiv
  refine Subalgebra.LinearDisjoint.of_basis_left _ _ a ?_
  have e : ((Algebra.adjoin k (Set.range y)).val ∘ a) =
      (MvPolynomial.aeval (R := B) y).toLinearMap ∘ MvPolynomial.basisMonomials ι B := by
    ext s; simp [a, MvPolynomial.aeval_monomial]
  rw [e]
  exact (MvPolynomial.basisMonomials ι B).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr ((algebraicIndependent_iff_injective_aeval).mp hy))

end

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def tensorInclusion (A B D : Subalgebra k Ω) (hDA : D ≤ A) : D ⊗[k] B →ₐ[k] A ⊗[k] B :=
  Algebra.TensorProduct.map (Subalgebra.inclusion hDA) (AlgHom.id k B)

theorem mulMap_tensorInclusion (A B D : Subalgebra k Ω) (hDA : D ≤ A) (x : D ⊗[k] B) :
    A.mulMap B (tensorInclusion A B D hDA x) = D.mulMap B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d b => simp [tensorInclusion]
  | add x y hx hy => simp [map_add, hx, hy]

noncomputable def leftTensorRangeHom (A B D : Subalgebra k Ω) (hDA : D ≤ A) : D →ₐ[k] (tensorInclusion A B D hDA).range :=
  (tensorInclusion A B D hDA).rangeRestrict.comp Algebra.TensorProduct.includeLeft

theorem leftTensorRangeHom_apply (A B D : Subalgebra k Ω) (hDA : D ≤ A) (d : D) :
    (leftTensorRangeHom A B D hDA d : A ⊗[k] B) = (Subalgebra.inclusion hDA d) ⊗ₜ[k] (1 : B) := by
  have h : (leftTensorRangeHom A B D hDA d : A ⊗[k] B) = tensorInclusion A B D hDA (d ⊗ₜ[k] 1) := rfl
  rw [h]
  simp [tensorInclusion]

theorem leftTensorRangeHom_injective (A B D : Subalgebra k Ω) (hDA : D ≤ A) : Function.Injective (leftTensorRangeHom A B D hDA) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  have h1 : A.mulMap B (leftTensorRangeHom A B D hDA d : A ⊗[k] B) = 0 := by rw [hd]; simp
  rw [leftTensorRangeHom_apply] at h1
  have h2 : (d : Ω) = 0 := by simpa using h1
  exact Subtype.ext h2

theorem isAlgebraic_tmul_one_tensorInclusion_range (A B D : Subalgebra k Ω) (hDA : D ≤ A) (a : A) (ha : IsAlgebraic D (a : Ω)) :
    IsAlgebraic (tensorInclusion A B D hDA).range (a ⊗ₜ[k] (1 : B)) := by
  obtain ⟨P, hP0, hP⟩ := ha
  refine ⟨P.map (leftTensorRangeHom A B D hDA).toRingHom,
    (Polynomial.map_ne_zero_iff (leftTensorRangeHom_injective A B D hDA)).mpr hP0, ?_⟩
  have hc : (algebraMap (tensorInclusion A B D hDA).range (A ⊗[k] B)).comp (leftTensorRangeHom A B D hDA).toRingHom =
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)).comp
        (Subalgebra.inclusion hDA).toRingHom := by
    ext d
    rw [RingHom.comp_apply, RingHom.comp_apply]
    exact (leftTensorRangeHom_apply A B D hDA d).trans (by simp)
  have h0 : Polynomial.eval₂ (Subalgebra.inclusion hDA).toRingHom a P = 0 := by
    have e := Polynomial.hom_eval₂ P (Subalgebra.inclusion hDA).toRingHom A.val.toRingHom a
    have e2 : A.val.toRingHom.comp (Subalgebra.inclusion hDA).toRingHom = algebraMap D Ω := by
      ext; rfl
    rw [e2] at e
    apply Subtype.val_injective
    change A.val.toRingHom _ = (0 : Ω)
    rw [e]
    simpa [Polynomial.aeval_def] using hP
  have e3 := Polynomial.hom_eval₂ P (Subalgebra.inclusion hDA).toRingHom
    (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)) a
  rw [h0, map_zero] at e3
  have e4 : (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)) a =
      a ⊗ₜ[k] (1 : B) := by simp
  rw [e4] at e3
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  exact e3.symm

theorem linearDisjoint_of_isAlgebraic (A B D : Subalgebra k Ω) [IsDomain (A ⊗[k] B)] (hDA : D ≤ A)
    (hD : D.LinearDisjoint B) (halg : ∀ a ∈ A, IsAlgebraic D a) : A.LinearDisjoint B := by
  rw [Subalgebra.linearDisjoint_iff_injective]
  have hR : ∀ r : (tensorInclusion A B D hDA).range, A.mulMap B r = 0 → r = 0 := by
    rintro ⟨_, s, rfl⟩ h
    have h' : D.mulMap B s = 0 := by rw [← mulMap_tensorInclusion A B D hDA]; exact h
    have hs := (Subalgebra.linearDisjoint_iff_injective.mp hD) (h'.trans (map_zero _).symm)
    apply Subtype.ext
    simp [hs]
  have halgT : ∀ t : A ⊗[k] B, IsAlgebraic (tensorInclusion A B D hDA).range t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact isAlgebraic_zero
    | tmul a b =>
      have e : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by simp
      rw [e]
      have hb : (1 : A) ⊗ₜ[k] b ∈ (tensorInclusion A B D hDA).range := ⟨(1 : D) ⊗ₜ b, by simp [tensorInclusion]⟩
      have h5 : IsAlgebraic (tensorInclusion A B D hDA).range
          (algebraMap (tensorInclusion A B D hDA).range (A ⊗[k] B) ⟨_, hb⟩) := isAlgebraic_algebraMap _
      exact (isAlgebraic_tmul_one_tensorInclusion_range A B D hDA a (halg a a.2)).mul h5
    | add x y hx hy => exact hx.add hy
  rw [injective_iff_map_eq_zero]
  intro t ht
  by_contra h0
  have hI := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker (A.mulMap B).toRingHom) h0
    (by simpa using ht) (halgT t)
  apply hI
  rw [eq_bot_iff]
  intro r hr
  simp only [Ideal.mem_comap, RingHom.mem_ker] at hr
  simpa using hR r hr
end

universe uF in
open IntermediateField.algebraAdjoinAdjoin in
theorem linearDisjointOfFreeOverAlgClosed : LinearDisjointOfFreeOverAlgClosed.{uF} := by
  intro k₀ Ω _ _ _ _ A B m y hyA hy halg
  rw [IntermediateField.linearDisjoint_iff']
  have : IsDomain (A.toSubalgebra ⊗[k₀] B.toSubalgebra) := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isDomain_tensorProduct_of_isAlgClosed
  have hDA : Algebra.adjoin k₀ (Set.range y) ≤ A.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyA i)
  refine linearDisjoint_of_isAlgebraic _ _ _ hDA (linearDisjoint_adjoin_of_algebraicIndependent B.toSubalgebra y hy) ?_
  intro a ha
  exact (halg a ha).restrictScalars (Algebra.adjoin k₀ (Set.range y))

end Desingularization.LogResolution.DeckTransformations.LinearDisjointness

end LinearDisjointTensorInclusion

section LinearDisjointSeparableAdjoin

open scoped TensorProduct IntermediateField

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem linearDisjoint_restrictScalars_of_tower (A L : IntermediateField k Ω) (M : IntermediateField L Ω)
    (H1 : A.LinearDisjoint L) (H2 : (IntermediateField.adjoin L (A : Set Ω)).LinearDisjoint M) :
    A.LinearDisjoint (M.restrictScalars k) := by
  let a := Module.Basis.ofVectorSpace k A
  apply IntermediateField.LinearDisjoint.of_basis_left a
  have h1 : LinearIndependent L (A.val ∘ a) := H1.linearIndependent_left a.linearIndependent
  let AL := IntermediateField.adjoin L (A : Set Ω)
  let a' : _ → AL := fun i => ⟨a i, IntermediateField.subset_adjoin _ _ (a i).2⟩
  have h2 : LinearIndependent L a' := by
    apply LinearIndependent.of_comp AL.val.toLinearMap
    exact h1
  have h3 := H2.linearIndependent_left h2
  rw [linearIndependent_iff'] at h3 ⊢
  intro s g hg i hi
  have e1 : ∑ j ∈ s, (g j : Ω) * (a j : Ω) = 0 := by
    rw [← hg]; rfl
  have e2 := h3 s (fun j => ⟨(g j : Ω), (g j).2⟩) (by
    rw [← e1]; rfl) i hi
  exact Subtype.ext (congrArg Subtype.val e2)

open Polynomial in
theorem algebraMap_coeff_mem_of_roots_mem [IsAlgClosed Ω] (S : IntermediateField k Ω) {R : Type*} [Field R]
    [Algebra R Ω] (q : R[X]) (hq : q.Monic)
    (hr : ∀ r ∈ (q.map (algebraMap R Ω)).roots, r ∈ S) (n : ℕ) :
    algebraMap R Ω (q.coeff n) ∈ S := by
  set Q := q.map (algebraMap R Ω)
  have hQ : (Q.roots.map fun a => X - C a).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _) IsAlgClosed.card_roots_eq_natDegree
  have hl : Q ∈ lifts (algebraMap S Ω) := by
    rw [← hQ]
    apply Subsemiring.multiset_prod_mem
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_lifts _).mpr ⟨X - C ⟨a, hr a ha⟩, by simp⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp hl n
  rw [← Polynomial.coeff_map]
  change Q.coeff n ∈ S
  rw [← hc]
  exact c.2

open Polynomial in
theorem linearDisjoint_simple_of_isSeparable [IsAlgClosed Ω] (A : IntermediateField k Ω)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) {θ : Ω}
    (hθ : IsSeparable k θ) : A.LinearDisjoint k⟮θ⟯ := by
  have hint : IsIntegral k θ := hθ.isIntegral
  have hqint : IsIntegral A θ := hint.tower_top
  set q := minpoly A θ with hq
  have hdvd : q ∣ (minpoly k θ).map (algebraMap k A) := minpoly.dvd_map_of_isScalarTower k A θ
  have hdvd' : q.map (algebraMap A Ω) ∣ (minpoly k θ).map (algebraMap k Ω) := by
    have := Polynomial.map_dvd (algebraMap A Ω) hdvd
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hroots : ∀ r ∈ (q.map (algebraMap A Ω)).roots, r ∈ separableClosure k Ω := by
    intro r hr
    rw [mem_separableClosure_iff]
    have h1 := (Polynomial.mem_roots'.mp hr).2
    have h2 : aeval r (minpoly k θ) = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd' h1
    have h3 : minpoly k r = minpoly k θ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h2 (minpoly.monic hint)).symm
    unfold IsSeparable
    rw [h3]; exact hθ
  have hc : ∀ n, ((q.coeff n : A) : Ω) ∈ (⊥ : IntermediateField k Ω) := by
    intro n
    exact hsep _ (q.coeff n).2
      ((mem_separableClosure_iff).mp (algebraMap_coeff_mem_of_roots_mem _ q (minpoly.monic hqint) hroots n))
  have hl : q ∈ lifts (algebraMap k A) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp (hc n)
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨g, hgq, hgdeg, hgm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hqint)
  have hgθ : aeval θ g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap A, hgq]
    exact minpoly.aeval A θ
  have hdeg : q.natDegree = (minpoly k θ).natDegree := by
    apply le_antisymm
    · have := Polynomial.natDegree_le_of_dvd hdvd
        ((Polynomial.map_ne_zero_iff (algebraMap k A).injective).mpr (minpoly.ne_zero hint))
      rwa [Polynomial.natDegree_map] at this
    · rw [← hgdeg]
      exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k θ hgm.ne_zero hgθ)
  let pb := IntermediateField.adjoin.powerBasis hint
  apply IntermediateField.LinearDisjoint.of_basis_right pb.basis
  have hli := linearIndependent_pow (K := A) θ
  have hdim : pb.dim = q.natDegree := by rw [hdeg]; rfl
  have := hli.comp (Fin.cast hdim) (Fin.cast_injective hdim)
  convert this using 1
  all_goals first
    | rfl
    | (funext i; simp [pb, PowerBasis.coe_basis])

theorem linearDisjoint_of_forall_finset_adjoin (A M : IntermediateField k Ω)
    (h : ∀ T : Finset Ω, (T : Set Ω) ⊆ M →
      A.LinearDisjoint (IntermediateField.adjoin k (T : Set Ω))) : A.LinearDisjoint M := by
  classical
  let b := Module.Basis.ofVectorSpace k M
  apply IntermediateField.LinearDisjoint.of_basis_right b
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let T : Finset Ω := s.image (fun i => (b i : Ω))
  have hT : (T : Set Ω) ⊆ M := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (b i).2
  let E := IntermediateField.adjoin k (T : Set Ω)
  let b' : s → E := fun i => ⟨b i, IntermediateField.subset_adjoin _ _
    (Finset.mem_image_of_mem _ i.2)⟩
  have hb' : LinearIndependent k b' := by
    have h1 : LinearIndependent k (M.val.toLinearMap ∘ (b ∘ (Subtype.val : s → _))) :=
      (b.linearIndependent.comp _ Subtype.val_injective).map' M.val.toLinearMap
        (LinearMap.ker_eq_bot.mpr M.val.injective)
    have e2 : E.val.toLinearMap ∘ b' = M.val.toLinearMap ∘ (b ∘ (Subtype.val : s → _)) := by
      funext i; rfl
    rw [← e2] at h1
    exact LinearIndependent.of_comp _ h1
  have h3 := (h T hT).linearIndependent_right hb'
  have e : (M.val ∘ b) ∘ (Subtype.val : s → _) = E.val ∘ b' := by
    funext i; rfl
  rw [e]
  exact h3

theorem linearDisjoint_separableClosure_of_primary [IsAlgClosed Ω] (A : IntermediateField k Ω)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) :
    A.LinearDisjoint (separableClosure k Ω) := by
  apply linearDisjoint_of_forall_finset_adjoin
  intro T hT
  set E := IntermediateField.adjoin k (T : Set Ω)
  have hTs : ∀ x ∈ (T : Set Ω), IsSeparable k x := fun x hx => hT hx
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hTs x hx).isIntegral
  have : Algebra.IsSeparable k E :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable k Ω).mpr hTs
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k E
  have hE : k⟮(α : Ω)⟯ = E := by
    have := congrArg (IntermediateField.lift (F := E)) hα
    rwa [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at this
  have hαs : IsSeparable k (α : Ω) := by
    have hle : E ≤ separableClosure k Ω := IntermediateField.adjoin_le_iff.mpr hT
    exact hle α.2
  rw [← hE]
  exact linearDisjoint_simple_of_isSeparable A hsep hαs

open IntermediateField.algebraAdjoinAdjoin in
theorem linearDisjoint_adjoin_field_of_algebraicIndependent (B : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent B y) :
    (IntermediateField.adjoin k (Set.range y)).LinearDisjoint B := by
  let b := Module.Basis.ofVectorSpace k B
  apply IntermediateField.LinearDisjoint.of_basis_right b
  have h1 := (linearDisjoint_adjoin_of_algebraicIndependent B.toSubalgebra y hy).linearIndependent_right_of_flat b.linearIndependent
  exact h1.localization (IntermediateField.adjoin k (Set.range y))
    (nonZeroDivisors (Algebra.adjoin k (Set.range y)))

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness

end LinearDisjointSeparableAdjoin

section SeparableAlgebraicClosureTower

open scoped TensorProduct IntermediateField
open Polynomial

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {Ω : Type*} [Field Ω]

def subfieldInclusionHom {k₁ k₂ : Type*} [Field k₁] [Field k₂] [Algebra k₁ Ω] [Algebra k₂ Ω]
    (K₁ : IntermediateField k₁ Ω) (K₂ : IntermediateField k₂ Ω) (h : (K₁ : Set Ω) ⊆ K₂) :
    K₁ →+* K₂ where
  toFun c := ⟨c, h c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {k₁ k₂ : Type*} [Field k₁] [Field k₂] [Algebra k₁ Ω] [Algebra k₂ Ω]
  (K₁ : IntermediateField k₁ Ω) (K₂ : IntermediateField k₂ Ω) (h : (K₁ : Set Ω) ⊆ K₂)
include h

theorem algebraMap_comp_subfieldInclusionHom : (algebraMap K₂ Ω).comp (subfieldInclusionHom K₁ K₂ h) = algebraMap K₁ Ω := rfl

theorem subfieldInclusionHom_injective : Function.Injective (subfieldInclusionHom K₁ K₂ h) := fun _ _ hab =>
  Subtype.ext (congrArg Subtype.val hab :)

theorem isAlgebraic_mono {x : Ω} (hx : IsAlgebraic K₁ x) : IsAlgebraic K₂ x := by
  obtain ⟨q, hq0, hq⟩ := hx
  refine ⟨q.map (subfieldInclusionHom K₁ K₂ h), (Polynomial.map_ne_zero_iff (subfieldInclusionHom_injective K₁ K₂ h)).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_subfieldInclusionHom]
  exact hq

theorem isSeparable_mono {x : Ω} (hx : IsSeparable K₁ x) : IsSeparable K₂ x := by
  have hd : minpoly K₂ x ∣ (minpoly K₁ x).map (subfieldInclusionHom K₁ K₂ h) := by
    apply minpoly.dvd
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_subfieldInclusionHom]
    exact minpoly.aeval K₁ x
  exact Polynomial.Separable.of_dvd ((show (minpoly K₁ x).Separable from hx).map) hd

theorem algebraicIndependent_mono {ι : Type*} {y : ι → Ω} (hy : AlgebraicIndependent K₂ y) :
    AlgebraicIndependent K₁ y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro q hq
  have e : MvPolynomial.aeval y (MvPolynomial.map (subfieldInclusionHom K₁ K₂ h) q) =
      MvPolynomial.aeval y q := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, algebraMap_comp_subfieldInclusionHom]
  have := hy _ (e.trans hq)
  exact MvPolynomial.map_injective _ (subfieldInclusionHom_injective K₁ K₂ h) (this.trans (map_zero _).symm)

end

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_isSeparable_pow_expChar (p : ℕ) [ExpChar k p] {x : Ω} (hx : x ∈ algebraicClosure k Ω) :
    ∃ n : ℕ, IsSeparable k (x ^ p ^ n) := by
  let E := algebraicClosure k Ω
  have : ExpChar (separableClosure k E) p :=
    expChar_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (separableClosure k E) p (⟨x, hx⟩ : E)
  refine ⟨n, ?_⟩
  have h1 : IsSeparable k (z : E) := z.2
  have h2 : E.val (z : E) = x ^ p ^ n := by
    have := congrArg E.val hz
    simpa using this
  rw [← h2]
  unfold IsSeparable
  rw [minpoly.algHom_eq E.val E.val.injective]
  exact h1

theorem separableClosure_le_algebraicClosure : separableClosure k Ω ≤ algebraicClosure k Ω := fun _ hx =>
  (mem_algebraicClosure_iff'.mpr (IsSeparable.isIntegral hx))

theorem linearDisjoint_adjoin_separableClosure_algebraicClosure (p : ℕ) [ExpChar k p] (sepField : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent k y)
    (hsepY : ∀ a ∈ sepField, IsSeparable (IntermediateField.adjoin k (Set.range y)) a) :
    (IntermediateField.adjoin (separableClosure k Ω) (sepField : Set Ω)).LinearDisjoint
      (IntermediateField.extendScalars (separableClosure_le_algebraicClosure (k := k) (Ω := Ω))) := by
  set ks := separableClosure k Ω
  set ka' := IntermediateField.extendScalars (separableClosure_le_algebraicClosure (k := k) (Ω := Ω))
  set L : IntermediateField ks Ω := IntermediateField.adjoin ks (Set.range y)
  set M : IntermediateField L Ω := IntermediateField.adjoin L (sepField : Set Ω)
  have hyka : AlgebraicIndependent (algebraicClosure k Ω) y := hy.extendScalars _
  have hyka' : AlgebraicIndependent ka' y :=
    algebraicIndependent_mono ka' (algebraicClosure k Ω) (fun _ h => h) hyka
  have H1 : ka'.LinearDisjoint L := (linearDisjoint_adjoin_field_of_algebraicIndependent ka' y hyka').symm
  have : ExpChar ks p := expChar_of_injective_algebraMap (algebraMap k ks).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap ks L).injective p
  have hpi : IsPurelyInseparable L (IntermediateField.adjoin L (ka' : Set Ω)) := by
    rw [IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem L Ω p]
    intro x hx
    obtain ⟨n, hn⟩ := exists_isSeparable_pow_expChar p (k := k) (x := x) hx
    refine ⟨n, ⟨⟨x ^ p ^ n, ?_⟩, rfl⟩⟩
    exact L.algebraMap_mem ⟨x ^ p ^ n, hn⟩
  have hyL : Set.range y ⊆ (L.restrictScalars k : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    rw [IntermediateField.coe_restrictScalars]
    exact IntermediateField.subset_adjoin ks (Set.range y) ⟨i, rfl⟩
  have hYL : ((IntermediateField.adjoin k (Set.range y) : IntermediateField k Ω) : Set Ω) ⊆ L := by
    have h := IntermediateField.adjoin_le_iff.mpr hyL
    intro z hz
    have := h hz
    rwa [IntermediateField.mem_restrictScalars] at this
  have hsepM : Algebra.IsSeparable L M :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable L Ω).mpr
      (fun a ha => isSeparable_mono _ L hYL (hsepY a ha))
  have H2 : (IntermediateField.adjoin L (ka' : Set Ω)).LinearDisjoint M :=
    (IntermediateField.linearDisjoint_of_isPurelyInseparable_of_isSeparable
      (E := IntermediateField.adjoin L (ka' : Set Ω)) M).symm
  have T := linearDisjoint_restrictScalars_of_tower ka' L M H1 H2
  refine T.symm.of_le_left ?_
  rw [IntermediateField.adjoin_le_iff, IntermediateField.coe_restrictScalars]
  exact IntermediateField.subset_adjoin L (sepField : Set Ω)

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness

end SeparableAlgebraicClosureTower

section LinearDisjointAlgebraicIndependent

open scoped TensorProduct IntermediateField

universe u

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {k : Type*} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem algebraicIndependent_adjoin_algebraicClosure (B : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent B y) :
    AlgebraicIndependent (IntermediateField.adjoin (algebraicClosure k Ω) (B : Set Ω)) y := by
  set ka := algebraicClosure k Ω
  set Bka := IntermediateField.adjoin ka (B : Set Ω)
  have hsub : (B : Set Ω) ⊆ Bka := IntermediateField.subset_adjoin ka (B : Set Ω)
  let _ : Algebra B Bka := (subfieldInclusionHom B Bka hsub).toAlgebra
  have : IsScalarTower B Bka Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let T : IntermediateField ka Ω := Subfield.toIntermediateField
    (algebraicClosure B Ω).toSubfield (fun x => by
      rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
      exact (mem_algebraicClosure_iff.mp x.2).tower_top B)
  have memT : ∀ x, x ∈ T ↔ IsAlgebraic B x := fun x => by
    show x ∈ (algebraicClosure B Ω).toSubfield ↔ _
    rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  have hle : Bka ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    intro b hb
    exact (memT b).mpr (isAlgebraic_algebraMap (⟨b, hb⟩ : B))
  have : Algebra.IsAlgebraic B Bka := ⟨fun s => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom B Bka Ω) (algebraMap Bka Ω).injective]
    exact (memT _).mp (hle s.2)⟩
  exact hy.extendScalars Bka

theorem linearDisjoint_of_isSeparable_adjoin_of_algebraicIndependent (p : ℕ) [ExpChar k p] [IsAlgClosed Ω] (sepField B : IntermediateField k Ω) {m : ℕ}
    (y : Fin m → Ω) (hyA : ∀ i, y i ∈ sepField) (hyB : AlgebraicIndependent B y)
    (hsepY : ∀ a ∈ sepField, IsSeparable (IntermediateField.adjoin k (Set.range y)) a)
    (hsep : ∀ a ∈ sepField, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) :
    sepField.LinearDisjoint B := by
  set ks := separableClosure k Ω
  set ka := algebraicClosure k Ω
  have hy : AlgebraicIndependent k y :=
    hyB.restrictScalars (R := k) (K := B) (algebraMap k B).injective
  have Hks : sepField.LinearDisjoint ks := linearDisjoint_separableClosure_of_primary sepField hsep
  have Hka' := linearDisjoint_adjoin_separableClosure_algebraicClosure p sepField y hy hsepY
  have Hka := linearDisjoint_restrictScalars_of_tower sepField ks _ Hks Hka'
  rw [IntermediateField.extendScalars_restrictScalars] at Hka
  have : IsAlgClosed ka := IsAlgClosure.isAlgClosed k
  set Bka := IntermediateField.adjoin ka (B : Set Ω)
  set Aka := IntermediateField.adjoin ka (sepField : Set Ω)
  set Y2 := IntermediateField.adjoin ka (Set.range y)
  have hY : ((IntermediateField.adjoin k (Set.range y) : IntermediateField k Ω) : Set Ω) ⊆ Y2 := by
    have h : IntermediateField.adjoin k (Set.range y) ≤ Y2.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff, IntermediateField.coe_restrictScalars]
      exact IntermediateField.subset_adjoin ka (Set.range y)
    intro z hz
    have := h hz
    rwa [IntermediateField.mem_restrictScalars] at this
  let T : IntermediateField ka Ω := Subfield.toIntermediateField
    (algebraicClosure Y2 Ω).toSubfield (fun x => by
      rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨x, Y2.algebraMap_mem x⟩ : Y2))
  have memT : ∀ x, x ∈ T ↔ IsAlgebraic Y2 x := fun x => by
    show x ∈ (algebraicClosure Y2 Ω).toSubfield ↔ _
    rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  have hAT : Aka ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    exact (memT a).mpr (isAlgebraic_mono _ Y2 hY (hsepY a ha).isIntegral.isAlgebraic)
  have H2 : Aka.LinearDisjoint Bka := linearDisjointOfFreeOverAlgClosed ka Ω Aka Bka m y
    (fun i => IntermediateField.subset_adjoin ka _ (hyA i)) (algebraicIndependent_adjoin_algebraicClosure B y hyB)
    (fun a ha => (memT a).mp (hAT ha))
  have H := linearDisjoint_restrictScalars_of_tower sepField ka Bka Hka H2
  refine H.of_le_right ?_
  intro b hb
  rw [IntermediateField.mem_restrictScalars]
  exact IntermediateField.subset_adjoin ka (B : Set Ω) hb

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness

end LinearDisjointAlgebraicIndependent

section LinearDisjointAlgClosedBase

open scoped TensorProduct IntermediateField

universe u

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {k : Type*} [Field k]

theorem linearIndependent_pow_pow_of_fin (p : ℕ) {B : Type*} [Field B] [Algebra k B]
    (hML : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p)
    (N : ℕ) {r : ℕ} (b : Fin r → B) (hb : LinearIndependent k b) :
    LinearIndependent k fun i => b i ^ p ^ N := by
  induction N with
  | zero => simpa using hb
  | succ N ih =>
    have h := hML r _ ih
    simpa [pow_succ, pow_mul] using h

theorem linearIndependent_pow_pow (p : ℕ) {B : Type*} [Field B] [Algebra k B]
    (hML : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p)
    (N : ℕ) {ι : Type*} [Fintype ι] (b : ι → B) (hb : LinearIndependent k b) :
    LinearIndependent k fun i => b i ^ p ^ N := by
  let e := Fintype.equivFin ι
  have h1 := linearIndependent_pow_pow_of_fin p hML N (b ∘ e.symm) (hb.comp _ e.symm.injective)
  have h2 := h1.comp e e.injective
  convert h2 using 1
  funext i
  simp

end

section
variable {k : Type*} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem linearDisjoint_of_algebraicIndependent_of_isAlgClosed (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed Ω] (A B : IntermediateField k Ω)
    (m : ℕ) (y : Fin m → Ω) (hyA : ∀ i, y i ∈ A) (hyB : AlgebraicIndependent B y)
    (halg : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k (Set.range y)) a)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω))
    (hML : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p) :
    A.LinearDisjoint B := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime Fact.out
  set Y := IntermediateField.adjoin k (Set.range y)
  have : ExpChar Y p := expChar_of_injective_algebraMap (algebraMap k Y).injective p
  let sepPart : IntermediateField k Ω := A ⊓ (separableClosure Y Ω).restrictScalars k
  have memA0 : ∀ x, x ∈ sepPart ↔ x ∈ A ∧ IsSeparable Y x := fun x => by
    show x ∈ A ∧ x ∈ (separableClosure Y Ω).restrictScalars k ↔ _
    rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
  have hyA0 : ∀ i, y i ∈ sepPart := fun i => (memA0 _).mpr ⟨hyA i,
    isSeparable_algebraMap (F := Y) (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : Y)⟩
  have H0 : sepPart.LinearDisjoint B := linearDisjoint_of_isSeparable_adjoin_of_algebraicIndependent p sepPart B y hyA0 hyB
    (fun a ha => ((memA0 a).mp ha).2) (fun a ha => hsep a ((memA0 a).mp ha).1)
  let b := Module.Basis.ofVectorSpace k B
  apply IntermediateField.LinearDisjoint.of_basis_right b
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hpow : ∀ j, ∃ n : ℕ, IsSeparable Y ((g j : Ω) ^ p ^ n) := fun j =>
    exists_isSeparable_pow_expChar p (k := Y) (x := (g j : Ω)) (mem_algebraicClosure_iff.mpr (halg _ (g j).2))
  choose n hn using hpow
  set N := s.sup n
  have hN : ∀ j ∈ s, (g j : Ω) ^ p ^ N ∈ sepPart := by
    intro j hj
    refine (memA0 _).mpr ⟨pow_mem (g j).2 _, ?_⟩
    have e : (g j : Ω) ^ p ^ N = ((g j : Ω) ^ p ^ n j) ^ p ^ (N - n j) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (Finset.le_sup hj)]
    rw [e, ← mem_separableClosure_iff]
    exact pow_mem (mem_separableClosure_iff.mpr (hn j)) _
  have hli := H0.linearIndependent_right (b := fun j : s => (b j) ^ p ^ N)
    (linearIndependent_pow_pow p hML N (fun j : s => b j) (b.linearIndependent.comp _ Subtype.val_injective))
  rw [linearIndependent_iff'] at hli
  have hg' : ∑ j ∈ s, (g j : Ω) * (b j : Ω) = 0 := by
    simpa [Algebra.smul_def] using hg
  have hsum : ∑ x : s, ((g x : Ω) ^ p ^ N) * ((b x : Ω) ^ p ^ N) = 0 := by
    rw [Finset.sum_coe_sort s (fun j => ((g j : Ω) ^ p ^ N) * ((b j : Ω) ^ p ^ N))]
    simp_rw [← mul_pow]
    rw [← sum_pow_char_pow, hg', zero_pow (pow_pos (Fact.out : p.Prime).pos N).ne']
  have key := hli Finset.univ (fun j => ⟨(g j : Ω) ^ p ^ N, hN j j.2⟩)
    (by simpa [Algebra.smul_def] using hsum) ⟨i, hi⟩ (Finset.mem_univ _)
  have h1 : (g i : Ω) ^ p ^ N = 0 := congrArg Subtype.val key
  exact Subtype.ext (pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos N).ne' |>.mp h1)

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness

end LinearDisjointAlgClosedBase

section LinearDisjointMap

open scoped TensorProduct IntermediateField

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {k Ω Ω' : Type*} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
  (f : Ω →ₐ[k] Ω')

theorem linearDisjoint_of_linearDisjoint_map (A B : IntermediateField k Ω) (H : (A.map f).LinearDisjoint (B.map f)) :
    A.LinearDisjoint B := by
  let b := Module.Basis.ofVectorSpace k B
  apply IntermediateField.LinearDisjoint.of_basis_right b
  have hb' : LinearIndependent k (IntermediateField.equivMap B f ∘ b) :=
    b.linearIndependent.map' (IntermediateField.equivMap B f).toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr (IntermediateField.equivMap B f).injective)
  have h1 := H.linearIndependent_right hb'
  rw [linearIndependent_iff'] at h1 ⊢
  intro s g hg i hi
  have hg' : ∑ j ∈ s, (g j : Ω) * (b j : Ω) = 0 := by simpa [Algebra.smul_def] using hg
  have key := h1 s (fun j => IntermediateField.equivMap A f (g j)) (by
    have := congrArg f hg'
    simpa [Algebra.smul_def, IntermediateField.coe_equivMap_apply, map_sum] using this) i hi
  exact (IntermediateField.equivMap A f).injective (key.trans (map_zero _).symm)

theorem algebraicIndependent_map (B : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent B y) : AlgebraicIndependent (B.map f) (f ∘ y) := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro q hq
  let e := IntermediateField.equivMap B f
  let q0 := MvPolynomial.map (e.symm : B.map f →+* B) q
  have hc : ((f : Ω →+* Ω').comp (algebraMap B Ω)).comp (e.symm : B.map f →+* B) =
      algebraMap (B.map f) Ω' := by
    ext x
    simp only [RingHom.comp_apply]
    have := IntermediateField.coe_equivMap_apply B f (e.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have h0 : f (MvPolynomial.aeval y q0) = 0 := by
    rw [MvPolynomial.aeval_def]
    change (f : Ω →+* Ω') (MvPolynomial.eval₂ (algebraMap B Ω) y q0) = 0
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hc]
    exact hq
  have h0' : MvPolynomial.aeval y q0 = 0 := f.injective (h0.trans (map_zero _).symm)
  have hq0 : q0 = 0 := hy q0 h0'
  have hid : (e : B →+* B.map f).comp (e.symm : B.map f →+* B) = RingHom.id _ := by
    ext x; simp
  have : q = MvPolynomial.map (e : B →+* B.map f) q0 := by
    simp only [q0, MvPolynomial.map_map, hid, MvPolynomial.map_id]
  rw [this, hq0, map_zero]

theorem isAlgebraic_map (K : IntermediateField k Ω) {a : Ω} (h : IsAlgebraic K a) :
    IsAlgebraic (K.map f) (f a) := by
  obtain ⟨q, hq0, hq⟩ := h
  let e := IntermediateField.equivMap K f
  refine ⟨q.map (e : K →+* K.map f), (Polynomial.map_ne_zero_iff e.injective).mpr hq0, ?_⟩
  have hc : (algebraMap (K.map f) Ω').comp (e : K →+* K.map f) =
      (f : Ω →+* Ω').comp (algebraMap K Ω) := by
    ext x; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  calc _ = (f : Ω →+* Ω') (Polynomial.eval₂ (algebraMap K Ω) a q) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [← Polynomial.aeval_def, hq, map_zero]

theorem mem_bot_of_isSeparable_of_mem_map (A : IntermediateField k Ω)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) :
    ∀ a ∈ A.map f, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω') := by
  intro a' ha' hs
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hsep a ha (IsSeparable.of_algHom k f hs))
  refine IntermediateField.mem_bot.mpr ⟨c, ?_⟩
  rw [← hc]
  exact (f.commutes c).symm

theorem linearIndependent_pow_of_map (p : ℕ) (B : IntermediateField k Ω)
    (hML : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p) :
    ∀ (r : ℕ) (b : Fin r → B.map f), LinearIndependent k b →
      LinearIndependent k fun i => b i ^ p := by
  intro r b' hb'
  let e := IntermediateField.equivMap B f
  have h1 : LinearIndependent k (e.symm ∘ b') :=
    hb'.map' e.symm.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  have h2 := (hML r _ h1).map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have eq : ((e.toLinearEquiv.toLinearMap : B →ₗ[k] B.map f) ∘ fun i => (e.symm ∘ b') i ^ p) =
      fun i => b' i ^ p := by
    funext i; simp
  rw [eq] at h2
  exact h2

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness

end LinearDisjointMap

section LinearDisjointFreeExtension

open scoped TensorProduct

universe u

namespace Desingularization.LogResolution.DeckTransformations

theorem linearDisjointOfFreeOverAlgClosed : LinearDisjointOfFreeOverAlgClosed.{u} := Desingularization.LogResolution.DeckTransformations.LinearDisjointness.linearDisjointOfFreeOverAlgClosed

theorem linearDisjointOfPrimaryOfSeparable {p : ℕ} [Fact p.Prime] : LinearDisjointOfPrimaryOfSeparable.{u} p := by
  intro k₀ Ω _ _ _ _ A B m y hyA hyB halg hsep hML
  let f : Ω →ₐ[k₀] AlgebraicClosure Ω := IsScalarTower.toAlgHom k₀ Ω (AlgebraicClosure Ω)
  apply LinearDisjointness.linearDisjoint_of_linearDisjoint_map f
  refine LinearDisjointness.linearDisjoint_of_algebraicIndependent_of_isAlgClosed p (A.map f) (B.map f) m (f ∘ y) (fun i => ⟨y i, hyA i, rfl⟩)
    (LinearDisjointness.algebraicIndependent_map f B y hyB) ?_ (LinearDisjointness.mem_bot_of_isSeparable_of_mem_map f A hsep)
    (LinearDisjointness.linearIndependent_pow_of_map f p B hML)
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  have h := LinearDisjointness.isAlgebraic_map f _ (halg a ha)
  rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h

end Desingularization.LogResolution.DeckTransformations

end LinearDisjointFreeExtension
