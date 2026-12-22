module

public import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence

@[expose] public section

section BasisComponent

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*} {σ : Type*}

noncomputable def basisComponent (B : Module.Basis ι κ R) (b : ι) : MvPolynomial σ R →+ MvPolynomial σ κ where
  toFun G := AddMonoidAlgebra.map ((Finsupp.lapply b).comp B.repr.toLinearMap).toAddMonoidHom G
  map_zero' := by ext m; exact (coeff_addMonoidAlgebraMap _ _ m).trans (by simp)
  map_add' := by
    intro x y; ext m
    rw [MvPolynomial.coeff_add]
    refine (coeff_addMonoidAlgebraMap _ _ m).trans ?_
    rw [coeff_addMonoidAlgebraMap, coeff_addMonoidAlgebraMap, MvPolynomial.coeff_add, map_add]

lemma coeff_basisComponent (B : Module.Basis ι κ R) (b : ι) (G : MvPolynomial σ R) (β : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (basisComponent B b G) β = B.repr (AddMonoidAlgebra.coeff G β) b := rfl

lemma support_basisComponent_subset (B : Module.Basis ι κ R) (b : ι) (G : MvPolynomial σ R) :
    (basisComponent B b G).support ⊆ G.support := by
  intro β hβ
  rw [mem_support_iff, coeff_basisComponent] at hβ
  rw [mem_support_iff]
  intro h; rw [h] at hβ; simp at hβ

variable (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r)
include hs

lemma basisComponent_C_mul_map (B : Module.Basis ι κ R) (b : ι) (r : R) (H : MvPolynomial σ κ) :
    basisComponent B b (C r * map φ H) = B.repr r b • H := by
  ext β
  rw [coeff_basisComponent, coeff_C_mul, coeff_map, MvPolynomial.coeff_smul, mul_comm, ← hs, map_smul,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

lemma basisComponent_mem_of_mem_span (B : Module.Basis ι κ R) (b : ι) (S : Submodule κ (MvPolynomial σ κ))
    {G : MvPolynomial σ R} (hG : G ∈ Submodule.span R (map φ '' (S : Set (MvPolynomial σ κ)))) :
    basisComponent B b G ∈ S := by
  suffices ∀ r : R, basisComponent B b (r • G) ∈ S by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs', rfl⟩ := hx
    intro r
    rw [smul_eq_C_mul, basisComponent_C_mul_map φ hs]
    exact S.smul_mem _ hs'
  | zero => intro r; simp
  | add x y _ _ hx hy => intro r; rw [smul_add, map_add]; exact S.add_mem (hx r) (hy r)
  | smul a x _ hx => intro r; rw [smul_smul]; exact hx _

lemma basisComponent_mem_of_mem_map (B : Module.Basis ι κ R) (b : ι) (I : Ideal (MvPolynomial σ κ))
    {G : MvPolynomial σ R} (hG : G ∈ I.map (map φ)) : basisComponent B b G ∈ I := by
  classical
  suffices ∀ h : MvPolynomial σ R, basisComponent B b (h * G) ∈ I by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs', rfl⟩ := hx
    intro h
    have e : h * map φ s = ∑ β ∈ h.support, C (AddMonoidAlgebra.coeff h β) * map φ (monomial β 1 * s) := by
      conv_lhs => rw [h.as_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_monomial, φ.map_one, ← mul_assoc, C_mul_monomial, mul_one]
    rw [e, map_sum]
    refine I.sum_mem fun β _ => ?_
    rw [basisComponent_C_mul_map φ hs, smul_eq_C_mul]
    exact I.mul_mem_left _ (I.mul_mem_left _ hs')
  | zero => intro h; simp
  | add x y _ _ hx hy => intro h; rw [mul_add, map_add]; exact I.add_mem (hx h) (hy h)
  | smul a x _ hx => intro h; rw [smul_eq_mul, ← mul_assoc]; exact hx _

lemma exists_eq_sum_C_mul_map_basisComponent (B : Module.Basis ι κ R) (G : MvPolynomial σ R) :
    ∃ T : Finset ι, G = ∑ b ∈ T, C (B b) * map φ (basisComponent B b G) := by
  classical
  refine ⟨G.support.biUnion fun β => (B.repr (AddMonoidAlgebra.coeff G β)).support, ?_⟩
  ext β
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_basisComponent]
  have hsub : (B.repr (AddMonoidAlgebra.coeff G β)).support ⊆ G.support.biUnion fun β => (B.repr (AddMonoidAlgebra.coeff G β)).support := by
    by_cases hb : β ∈ G.support
    · exact Finset.subset_biUnion_of_mem (fun β => (B.repr (AddMonoidAlgebra.coeff G β)).support) hb
    · rw [notMem_support_iff.mp hb]; simp
  have h2 := B.linearCombination_repr (AddMonoidAlgebra.coeff G β)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
  rw [← Finset.sum_subset hsub] at *
  · conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hs, mul_comm]
  · intro b _ hb
    rw [Finsupp.notMem_support_iff.mp hb, φ.map_zero, mul_zero]

lemma mem_map_of_basisComponent_mem (B : Module.Basis ι κ R) (I : Ideal (MvPolynomial σ κ)) (G : MvPolynomial σ R)
    (h : ∀ b, basisComponent B b G ∈ I) : G ∈ I.map (map φ) := by
  obtain ⟨T, hT⟩ := exists_eq_sum_C_mul_map_basisComponent φ hs B G
  rw [hT]
  exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h b))

lemma mem_span_of_basisComponent_mem (B : Module.Basis ι κ R) (S : Set (MvPolynomial σ κ)) (G : MvPolynomial σ R)
    (h : ∀ b, basisComponent B b G ∈ S) : G ∈ Submodule.span R (map φ '' S) := by
  obtain ⟨T, hT⟩ := exists_eq_sum_C_mul_map_basisComponent φ hs B G
  rw [hT]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h b, rfl⟩)

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

end BasisComponent

section CoefficientFunctional

section DiagonalLeadingTerm

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {R : Type u} [CommRing R]

lemma totalDegree_le_iff_forall_degree_le {P : MvPolynomial (Fin M) R} {N : ℕ} :
    P.totalDegree ≤ N ↔ ∀ s ∈ P.support, s.degree ≤ N := by
  unfold totalDegree; rw [Finset.sup_le_iff]; rfl

def lowWeightMonomials (N w : ℕ) : Set (Fin M →₀ ℕ) := {s | s.degree ≤ N ∧ monomialWeight N s < w}

lemma weightLt_iff_mem_restrictSupport {N w : ℕ} {G : MvPolynomial (Fin M) R} :
    WeightLt N w G ↔ G ∈ restrictSupport R (lowWeightMonomials N w) := by
  rw [mem_restrictSupport_iff, WeightLt, totalDegree_le_iff_forall_degree_le]
  constructor
  · rintro ⟨h1, h2⟩ s hs; exact ⟨h1 s hs, h2 s hs⟩
  · intro h; exact ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩

lemma monomialWeight_add (N : ℕ) (a b : Fin M →₀ ℕ) : monomialWeight N (a + b) = monomialWeight N a + monomialWeight N b := by
  unfold monomialWeight; exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma monomialWeight_single (N : ℕ) (a : Fin M) (k : ℕ) : monomialWeight N (Finsupp.single a k) = k * (N+1)^(a:ℕ) := by
  unfold monomialWeight; exact Finsupp.sum_single_index (zero_mul _)

noncomputable def diagPowProd (g : Matrix (Fin M) (Fin M) R) (β : Fin M →₀ ℕ) : R := ∏ a, g a a ^ β a

lemma diagPowProd_add (g : Matrix (Fin M) (Fin M) R) (β β' : Fin M →₀ ℕ) :
    diagPowProd g (β + β') = diagPowProd g β * diagPowProd g β' := by
  simp [diagPowProd, pow_add, Finset.prod_mul_distrib]

lemma diagPowProd_zero (g : Matrix (Fin M) (Fin M) R) : diagPowProd g 0 = 1 := by simp [diagPowProd]

lemma diagPowProd_single (g : Matrix (Fin M) (Fin M) R) (a : Fin M) (k : ℕ) :
    diagPowProd g (Finsupp.single a k) = g a a ^ k := by
  unfold diagPowProd
  rw [Finset.prod_eq_single a]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

def SubstHasDiagonalLeadingTerm (g : Matrix (Fin M) (Fin M) R) (N : ℕ) (β : Fin M →₀ ℕ) (f : MvPolynomial (Fin M) R) : Prop :=
  ∀ γ ∈ (f - C (diagPowProd g β) * monomial β 1).support,
    γ.degree ≤ β.degree ∧ (β.degree ≤ N → monomialWeight N γ < monomialWeight N β)

lemma eq_of_mem_support_C_mul_monomial (β : Fin M →₀ ℕ) (c : R) :
    ∀ γ ∈ (C c * monomial β (1 : R)).support, γ = β := by
  intro γ hγ
  rw [C_mul_monomial, mul_one] at hγ
  exact Finset.mem_singleton.mp (support_monomial_subset hγ)

lemma degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β : Fin M →₀ ℕ} {f : MvPolynomial (Fin M) R}
    (h : SubstHasDiagonalLeadingTerm g N β f) : ∀ γ ∈ f.support, γ.degree ≤ β.degree ∧ (β.degree ≤ N → monomialWeight N γ ≤ monomialWeight N β) := by
  classical
  intro γ hγ
  have hf : f = (f - C (diagPowProd g β) * monomial β 1) + C (diagPowProd g β) * monomial β 1 := by ring
  rw [hf] at hγ
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · exact ⟨(h γ h1).1, fun hN => ((h γ h1).2 hN).le⟩
  · rw [eq_of_mem_support_C_mul_monomial β _ γ h1]; exact ⟨le_rfl, fun _ => le_rfl⟩

lemma substHasDiagonalLeadingTerm_mul {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β β' : Fin M →₀ ℕ}
    {f h : MvPolynomial (Fin M) R} (hf : SubstHasDiagonalLeadingTerm g N β f) (hh : SubstHasDiagonalLeadingTerm g N β' h) :
    SubstHasDiagonalLeadingTerm g N (β + β') (f * h) := by
  classical
  intro γ hγ
  have e : f * h - C (diagPowProd g (β + β')) * monomial (β + β') 1 =
      f * (h - C (diagPowProd g β') * monomial β' 1) + (f - C (diagPowProd g β) * monomial β 1) *
        (C (diagPowProd g β') * monomial β' 1) := by
    rw [diagPowProd_add, ← mul_one (1 : R), ← monomial_mul, C_mul]; ring
  rw [e] at hγ
  have hd : (β + β').degree = β.degree + β'.degree := map_add _ _ _
  rw [hd, monomialWeight_add]
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm hf x hx
    have a2 := hh y hy
    rw [map_add, monomialWeight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); have := a2.2 (by omega); omega
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := hf x hx
    rw [eq_of_mem_support_C_mul_monomial β' _ y hy, map_add, monomialWeight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); omega

lemma substHasDiagonalLeadingTerm_one (g : Matrix (Fin M) (Fin M) R) (N : ℕ) : SubstHasDiagonalLeadingTerm g N 0 (1 : MvPolynomial (Fin M) R) := by
  intro γ hγ; simp [diagPowProd_zero] at hγ

lemma linearSubst_X_sub_diagonal_eq_sum_lt {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (a : Fin M) :
    linearSubst g (X a) - C (diagPowProd g (Finsupp.single a 1)) * monomial (Finsupp.single a 1) 1 =
      ∑ l, if l < a then C (g a l) * X l else 0 := by
  classical
  rw [diagPowProd_single, pow_one, ← X, linearSubst, aeval_X]
  have : ∀ l, C (g a l) * (X l : MvPolynomial (Fin M) R) =
      (if l < a then C (g a l) * X l else 0) + (if l = a then C (g a a) * X a else 0) := by
    intro l
    rcases lt_trichotomy l a with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.mpr h.le, h.ne', hg a l h]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma linearSubst_X_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (a : Fin M) :
    SubstHasDiagonalLeadingTerm g N (Finsupp.single a 1) (linearSubst g (X a)) := by
  classical
  intro γ hγ
  rw [linearSubst_X_sub_diagonal_eq_sum_lt hg] at hγ
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  by_cases hla : l < a
  · rw [if_pos hla] at hl
    have := eq_of_mem_support_C_mul_monomial (Finsupp.single l 1) (g a l) γ hl
    subst this
    refine ⟨by simp, fun hN => ?_⟩
    simp only [Finsupp.degree_single] at hN
    rw [monomialWeight_single, monomialWeight_single, one_mul, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hla
  · rw [if_neg hla] at hl; simp at hl

lemma linearSubst_X_pow_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (a : Fin M) (k : ℕ) :
    SubstHasDiagonalLeadingTerm g N (Finsupp.single a k) (linearSubst g (X a) ^ k) := by
  induction k with
  | zero => simpa using substHasDiagonalLeadingTerm_one g N
  | succ k ih =>
    rw [pow_succ, show Finsupp.single a (k+1) = Finsupp.single a k + Finsupp.single a 1 by
      rw [Finsupp.single_add]]
    exact substHasDiagonalLeadingTerm_mul ih (linearSubst_X_hasDiagonalLeadingTerm hg N a)

lemma linearSubst_monomial_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (β : Fin M →₀ ℕ) :
    SubstHasDiagonalLeadingTerm g N β (linearSubst g (monomial β 1)) := by
  induction β using Finsupp.induction with
  | zero => simpa using substHasDiagonalLeadingTerm_one g N
  | single_add a b f _ _ ih =>
    rw [← mul_one (1 : R), ← monomial_mul, map_mul, ← X_pow_eq_monomial, map_pow]
    exact substHasDiagonalLeadingTerm_mul (linearSubst_X_pow_hasDiagonalLeadingTerm hg N a b) ih

lemma exists_mem_support_of_mem_support_linearSubst (g : Matrix (Fin M) (Fin M) R) (G : MvPolynomial (Fin M) R) :
    ∀ γ ∈ (linearSubst g G).support, ∃ β ∈ G.support, γ ∈ (linearSubst g (monomial β 1)).support := by
  classical
  intro γ hγ
  have e : linearSubst g G = ∑ β ∈ G.support, C (AddMonoidAlgebra.coeff G β) * linearSubst g (monomial β 1) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_one (AddMonoidAlgebra.coeff G β), ← C_mul_monomial, map_mul, mul_one]
    simp [linearSubst]
  rw [mem_support_iff, e, coeff_sum] at hγ
  obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  rw [coeff_C_mul] at hne
  exact ⟨β, hβ, mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩

lemma weightLt_linearSubst {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) {N w : ℕ} {G : MvPolynomial (Fin M) R}
    (h : WeightLt N w G) : WeightLt N w (linearSubst g G) := by
  rw [weightLt_iff_mem_restrictSupport] at h ⊢
  intro γ hγ
  obtain ⟨β, hβ, hγ'⟩ := exists_mem_support_of_mem_support_linearSubst g G γ hγ
  have hb := h hβ
  have := degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm (linearSubst_monomial_hasDiagonalLeadingTerm hg N β) γ hγ'
  exact ⟨this.1.trans hb.1, (this.2 hb.1).trans_lt hb.2⟩

lemma weightLt_map {κ : Type u} [CommRing κ] (φ : κ →+* R) {N w : ℕ} {G : MvPolynomial (Fin M) κ}
    (h : WeightLt N w G) : WeightLt N w (map φ G) := by
  rw [weightLt_iff_mem_restrictSupport] at h ⊢
  exact fun γ hγ => h (support_map_subset φ G hγ)

lemma weightLt_linearSubst_map_sub_leadingTerm {κ : Type u} [CommRing κ] (φ : κ →+* R) {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g)
    {N : ℕ} {α : Fin M →₀ ℕ} (hα : α.degree ≤ N) {y : MvPolynomial (Fin M) κ}
    (hy : WeightLt N (monomialWeight N α) (y - monomial α 1)) :
    WeightLt N (monomialWeight N α) (linearSubst g (map φ y) - C (diagPowProd g α) * monomial α 1) := by
  have e0 : map φ y = monomial α 1 + map φ (y - monomial α 1) := by
    rw [map_sub, map_monomial, φ.map_one]; ring
  have e : linearSubst g (map φ y) - C (diagPowProd g α) * monomial α 1 =
      (linearSubst g (monomial α 1) - C (diagPowProd g α) * monomial α 1) + linearSubst g (map φ (y - monomial α 1)) := by
    conv_lhs => rw [e0]
    rw [map_add]; ring
  rw [e, weightLt_iff_mem_restrictSupport]
  refine add_mem ?_ (weightLt_iff_mem_restrictSupport.mp (weightLt_linearSubst hg (weightLt_map φ hy)))
  intro γ hγ
  have := linearSubst_monomial_hasDiagonalLeadingTerm hg N α γ hγ
  exact ⟨this.1.trans hα, this.2 hα⟩

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

end DiagonalLeadingTerm

section CoefficientFunctional

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {κ : Type u} [Field κ]

noncomputable def coeffFunctional (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) κ) : κ :=
  l.sum fun β c => c * AddMonoidAlgebra.coeff G β

lemma basis_mem_restrictSupport_of_monomialWeight_lt {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) {j : Fin F.m} {w : ℕ} (hw : monomialWeight F.N (F.α j) < w) :
    F.y j ∈ restrictSupport κ (lowWeightMonomials (M := M) F.N w) := by
  have e : F.y j = monomial (F.α j) 1 + (F.y j - monomial (F.α j) 1) := by ring
  rw [e]
  refine add_mem ?_ ((restrictSupport_mono κ ?_) (weightLt_iff_mem_restrictSupport.mp (F.lead j)))
  · rw [mem_restrictSupport_iff]
    intro γ hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hγ))]
    exact ⟨F.deg j, hw⟩
  · intro γ hγ; exact ⟨hγ.1, hγ.2.trans hw⟩

lemma linearIndependent_mkQ_basis {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (F.y i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp_rw [← map_smul, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.restrictScalars_mem] at hg
  by_contra hne
  simp only [not_forall] at hne
  set s := Finset.univ.filter fun i => g i ≠ 0 with hsdef
  have hsn : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [hsdef, hi]⟩
  set i₀ := s.max' hsn
  have hi₀ : g i₀ ≠ 0 := by simpa [hsdef] using s.max'_mem hsn
  have hgt : ∀ j, i₀ < j → g j = 0 := by
    intro j hj; by_contra h
    exact absurd (s.le_max' j (by simp [hsdef, h])) (not_le.mpr hj)
  let t : Fin F.m → MvPolynomial (Fin M) κ := fun j =>
    ((g i₀)⁻¹ * g j) • F.y j - if j = i₀ then monomial (F.α i₀) 1 else 0
  have hsum : ∑ j, t j = (g i₀)⁻¹ • ∑ j, g j • F.y j - monomial (F.α i₀) 1 := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.smul_sum, smul_smul]
  have ht : ∀ j, t j ∈ restrictSupport κ (lowWeightMonomials (M := M) F.N (monomialWeight F.N (F.α i₀))) := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [t, if_true, inv_mul_cancel₀ hi₀, one_smul]
      exact weightLt_iff_mem_restrictSupport.mp (F.lead _)
    · simp only [t, hj, if_false, sub_zero]
      rcases lt_or_gt_of_ne hj with h | h
      · exact Submodule.smul_mem _ _ (basis_mem_restrictSupport_of_monomialWeight_lt F (F.mono h))
      · rw [hgt j h, mul_zero, zero_smul]; exact zero_mem _
  apply F.min i₀ (-∑ j, t j)
  · exact weightLt_iff_mem_restrictSupport.mpr (neg_mem (sum_mem fun j _ => ht j))
  · rw [sub_neg_eq_add, hsum, add_sub_cancel, smul_eq_C_mul]
    exact I.mul_mem_left _ hg

lemma exists_functional_vanishing_on_ideal_dual_to_basis {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) (i : Fin F.m) : ∃ f : MvPolynomial (Fin M) κ →ₗ[κ] κ,
      (∀ G ∈ I, f G = 0) ∧ ∀ j, f (F.y j) = if j = i then 1 else 0 := by
  classical
  have li := linearIndependent_mkQ_basis F
  obtain ⟨h, hh⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp li.repr)
  refine ⟨h.comp (I.restrictScalars κ).mkQ, ?_, ?_⟩
  · intro G hG
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.restrictScalars_mem _ _ _).mpr hG), map_zero]
  · intro j
    have hmem : (I.restrictScalars κ).mkQ (F.y j) ∈
        Submodule.span κ (Set.range fun i => (I.restrictScalars κ).mkQ (F.y i)) :=
      Submodule.subset_span ⟨j, rfl⟩
    have := LinearMap.congr_fun hh ⟨_, hmem⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      li.repr_eq_single j _ rfl, Finsupp.lapply_apply, Finsupp.single_apply] at this
    rw [LinearMap.comp_apply, this]

lemma exists_coeffFunctional_eq_of_totalDegree_le (N : ℕ) (f : MvPolynomial (Fin M) κ →ₗ[κ] κ) :
    ∃ l : (Fin M →₀ ℕ) →₀ κ, ∀ G, G.totalDegree ≤ N → coeffFunctional l G = f G := by
  classical
  set S := (Finset.range (N+1)).biUnion fun n => (Finset.univ : Finset (Fin M)).finsuppAntidiag n
  have hS : ∀ β : Fin M →₀ ℕ, β.degree ≤ N → β ∈ S := by
    intro β hβ
    refine Finset.mem_biUnion.mpr ⟨β.degree, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum β).symm, Finset.subset_univ _⟩
  refine ⟨Finsupp.onFinset S (fun β => if β ∈ S then f (monomial β 1) else 0)
    (by intro β h; by_contra hb; simp [hb] at h), ?_⟩
  intro G hG
  rw [coeffFunctional, Finsupp.onFinset_sum _ (fun _ => zero_mul _)]
  have hsub : G.support ⊆ S := fun β hβ => hS β (totalDegree_le_iff_forall_degree_le.mp hG β hβ)
  conv_rhs => rw [G.as_sum, Finset.sum_subset hsub (fun β _ hβ => by
    rw [notMem_support_iff.mp hβ, monomial_zero])]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [if_pos hβ, ← mul_one (AddMonoidAlgebra.coeff G β), ← smul_eq_mul (AddMonoidAlgebra.coeff G β), ← smul_monomial, map_smul,
    smul_eq_mul, mul_comm, mul_one]
  exact (smul_eq_mul _ _).symm

lemma exists_coeffFunctional_dual_to_basis {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) : ∃ l : Fin F.m → (Fin M →₀ ℕ) →₀ κ,
      (∀ i, ∀ G ∈ I, G.totalDegree ≤ F.N → coeffFunctional (l i) G = 0) ∧
      ∀ i j, coeffFunctional (l i) (F.y j) = if j = i then 1 else 0 := by
  choose f hf1 hf2 using exists_functional_vanishing_on_ideal_dual_to_basis F
  choose l hl using fun i => exists_coeffFunctional_eq_of_totalDegree_le F.N (f i)
  refine ⟨l, fun i G hG hd => (hl i G hd).trans (hf1 i G hG), fun i j => ?_⟩
  rw [hl i _ ((weightLt_iff_mem_restrictSupport.mpr (basis_mem_restrictSupport_of_monomialWeight_lt F (Nat.lt_succ_self _))).1), hf2]

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

end CoefficientFunctional

end CoefficientFunctional

section TriangularCoefficients

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*}

lemma repr_coeffPairing (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r) (B : Module.Basis ι κ R)
    (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) R) (b : ι) :
    B.repr (coeffPairing φ l G) b = coeffFunctional l (basisComponent B b G) := by
  rw [coeffPairing, coeffFunctional, Finsupp.sum, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← hs, map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_basisComponent]

lemma coeffFunctional_add (l : (Fin M →₀ ℕ) →₀ κ) (G H : MvPolynomial (Fin M) κ) :
    coeffFunctional l (G + H) = coeffFunctional l G + coeffFunctional l H := by
  simp only [coeffFunctional, MvPolynomial.coeff_add, mul_add]; exact Finsupp.sum_add

lemma coeffFunctional_sum_C_mul (l : (Fin M →₀ ℕ) →₀ κ) {m : ℕ} (e : Fin m → κ) (y : Fin m → MvPolynomial (Fin M) κ) :
    coeffFunctional l (∑ j, C (e j) * y j) = ∑ j, e j * coeffFunctional l (y j) := by
  simp only [coeffFunctional, Finsupp.sum, coeff_sum, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

lemma mem_restrictSupport_degree_le_of_mem_lowWeightMonomials {N w : ℕ} {G : MvPolynomial (Fin M) κ} (h : G ∈ restrictSupport κ (lowWeightMonomials (M := M) N w)) :
    G ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ N} :=
  by
    refine restrictSupport_mono κ ?_ h
    exact fun s hs => hs.1

lemma exists_triangular_coeffs_basisComponent_linearSubst {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) (l : Fin F.m → (Fin M →₀ ℕ) →₀ κ)
    (hl1 : ∀ i, ∀ G ∈ I, G.totalDegree ≤ F.N → coeffFunctional (l i) G = 0)
    (hl2 : ∀ i j, coeffFunctional (l i) (F.y j) = if j = i then 1 else 0)
    (φ₁ φ₂ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ₁ c * r) (B : Module.Basis ι κ R)
    {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (i : Fin F.m)
    (H2 : linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set (MvPolynomial (Fin M) κ))))
    (b : ι) : ∃ e : Fin F.m → κ, (∀ i', i < i' → e i' = 0) ∧ e i = B.repr (diagPowProd g (F.α i)) b ∧
      basisComponent B b (linearSubst g (map φ₂ (F.y i))) - ∑ i', C (e i') * F.y i' ∈ I ∧
      ∀ i', coeffFunctional (l i') (basisComponent B b (linearSubst g (map φ₂ (F.y i)))) = e i' := by
  classical
  set z := linearSubst g (map φ₂ (F.y i)) with hz
  set w := basisComponent B b z
  have hw : w ∈ Cb := basisComponent_mem_of_mem_span φ₁ hs B b (Subalgebra.toSubmodule Cb) H2
  set c := B.repr (diagPowProd g (F.α i)) b
  have hlead := weightLt_linearSubst_map_sub_leadingTerm φ₂ hg (F.deg i) (F.lead i)
  have hmono : map φ₁ (monomial (F.α i) (1 : κ)) = monomial (F.α i) 1 := by
    rw [map_monomial, φ₁.map_one]
  have hcz : basisComponent B b (z - C (diagPowProd g (F.α i)) * monomial (F.α i) 1) = w - c • monomial (F.α i) 1 := by
    rw [map_sub, ← hmono, basisComponent_C_mul_map φ₁ hs]
  set V := w - c • F.y i
  have hV : V ∈ restrictSupport κ (lowWeightMonomials (M := M) F.N (monomialWeight F.N (F.α i))) := by
    have : V = (w - c • monomial (F.α i) 1) - c • (F.y i - monomial (F.α i) 1) := by
      simp only [V, smul_sub]; ring
    rw [this, ← hcz]
    refine sub_mem ?_ (Submodule.smul_mem _ _ (weightLt_iff_mem_restrictSupport.mp (F.lead i)))
    rw [mem_restrictSupport_iff]
    exact fun γ hγ => (weightLt_iff_mem_restrictSupport.mp hlead) (support_basisComponent_subset B b _ (Finset.mem_coe.mp hγ))
  have hVC : V ∈ Cb := Cb.sub_mem hw (Cb.smul_mem (F.mem i) c)
  obtain ⟨c', hc'0, hc'I⟩ := F.span V hVC _ (weightLt_iff_mem_restrictSupport.mpr hV)
  set e : Fin F.m → κ := fun i' => c' i' + if i' = i then c else 0
  have hsum : ∑ i', C (e i') * F.y i' = ∑ i', C (c' i') * F.y i' + c • F.y i := by
    simp only [e, C_add, add_mul, Finset.sum_add_distrib, smul_eq_C_mul]
    congr 1
    simp only [apply_ite C, C_0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdiff : w - ∑ i', C (e i') * F.y i' = V - ∑ i', C (c' i') * F.y i' := by
    rw [hsum]; simp only [V]; ring
  have hI : w - ∑ i', C (e i') * F.y i' ∈ I := by rw [hdiff]; exact hc'I
  have hdeg : (w - ∑ i', C (e i') * F.y i').totalDegree ≤ F.N := by
    rw [hdiff]
    have h1 : V - ∑ i', C (c' i') * F.y i' ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ F.N} := by
      refine sub_mem (mem_restrictSupport_degree_le_of_mem_lowWeightMonomials hV) (sum_mem fun j _ => ?_)
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (mem_restrictSupport_degree_le_of_mem_lowWeightMonomials (basis_mem_restrictSupport_of_monomialWeight_lt F (Nat.lt_succ_self _)))
    exact totalDegree_le_iff_forall_degree_le.mpr fun s hs => h1 (Finset.mem_coe.mpr hs)
  refine ⟨e, fun i' hi' => ?_, ?_, hI, fun i' => ?_⟩
  · simp only [e, hc'0 i' (F.mono hi').le, zero_add, if_neg (ne_of_gt hi')]
  · simp only [e, hc'0 i le_rfl, zero_add, if_true]
  · have : w = (w - ∑ i', C (e i') * F.y i') + ∑ i', C (e i') * F.y i' := by ring
    rw [this, coeffFunctional_add, hl1 i' _ hI hdeg, coeffFunctional_sum_C_mul, zero_add]
    simp only [hl2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

end TriangularCoefficients

section BasisComponentEvaluation

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*}

lemma basisComponent_monomial (B : Module.Basis ι κ R) (b : ι) {σ : Type*} (u : σ →₀ ℕ) (a : R) :
    basisComponent B b (monomial u a) = monomial u (B.repr a b) := by
  classical
  ext β
  rw [coeff_basisComponent, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

lemma basisComponent_aeval_map (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r) (B : Module.Basis ι κ R)
    (b : ι) {M m : ℕ} (y : Fin m → MvPolynomial (Fin M) κ) (P : MvPolynomial (Fin m) R) :
    basisComponent B b (aeval (fun i => map φ (y i)) P) = aeval y (basisComponent B b P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [aeval_monomial, basisComponent_monomial, aeval_monomial, algebraMap_eq, algebraMap_eq]
    have : (u.prod fun i k => (map φ (y i)) ^ k) = map φ (u.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp only [map_pow]
    rw [this, basisComponent_C_mul_map φ hs, smul_eq_C_mul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

lemma aeval_sub_aeval_mem_of_sub_mem {m : ℕ} {S : Type*} [CommRing S] [Algebra R S] (𝔞 : Ideal S) (x x' : Fin m → S)
    (h : ∀ i, x i - x' i ∈ 𝔞) (P : MvPolynomial (Fin m) R) : aeval x P - aeval x' P ∈ 𝔞 := by
  rw [← Ideal.Quotient.eq]
  have e1 : ∀ z : Fin m → S, Ideal.Quotient.mk 𝔞 (aeval z P) =
      aeval (fun i => Ideal.Quotient.mkₐ R 𝔞 (z i)) P :=
    fun z => comp_aeval_apply z (Ideal.Quotient.mkₐ R 𝔞) P
  have hx : (fun i => Ideal.Quotient.mkₐ R 𝔞 (x i)) = fun i => Ideal.Quotient.mkₐ R 𝔞 (x' i) := by
    funext i; rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]; exact h i
  rw [e1, e1, hx]

lemma aeval_linearSubst {M m : ℕ} (Θ : Matrix (Fin m) (Fin m) R) (x : Fin m → MvPolynomial (Fin M) R)
    (P : MvPolynomial (Fin m) R) :
    aeval x (linearSubst Θ P) = aeval (fun a => ∑ l, C (Θ a l) * x l) P := by
  rw [linearSubst, comp_aeval_apply]
  refine congrArg (fun f => aeval f P) (funext fun a => ?_)
  simp [map_sum, algebraMap_eq]

lemma aeval_linearSubst_map {M m : ℕ} (φ₂ : κ →+* R) (g : Matrix (Fin M) (Fin M) R)
    (y : Fin m → MvPolynomial (Fin M) κ) (Q : MvPolynomial (Fin m) κ) :
    aeval (fun i => linearSubst g (map φ₂ (y i))) (map φ₂ Q) = linearSubst g (map φ₂ (aeval y Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [linearSubst, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

end BasisComponentEvaluation

section TriangularSubstitutionEchelon

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

theorem triangularSubstActsOnEchelonBasis : TriangularSubstActsOnEchelonBasis := by
  intro κ _ M I Cb F _
  obtain ⟨l, hl1, hl2⟩ := exists_coeffFunctional_dual_to_basis F
  refine ⟨l, ?_⟩
  intro R _ φ₁ φ₂ g hg H1 H2 Θ
  letI : Module κ R := Module.compHom R φ₁
  have hs : ∀ (c : κ) (r : R), c • r = φ₁ c * r := fun _ _ => rfl
  let B := Module.Basis.ofVectorSpace κ R
  choose e he0 hei heI heL using fun i b => exists_triangular_coeffs_basisComponent_linearSubst F l hl1 hl2 φ₁ φ₂ hs B hg i (H2 i) b
  have hΘ : ∀ i i' b, B.repr (Θ i i') b = e i b i' := by
    intro i i' b
    simp only [Θ, Matrix.of_apply]
    rw [repr_coeffPairing φ₁ hs, heL]
  have tri : IsLowerTriangular Θ := fun i i' h => B.ext_elem fun b => by
    rw [hΘ, he0 i b i' h, map_zero, Finsupp.zero_apply]
  have diag : ∀ i, Θ i i = ∏ a, g a a ^ F.α i a := fun i => B.ext_elem fun b => by
    rw [hΘ, hei]; rfl
  have cong : ∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈
      I.map (map φ₁) := by
    intro i
    apply mem_map_of_basisComponent_mem φ₁ hs B
    intro b
    rw [map_sub, map_sum]
    simp only [basisComponent_C_mul_map φ₁ hs, hΘ, smul_eq_C_mul]
    exact heI i b
  refine ⟨tri, diag, cong, ?_⟩
  have key2 : ∀ Q₀ ∈ F.boundedDegreeRelations, linearSubst Θ (map φ₂ Q₀) ∈ spanMap φ₁ F.boundedDegreeRelations := by
    intro Q₀ hQ₀
    apply mem_span_of_basisComponent_mem φ₁ hs B
    intro b
    refine ⟨totalDegree_le_iff_forall_degree_le.mpr fun s hs' => ?_, ?_⟩
    · obtain ⟨β, hβ, hsβ⟩ := exists_mem_support_of_mem_support_linearSubst Θ _ s (support_basisComponent_subset B b _ hs')
      exact ((degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm (linearSubst_monomial_hasDiagonalLeadingTerm tri 0 β) s hsβ).1).trans
        (totalDegree_le_iff_forall_degree_le.mp hQ₀.1 β (support_map_subset _ _ hβ))
    · rw [← basisComponent_aeval_map φ₁ hs B b]
      apply basisComponent_mem_of_mem_map φ₁ hs B b
      rw [aeval_linearSubst]
      have h1 := aeval_sub_aeval_mem_of_sub_mem (R := R) (I.map (map φ₁))
        (fun a => ∑ l, C (Θ a l) * map φ₁ (F.y l)) (fun a => linearSubst g (map φ₂ (F.y a)))
        (fun a => by rw [← neg_sub]; exact neg_mem (cong a)) (map φ₂ Q₀)
      rw [aeval_linearSubst_map] at h1
      have h2 := H1 _ hQ₀.2
      simpa using add_mem h1 h2
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q₀, hQ₀, rfl⟩ := hx
    exact key2 Q₀ hQ₀
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Desingularization.LogResolution.AnalyticFrames

end TriangularSubstitutionEchelon
