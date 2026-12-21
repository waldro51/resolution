module

public import Desingularization.LogResolution.AdditivePolynomials.BasisComponent
public import Desingularization.LogResolution.AdditivePolynomials.CoefficientFunctional

@[expose] public section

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
  simp only [coeffFunctional, coeff_add, mul_add]; exact Finsupp.sum_add

lemma coeffFunctional_sum_C_mul (l : (Fin M →₀ ℕ) →₀ κ) {m : ℕ} (e : Fin m → κ) (y : Fin m → MvPolynomial (Fin M) κ) :
    coeffFunctional l (∑ j, C (e j) * y j) = ∑ j, e j * coeffFunctional l (y j) := by
  simp only [coeffFunctional, Finsupp.sum, coeff_sum, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

lemma mem_restrictSupport_degree_le_of_mem_lowWeightMonomials {N w : ℕ} {G : MvPolynomial (Fin M) κ} (h : G ∈ restrictSupport κ (lowWeightMonomials (M := M) N w)) :
    G ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ N} :=
  (restrictSupport_mono κ (fun s hs => hs.1)) h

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
