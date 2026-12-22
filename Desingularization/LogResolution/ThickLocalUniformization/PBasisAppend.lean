module

public import Desingularization.LogResolution.ThickLocalUniformization.GaussTupleDefs
public import Desingularization.LogResolution.ThickLocalUniformization.ThickComap
public import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationPSpan
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents

@[expose] public section

section GaussTupleValuation

open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {N : ℕ}

noncomputable def exponentFinsupp (J : Fin N → Fin p) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ)

theorem eq_and_eq_of_exponentFinsupp_add_nsmul_eq {J J' : Fin N → Fin p} {e e' : Fin N →₀ ℕ} (h : exponentFinsupp J' + p • e' = exponentFinsupp J + p • e) : J' = J ∧ e' = e := by
  have key : ∀ i, J' i = J i ∧ e' i = e i := by
    intro i
    have h1 : (J' i : ℕ) + p * e' i = J i + p * e i := by simpa [exponentFinsupp] using DFunLike.congr_fun h i
    have h2 := congrArg (· % p) h1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J i).2, Nat.mod_eq_of_lt (J' i).2] at h2
    refine ⟨Fin.ext h2, ?_⟩
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_left_cancel h1)
  exact ⟨funext fun i => (key i).1, Finsupp.ext fun i => (key i).2⟩

theorem coeff_monomial_mul_pow [CharP K p] (J J' : Fin N → Fin p) (e : Fin N →₀ ℕ) (b : K) (P : MvPolynomial (Fin N) K) :
    AddMonoidAlgebra.coeff (monomial (exponentFinsupp J') b * P ^ p) (exponentFinsupp J + p • e) = if J' = J then b * AddMonoidAlgebra.coeff P e ^ p else 0 := by
  classical
  conv_lhs => rw [P.as_sum, sum_pow_char, Finset.mul_sum]
  simp only [monomial_pow, monomial_mul, coeff_sum, coeff_monomial]
  by_cases hJ : J' = J
  · subst hJ
    rw [if_pos rfl, Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro e' _ hne
      exact if_neg fun h => hne (eq_and_eq_of_exponentFinsupp_add_nsmul_eq h).2
    · intro he
      rw [if_pos rfl, notMem_support_iff.1 he, zero_pow hp.out.ne_zero, mul_zero]
  · rw [if_neg hJ]
    exact Finset.sum_eq_zero fun e' _ => if_neg fun h => hJ (eq_and_eq_of_exponentFinsupp_add_nsmul_eq h).1

theorem coeff_sum_monomial_mul_pow [CharP K p] {ι : Type} [Fintype ι] (b : ι → K) (C : ι × (Fin N → Fin p) → MvPolynomial (Fin N) K)
    (J : Fin N → Fin p) (e : Fin N →₀ ℕ) :
    AddMonoidAlgebra.coeff (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) (exponentFinsupp J + p • e) = ∑ i, b i * AddMonoidAlgebra.coeff (C (i, J)) e ^ p := by
  classical
  rw [coeff_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_monomial_mul_pow]
  rw [Finset.sum_ite_eq' Finset.univ J, if_pos (Finset.mem_univ _)]

theorem aeval_monomial_exponentFinsupp (a : Fin N → K') (J : Fin N → Fin p) (b : K) :
    aeval a (monomial (exponentFinsupp J) b) = algebraMap K K' b * pMonomial p a J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [exponentFinsupp, pMonomial]

theorem exists_aeval_eq_mul_of_adjoin_eq_top (a : Fin N → K') (hg : IntermediateField.adjoin K (Set.range a) = ⊤) {ι : Type} [Fintype ι] (c : ι → K') :
    ∃ (q : K') (C : ι → MvPolynomial (Fin N) K), q ≠ 0 ∧ ∀ z, aeval a (C z) = q * c z := by
  classical
  have h : ∀ z, ∃ (P Q : MvPolynomial (Fin N) K), aeval a Q ≠ 0 ∧ aeval a P = aeval a Q * c z := by
    intro z
    have hz : c z ∈ IntermediateField.adjoin K (Set.range a) := hg ▸ IntermediateField.mem_top
    obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_range_iff K a _).1 hz
    by_cases hQ : aeval a Q = 0
    · exact ⟨0, 1, by simp, by simp [h, hQ]⟩
    · exact ⟨P, Q, hQ, by rw [h]; field_simp⟩
  choose P Q hQ hPQ using h
  refine ⟨∏ z, aeval a (Q z), fun z => P z * ∏ y ∈ Finset.univ.erase z, Q y, Finset.prod_ne_zero_iff.2 fun z _ => hQ z,
    fun z => ?_⟩
  rw [map_mul, map_prod, hPQ, ← Finset.mul_prod_erase Finset.univ (fun y => aeval a (Q y)) (Finset.mem_univ z)]
  ring

variable {v : Valuation K' ℝ≥0} {a : Fin N → K'} {r : Fin N → ℝ≥0}

theorem mul_valuation_aeval_pow_le_valuation_aeval_sum [CharP K p] (hG : IsGaussTuple K v a r) {ι : Type} [Fintype ι] (b : ι → K) (c : ℝ≥0)
    (hc : ∀ (x : ι → K) i, c * v (algebraMap K K' (x i)) ^ p ≤ v (algebraMap K K' (∑ j, b j * x j ^ p)))
    (C : ι × (Fin N → Fin p) → MvPolynomial (Fin N) K) (i : ι) (J : Fin N → Fin p) :
    c * (∏ l, r l ^ (J l : ℕ)) * v (aeval a (C (i, J))) ^ p ≤
      v (aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p)) := by
  classical
  set S := v (aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p))
  have hterm : ∀ e, c * (∏ l, r l ^ (J l : ℕ)) * v (aeval a (monomial e (AddMonoidAlgebra.coeff (C (i, J)) e))) ^ p ≤ S := by
    intro e
    have h1 := hG.2 (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) (exponentFinsupp J + p • e)
    rw [coeff_sum_monomial_mul_pow] at h1
    have h2 := hc (fun j => AddMonoidAlgebra.coeff (C (j, J)) e) i
    refine le_trans (le_of_eq ?_) ((mul_le_mul_left h2 _).trans h1)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod]
    simp only [map_pow, hG.1, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, exponentFinsupp,
      Finsupp.coe_equivFunOnFinite_symm, pow_add, Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow, ← pow_mul,
      mul_comm p]
    ring
  by_cases h0 : C (i, J) = 0
  · simp [h0, hp.out.ne_zero]
  obtain ⟨e, -, he⟩ := Finset.exists_max_image (C (i, J)).support
    (fun e => v (aeval a (monomial e (AddMonoidAlgebra.coeff (C (i, J)) e)))) (support_nonempty.2 h0)
  refine le_trans ?_ (hterm e)
  gcongr
  conv_lhs => rw [(C (i, J)).as_sum, map_sum]
  exact v.map_sum_le he

theorem mul_valuation_pow_le_valuation_sum_of_isGaussTuple [CharP K p] (hG : IsGaussTuple K v a r) (hg : IntermediateField.adjoin K (Set.range a) = ⊤)
    {ι : Type} [Fintype ι] (b : ι → K) (c : ℝ≥0)
    (hc : ∀ (x : ι → K) i, c * v (algebraMap K K' (x i)) ^ p ≤ v (algebraMap K K' (∑ j, b j * x j ^ p)))
    (A : ι × (Fin N → Fin p) → K') (i : ι) (J : Fin N → Fin p) :
    c * (∏ l, r l ^ (J l : ℕ)) * v (A (i, J)) ^ p ≤ v (∑ z, algebraMap K K' (b z.1) * pMonomial p a z.2 * A z ^ p) := by
  obtain ⟨q, C, hq, hC⟩ := exists_aeval_eq_mul_of_adjoin_eq_top a hg A
  have h := mul_valuation_aeval_pow_le_valuation_aeval_sum hG b c hc C i J
  have e : aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) =
      q ^ p * ∑ z, algebraMap K K' (b z.1) * pMonomial p a z.2 * A z ^ p := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, map_pow, aeval_monomial_exponentFinsupp, hC]; ring
  rw [e, hC, map_mul, map_mul, map_pow, mul_pow] at h
  have hq' : 0 < v q ^ p := pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hq)) _
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) hq'
  ring

theorem eq_zero_of_sum_pMonomial_mul_pow_eq_zero [CharP K p] (hr : ∀ i, 0 < r i) (hG : IsGaussTuple K v a r) (hg : IntermediateField.adjoin K (Set.range a) = ⊤)
    {ι : Type} [Fintype ι] (b : ι → K) (hb : ∀ x : ι → K, ∑ j, b j * x j ^ p = 0 → ∀ i, x i = 0)
    (A : ι × (Fin N → Fin p) → K') (h0 : ∑ z, algebraMap K K' (b z.1) * pMonomial p a z.2 * A z ^ p = 0) (z) : A z = 0 := by
  obtain ⟨q, C, hq, hC⟩ := exists_aeval_eq_mul_of_adjoin_eq_top a hg A
  have e : aeval a (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) = 0 := by
    rw [← mul_zero (q ^ p), ← h0, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, map_pow, aeval_monomial_exponentFinsupp, hC]; ring
  have hz : C z = 0 := by
    ext e'
    have h1 := hG.2 (∑ z, monomial (exponentFinsupp z.2) (b z.1) * C z ^ p) (exponentFinsupp z.2 + p • e')
    rw [e, coeff_sum_monomial_mul_pow, map_zero, nonpos_iff_eq_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [Valuation.zero_iff, map_eq_zero] at h1
      exact hb _ h1 z.1
    · exact absurd h1 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hr i).ne')
  have := hC z
  rw [hz, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hq

end Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents

end GaussTupleValuation

section PBasisAppend

open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents

theorem GaussTupleExponents.sum_pMonomial_append {p : ℕ} {K' : Type u} [Field K'] {D N : ℕ} (t : Fin D → K') (a : Fin N → K')
    (A : (Fin (D + N) → Fin p) → K') :
    ∑ I, pMonomial p (Fin.append t a) I * A I ^ p =
      ∑ z : (Fin D → Fin p) × (Fin N → Fin p), pMonomial p t z.1 * pMonomial p a z.2 * A (Fin.append z.1 z.2) ^ p := by
  rw [← (Fin.appendEquiv D N).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← pMonomial_append]
  rfl

theorem isPBasisAppendAndThickIffOfGauss : IsPBasisAppendAndThickIffOfGauss.{u} := by
  intro p hp K K' _ _ _ _ v N a r hr hG hg D t ht
  classical
  have : CharP K p := (algebraMap K K').charP (algebraMap K K').injective p
  set t' : Fin D → K' := fun i => algebraMap K K' (t i) with ht'
  have hmon : ∀ I, pMonomial p t' I = algebraMap K K' (pMonomial p t I) := fun I => by simp [pMonomial, ht']
  have hind : ∀ x : (Fin D → Fin p) → K, ∑ j, pMonomial p t j * x j ^ p = 0 → ∀ i, x i = 0 := fun x hx i =>
    congrFun (FrobeniusComponents.eq_zero_of_ofComponents_eq_zero ht x hx) i
  have hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p (Fin.append t' a) := by
    intro A hA I
    rw [GaussTupleExponents.sum_pMonomial_append] at hA
    simp only [hmon] at hA
    have := eq_zero_of_sum_pMonomial_mul_pow_eq_zero hr hG hg (pMonomial p t) hind (fun z => A (Fin.append z.1 z.2)) hA ((Fin.appendEquiv D N).symm I)
    have e : Fin.append ((Fin.appendEquiv D N).symm I).1 ((Fin.appendEquiv D N).symm I).2 = I :=
      (Fin.appendEquiv D N).apply_symm_apply I
    rwa [e] at this
  have hT : ∀ i, Fin.append t' a i ∈ (⊤ : Subalgebra K K') := fun _ => trivial
  have hvar : ∀ i, HasPBasisComponentsIn p (Fin.append t' a) (⊤ : Subalgebra K K') (Fin.append t' a i) := fun i => by
    have := hasPBasisComponentsIn_prod_pow (p := p) (Fin.append t' a) ⊤ hT (Pi.single i 1)
    rwa [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
      pow_one] at this
  have hK : ∀ c : K, HasPBasisComponentsIn p (Fin.append t' a) (⊤ : Subalgebra K K') (algebraMap K K' c) := fun c => by
    obtain ⟨x, hx, -⟩ := ht c
    rw [hx, map_sum]
    refine hasPBasisComponentsIn_sum _ _ _ _ fun I _ => ?_
    rw [map_mul, map_pow]
    refine hasPBasisComponentsIn_mul_pow _ _ ?_ trivial
    have := hasPBasisComponentsIn_prod_pow (p := p) (Fin.append t' a) ⊤ hT (Fin.append (fun i => (I i : ℕ)) fun _ => 0)
    simpa [Fin.prod_univ_add, ht'] using this
  have hP : ∀ P : MvPolynomial (Fin N) K, HasPBasisComponentsIn p (Fin.append t' a) (⊤ : Subalgebra K K') (aeval a P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact hK c
    | add P Q hP hQ => rw [map_add]; exact hasPBasisComponentsIn_add _ _ hP hQ
    | mul_X P i hP =>
      rw [map_mul, aeval_X]
      exact hasPBasisComponentsIn_mul _ _ hT hP (by simpa using hvar (Fin.natAdd D i))
  have hB : IsPBasis p (Fin.append t' a) := by
    intro f
    obtain ⟨q, C, hq, hC⟩ := exists_aeval_eq_mul_of_adjoin_eq_top a hg (fun b : Bool => if b then f else 1)
    have h1 : aeval a (C true) = q * f := by simpa using hC true
    have h2 : aeval a (C false) = q := by simpa using hC false
    have e : f = aeval a (C true * C false ^ (p - 1)) * q⁻¹ ^ p := by
      obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
      rw [map_mul, map_pow, h1, h2, inv_pow, hm, Nat.add_sub_cancel, pow_succ]; field_simp
    obtain ⟨A, -, hA⟩ := hasPBasisComponentsIn_mul_pow _ _ (hP (C true * C false ^ (p - 1))) (c := q⁻¹) trivial
    rw [← e] at hA
    exact ⟨A, hA, fun B hB => eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hI B A (hB.symm.trans hA)⟩
  refine ⟨hB, fun hth => ?_, fun hth => ?_⟩
  · let ε := Fintype.equivFin (Fin D → Fin p)
    obtain ⟨c, hc0, hc⟩ := hth _ (fun j => pMonomial p t (ε.symm j)) (fun x hx j => by
      have := hind (fun I => x (ε I)) (by rw [← hx, ← ε.sum_comp]; simp) (ε.symm j)
      simpa using this)
    have hc' : ∀ (x : (Fin D → Fin p) → K) i,
        c * v (algebraMap K K' (x i)) ^ p ≤ v (algebraMap K K' (∑ j, pMonomial p t j * x j ^ p)) := fun x i => by
      have := hc (fun j => x (ε.symm j)) (ε i)
      rw [ε.symm.sum_comp (fun I => pMonomial p t I * x I ^ p)] at this
      simpa [Valuation.comap_apply] using this
    obtain ⟨J₀, -, hJ₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N → Fin p))
      (fun J => ∏ l, r l ^ (J l : ℕ)) ⟨fun _ => ⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
    refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isThick_of_components p v _ hB (c * ∏ l, r l ^ (J₀ l : ℕ))
      (mul_pos hc0 (Finset.prod_pos fun l _ => pow_pos (hr l) _)) fun A I => ?_
    have h := mul_valuation_pow_le_valuation_sum_of_isGaussTuple hG hg (pMonomial p t) c hc' (fun z => A (Fin.append z.1 z.2)) ((Fin.appendEquiv D N).symm I).1
      ((Fin.appendEquiv D N).symm I).2
    have e : Fin.append ((Fin.appendEquiv D N).symm I).1 ((Fin.appendEquiv D N).symm I).2 = I :=
      (Fin.appendEquiv D N).apply_symm_apply I
    have e2 := GaussTupleExponents.sum_pMonomial_append (p := p) t' a A
    simp only [hmon] at e2
    simp only [e] at h
    rw [← e2] at h
    refine le_trans ?_ h
    exact mul_le_mul' (mul_le_mul' le_rfl (hJ₀ _ (Finset.mem_univ _))) le_rfl
  · refine thickComapOfPIndependentPreserved p K K' v (fun m b hb x hx i => ?_) hth
    let z : Fin N → Fin p := fun _ => ⟨0, hp.out.pos⟩
    have := eq_zero_of_sum_pMonomial_mul_pow_eq_zero hr hG hg b hb (fun y => if y.2 = z then x y.1 else 0) (by
      refine Eq.trans ?_ hx
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single z (fun J _ hJ => by simp [hJ, hp.out.ne_zero]) (by simp)]
      simp [pMonomial, z]) (i, z)
    simpa using this

end Desingularization.LogResolution.ThickLocalUniformization

end PBasisAppend
