module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Nakayama

@[expose] public section

section PIndependentFamily

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section
variable {p : ℕ} {A : Type*} [CommRing A]

def pMonomialSumSet (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → A) : Set A :=
  {x | ∃ a : (ι → Fin p) → A, x = ∑ I, pMonomial p t I * a I ^ p}

variable [hp : Fact p.Prime] [CharP A p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → A)

theorem zero_mem_pMonomialSumSet : (0 : A) ∈ pMonomialSumSet p t :=
  ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

theorem add_mem_pMonomialSumSet {x y : A} (hx : x ∈ pMonomialSumSet p t) (hy : y ∈ pMonomialSumSet p t) : x + y ∈ pMonomialSumSet p t := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a + b, ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem neg_mem_pMonomialSumSet {x : A} (hx : x ∈ pMonomialSumSet p t) : -x ∈ pMonomialSumSet p t := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨-a, ?_⟩
  have hneg : ∀ c : A, (-c) ^ p = -(c ^ p) := fun c => by
    rw [neg_pow, neg_one_pow_char A p, neg_one_mul]
  simp only [Pi.neg_apply, hneg, mul_neg, Finset.sum_neg_distrib]

theorem mul_pow_mem_pMonomialSumSet {x : A} (hx : x ∈ pMonomialSumSet p t) (c : A) : x * c ^ p ∈ pMonomialSumSet p t := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨fun I => a I * c, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

theorem pMonomial_zero : pMonomial p t 0 = 1 := by simp [pMonomial]

theorem pow_char_mem_pMonomialSumSet (c : A) : c ^ p ∈ pMonomialSumSet p t := by
  refine ⟨fun I => if I = 0 then c else 0, ?_⟩
  rw [Finset.sum_eq_single (0 : ι → Fin p)]
  · simp [pMonomial_zero]
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem one_mem_pMonomialSumSet : (1 : A) ∈ pMonomialSumSet p t := by simpa using pow_char_mem_pMonomialSumSet t (1 : A)

theorem family_mul_mem_pMonomialSumSet (i : ι) {x : A} (hx : x ∈ pMonomialSumSet p t) : t i * x ∈ pMonomialSumSet p t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, rfl⟩ := hx
  have h2 : 2 ≤ p := hp.out.two_le
  let σ : (ι → Fin p) ≃ (ι → Fin p) := Equiv.addRight (Pi.single i (1 : Fin p))
  have hval1 : ((1 : Fin p) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have key : ∀ I : ι → Fin p, t i * pMonomial p t I =
      pMonomial p t (σ I) * (if ((I i : ℕ) + 1 = p) then t i else 1) ^ p := by
    intro I
    have hσ : ∀ j, j ≠ i → σ I j = I j := fun j hj => by
      simp [σ, hj]
    have hσi : ((σ I i : Fin p) : ℕ) = if (I i : ℕ) + 1 = p then 0 else (I i : ℕ) + 1 := by
      simp only [σ, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]
      rw [Fin.val_add, hval1]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by have := (I i).isLt; omega)
    unfold pMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => t j ^ ((σ I j : Fin p) : ℕ)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, t j ^ ((σ I j : Fin p) : ℕ) =
        ∏ j ∈ Finset.univ.erase i, t j ^ ((I j : Fin p) : ℕ) :=
      Finset.prod_congr rfl fun j hj => by rw [hσ j (Finset.ne_of_mem_erase hj)]
    rw [hrest, hσi]
    split_ifs with h
    · rw [pow_zero, one_mul, show t i * (t i ^ ((I i : Fin p) : ℕ) * ∏ x ∈ Finset.univ.erase i, t x ^ ((I x : Fin p) : ℕ))
          = (∏ x ∈ Finset.univ.erase i, t x ^ ((I x : Fin p) : ℕ)) * t i ^ ((I i : ℕ) + 1) by ring, h]
    · rw [one_pow, mul_one, pow_succ]; ring
  refine ⟨fun J => (if (((σ.symm J) i : ℕ) + 1 = p) then t i else 1) * a (σ.symm J), ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ (fun I => ?_)
  simp only [Equiv.symm_apply_apply]
  rw [← mul_assoc, key, mul_pow]; ring

theorem family_pow_mul_mem_pMonomialSumSet (i : ι) (n : ℕ) {x : A} (hx : x ∈ pMonomialSumSet p t) : t i ^ n * x ∈ pMonomialSumSet p t := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_assoc]; exact family_mul_mem_pMonomialSumSet t i ih

theorem pMonomial_mul_mem_pMonomialSumSet (I : ι → Fin p) {x : A} (hx : x ∈ pMonomialSumSet p t) : pMonomial p t I * x ∈ pMonomialSumSet p t := by
  unfold pMonomial
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using hx
  | insert j s hj ih => rw [Finset.prod_insert hj, mul_assoc]; exact family_pow_mul_mem_pMonomialSumSet t j _ ih

theorem sum_mem_pMonomialSumSet {κ : Type*} (s : Finset κ) (f : κ → A) (h : ∀ k ∈ s, f k ∈ pMonomialSumSet p t) :
    ∑ k ∈ s, f k ∈ pMonomialSumSet p t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_pMonomialSumSet t
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_mem_pMonomialSumSet t (h j (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem mul_mem_pMonomialSumSet {x y : A} (hx : x ∈ pMonomialSumSet p t) (hy : y ∈ pMonomialSumSet p t) : x * y ∈ pMonomialSumSet p t := by
  obtain ⟨b, rfl⟩ := hy
  rw [Finset.mul_sum]
  refine sum_mem_pMonomialSumSet t _ _ fun I _ => ?_
  rw [← mul_assoc, mul_comm x]
  exact mul_pow_mem_pMonomialSumSet t (pMonomial_mul_mem_pMonomialSumSet t I hx) _

theorem mem_pMonomialSumSet (i : ι) : t i ∈ pMonomialSumSet p t := by simpa using family_mul_mem_pMonomialSumSet t i (one_mem_pMonomialSumSet t)

theorem subring_closure_subset_pMonomialSumSet :
    (Subring.closure (Set.range (fun x : A => x ^ p) ∪ Set.range t) : Set A) ⊆ pMonomialSumSet p t := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact pow_char_mem_pMonomialSumSet t c
    · exact mem_pMonomialSumSet t i
  | zero => exact zero_mem_pMonomialSumSet t
  | one => exact one_mem_pMonomialSumSet t
  | add x y _ _ hx hy => exact add_mem_pMonomialSumSet t hx hy
  | neg x _ hx => exact neg_mem_pMonomialSumSet t hx
  | mul x y _ _ hx hy => exact mul_mem_pMonomialSumSet t hx hy

theorem pMonomial_mem_subring (S : Subring A) (ht : ∀ i, t i ∈ S) (I : ι → Fin p) : pMonomial p t I ∈ S :=
  Subring.prod_mem _ fun i _ => Subring.pow_mem _ (ht i) _

theorem mem_subring_of_mem_pMonomialSumSet (S : Subring A) (ht : ∀ i, t i ∈ S) (hS : ∀ c : A, c ^ p ∈ S) {x : A}
    (hx : x ∈ pMonomialSumSet p t) : x ∈ S := by
  obtain ⟨a, rfl⟩ := hx
  exact Subring.sum_mem _ fun I _ => Subring.mul_mem _ (pMonomial_mem_subring t S ht I) (hS _)

end

section
variable {p : ℕ} {R : Type*} [CommRing R]

def consFamily {ι : Type} (x : R) (t : ι → R) : Option ι → R := fun o => Option.elim o x t

def consExponent {ι : Type} (k : Fin p) (J : ι → Fin p) : Option ι → Fin p := fun o => Option.elim o k J

theorem sum_pMonomial_consFamily {ι : Type} [Fintype ι] [DecidableEq ι] (x : R) (t : ι → R)
    (a : (Option ι → Fin p) → R) :
    ∑ I, pMonomial p (consFamily x t) I * a I ^ p =
      ∑ k : Fin p, x ^ (k : ℕ) * ∑ J, pMonomial p t J * a (consExponent k J) ^ p := by
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv Equiv.piOptionEquivProd _ _ (fun I => ?_)
  have hI : I = consExponent (I none) (fun i => I (some i)) := by
    funext o; cases o <;> rfl
  simp only [Equiv.piOptionEquivProd_apply]
  conv_lhs => rw [hI]
  simp only [pMonomial, Fintype.prod_option, consFamily, consExponent, Option.elim]
  ring

theorem sum_pMonomial_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (t : ι' → R) (a : (ι → Fin p) → R) :
    ∑ I, pMonomial p (t ∘ e) I * a I ^ p = ∑ J, pMonomial p t J * a (fun i => J (e i)) ^ p := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun I => ?_)
  have h1 : pMonomial p (t ∘ e) I = pMonomial p t (e.arrowCongr (Equiv.refl _) I) := by
    unfold pMonomial
    rw [← e.prod_comp]
    simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 3
  funext i
  simp [Equiv.arrowCongr_apply]

theorem isPIndependent_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    {t : ι' → R} (ht : IsPIndependent p t) : IsPIndependent p (t ∘ e) := by
  intro a ha I
  rw [sum_pMonomial_comp_equiv] at ha
  have := ht _ ha (fun j => I (e.symm j))
  simpa using this

end

section
variable {p : ℕ} {κ : Type*} [Field κ] [hp : Fact p.Prime] [CharP κ p]

theorem pow_mem_pMonomialSumSet_of_mem {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) {x : κ} (hx : x ∈ pMonomialSumSet p t) (n : ℕ) :
    x ^ n ∈ pMonomialSumSet p t := by
  induction n with
  | zero => simpa using one_mem_pMonomialSumSet t
  | succ n ih => rw [pow_succ]; exact mul_mem_pMonomialSumSet t ih hx

theorem subfield_closure_subset_pMonomialSumSet {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) :
    (Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t) : Set κ) ⊆ pMonomialSumSet p t := by
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact pow_char_mem_pMonomialSumSet t c
    · exact mem_pMonomialSumSet t i
  | one => exact one_mem_pMonomialSumSet t
  | add x y _ _ hx hy => exact add_mem_pMonomialSumSet t hx hy
  | neg x _ hx => exact neg_mem_pMonomialSumSet t hx
  | mul x y _ _ hx hy => exact mul_mem_pMonomialSumSet t hx hy
  | inv x _ hx =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem_pMonomialSumSet t
    have e : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      have hpx : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [inv_pow, hpx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]; exact mul_pow_mem_pMonomialSumSet t (pow_mem_pMonomialSumSet_of_mem t hx _) _

theorem mem_subfield_closure_of_mem_pMonomialSumSet {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) {x : κ} (hx : x ∈ pMonomialSumSet p t) :
    x ∈ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t) :=
  mem_subring_of_mem_pMonomialSumSet t (Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t)).toSubring
    (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)) hx

theorem eq_zero_of_sum_pow_mul_eq_zero_of_not_mem (L : Subfield κ) (w : κ) (hw : w ∉ L) (hwp : w ^ p ∈ L) (A : Fin p → κ) (hA : ∀ k, A k ∈ L)
    (h : ∑ k : Fin p, w ^ (k : ℕ) * A k = 0) : ∀ k, A k = 0 := by
  classical
  open Polynomial in
  have hirr : Irreducible (X ^ p - C (⟨w ^ p, hwp⟩ : L)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out (fun b hb => hw ?_)
    have hb' : ((b : κ)) ^ p = w ^ p := by
      have := congrArg Subtype.val hb; simpa using this
    have : (b : κ) = w := frobenius_inj κ p hb'
    rw [← this]; exact b.2
  open Polynomial in
  have hmin : X ^ p - C (⟨w ^ p, hwp⟩ : L) = minpoly L w := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp.out.ne_zero)
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.2 rfl
  open Polynomial in
  let f : L[X] := ∑ k : Fin p, monomial (k : ℕ) (⟨A k, hA k⟩ : L)
  open Polynomial in
  have hf : aeval w f = 0 := by
    simp only [f, map_sum, aeval_monomial]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]; rfl
  open Polynomial in
  have hcoeff : ∀ k : Fin p, f.coeff k = ⟨A k, hA k⟩ := by
    intro k
    simp only [f, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; rw [if_neg (fun e => hj (Fin.ext e))]
    · simp
  open Polynomial in
  have hf0 : f = 0 := by
    by_contra hne
    have hdvd := minpoly.dvd L w hf
    rw [← hmin] at hdvd
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_X_pow_sub_C] at hle
    have hlt : f.natDegree < p := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hne]
      refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).2 fun k _ => ?_
      exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
    omega
  intro k
  have := hcoeff k
  rw [hf0, Polynomial.coeff_zero] at this
  exact (congrArg Subtype.val this).symm

theorem isPIndependent_consFamily {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) (ht : IsPIndependent p t) (w : κ)
    (hw : w ∉ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t)) : IsPIndependent p (consFamily w t) := by
  intro a ha
  rw [sum_pMonomial_consFamily] at ha
  have hA := eq_zero_of_sum_pow_mul_eq_zero_of_not_mem _ w hw (Subfield.subset_closure (Or.inl ⟨w, rfl⟩)) _
    (fun k => mem_subfield_closure_of_mem_pMonomialSumSet t ⟨fun J => a (consExponent k J), rfl⟩) ha
  intro I
  have hI : I = consExponent (I none) (fun i => I (some i)) := by
    funext o; cases o <;> rfl
  rw [hI]
  exact ht _ (hA (I none)) _

def optionEquivInsert {ι : Type} [DecidableEq ι] (s : Finset ι) (j : ι) (hj : j ∉ s) :
    Option s ≃ (insert j s : Finset ι) where
  toFun o := Option.elim o ⟨j, Finset.mem_insert_self _ _⟩ (fun x => ⟨x, Finset.mem_insert_of_mem x.2⟩)
  invFun y := if h : (y : ι) = j then none else some ⟨y, (Finset.mem_insert.1 y.2).resolve_left h⟩
  left_inv o := by
    cases o with
    | none => simp
    | some x =>
      have : (x : ι) ≠ j := fun h => hj (h ▸ x.2)
      simp [this]
  right_inv y := by
    by_cases h : (y : ι) = j
    · simp only [h, dite_true, Option.elim]; exact Subtype.ext h.symm
    · simp [h]

theorem isPIndependent_empty {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → κ) :
    IsPIndependent p (fun i : (∅ : Finset ι) => z i) := by
  intro a ha I
  have hsub : ∀ J : (∅ : Finset ι) → Fin p, J = I := fun J => funext fun i => (Finset.notMem_empty (i : ι) i.2).elim
  rw [Finset.sum_eq_single I (fun J _ hJ => absurd (hsub J) hJ) (fun h => absurd (Finset.mem_univ _) h)] at ha
  have h1 : pMonomial p (fun i : (∅ : Finset ι) => z i) I = 1 := by
    unfold pMonomial; exact Finset.prod_of_isEmpty _
  rw [h1, one_mul] at ha
  exact pow_eq_zero_iff hp.out.ne_zero |>.1 ha

theorem exists_isPIndependent_subset_mem_closure {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → κ) (T : Finset ι) :
    ∃ s ⊆ T, IsPIndependent p (fun i : s => z i) ∧
      ∀ j ∈ T, z j ∈ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, isPIndependent_empty z, fun j hj => absurd hj (by simp)⟩
  | insert j T hjT ih =>
    obtain ⟨s, hsT, hind, hcl⟩ := ih
    by_cases hz : z j ∈ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i))
    · refine ⟨s, hsT.trans (Finset.subset_insert _ _), hind, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.1 hj' with rfl | h
      · exact hz
      · exact hcl j' h
    · have hjs : j ∉ s := fun h => hjT (hsT h)
      let e := optionEquivInsert s j hjs
      have hcomp : (fun i : (insert j s : Finset ι) => z i) ∘ e = consFamily (z j) (fun i : s => z i) := by
        funext o; cases o <;> rfl
      have hind' : IsPIndependent p ((fun i : (insert j s : Finset ι) => z i) ∘ e) := by
        rw [hcomp]; exact isPIndependent_consFamily _ hind _ hz
      have hind'' := isPIndependent_comp_equiv e.symm hind'
      have hmono : Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i)) ≤
          Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : (insert j s : Finset ι) => z i)) := by
        refine Subfield.closure_mono (Set.union_subset_union_right _ ?_)
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i, Finset.mem_insert_of_mem i.2⟩, rfl⟩
      refine ⟨insert j s, Finset.insert_subset_insert _ hsT, ?_, fun j' hj' => ?_⟩
      · have : ((fun i : (insert j s : Finset ι) => z i) ∘ e) ∘ e.symm = fun i : (insert j s : Finset ι) => z i := by
          funext i; simp
        rw [← this]; exact hind''
      · rcases Finset.mem_insert.1 hj' with rfl | h
        · exact Subfield.subset_closure (Or.inr ⟨⟨j', Finset.mem_insert_self _ _⟩, rfl⟩)
        · exact hmono (hcl j' h)

theorem exists_isPIndependent_subfamily_spanning {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → κ)
    (hgen : ∀ x : κ, ∃ a : (ι → Fin p) → κ, x = ∑ I, pMonomial p z I * a I ^ p) :
    ∃ s : Finset ι, IsPIndependent p (fun i : s => z i) ∧
      ∀ x : κ, ∃ a : (s → Fin p) → κ, x = ∑ I, pMonomial p (fun i : s => z i) I * a I ^ p := by
  obtain ⟨s, -, hind, hcl⟩ := exists_isPIndependent_subset_mem_closure (p := p) z Finset.univ
  refine ⟨s, hind, fun x => ?_⟩
  have hle : Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range z) ≤
      Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i)) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    · exact hcl i (Finset.mem_univ _)
  exact subfield_closure_subset_pMonomialSumSet _ (hle (mem_subfield_closure_of_mem_pMonomialSumSet z (hgen x)))

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

end PIndependentFamily

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing

theorem maximalIdeal_eq_bot_of_isPIndependent_residue {C : Type*} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    (p : ℕ) [hp : Fact p.Prime] [CharP C p] (d : ℕ) (W : Fin d → C)
    (hgen : ∀ f : C, ∃ c : (Fin d → Fin p) → C,
      f = ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p)
    (hind : ∀ c : (Fin d → Fin p) → ResidueField C,
      ∑ β, (∏ i, residue C (W i) ^ (β i : ℕ)) * c β ^ p = 0 → ∀ β, c β = 0) :
    maximalIdeal C = ⊥ := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hle : maximalIdeal C ≤ maximalIdeal C • maximalIdeal C := by
    intro f hf
    obtain ⟨c, hc⟩ := hgen f
    have h0 : ∑ β, (∏ i, residue C (W i) ^ (β i : ℕ)) * residue C (c β) ^ p = 0 := by
      have := (residue_eq_zero_iff f).2 hf
      rw [hc] at this
      simpa [map_sum, map_mul, map_prod, map_pow] using this
    have hcm : ∀ β, c β ∈ maximalIdeal C := fun β =>
      (residue_eq_zero_iff _).1 (hind (fun β => residue C (c β)) h0 β)
    rw [hc, smul_eq_mul]
    refine Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ ?_
    have : c β ^ p = c β * (c β * c β ^ (p - 2)) := by
      rw [← pow_succ', ← pow_succ']; congr 1; omega
    rw [this]
    exact Ideal.mul_mem_mul (hcm β) (Ideal.mul_mem_right _ _ (hcm β))
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian _) hle (maximalIdeal_le_jacobson ⊥)

variable {p : ℕ} [hp : Fact p.Prime]

theorem charP_quotient {R : Type*} [CommRing R] [CharP R p] (J : Ideal R) (hJ : J ≠ ⊤) : CharP (R ⧸ J) p := by
  refine CharP.quotient' p J (fun x hx => ?_)
  by_contra h
  have hpx : ¬ (p ∣ x) := fun hd => h ((CharP.cast_eq_zero_iff R p x).2 hd)
  have hz : (x : ZMod p) ≠ 0 := fun h0 => hpx ((ZMod.natCast_eq_zero_iff x p).1 h0)
  have hu : IsUnit (x : R) := by
    have := (isUnit_iff_ne_zero.2 hz).map (ZMod.castHom (dvd_refl p) R)
    simpa using this
  exact hJ (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem map_pMonomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (I : ι → Fin p) : f (pMonomial p t I) = pMonomial p (fun i => f (t i)) I := by
  simp [pMonomial, map_prod, map_pow]

theorem map_sum_pMonomial_mul_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (a : (ι → Fin p) → R) :
    f (∑ I, pMonomial p t I * a I ^ p) = ∑ I, pMonomial p (fun i => f (t i)) I * f (a I) ^ p := by
  simp only [map_sum, map_mul, map_pow, map_pMonomial]

theorem exists_subset_pMonomial_basis_mod_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R p]
    {ι : Type} [Fintype ι] [DecidableEq ι] (I : Ideal R) (hI : I ≤ maximalIdeal R) (z : ι → R)
    (hgen : ∀ f : R, ∃ a : (ι → Fin p) → R, f - ∑ J, pMonomial p z J * a J ^ p ∈ I) :
    ∃ (s : Finset ι) (b : ι → (s → Fin p) → R),
      (∀ f : R, ∃ a : (s → Fin p) → R, f - ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R) ∧
      (∀ a : (s → Fin p) → R, ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R →
        ∀ J, a J ∈ maximalIdeal R) ∧
      (∀ j, z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p ∈ maximalIdeal R) ∧
      maximalIdeal R ≤ I ⊔ Ideal.span (Set.range fun j : {j // j ∉ s} =>
        z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p) := by
  classical
  have : CharP (ResidueField R) p := charP_quotient (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hgenκ : ∀ x : ResidueField R, ∃ a : (ι → Fin p) → ResidueField R,
      x = ∑ J, pMonomial p (fun i => residue R (z i)) J * a J ^ p := by
    intro x
    obtain ⟨f, rfl⟩ := residue_surjective x
    obtain ⟨a, ha⟩ := hgen f
    refine ⟨fun J => residue R (a J), ?_⟩
    rw [← map_sum_pMonomial_mul_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hI ha
  obtain ⟨s, hind, hgs⟩ := exists_isPIndependent_subfamily_spanning (p := p) (fun i => residue R (z i)) hgenκ
  have resgen : ∀ f : R, ∃ a : (s → Fin p) → R,
      f - ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R := by
    intro f
    obtain ⟨a, ha⟩ := hgs (residue R f)
    refine ⟨fun J => (residue_surjective (a J)).choose, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_sum_pMonomial_mul_pow, sub_eq_zero, ha]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [(residue_surjective (a J)).choose_spec]
  have resind : ∀ a : (s → Fin p) → R, ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R →
      ∀ J, a J ∈ maximalIdeal R := by
    intro a ha J
    rw [← residue_eq_zero_iff] at ha ⊢
    rw [map_sum_pMonomial_mul_pow] at ha
    exact hind (fun J => residue R (a J)) ha J
  let b : ι → (s → Fin p) → R := fun j => (resgen (z j)).choose
  have hb : ∀ j, z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p ∈ maximalIdeal R :=
    fun j => (resgen (z j)).choose_spec
  refine ⟨s, b, resgen, resind, hb, ?_⟩
  set Y : Set R := Set.range fun j : {j // j ∉ s} => z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p
  set JJ : Ideal R := I ⊔ Ideal.span Y with hJJ
  have hJm : JJ ≤ maximalIdeal R := sup_le hI (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hb j))
  have hJtop : JJ ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJm))
  have : Nontrivial (R ⧸ JJ) := Ideal.Quotient.nontrivial_iff.2 hJtop
  have : IsLocalRing (R ⧸ JJ) := IsLocalRing.of_surjective' (Ideal.Quotient.mk JJ) Ideal.Quotient.mk_surjective
  have : CharP (R ⧸ JJ) p := charP_quotient JJ hJtop
  have mC : ∀ x : R, Ideal.Quotient.mk JJ x ∈ maximalIdeal (R ⧸ JJ) ↔ x ∈ maximalIdeal R := by
    intro x
    constructor
    · intro h
      by_contra hx
      have hu : IsUnit x := by
        by_contra h'; exact hx ((mem_maximalIdeal x).2 h')
      exact (mem_maximalIdeal _).1 h (hu.map _)
    · intro hx
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ JJ)ˣ).1
      have h1 : Ideal.Quotient.mk JJ (x * y) = 1 := by
        rw [map_mul, ← hu, hy]; exact u.mul_inv
      have h2 : x * y - 1 ∈ JJ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
      have h3 : (1 : R) ∈ maximalIdeal R := by
        have := (maximalIdeal R).sub_mem ((maximalIdeal R).mul_mem_right y hx) (hJm h2)
        simpa using this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  let d := Fintype.card s
  let eq : s ≃ Fin d := Fintype.equivFin s
  let WR : Fin d → R := fun k => z (eq.symm k)
  let W : Fin d → R ⧸ JJ := fun k => Ideal.Quotient.mk JJ (WR k)
  have hWR : (fun i : s => z i) ∘ eq.symm = WR := rfl
  let S : Subring (R ⧸ JJ) := Subring.closure (Set.range (fun x : R ⧸ JJ => x ^ p) ∪ Set.range W)
  have hzS : ∀ j, Ideal.Quotient.mk JJ (z j) ∈ S := by
    intro j
    by_cases hj : j ∈ s
    · refine Subring.subset_closure (Or.inr ⟨eq ⟨j, hj⟩, ?_⟩)
      simp [W, WR]
    · have hmem : z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p ∈ JJ :=
        Ideal.mem_sup_right (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have e1 : Ideal.Quotient.mk JJ (z j) =
          Ideal.Quotient.mk JJ (∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
      rw [e1, map_sum_pMonomial_mul_pow]
      refine mem_subring_of_mem_pMonomialSumSet _ S (fun i => Subring.subset_closure (Or.inr ⟨eq i, ?_⟩))
        (fun c => Subring.subset_closure (Or.inl ⟨c, rfl⟩)) ⟨_, rfl⟩
      simp [W, WR]
  have hgenC : ∀ f : R ⧸ JJ, ∃ c : (Fin d → Fin p) → R ⧸ JJ,
      f = ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p := by
    intro f
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨a, ha⟩ := hgen g
    have e1 : Ideal.Quotient.mk JJ g = Ideal.Quotient.mk JJ (∑ J, pMonomial p z J * a J ^ p) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_sup_left ha
    have hS : Ideal.Quotient.mk JJ g ∈ S := by
      rw [e1, map_sum_pMonomial_mul_pow]
      exact mem_subring_of_mem_pMonomialSumSet _ S hzS (fun c => Subring.subset_closure (Or.inl ⟨c, rfl⟩)) ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := subring_closure_subset_pMonomialSumSet W hS
    exact ⟨c, hc⟩
  have hindC : ∀ c : (Fin d → Fin p) → ResidueField (R ⧸ JJ),
      ∑ β, (∏ i, residue (R ⧸ JJ) (W i) ^ (β i : ℕ)) * c β ^ p = 0 → ∀ β, c β = 0 := by
    intro c hc β
    let r : (Fin d → Fin p) → R := fun β =>
      (Ideal.Quotient.mk_surjective (residue_surjective (c β)).choose).choose
    have hr : ∀ β, residue (R ⧸ JJ) (Ideal.Quotient.mk JJ (r β)) = c β := fun β => by
      simp only [r]
      rw [(Ideal.Quotient.mk_surjective (residue_surjective (c β)).choose).choose_spec,
        (residue_surjective (c β)).choose_spec]
    have h0 : residue (R ⧸ JJ) (Ideal.Quotient.mk JJ (∑ β, pMonomial p WR β * r β ^ p)) = 0 := by
      rw [map_sum_pMonomial_mul_pow, map_sum_pMonomial_mul_pow]
      simp only [hr]
      exact hc
    rw [residue_eq_zero_iff, mC, ← hWR, sum_pMonomial_comp_equiv] at h0
    have h1 := resind _ h0 (fun i => β (eq i))
    simp only [Equiv.apply_symm_apply] at h1
    rw [← hr β, residue_eq_zero_iff, mC]
    exact h1
  have hbot := maximalIdeal_eq_bot_of_isPIndependent_residue (C := R ⧸ JJ) p d W hgenC hindC
  intro x hx
  rw [← mC, hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact hx

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
