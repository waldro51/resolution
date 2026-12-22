module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

section PowCombination

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

section
variable {R : Type u} [CommRing R] {p : ℕ}

def monomialProd {s : ℕ} (z : Fin s → R) (I : Fin s → Fin p) : R := ∏ i, z i ^ (I i : ℕ)

def IsPowCombination (p : ℕ) {s : ℕ} (z : Fin s → R) (A : Set R) (y : R) : Prop :=
  ∃ c : (Fin s → Fin p) → R, (∀ I, c I ∈ A) ∧ y = ∑ I, monomialProd z I * c I ^ p

variable [hp : Fact p.Prime] [CharP R p]

lemma isPowCombination_zero {s : ℕ} (z : Fin s → R) (A : Subring R) : IsPowCombination p z A 0 :=
  ⟨fun _ => 0, fun _ => A.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

lemma isPowCombination_add {s : ℕ} {z : Fin s → R} {A : Subring R} {y y' : R} (h : IsPowCombination p z A y)
    (h' : IsPowCombination p z A y') : IsPowCombination p z A (y + y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨fun I => c I + c' I, fun I => A.add_mem (hc I) (hc' I), ?_⟩
  simp only [add_pow_char, mul_add, Finset.sum_add_distrib]

lemma isPowCombination_sum {s : ℕ} {z : Fin s → R} {A : Subring R} {ι : Type*} (t : Finset ι) (f : ι → R)
    (h : ∀ i ∈ t, IsPowCombination p z A (f i)) : IsPowCombination p z A (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isPowCombination_zero (p := p) z A
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isPowCombination_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isPowCombination_mul_pow {s : ℕ} {z : Fin s → R} {A : Subring R} {y b : R} (h : IsPowCombination p z A y)
    (hb : b ∈ A) : IsPowCombination p z A (y * b ^ p) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun I => c I * b, fun I => A.mul_mem (hc I) hb, ?_⟩
  simp only [Finset.sum_mul, mul_pow, mul_assoc]

lemma isPowCombination_monomialProd_mul_pow {s : ℕ} (z : Fin s → R) {A : Subring R} (I : Fin s → Fin p) {b : R}
    (hb : b ∈ A) : IsPowCombination p z A (monomialProd z I * b ^ p) := by
  classical
  refine ⟨fun J => if J = I then b else 0, fun J => by dsimp only; split_ifs <;> simp [hb, A.zero_mem], ?_⟩
  simp [ite_pow, zero_pow hp.out.ne_zero]

lemma isPowCombination_neg {s : ℕ} {z : Fin s → R} {A : Subring R} {y : R} (h : IsPowCombination p z A y) :
    IsPowCombination p z A (-y) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun I => -c I, fun I => A.neg_mem (hc I), ?_⟩
  have h1 : ∀ x : R, (-x) ^ p = -(x ^ p) := fun x => by
    rw [neg_pow, neg_one_pow_char R p]; ring
  simp only [h1, mul_neg, Finset.sum_neg_distrib]

lemma monomialProd_zero {s : ℕ} (z : Fin s → R) : monomialProd z (0 : Fin s → Fin p) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp [monomialProd]

lemma monomialProd_mul {s : ℕ} (z : Fin s → R) (I J : Fin s → Fin p) :
    monomialProd z I * monomialProd z J = monomialProd z (fun i => (⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
      (∏ i, z i ^ (((I i : ℕ) + J i) / p)) ^ p := by
  unfold monomialProd
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ p, Nat.mod_add_div]

lemma isPowCombination_mul {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) {y y' : R}
    (h : IsPowCombination p z A y) (h' : IsPowCombination p z A y') : IsPowCombination p z A (y * y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  rw [Finset.sum_mul_sum]
  refine isPowCombination_sum _ _ fun I _ => isPowCombination_sum _ _ fun J _ => ?_
  have e : monomialProd z I * c I ^ p * (monomialProd z J * c' J ^ p) = monomialProd z I * monomialProd z J * (c I * c' J) ^ p := by ring
  rw [e, monomialProd_mul, mul_assoc, ← mul_pow]
  exact isPowCombination_monomialProd_mul_pow z _ (A.mul_mem (A.prod_mem fun i _ => A.pow_mem (hz i) _)
    (A.mul_mem (hc I) (hc' J)))

lemma isPowCombination_one {s : ℕ} (z : Fin s → R) (A : Subring R) : IsPowCombination p z A 1 := by
  have := isPowCombination_monomialProd_mul_pow (p := p) z (A := A) 0 A.one_mem
  rwa [monomialProd_zero, one_pow, mul_one] at this

def powCombinationSubring (p : ℕ) [Fact p.Prime] [CharP R p] {s : ℕ} (z : Fin s → R) (A : Subring R)
    (hz : ∀ i, z i ∈ A) : Subring R where
  carrier := {y | IsPowCombination p z A y}
  mul_mem' := isPowCombination_mul hz
  one_mem' := isPowCombination_one z A
  add_mem' := isPowCombination_add
  zero_mem' := isPowCombination_zero z A
  neg_mem' := isPowCombination_neg

lemma pow_mem_powCombinationSubring {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) {b : R}
    (hb : b ∈ A) : b ^ p ∈ powCombinationSubring p z A hz := by
  have := isPowCombination_monomialProd_mul_pow (p := p) z (A := A) 0 hb
  rwa [monomialProd_zero, one_mul] at this

lemma apply_mem_powCombinationSubring {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) (i : Fin s) :
    z i ∈ powCombinationSubring p z A hz := by
  classical
  have h := isPowCombination_monomialProd_mul_pow (p := p) z (A := A) (Function.update 0 i ⟨1, hp.out.one_lt⟩) A.one_mem
  have e : monomialProd z (Function.update (0 : Fin s → Fin p) i ⟨1, hp.out.one_lt⟩) = z i := by
    unfold monomialProd
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb; simp [Function.update_of_ne hb]
    · simp
  rwa [e, one_pow, mul_one] at h

lemma mem_of_isPowCombination {s : ℕ} {z : Fin s → R} {A : Subring R} (hz : ∀ i, z i ∈ A) {y : R}
    (h : IsPowCombination p z A y) : y ∈ A := by
  obtain ⟨c, hc, rfl⟩ := h
  exact A.sum_mem fun I _ => A.mul_mem (A.prod_mem fun i _ => A.pow_mem (hz i) _)
    (A.pow_mem (hc I) _)

lemma isPowCombination_of_forall_mem_powCombinationSubring {s t : ℕ} {z : Fin s → R} {w : Fin t → R} {A : Subring R} (hz : ∀ i, z i ∈ A)
    (hw : ∀ i, w i ∈ powCombinationSubring p z A hz) {y : R} (h : IsPowCombination p w A y) : IsPowCombination p z A y := by
  obtain ⟨c, hc, rfl⟩ := h
  exact (powCombinationSubring p z A hz).sum_mem fun I _ => (powCombinationSubring p z A hz).mul_mem
    ((powCombinationSubring p z A hz).prod_mem fun i _ => (powCombinationSubring p z A hz).pow_mem (hw i) _)
    (pow_mem_powCombinationSubring hz (hc I))

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end PowCombination

section MulMemOfPowMem

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {R : Type u} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma exists_ne_zero_mul_mem_of_pow_mem (M : Subring R) (g : R) (hgp : g ^ p ∈ M) (b : Fin p → R) (hb : ∀ j, b j ∈ M)
    (hne : ∃ j, b j ≠ 0) (hrel : ∑ j, b j * g ^ (j : ℕ) = 0) :
    ∃ e ∈ M, e ≠ 0 ∧ e * g ∈ M := by
  classical
  let K := FractionRing R
  let φ := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have : CharP K p := charP_of_injective_algebraMap hφ p
  let S : Subring K := M.map φ
  let L : Subfield K := Subfield.closure (S : Set K)
  have hal : ∀ y : L, algebraMap L K y = y := fun _ => rfl
  have memL : ∀ y ∈ M, φ y ∈ L := fun y hy => Subfield.subset_closure (Subring.mem_map.2 ⟨y, hy, rfl⟩)
  let x := φ g
  let bb : Fin p → L := fun j => ⟨φ (b j), memL _ (hb j)⟩
  let P : L[X] := ∑ j : Fin p, C (bb j) * X ^ (j : ℕ)
  have hPdeg : P.degree < p := degree_sum_fin_lt bb
  obtain ⟨j0, hj0⟩ := hne
  have hPc : P.coeff j0 = bb j0 := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; rw [if_neg]; exact fun h => hj (Fin.ext h.symm)
    · simp
  have hP0 : P ≠ 0 := by
    intro h
    have := hPc; rw [h, coeff_zero] at this
    apply hj0; apply hφ
    have := congrArg Subtype.val this
    simpa [bb] using this.symm
  have hPx : aeval x P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    have : ∑ j : Fin p, φ (b j) * x ^ (j : ℕ) = φ (∑ j, b j * g ^ (j : ℕ)) := by
      simp [x, map_sum, map_mul, map_pow]
    simpa [bb, hal] using (this.trans (by rw [hrel, map_zero]))
  let xp : L := ⟨φ (g ^ p), memL _ hgp⟩
  have hint : IsIntegral L x := by
    refine ⟨X ^ p - C xp, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
    simp [xp, x, eval₂_sub, map_pow, hal]
  have hdvd1 : minpoly L x ∣ P := minpoly.dvd L x hPx
  have hdeg1 : (minpoly L x).natDegree < p := by
    have := natDegree_le_of_dvd hdvd1 hP0
    have h2 : P.natDegree < p := by
      rcases Nat.eq_zero_or_pos P.natDegree with h | h
      · rw [h]; exact hp.out.pos
      · exact (natDegree_lt_iff_degree_lt hP0).2 hPdeg
    omega
  have hdvd2 : minpoly L x ∣ X ^ p - C xp :=
    minpoly.dvd L x (by simp [xp, x, map_pow, hal])
  have hdvd3 : (minpoly L x).map (algebraMap L K) ∣ (X - C x) ^ p := by
    have := Polynomial.map_dvd (algebraMap L K) hdvd2
    convert this using 1
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← C_pow]
    simp [xp, x, map_pow, hal]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_X_sub_C x) p).1 hdvd3
  have heq : (minpoly L x).map (algebraMap L K) = (X - C x) ^ i :=
    eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C x).pow i) hi
  have hni : (minpoly L x).natDegree = i := by
    have := congrArg natDegree heq
    rwa [natDegree_map, (monic_X_sub_C x).natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hipos : 0 < i := hni ▸ minpoly.natDegree_pos hint
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hc := congrArg (fun q => AddMonoidAlgebra.coeff q k) heq
  simp only [coeff_map] at hc
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.choose_succ_self_right,
    show k + 1 - k = 1 by omega, pow_one] at hc
  have hk : ((k + 1 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hxL : x ∈ L := by
    have h1 : -x * ((k + 1 : ℕ) : K) ∈ L := hc ▸ ((minpoly L x).coeff k).2
    have h2 : x = -(-x * ((k + 1 : ℕ) : K)) * ((k + 1 : ℕ) : K)⁻¹ := by
      rw [neg_mul_eq_neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hk, mul_one]
    rw [h2]
    exact L.mul_mem (L.neg_mem h1) (L.inv_mem (natCast_mem L _))
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hxL
  obtain ⟨y1, hy1, y2, hy2, hxy⟩ := hxL
  obtain ⟨m, hm, rfl⟩ := Subring.mem_map.1 hy1
  obtain ⟨e, he, rfl⟩ := Subring.mem_map.1 hy2
  by_cases he0 : e = 0
  · subst he0
    have : g = 0 := by apply hφ; rw [← show x = φ g from rfl, ← hxy]; simp
    exact ⟨1, M.one_mem, one_ne_zero, by simp [this, M.zero_mem]⟩
  · refine ⟨e, he, he0, ?_⟩
    have hφe : φ e ≠ 0 := fun h => he0 (hφ (h.trans (map_zero φ).symm))
    have : φ (e * g) = φ m := by
      rw [map_mul]; change φ e * x = φ m; rw [← hxy, mul_div_assoc', mul_div_cancel_left₀ _ hφe]
    rw [hφ this]; exact hm

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end MulMemOfPowMem

section PowIndependent

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

section
variable {R : Type u} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

def PowIndependent (p : ℕ) {s : ℕ} (w : Fin s → R) (A : Set R) : Prop :=
  ∀ c : (Fin s → Fin p) → R, (∀ I, c I ∈ A) → ∑ I, monomialProd w I * c I ^ p = 0 → c = 0

lemma powIndependent_of_isEmpty (A : Set R) : PowIndependent p (Fin.elim0 : Fin 0 → R) A := by
  intro c _ h
  have hu : ∀ I : Fin 0 → Fin p, I = default := fun I => Subsingleton.elim _ _
  rw [Fintype.sum_subsingleton _ default] at h
  simp only [monomialProd, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h
  funext I
  rw [hu I]
  exact pow_eq_zero_iff hp.out.ne_zero |>.1 h

lemma monomialProd_cons {s : ℕ} (g : R) (w : Fin s → R) (j : Fin p) (J : Fin s → Fin p) :
    monomialProd (Fin.cons g w : Fin (s + 1) → R) (Fin.cons j J : Fin (s + 1) → Fin p) =
      g ^ (j : ℕ) * monomialProd w J := by
  simp [monomialProd, Fin.prod_univ_succ]

lemma sum_eq_sum_sum_cons {s : ℕ} (f : (Fin (s + 1) → Fin p) → R) :
    ∑ I, f I = ∑ j : Fin p, ∑ J : Fin s → Fin p, f (Fin.cons j J) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin p) _ _ (fun x => rfl)).symm

lemma exists_powIndependent_pow_mul_isPowCombination_list (A : Subring R) : ∀ G : List R, (∀ g ∈ G, g ∈ A) →
    ∃ (s : ℕ) (w : Fin s → R) (hw : ∀ i, w i ∈ A) (d : R), PowIndependent p w A ∧ d ∈ A ∧ d ≠ 0 ∧
      ∀ g ∈ G, IsPowCombination p w A (d ^ p * g)
  | [], _ => ⟨0, Fin.elim0, fun i => i.elim0, 1, powIndependent_of_isEmpty _, A.one_mem, one_ne_zero,
      fun g hg => by simp at hg⟩
  | g :: G, hG => by
    obtain ⟨s, w, hw, d, hind, hd, hd0, hsp⟩ := exists_powIndependent_pow_mul_isPowCombination_list A G fun g' hg' => hG g' (by simp [hg'])
    have hgA : g ∈ A := hG g (by simp)
    let z : Fin (s + 1) → R := Fin.cons g w
    have hz : ∀ i, z i ∈ A := fun i => Fin.cases (by simpa [z] using hgA) (fun i => by simpa [z] using hw i) i
    by_cases hI : PowIndependent p z A
    · refine ⟨s + 1, z, hz, d, hI, hd, hd0, fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact (powCombinationSubring p z A hz).mul_mem (pow_mem_powCombinationSubring hz hd) (by simpa [z] using apply_mem_powCombinationSubring hz 0)
      · refine isPowCombination_of_forall_mem_powCombinationSubring hz (fun i => ?_) (hsp g' hg')
        simpa [z] using apply_mem_powCombinationSubring hz i.succ
    · simp only [PowIndependent, not_forall] at hI
      obtain ⟨c, hcA, hsum, hc0⟩ := hI
      let b : Fin p → R := fun j => ∑ J : Fin s → Fin p, monomialProd w J * c (Fin.cons j J) ^ p
      have hb : ∀ j, b j ∈ powCombinationSubring p w A hw := fun j => ⟨fun J => c (Fin.cons j J), fun J => hcA _, rfl⟩
      have hrel : ∑ j, b j * g ^ (j : ℕ) = 0 := by
        rw [← hsum, sum_eq_sum_sum_cons]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [monomialProd_cons]; ring
      have hne : ∃ j, b j ≠ 0 := by
        by_contra hne
        push Not at hne
        apply hc0
        funext I
        have h1 := hind (fun J => c (Fin.cons (I 0) J)) (fun J => hcA _) (hne (I 0))
        have h2 := congrFun h1 (Fin.tail I)
        simpa [Fin.cons_self_tail] using h2
      obtain ⟨e, he, he0, heg⟩ := exists_ne_zero_mul_mem_of_pow_mem (powCombinationSubring p w A hw) g (pow_mem_powCombinationSubring hw hgA) b hb hne hrel
      have heA : e ∈ A := mem_of_isPowCombination hw he
      refine ⟨s, w, hw, d * e, hind, A.mul_mem hd heA, mul_ne_zero hd0 he0, fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · have : (d * e) ^ p * g' = d ^ p * e ^ (p - 1) * (e * g') := by
          have h3 : e ^ p = e ^ (p - 1) * e := by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
          rw [mul_pow, h3]; ring
        rw [this]
        exact (powCombinationSubring p w A hw).mul_mem ((powCombinationSubring p w A hw).mul_mem (pow_mem_powCombinationSubring hw hd)
          ((powCombinationSubring p w A hw).pow_mem he _)) heg
      · have := isPowCombination_mul_pow (hsp g' hg') heA
        rwa [show d ^ p * g' * e ^ p = (d * e) ^ p * g' by ring] at this

lemma exists_powIndependent_pow_mul_isPowCombination (A : Subring R) {t : ℕ} (v : Fin t → R) (hv : ∀ i, v i ∈ A)
    (hspan : ∀ y ∈ A, IsPowCombination p v A y) :
    ∃ (s : ℕ) (w : Fin s → R) (hw : ∀ i, w i ∈ A) (d : R), PowIndependent p w A ∧ d ∈ A ∧ d ≠ 0 ∧
      ∀ y ∈ A, IsPowCombination p w A (d ^ p * y) := by
  classical
  obtain ⟨s, w, hw, d, hind, hd, hd0, hsp⟩ :=
    exists_powIndependent_pow_mul_isPowCombination_list (p := p) A ((Finset.univ : Finset (Fin t → Fin p)).toList.map (monomialProd v))
      (by
        intro g hg
        obtain ⟨I, -, rfl⟩ := List.mem_map.1 hg
        exact A.prod_mem fun i _ => A.pow_mem (hv i) _)
  refine ⟨s, w, hw, d, hind, hd, hd0, fun y hy => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hspan y hy
  rw [Finset.mul_sum]
  refine isPowCombination_sum _ _ fun I _ => ?_
  rw [← mul_assoc]
  exact isPowCombination_mul_pow (hsp _ (List.mem_map.2 ⟨I, by simp, rfl⟩)) (hc I)

end

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]

lemma isPowCombination_of_mem_adjoin {j n : ℕ} (u : Fin j → κ) (hu : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, monomialProd u I * c I ^ p)
    (x : Fin n → R) :
    ∃ hv : ∀ i, Fin.append (fun i => algebraMap κ R (u i)) x i ∈ (Algebra.adjoin κ (Set.range x)).toSubring,
      ∀ y ∈ (Algebra.adjoin κ (Set.range x)).toSubring,
        IsPowCombination p (Fin.append (fun i => algebraMap κ R (u i)) x) (Algebra.adjoin κ (Set.range x)).toSubring y := by
  set A := (Algebra.adjoin κ (Set.range x)).toSubring with hA
  set v := Fin.append (fun i => algebraMap κ R (u i)) x
  have hv : ∀ i, v i ∈ A := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [v, Fin.append_left]
      exact Subalgebra.algebraMap_mem _ _
    · simp only [v, Fin.append_right]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
  refine ⟨hv, fun y hy => ?_⟩
  show y ∈ powCombinationSubring p v A hv
  rw [hA, Algebra.adjoin_eq_ring_closure] at hy
  refine (Subring.closure_le.2 ?_) hy
  rintro z (⟨r, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨c, hc⟩ := hu r
    have h1 : IsPowCombination p (fun i => algebraMap κ R (u i)) A (algebraMap κ R r) := by
      refine ⟨fun I => algebraMap κ R (c I), fun I => Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [hc]
      simp [monomialProd, map_sum, map_mul, map_prod, map_pow]
    refine isPowCombination_of_forall_mem_powCombinationSubring hv (fun i => ?_) h1
    have := apply_mem_powCombinationSubring hv (Fin.castAdd n i)
    simpa [v] using this
  · have := apply_mem_powCombinationSubring hv (Fin.natAdd j i)
    simpa [v] using this

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end PowIndependent

section PolynomialInvariants

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

noncomputable def invariants (γ : R →ₐ[κ] R[X]) : Subalgebra κ R :=
  AlgHom.equalizer γ (IsScalarTower.toAlgHom κ R R[X])

lemma mem_invariants_iff (γ : R →ₐ[κ] R[X]) {g : R} : g ∈ invariants γ ↔ γ g = C g := by
  simp [invariants, AlgHom.mem_equalizer]

variable (γ : R →ₐ[κ] R[X]) (h0 : ∀ g, (γ g).coeff 0 = g)
  (hit : ∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m))
include h0

lemma mem_invariants_of_natDegree_eq_zero {g : R} (h : (γ g).natDegree = 0) : g ∈ invariants γ := by
  rw [mem_invariants_iff, eq_C_of_natDegree_eq_zero h, h0]

lemma ne_zero_of_natDegree_pos {g : R} (h : 0 < (γ g).natDegree) : γ g ≠ 0 := by
  intro h'
  rw [h'] at h
  simp at h

include hit

lemma leadingCoeff_mem_invariants (g : R) : (γ g).coeff (γ g).natDegree ∈ invariants γ := by
  rw [mem_invariants_iff]
  ext l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [h0, coeff_C_zero]
  · rw [hit, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, coeff_C, if_neg (by omega)]

lemma natDegree_coeff_natDegree_sub (g : R) {l : ℕ} (hl : l ≤ (γ g).natDegree) (hc : (((γ g).natDegree.choose l : ℕ) : R) ≠ 0)
    (hg : γ g ≠ 0) : (γ ((γ g).coeff ((γ g).natDegree - l))).natDegree = l := by
  set n := (γ g).natDegree
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro l' hl'
    have hl'' : l < l' := by exact_mod_cast hl'
    rw [hit, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [hit, show l + (n - l) = n by omega]
    exact mul_ne_zero hc (leadingCoeff_ne_zero.2 hg)

end

lemma choose_prime_pow_mul_prime_pow_modEq {p : ℕ} [hp : Fact p.Prime] (a r : ℕ) : (p ^ a * r).choose (p ^ a) ≡ r [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have hp0 : 0 < p := hp.out.pos
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    have h1 : p ^ (a + 1) * r = p * (p ^ a * r) := by ring
    have h2 : p ^ (a + 1) = p * p ^ a := by ring
    rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0,
      Nat.mul_div_cancel_left _ hp0, Nat.choose_self, one_mul]
    exact ih

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]
variable (γ : R →ₐ[κ] R[X]) (h0 : ∀ g, (γ g).coeff 0 = g)
  (hit : ∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m))
include h0 hit

lemma natDegree_coeff_natDegree_sub_prime_pow (g : R) (a r : ℕ) (hr : ¬ p ∣ r) (hn : (γ g).natDegree = p ^ a * r) (hpos : 0 < r) :
    (γ ((γ g).coeff ((γ g).natDegree - p ^ a))).natDegree = p ^ a := by
  have hg : γ g ≠ 0 := by
    apply ne_zero_of_natDegree_pos γ h0
    rw [hn]
    exact Nat.mul_pos (pow_pos hp.out.pos _) hpos
  apply natDegree_coeff_natDegree_sub γ h0 hit g
  · rw [hn]
    exact Nat.le_mul_of_pos_right _ hpos
  · rw [hn, Ne, CharP.cast_eq_zero_iff R p]
    intro h
    apply hr
    have := (choose_prime_pow_mul_prime_pow_modEq (p := p) a r)
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd h] at this
    exact Nat.dvd_of_mod_eq_zero this.symm
  · exact hg

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end PolynomialInvariants

section InvariantCoeffEval

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

lemma apply_eval_eq_comp (γ : R →ₐ[κ] R[X]) (S : R) (P : R[X]) (hP : ∀ k, P.coeff k ∈ invariants γ) :
    γ (P.eval S) = P.comp (γ S) := by
  rw [eval_eq_sum_range, comp, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, (mem_invariants_iff γ).1 (hP k)]

lemma eq_zero_of_eval_eq_zero_of_coeff_mem_invariants (γ : R →ₐ[κ] R[X]) (S : R) (hq : 0 < (γ S).natDegree) (P : R[X])
    (hP : ∀ k, P.coeff k ∈ invariants γ) (h : P.eval S = 0) : P = 0 := by
  by_contra hP0
  have h1 := apply_eval_eq_comp γ S P hP
  rw [h, map_zero] at h1
  have h2 : (P.comp (γ S)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_comp (by omega)]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hP0)
      (pow_ne_zero _ (leadingCoeff_ne_zero.2 (by intro h'; rw [h'] at hq; simp at hq)))
  rw [← h1] at h2
  simp at h2

variable {p : ℕ} [hp : Fact p.Prime] [hcp : CharP R p]
variable (γ : R →ₐ[κ] R[X]) (h0 : ∀ g, (γ g).coeff 0 = g)
  (hit : ∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m))
include h0 hit hp hcp

lemma natDegree_dvd_natDegree_of_minimal (S : R) (hq : 0 < (γ S).natDegree)
    (hmin : ∀ g, 0 < (γ g).natDegree → (γ S).natDegree ≤ (γ g).natDegree) (g : R) :
    (γ S).natDegree ∣ (γ g).natDegree := by
  set q := (γ S).natDegree with hqdef
  rcases Nat.eq_zero_or_pos (γ g).natDegree with hn | hn
  · rw [hn]; exact dvd_zero _
  obtain ⟨a, r, hr, hra⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  have hrpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hra; omega)
  have h1 := natDegree_coeff_natDegree_sub_prime_pow (p := p) γ h0 hit g a r hr hra hrpos
  have hqa : q ≤ p ^ a := by
    have := hmin _ (by rw [h1]; exact pow_pos hp.out.pos _); rwa [h1] at this
  obtain ⟨b, r', hr', hrb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' p hp.out.ne_one
  have hr'pos : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; simp at hrb; omega)
  have h2 := natDegree_coeff_natDegree_sub_prime_pow (p := p) γ h0 hit S b r' hr' hrb hr'pos
  have hqb : q ≤ p ^ b := by
    have := hmin _ (by rw [h2]; exact pow_pos hp.out.pos _); rwa [h2] at this
  have hbq : p ^ b ≤ q := Nat.le_of_dvd hq ⟨r', hrb⟩
  have hqe : q = p ^ b := le_antisymm hqb hbq
  rw [hqe] at hqa
  have hba : b ≤ a := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hqa
  rw [hqe, hra]
  exact Dvd.dvd.mul_right (pow_dvd_pow p hba) r

lemma exists_leadingCoeff_pow_mul_eq_eval (S : R) (hq : 0 < (γ S).natDegree)
    (hmin : ∀ g, 0 < (γ g).natDegree → (γ S).natDegree ≤ (γ g).natDegree) (g : R) :
    ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ invariants γ) ∧
      ((γ S).coeff (γ S).natDegree) ^ N * g = P.eval S := by
  set q := (γ S).natDegree with hqdef
  set a := (γ S).coeff q with hadef
  have hS0 : γ S ≠ 0 := ne_zero_of_natDegree_pos γ h0 hq
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 hS0
  have haI : a ∈ invariants γ := leadingCoeff_mem_invariants γ h0 hit S
  suffices H : ∀ n g, (γ g).natDegree = n → ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ invariants γ) ∧
      a ^ N * g = P.eval S from H _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · refine ⟨0, C g, fun k => ?_, by simp⟩
    rw [coeff_C]; split_ifs
    · exact mem_invariants_of_natDegree_eq_zero γ h0 hn
    · exact (invariants γ).zero_mem
  obtain ⟨m, hm⟩ := natDegree_dvd_natDegree_of_minimal (p := p) γ h0 hit S hq hmin g
  rw [hn] at hm
  set c := (γ g).coeff n with hcdef
  have hg0 : γ g ≠ 0 := ne_zero_of_natDegree_pos γ h0 (hn ▸ hnpos)
  have hc0 : c ≠ 0 := by rw [hcdef, ← hn]; exact leadingCoeff_ne_zero.2 hg0
  have hcI : c ∈ invariants γ := by rw [hcdef, ← hn]; exact leadingCoeff_mem_invariants γ h0 hit g
  set h := a ^ m * g - c * S ^ m with hhdef
  have hgh : γ h = C a ^ m * γ g - C c * (γ S) ^ m := by
    rw [hhdef, map_sub, map_mul, map_pow, map_mul, map_pow, (mem_invariants_iff γ).1 haI, (mem_invariants_iff γ).1 hcI]
  have hP1 : (C a ^ m * γ g).natDegree = n := by
    rw [← C_pow, natDegree_C_mul (pow_ne_zero _ ha0), hn]
  have hP2 : (C c * (γ S) ^ m).natDegree = n := by
    rw [natDegree_C_mul hc0, natDegree_pow, hm, mul_comm]
  have hP1ne : C a ^ m * γ g ≠ 0 := by
    rw [← C_pow]; exact mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ ha0)) hg0
  have hP2ne : C c * (γ S) ^ m ≠ 0 := mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ hS0)
  have hlt : (γ h).degree < n := by
    rw [hgh]
    have := degree_sub_lt (p := C a ^ m * γ g) (q := C c * (γ S) ^ m)
      (by rw [degree_eq_natDegree hP1ne, degree_eq_natDegree hP2ne, hP1, hP2]) hP1ne
      (by
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, leadingCoeff_C,
          leadingCoeff_C]
        change a ^ m * (γ g).coeff (γ g).natDegree = c * (γ S).coeff (γ S).natDegree ^ m
        rw [hn, mul_comm])
    rwa [degree_eq_natDegree hP1ne, hP1] at this
  have hlt' : (γ h).natDegree < n := by
    by_cases h0' : γ h = 0
    · rw [h0', natDegree_zero]; exact hnpos
    · exact (natDegree_lt_iff_degree_lt h0').2 hlt
  obtain ⟨N, P, hP, hPe⟩ := ih _ hlt' h rfl
  refine ⟨N + m, P + C (a ^ N * c) * X ^ m, fun k => ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul_X_pow]
    refine (invariants γ).add_mem (hP k) ?_
    split_ifs
    · exact (invariants γ).mul_mem ((invariants γ).pow_mem haI _) hcI
    · exact (invariants γ).zero_mem
  · rw [eval_add, ← hPe, eval_mul, eval_C, eval_pow, eval_X, hhdef]
    ring

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end InvariantCoeffEval

section PowMulPolynomial

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R]

def PowMulIsPolynomialIn (T : Subalgebra κ R) (a S g : R) : Prop :=
  ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ T) ∧ a ^ N * g = P.eval S

def powMulIsPolynomialInSubalgebra (T : Subalgebra κ R) (a S : R) (ha : a ∈ T) : Subalgebra κ R where
  carrier := {g | PowMulIsPolynomialIn T a S g}
  mul_mem' := by
    rintro g g' ⟨N, P, hP, he⟩ ⟨N', P', hP', he'⟩
    refine ⟨N + N', P * P', fun k => ?_, ?_⟩
    · rw [coeff_mul]; exact T.sum_mem fun x _ => T.mul_mem (hP _) (hP' _)
    · rw [eval_mul, ← he, ← he']; ring
  add_mem' := by
    rintro g g' ⟨N, P, hP, he⟩ ⟨N', P', hP', he'⟩
    refine ⟨N + N', C (a ^ N') * P + C (a ^ N) * P', fun k => ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul, coeff_C_mul]
      exact T.add_mem (T.mul_mem (T.pow_mem ha _) (hP _)) (T.mul_mem (T.pow_mem ha _) (hP' _))
    · rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, ← he, ← he']; ring
  algebraMap_mem' := by
    intro r
    refine ⟨0, C (algebraMap κ R r), fun k => ?_, by simp⟩
    rw [coeff_C]; split_ifs
    · exact T.algebraMap_mem r
    · exact T.zero_mem

lemma exists_pow_mul_eq_eval_of_powMulIsPolynomialIn {T : Subalgebra κ R} {a S g : R} (ha : a ∈ T) (h : PowMulIsPolynomialIn T a S g) :
    ∃ N, ∀ N', N ≤ N' → ∃ P : R[X], (∀ k, P.coeff k ∈ T) ∧ a ^ N' * g = P.eval S := by
  obtain ⟨N, P, hP, he⟩ := h
  refine ⟨N, fun N' hN' => ⟨C (a ^ (N' - N)) * P, fun k => ?_, ?_⟩⟩
  · rw [coeff_C_mul]; exact T.mul_mem (T.pow_mem ha _) (hP k)
  · rw [eval_mul, eval_C, ← he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN']

variable [IsDomain R]

lemma exists_adjoin_invariants_powMulIsPolynomialIn (γ : R →ₐ[κ] R[X]) [Algebra.FiniteType κ R] (a S : R) (haI : a ∈ invariants γ)
    (hrep : ∀ g, ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ invariants γ) ∧ a ^ N * g = P.eval S) :
    ∃ (n : ℕ) (x : Fin n → R), (∀ i, x i ∈ invariants γ) ∧ a ∈ Algebra.adjoin κ (Set.range x) ∧
      ∀ g, PowMulIsPolynomialIn (Algebra.adjoin κ (Set.range x)) a S g := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := κ) (A := R)
  choose N P hP he using hrep
  let Y : Finset R := insert a (s.biUnion fun x => (Finset.range ((P x).natDegree + 1)).image (P x).coeff)
  let x : Fin Y.card → R := fun i => (Y.equivFin.symm i : R)
  have hx : Set.range x = (Y : Set R) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact (Y.equivFin.symm i).2
    · intro hy; exact ⟨Y.equivFin ⟨y, hy⟩, by simp [x]⟩
  refine ⟨Y.card, x, fun i => ?_, ?_, fun g => ?_⟩
  · have := (Y.equivFin.symm i).2
    simp only [Y, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at this
    rcases this with h | ⟨y, -, k, -, hk⟩
    · show (Y.equivFin.symm i : R) ∈ invariants γ; rw [h]; exact haI
    · show (Y.equivFin.symm i : R) ∈ invariants γ; rw [← hk]; exact hP y k
  · rw [hx]; exact Algebra.subset_adjoin (Finset.mem_insert_self _ _)
  · have key : ∀ y ∈ Y, y ∈ Algebra.adjoin κ (Set.range x) := fun y hy => by
      rw [hx]; exact Algebra.subset_adjoin hy
    have haT : a ∈ Algebra.adjoin κ (Set.range x) := key _ (Finset.mem_insert_self _ _)
    have hle : Algebra.adjoin κ (s : Set R) ≤ powMulIsPolynomialInSubalgebra (Algebra.adjoin κ (Set.range x)) a S haT := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      refine ⟨N y, P y, fun k => ?_, he y⟩
      by_cases hk : k ≤ (P y).natDegree
      · apply key
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy,
          Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Subalgebra.zero_mem _
    exact hle (hs ▸ Algebra.mem_top)

end

section
variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma coeff_pow_char (P : R[X]) (n : ℕ) :
    (P ^ p).coeff n = if p ∣ n then (P.coeff (n / p)) ^ p else 0 := by
  rw [← map_frobenius_expand, coeff_map, coeff_expand hp.out.pos]
  split_ifs <;> simp [frobenius_def, zero_pow hp.out.ne_zero]

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end PowMulPolynomial

section PowMulMonomialExpansion

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

lemma false_of_dvd_add_sub_of_ne {p l0 l t : ℕ} (hp : 0 < p) (hl0 : l0 < p) (hl : l < p) (hne : l ≠ l0) (ht : p ∣ t)
    (h1 : l ≤ l0 + t) (h2 : p ∣ l0 + t - l) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · have e : l0 + t - l = (l0 - l) + t := by omega
    rw [e] at h2
    have := (Nat.dvd_add_left ht).1 h2
    have := Nat.le_of_dvd (by omega) this
    omega
  · have htp : p ≤ t := Nat.le_of_dvd (by omega) ht
    have e : l0 + t - l = (p - (l - l0)) + (t - p) := by omega
    rw [e] at h2
    have := (Nat.dvd_add_left (Nat.dvd_sub ht dvd_rfl)).1 h2
    have := Nat.le_of_dvd (by omega) this
    omega

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]

lemma isPowCombination_pow_mul_mul_pow_cons {s : ℕ} (A : Subring R) (w : Fin s → R) (S d : R)
    (hsp : ∀ y ∈ A, IsPowCombination p w A (d ^ p * y)) (e : ℕ) {c : R} (hc : c ∈ A) (k : ℕ) :
    IsPowCombination p (Fin.cons S w : Fin (s + 1) → R) (⊤ : Subring R) (d ^ (p * (e + 1)) * c * S ^ k) := by
  obtain ⟨b, -, hbe⟩ := hsp c hc
  have h2 : S ^ k = S ^ (k % p) * (S ^ (k / p)) ^ p := by
    rw [← pow_mul, ← pow_add, mul_comm (k / p) p, Nat.mod_add_div]
  have : d ^ (p * (e + 1)) * c * S ^ k = (d ^ p * c) * ((d ^ e * S ^ (k / p)) ^ p * S ^ (k % p)) := by
    rw [h2]; ring
  rw [this, hbe, Finset.sum_mul]
  refine isPowCombination_sum _ _ fun J _ => ?_
  have e3 : monomialProd w J * b J ^ p * ((d ^ e * S ^ (k / p)) ^ p * S ^ (k % p)) =
      monomialProd (Fin.cons S w : Fin (s + 1) → R) (Fin.cons (⟨k % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) J) *
        (b J * (d ^ e * S ^ (k / p))) ^ p := by
    rw [monomialProd_cons]; ring
  rw [e3]
  exact isPowCombination_monomialProd_mul_pow _ _ (Subring.mem_top _)

lemma exists_pow_mul_eq_sum_monomial_mul_pow {s : ℕ} (T : Subalgebra κ R) (w : Fin s → R) (S a d : R) (ha : a ∈ T)
    (hsp : ∀ y ∈ T.toSubring, IsPowCombination p w T.toSubring (d ^ p * y)) (hgood : ∀ g, PowMulIsPolynomialIn T a S g) (y : R) :
    ∃ (e : ℕ) (c : (Fin (s + 1) → Fin p) → R),
      (a * d) ^ (p * e) * y = ∑ I, (∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p := by
  obtain ⟨N, P, hP, he⟩ := hgood y
  have hpe : N ≤ p * (N + 1) := by nlinarith [hp.out.one_lt]
  set P' := C (a ^ (p * (N + 1) - N)) * P with hP'
  have hP'c : ∀ k, P'.coeff k ∈ T := fun k => by
    rw [hP', coeff_C_mul]; exact T.mul_mem (T.pow_mem ha _) (hP k)
  have h1 : (a * d) ^ (p * (N + 1)) * y =
      ∑ k ∈ Finset.range (P'.natDegree + 1), d ^ (p * (N + 1)) * P'.coeff k * S ^ k := by
    have : (a * d) ^ (p * (N + 1)) * y = d ^ (p * (N + 1)) * (a ^ (p * (N + 1) - N) * (a ^ N * y)) := by
      rw [mul_pow, ← mul_assoc (a ^ (p * (N + 1) - N)), ← pow_add, Nat.sub_add_cancel hpe]; ring
    rw [this, he, ← eval_C_mul, ← hP', eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : IsPowCombination p (Fin.cons S w : Fin (s + 1) → R) (⊤ : Subring R) ((a * d) ^ (p * (N + 1)) * y) := by
    rw [h1]
    exact isPowCombination_sum _ _ fun k _ => isPowCombination_pow_mul_mul_pow_cons T.toSubring w S d hsp N (hP'c k) k
  obtain ⟨c, -, hc⟩ := h2
  exact ⟨N + 1, c, hc⟩

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end PowMulMonomialExpansion

section MonomialPowSum

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]

lemma coeff_sum_monomialProd_mul_X_pow_mul_pow {s : ℕ} (w : Fin s → R) (P : (Fin (s + 1) → Fin p) → R[X]) (l0 : Fin p) (m : ℕ) :
    (∑ l : Fin p, ∑ J : Fin s → Fin p, C (monomialProd w J) * X ^ (l : ℕ) * P (Fin.cons l J) ^ p).coeff
      ((l0 : ℕ) + p * m) = ∑ J : Fin s → Fin p, monomialProd w J * ((P (Fin.cons l0 J)).coeff m) ^ p := by
  rw [finsetSum_coeff, Finset.sum_eq_single l0]
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_pow_char,
      show (l0 : ℕ) + p * m - l0 = p * m by omega, if_pos (dvd_mul_right p m),
      Nat.mul_div_cancel_left _ hp.out.pos]
  · intro l _ hl
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_pow_char]
    split_ifs with h1 h2
    · exact (false_of_dvd_add_sub_of_ne hp.out.pos l0.2 l.2 (fun h => hl (Fin.ext h)) (dvd_mul_right p m) h1 h2).elim
    · simp
    · simp
  · simp

lemma eq_zero_of_sum_monomial_mul_pow_eq_zero {s : ℕ} (T : Subalgebra κ R) (w : Fin s → R) (hw : ∀ i, w i ∈ T) (S a : R) (ha0 : a ≠ 0)
    (ha : a ∈ T) (hind : PowIndependent p w T.toSubring) (hgood : ∀ g, PowMulIsPolynomialIn T a S g)
    (htr : ∀ Q : R[X], (∀ k, Q.coeff k ∈ T) → Q.eval S = 0 → Q = 0)
    (c : (Fin (s + 1) → Fin p) → R)
    (hc : ∑ I, (∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p = 0) : c = 0 := by
  classical
  choose N0 hN0 using fun I => exists_pow_mul_eq_eval_of_powMulIsPolynomialIn ha (hgood (c I))
  set M := Finset.univ.sup N0
  choose P hP he using fun I => hN0 I M (Finset.le_sup (Finset.mem_univ I))
  let Q : R[X] := ∑ l : Fin p, ∑ J : Fin s → Fin p, C (monomialProd w J) * X ^ (l : ℕ) * P (Fin.cons l J) ^ p
  have hlift : ∀ F : R[X], (∀ k, F.coeff k ∈ T) ↔ F ∈ lifts (algebraMap T R) := fun F => by
    rw [lifts_iff_coeff_lifts]
    refine forall_congr' fun k => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, ?_⟩
    rintro ⟨t, ht⟩; rw [← ht]; exact t.2
  have hpmT : ∀ J : Fin s → Fin p, monomialProd w J ∈ T := fun J => T.prod_mem fun i _ => T.pow_mem (hw i) _
  have hQc : ∀ k, Q.coeff k ∈ T := by
    rw [hlift]
    refine Subsemiring.sum_mem _ fun l _ => Subsemiring.sum_mem _ fun J _ => ?_
    refine Subsemiring.mul_mem _ (Subsemiring.mul_mem _ ?_ (Subsemiring.pow_mem _ (X_mem_lifts _) _))
      (Subsemiring.pow_mem _ ((hlift _).1 (hP _)) _)
    exact C_mem_lifts (algebraMap T R) ⟨monomialProd w J, hpmT J⟩
  have hQe : Q.eval S = 0 := by
    have h1 : Q.eval S = a ^ (p * M) *
        ∑ I, (∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p := by
      rw [Finset.mul_sum]
      have h2 : ∀ I, a ^ (p * M) * ((∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p) =
          monomialProd (Fin.cons S w : Fin (s + 1) → R) I * ((P I).eval S) ^ p := fun I => by
        rw [← he I, monomialProd]; ring
      rw [Finset.sum_congr rfl fun I _ => h2 I, sum_eq_sum_sum_cons]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, monomialProd_cons]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun J _ => ?_
      ring
    rw [h1, hc, mul_zero]
  have hQ0 : Q = 0 := htr Q hQc hQe
  have hcoef : ∀ I m, (P I).coeff m = 0 := by
    intro I m
    have h3 := coeff_sum_monomialProd_mul_X_pow_mul_pow w P (I 0) m
    rw [show (∑ l : Fin p, ∑ J : Fin s → Fin p, C (monomialProd w J) * X ^ (l : ℕ) * P (Fin.cons l J) ^ p) = Q
      from rfl, hQ0, coeff_zero] at h3
    have h4 := hind (fun J => (P (Fin.cons (I 0) J)).coeff m) (fun J => hP _ m) h3.symm
    have h5 := congrFun h4 (Fin.tail I)
    simpa [Fin.cons_self_tail] using h5
  funext I
  have h6 : P I = 0 := Polynomial.ext fun m => by rw [hcoef, coeff_zero]
  have h7 := he I
  rw [h6, eval_zero] at h7
  exact (mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ ha0)

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

end MonomialPowSum
