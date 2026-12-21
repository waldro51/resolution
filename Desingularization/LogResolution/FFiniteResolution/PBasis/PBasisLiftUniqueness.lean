module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Order

@[expose] public section

section PBasisExpansion

open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def exponentCarry (p : ℕ) (I J : ι → Fin p) (i : ι) : ℕ := ((I i : ℕ) + J i) / p

theorem pMonomial_mul {S : Type*} [CommRing S] (u : ι → S) (I J : ι → Fin p) :
    pMonomial p u I * pMonomial p u J = pMonomial p u (I + J) * (∏ i, u i ^ exponentCarry p I J i) ^ p := by
  unfold pMonomial
  rw [← prod_mul_distrib, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only [Pi.add_apply, Fin.val_add, exponentCarry]
  exact (Nat.mod_add_div' _ _).symm

theorem sum_pMonomial_mul_sum_pMonomial {S : Type*} [CommRing S] (u : ι → S) (x y : (ι → Fin p) → S) :
    (∑ I, pMonomial p u I * x I) * (∑ J, pMonomial p u J * y J) =
      ∑ K, pMonomial p u K * ∑ IJ ∈ univ.filter (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2 = K),
        (∏ i, u i ^ exponentCarry p IJ.1 IJ.2 i) ^ p * (x IJ.1 * y IJ.2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_fiberwise Finset.univ (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun IJ hMemFilter => ?_
  rw [Finset.mem_filter] at hMemFilter
  have := pMonomial_mul (p := p) u IJ.1 IJ.2
  rw [← hMemFilter.2]
  linear_combination (x IJ.1 * y IJ.2) * this

theorem map_pMonomial {S S' : Type*} [CommRing S] [CommRing S'] (g : S →+* S') (u : ι → S) (I : ι → Fin p) :
    g (pMonomial p u I) = pMonomial p (g ∘ u) I := by simp [pMonomial, map_prod, map_pow]

end

section
variable {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}

noncomputable def components (ht : IsPBasis p t) (f : R) : (ι → Fin p) → R := (ht f).choose

theorem eq_sum_pMonomial_mul_components_pow (ht : IsPBasis p t) (f : R) : f = ∑ I, pMonomial p t I * components ht f I ^ p :=
  (ht f).choose_spec.1

theorem components_eq_of_eq_sum (ht : IsPBasis p t) {f : R} {a : (ι → Fin p) → R} (h : f = ∑ I, pMonomial p t I * a I ^ p) :
    components ht f = a := ((ht f).choose_spec.2 a h).symm

theorem components_add (ht : IsPBasis p t) (f g : R) : components ht (f + g) = components ht f + components ht g := by
  apply components_eq_of_eq_sum
  conv_lhs => rw [eq_sum_pMonomial_mul_components_pow ht f, eq_sum_pMonomial_mul_components_pow ht g]
  simp [add_pow_char, mul_add, sum_add_distrib]

theorem components_mul (ht : IsPBasis p t) (f g : R) (K : ι → Fin p) :
    components ht (f * g) K = ∑ IJ ∈ univ.filter (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2 = K),
        (∏ i, t i ^ exponentCarry p IJ.1 IJ.2 i) * (components ht f IJ.1 * components ht g IJ.2) := by
  suffices h : components ht (f * g) = fun K => ∑ IJ ∈ univ.filter (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2 = K),
        (∏ i, t i ^ exponentCarry p IJ.1 IJ.2 i) * (components ht f IJ.1 * components ht g IJ.2) from congrFun h K
  apply components_eq_of_eq_sum
  conv_lhs => rw [eq_sum_pMonomial_mul_components_pow ht f, eq_sum_pMonomial_mul_components_pow ht g]
  rw [sum_pMonomial_mul_sum_pMonomial]
  refine sum_congr rfl fun K _ => ?_
  congr 1
  rw [sum_pow_char]
  refine sum_congr rfl fun IJ _ => ?_
  simp only [mul_pow]

theorem components_one (ht : IsPBasis p t) : components ht (1 : R) = fun I => if I = 0 then 1 else 0 := by
  apply components_eq_of_eq_sum
  rw [Finset.sum_eq_single (0 : ι → Fin p)]
  · simp [pMonomial]
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · simp

def singleExponent (p : ℕ) [Fact p.Prime] (i : ι) : ι → Fin p := fun j => if j = i then ⟨1, (Fact.out : p.Prime).one_lt⟩ else ⟨0, (Fact.out : p.Prime).pos⟩

theorem pMonomial_singleExponent {S : Type*} [CommRing S] (u : ι → S) (i : ι) : pMonomial p u (singleExponent p i) = u i := by
  unfold pMonomial singleExponent
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem components_self (ht : IsPBasis p t) (i : ι) : components ht (t i) = fun I => if I = singleExponent p i then 1 else 0 := by
  apply components_eq_of_eq_sum
  rw [Finset.sum_eq_single (singleExponent p i)]
  · simp [pMonomial_singleExponent]
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · simp

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end PBasisExpansion

section FrobeniusQuotientLift

open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}
variable {C : Type u} [CommRing C] [CharP C p]

noncomputable def frobeniusQuotient (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') : C ⧸ J →+* C ⧸ J' :=
  Ideal.Quotient.lift J ((Ideal.Quotient.mk J').comp (frobenius C p))
    (fun x hx => by simpa [frobenius_def] using Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx))

theorem frobeniusQuotient_mk (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (x : C) :
    frobeniusQuotient J J' h (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J' (x ^ p) := by
  simp [frobeniusQuotient, frobenius_def]

theorem factor_frobeniusQuotient (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (hle : J' ≤ J) (x : C ⧸ J) :
    Ideal.Quotient.factor hle (frobeniusQuotient J J' h x) = x ^ p := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [frobeniusQuotient_mk, Ideal.Quotient.factor_mk, map_pow]

theorem exists_lift_quotient_of_pow_mem (ht : IsPBasis p t) (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (hle : J' ≤ J)
    (v : ι → C) (ψ : R →+* C ⧸ J) (hψ : ∀ i, ψ (t i) = Ideal.Quotient.mk J (v i)) :
    ∃ ψ' : R →+* C ⧸ J', (∀ i, ψ' (t i) = Ideal.Quotient.mk J' (v i)) ∧
      (Ideal.Quotient.factor hle).comp ψ' = ψ := by
  set u : ι → C ⧸ J' := fun i => Ideal.Quotient.mk J' (v i) with hu
  set F : R → C ⧸ J' := fun f => ∑ I, pMonomial p u I * frobeniusQuotient J J' h (ψ (components ht f I)) with hF
  have hadd : ∀ f g, F (f + g) = F f + F g := by
    intro f g; simp only [F, components_add, Pi.add_apply, map_add, mul_add, sum_add_distrib]
  have hfrob_t : ∀ i, frobeniusQuotient J J' h (ψ (t i)) = u i ^ p := by
    intro i; rw [hψ, frobeniusQuotient_mk, map_pow]
  have hmul : ∀ f g, F (f * g) = F f * F g := by
    intro f g
    simp only [F]
    rw [sum_pMonomial_mul_sum_pMonomial]
    refine sum_congr rfl fun K _ => ?_
    rw [components_mul ht, map_sum, map_sum]
    congr 1
    refine sum_congr rfl fun IJ _ => ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_prod, map_prod, ← prod_pow]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, hfrob_t, ← pow_mul, ← pow_mul, mul_comm]
  have hone : F 1 = 1 := by
    simp only [F, components_one ht]
    rw [Finset.sum_eq_single (0 : ι → Fin p)]
    · simp [pMonomial]
    · intro I _ hI; simp [hI]
    · simp
  refine ⟨{ toFun := F, map_one' := hone, map_mul' := hmul,
            map_zero' := by have := hadd 0 0; rw [add_zero] at this; linear_combination -this,
            map_add' := hadd }, ?_, ?_⟩
  · intro i
    show F (t i) = u i
    simp only [F, components_self ht]
    rw [Finset.sum_eq_single (singleExponent p i)]
    · simp [pMonomial_singleExponent]
    · intro I _ hI; simp [hI]
    · simp
  · have hu' : (Ideal.Quotient.factor hle) ∘ u = ψ ∘ t := funext fun i => by simp [u, hψ]
    refine RingHom.ext fun f => ?_
    show Ideal.Quotient.factor hle (F f) = ψ f
    conv_rhs => rw [eq_sum_pMonomial_mul_components_pow ht f]
    simp only [F, map_sum, map_mul, map_pMonomial, factor_frobeniusQuotient, map_pow, hu']

theorem sub_mem_of_pow_mem_of_eq_on_pBasis (ht : IsPBasis p t) (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (φ ψ : R →+* C)
    (h1 : ∀ i, φ (t i) = ψ (t i)) (h2 : ∀ x, φ x - ψ x ∈ J) (f : R) : φ f - ψ f ∈ J' := by
  rw [eq_sum_pMonomial_mul_components_pow ht f]
  simp only [map_sum, map_mul, map_pow, map_pMonomial]
  rw [show φ ∘ t = ψ ∘ t from funext h1, ← sum_sub_distrib]
  refine J'.sum_mem fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char]
  exact J'.mul_mem_left _ (h _ (h2 _))

theorem sub_mem_of_le_of_forall_succ_sub_mem (J : ℕ → Ideal C) (hJle : ∀ k, J (k+1) ≤ J k) (f : ℕ → C)
    (hf : ∀ k, f (k+1) - f k ∈ J k) {m n : ℕ} (hmn : m ≤ n) : f n - f m ∈ J m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hmono : J n ≤ J m := by
      clear ih; induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih2 => exact (hJle n).trans ih2
    have := (J m).add_mem ih (hmono (hf n))
    rwa [show f n - f m + (f (n+1) - f n) = f (n+1) - f m by ring] at this

theorem ringHom_eq_of_filtration (ht : IsPBasis p t) (J : ℕ → Ideal C) (hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1))
    (haus : ∀ x, (∀ k, x ∈ J k) → x = 0) (φ ψ : R →+* C) (h1 : ∀ i, φ (t i) = ψ (t i))
    (h0 : ∀ x, φ x - ψ x ∈ J 0) : φ = ψ := by
  have key : ∀ k x, φ x - ψ x ∈ J k := by
    intro k; induction k with
    | zero => exact h0
    | succ k ih => exact sub_mem_of_pow_mem_of_eq_on_pBasis ht (J k) (J (k+1)) (hJp k) φ ψ h1 ih
  exact RingHom.ext fun x => sub_eq_zero.mp (haus _ fun k => key k x)

theorem exists_ringHom_lift_of_filtration (ht : IsPBasis p t) (J : ℕ → Ideal C) (hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1))
    (hJle : ∀ k, J (k+1) ≤ J k) (haus : ∀ x, (∀ k, x ∈ J k) → x = 0)
    (cpl : ∀ f : ℕ → C, (∀ k, f (k+1) - f k ∈ J k) → ∃ L, ∀ k, L - f k ∈ J k)
    (v : ι → C) (ψ₀ : R →+* C ⧸ J 0) (hψ₀ : ∀ i, ψ₀ (t i) = Ideal.Quotient.mk _ (v i)) :
    ∃ φ : R →+* C, (Ideal.Quotient.mk (J 0)).comp φ = ψ₀ ∧ ∀ i, φ (t i) = v i := by
  have key : ∀ k (ψ : R →+* C ⧸ J k), (∀ i, ψ (t i) = Ideal.Quotient.mk _ (v i)) →
      ∃ ψ' : R →+* C ⧸ J (k+1), (∀ i, ψ' (t i) = Ideal.Quotient.mk _ (v i)) ∧
        (Ideal.Quotient.factor (hJle k)).comp ψ' = ψ :=
    fun k ψ hψ => exists_lift_quotient_of_pow_mem ht _ _ (hJp k) (hJle k) v ψ hψ
  choose! nxt hnxt1 hnxt2 using key
  let sq' : (k : ℕ) → {ψ : R →+* C ⧸ J k // ∀ i, ψ (t i) = Ideal.Quotient.mk _ (v i)} :=
    fun k => Nat.rec ⟨ψ₀, hψ₀⟩ (fun k s => ⟨nxt k s.1 s.2, hnxt1 k s.1 s.2⟩) k
  let sq : (k : ℕ) → (R →+* C ⧸ J k) := fun k => (sq' k).1
  have hsq0 : sq 0 = ψ₀ := rfl
  have hsq_t : ∀ k i, sq k (t i) = Ideal.Quotient.mk _ (v i) := fun k => (sq' k).2
  have hsq_f : ∀ k, (Ideal.Quotient.factor (hJle k)).comp (sq (k+1)) = sq k := fun k =>
    hnxt2 k (sq' k).1 (sq' k).2
  let r : ℕ → R → C := fun k f => Function.surjInv (Ideal.Quotient.mk_surjective (I := J k)) (sq k f)
  have hr : ∀ k f, Ideal.Quotient.mk (J k) (r k f) = sq k f := fun k f =>
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := J k)) _
  have hcons : ∀ f k, r (k+1) f - r k f ∈ J k := by
    intro f k
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.factor_mk (hJle k), hr, hr, ← hsq_f k]; rfl
  choose L hL using fun f => cpl (fun k => r k f) (hcons f)
  have hLk : ∀ k f, Ideal.Quotient.mk (J k) (L f) = sq k f := by
    intro k f; rw [← hr, Ideal.Quotient.eq]; exact hL f k
  have ext0 : ∀ x y : C, (∀ k, Ideal.Quotient.mk (J k) x = Ideal.Quotient.mk (J k) y) → x = y := by
    intro x y h; exact sub_eq_zero.mp (haus _ fun k => Ideal.Quotient.eq.mp (h k))
  refine ⟨{ toFun := L,
            map_one' := ext0 _ _ fun k => by rw [hLk, map_one, map_one],
            map_mul' := fun f g => ext0 _ _ fun k => by rw [hLk, map_mul, map_mul, hLk, hLk],
            map_zero' := ext0 _ _ fun k => by rw [hLk, map_zero, map_zero],
            map_add' := fun f g => ext0 _ _ fun k => by rw [hLk, map_add, map_add, hLk, hLk] }, ?_, ?_⟩
  · exact RingHom.ext fun f => hLk 0 f
  · intro i; exact ext0 _ _ fun k => by
      show Ideal.Quotient.mk (J k) (L (t i)) = _
      rw [hLk, hsq_t]

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end FrobeniusQuotientLift

section PBasisLiftUniqueness

open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [hp : Fact p.Prime]

theorem existsUnique_ringHom_lift_of_isPBasis_of_isAdicComplete {R C : Type u} [CommRing R] [CommRing C] [CharP R p] [CharP C p] {ι : Type} [Fintype ι]
    [DecidableEq ι] {t : ι → R} (ht : IsPBasis p t) (N : Ideal C)
    (haus : ∀ x, (∀ k, x ∈ N ^ (p ^ k)) → x = 0)
    (cpl : ∀ f : ℕ → C, (∀ k, f (k+1) - f k ∈ N ^ (p ^ k)) → ∃ L, ∀ k, L - f k ∈ N ^ (p ^ k))
    (φ₀ : R →+* C ⧸ N) (v : ι → C) (hv : ∀ i, Ideal.Quotient.mk N (v i) = φ₀ (t i)) :
    ∃! φ : R →+* C, (Ideal.Quotient.mk N).comp φ = φ₀ ∧ ∀ i, φ (t i) = v i := by
  have hJp : ∀ k, ∀ x ∈ N ^ (p ^ k), x ^ p ∈ N ^ (p ^ (k+1)) := by
    intro k x hx; rw [pow_succ, pow_mul]; exact Ideal.pow_mem_pow hx p
  have hJle : ∀ k, N ^ (p ^ (k+1)) ≤ N ^ (p ^ k) := fun k =>
    Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.out.pos k.le_succ)
  have hle0 : N ^ (p ^ 0) ≤ N := by simp
  have h0 : ∀ x ∈ N, x ^ p ∈ N ^ (p ^ 0) := by
    intro x hx; simpa using N.pow_mem_of_mem hx p hp.out.pos
  obtain ⟨ψ₀, hψ₀t, hψ₀f⟩ := exists_lift_quotient_of_pow_mem ht N (N ^ (p ^ 0)) h0 hle0 v φ₀ (fun i => (hv i).symm)
  obtain ⟨φ, hφ0, hφt⟩ := exists_ringHom_lift_of_filtration ht (fun k => N ^ (p ^ k)) hJp hJle haus cpl v ψ₀ hψ₀t
  have hφN : (Ideal.Quotient.mk N).comp φ = φ₀ := by
    rw [← hψ₀f, ← hφ0, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk]
  refine ⟨φ, ⟨hφN, hφt⟩, ?_⟩
  rintro φ' ⟨h1, h2⟩
  refine ringHom_eq_of_filtration ht (fun k => N ^ (p ^ k)) hJp haus φ' φ (fun i => by rw [h2, hφt]) fun x => ?_
  have := congrArg (fun g : R →+* C ⧸ N => g x) (h1.trans hφN.symm)
  simp only [RingHom.comp_apply] at this
  simpa using Ideal.Quotient.eq.mp this

theorem pBasisLiftUniqueOfNilpotent : PBasisLiftUniqueOfNilpotent.{u} p := by
  intro R C _ _ _ _ ι _ _ t ht N a hN φ₀ v hv
  have hle : ∀ n, a ≤ n → N ^ n = ⊥ := fun n h => le_bot_iff.mp ((Ideal.pow_le_pow_right h).trans hN.le)
  have ha : a ≤ p ^ a := (Nat.lt_pow_self hp.out.one_lt).le
  have hJle : ∀ k, N ^ (p ^ (k+1)) ≤ N ^ (p ^ k) := fun k =>
    Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.out.pos k.le_succ)
  refine existsUnique_ringHom_lift_of_isPBasis_of_isAdicComplete p ht N (fun x hx => ?_) (fun f hf => ⟨f a, fun k => ?_⟩) φ₀ v hv
  · have := hx a; rwa [hle _ ha, Ideal.mem_bot] at this
  · rcases le_total k a with hka | hak
    · exact sub_mem_of_le_of_forall_succ_sub_mem (fun k => N ^ (p ^ k)) hJle f hf hka
    · have h := sub_mem_of_le_of_forall_succ_sub_mem (fun k => N ^ (p ^ k)) hJle f hf hak
      simp only [hle _ ha, Ideal.mem_bot] at h
      rw [show f a - f k = -(f k - f a) by ring, h, neg_zero]; exact Ideal.zero_mem _

theorem pBasisLiftUniqueOfAdicComplete : PBasisLiftUniqueOfAdicComplete.{u} p := by
  intro R C _ _ _ _ ι _ _ t ht N hC φ₀ v hv
  have hsm : ∀ n (x : C), x ∈ (N ^ n • ⊤ : Submodule C C) ↔ x ∈ N ^ n := by
    intro n x; rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hpn : ∀ n, N ^ (p ^ n) ≤ N ^ n := fun n => Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le
  have hJle : ∀ k, N ^ (p ^ (k+1)) ≤ N ^ (p ^ k) := fun k =>
    Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.out.pos k.le_succ)
  refine existsUnique_ringHom_lift_of_isPBasis_of_isAdicComplete p ht N (fun x hx => ?_) (fun f hf => ?_) φ₀ v hv
  · refine hC.toIsHausdorff.haus' x fun n => ?_
    rw [SModEq.sub_mem, sub_zero, hsm]; exact hpn n (hx n)
  · have hc := fun {m n : ℕ} (h : m ≤ n) => sub_mem_of_le_of_forall_succ_sub_mem (fun k => N ^ (p ^ k)) hJle f hf h
    obtain ⟨L, hL⟩ := hC.toIsPrecomplete.prec' f fun {m n} hmn => by
      rw [SModEq.sub_mem, hsm, show f m - f n = -(f n - f m) by ring]
      exact (N ^ m).neg_mem (hpn m (hc hmn))
    refine ⟨L, fun k => ?_⟩
    have e1 := hL (p ^ k); rw [SModEq.sub_mem, hsm] at e1
    have e2 := hc (Nat.lt_pow_self hp.out.one_lt (n := k)).le
    have := (N ^ (p ^ k)).sub_mem e2 e1
    rwa [show f (p ^ k) - f k - (f (p ^ k) - L) = L - f k by ring] at this

def orderGeIdeal (ι : Type) (R : Type u) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {f | (n : ℕ∞) ≤ f.order}
  zero_mem' := by simp [MvPowerSeries.order_zero]
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) MvPowerSeries.min_order_le_add
  smul_mem' := fun c f hf => by
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at hf ⊢
    exact le_trans hf (le_trans le_add_self MvPowerSeries.le_order_mul)

theorem existsUniqueTaylorMap : ExistsUniqueTaylorMap.{u} p := by
  intro R _ _ ι _ _ t ht
  have : CharP (MvPowerSeries ι R) p :=
    charP_of_injective_algebraMap (R := R) (MvPowerSeries.C_injective (σ := ι) (R := R)) p
  let J : ℕ → Ideal (MvPowerSeries ι R) := fun k => orderGeIdeal ι R (p ^ k)
  have hmem : ∀ k f, f ∈ J k ↔ ((p ^ k : ℕ) : ℕ∞) ≤ f.order := fun _ _ => Iff.rfl
  have hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1) := by
    intro k x hx; rw [hmem] at hx ⊢
    refine le_trans ?_ (MvPowerSeries.le_order_pow p)
    calc ((p ^ (k+1) : ℕ) : ℕ∞) = p • ((p ^ k : ℕ) : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ p • x.order := nsmul_le_nsmul_right hx p
  have hJle : ∀ k, J (k+1) ≤ J k := fun k x hx => (hmem _ _).mpr
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right hp.out.pos k.le_succ) ((hmem _ _).mp hx))
  have haus : ∀ x, (∀ k, x ∈ J k) → x = 0 := by
    intro x hx
    rw [← MvPowerSeries.order_eq_top_iff]
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := hx n; rw [hmem, ← hn] at h1
    have h2 : p ^ n ≤ n := by exact_mod_cast h1
    have h3 := Nat.lt_pow_self hp.out.one_lt (n := n)
    omega
  have hJ0 : ∀ f, f ∈ J 0 ↔ MvPowerSeries.constantCoeff f = 0 := by
    intro f; rw [hmem]; simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero
  have cpl : ∀ f : ℕ → MvPowerSeries ι R, (∀ k, f (k+1) - f k ∈ J k) → ∃ L, ∀ k, L - f k ∈ J k := by
    intro f hf
    have hc := fun {m n : ℕ} (h : m ≤ n) => sub_mem_of_le_of_forall_succ_sub_mem J hJle f hf h
    let L : MvPowerSeries ι R := fun d => MvPowerSeries.coeff d (f d.degree)
    refine ⟨L, fun k => ?_⟩
    rw [hmem]
    refine MvPowerSeries.le_order fun d hd => ?_
    rw [map_sub, sub_eq_zero]
    show MvPowerSeries.coeff d (f d.degree) = MvPowerSeries.coeff d (f k)
    have hd' : d.degree < p ^ k := by exact_mod_cast hd
    have hm : d.degree < p ^ (min d.degree k) := by
      rcases le_total d.degree k with h | h
      · rw [min_eq_left h]; exact Nat.lt_pow_self hp.out.one_lt
      · rw [min_eq_right h]; exact hd'
    have e1 := MvPowerSeries.coeff_of_lt_order (d := d)
      (lt_of_lt_of_le (by exact_mod_cast hm) ((hmem _ _).mp (hc (min_le_left d.degree k))))
    have e2 := MvPowerSeries.coeff_of_lt_order (d := d)
      (lt_of_lt_of_le (by exact_mod_cast hm) ((hmem _ _).mp (hc (min_le_right d.degree k))))
    rw [map_sub, sub_eq_zero] at e1 e2
    rw [e1, e2]
  let ψ₀ : R →+* MvPowerSeries ι R ⧸ J 0 := (Ideal.Quotient.mk (J 0)).comp (algebraMap R (MvPowerSeries ι R))
  let v : ι → MvPowerSeries ι R := fun i => algebraMap R (MvPowerSeries ι R) (t i) + MvPowerSeries.X i
  have hψ₀ : ∀ i, ψ₀ (t i) = Ideal.Quotient.mk _ (v i) := by
    intro i; rw [RingHom.comp_apply, Ideal.Quotient.eq, hJ0]; simp [v]
  obtain ⟨T, hT0, hTt⟩ := exists_ringHom_lift_of_filtration ht J hJp hJle haus cpl v ψ₀ hψ₀
  have hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g := by
    intro g
    have := congrArg (fun h : R →+* MvPowerSeries ι R ⧸ J 0 => h g) hT0
    simp only [RingHom.comp_apply, ψ₀] at this
    have h' := (hJ0 _).mp (Ideal.Quotient.eq.mp this)
    rw [map_sub, sub_eq_zero] at h'
    rw [h', MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨T, ⟨hTt, hTc⟩, ?_⟩
  rintro T' ⟨h1, h2⟩
  exact ringHom_eq_of_filtration ht J hJp haus T' T (fun i => by rw [h1, hTt])
    (fun x => by rw [hJ0, map_sub, h2, hTc, sub_self])

theorem ringHomEqOfValuationClosePBasis : RingHomEqOfValuationClosePBasis.{u} p := by
  intro K Ω _ _ _ _ ι _ _ t ht w φ ψ ρ hρ hφ hψ hd h1
  have key : ∀ k g, w (φ g - ψ g) ≤ ρ ^ (p ^ k) := by
    intro k; induction k with
    | zero => intro g; simpa using hd g
    | succ k ih =>
      intro g
      rw [eq_sum_pMonomial_mul_components_pow ht g]
      simp only [map_sum, map_mul, map_pow, map_pMonomial]
      rw [show ψ ∘ t = φ ∘ t from funext fun i => (h1 i).symm, ← sum_sub_distrib]
      apply Valuation.map_sum_le
      intro I _
      rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
      calc w (pMonomial p (φ ∘ t) I) * w (φ (components ht g I) - ψ (components ht g I)) ^ p
          ≤ 1 * (ρ ^ p ^ k) ^ p := by
            refine mul_le_mul' ?_ (pow_le_pow_left₀ zero_le (ih _) p)
            rw [← map_pMonomial]; exact hφ _
        _ = ρ ^ p ^ (k+1) := by rw [one_mul, ← pow_mul, pow_succ]
  refine RingHom.ext fun g => ?_
  rw [← sub_eq_zero, ← w.zero_iff]
  by_contra hne
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hne) hρ
  have h2 : ρ ^ p ^ n ≤ ρ ^ n :=
    pow_le_pow_of_le_one zero_le hρ.le (Nat.lt_pow_self hp.out.one_lt).le
  exact absurd ((key n g).trans h2) (not_le.mpr hn)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end PBasisLiftUniqueness
