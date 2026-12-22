module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

section NondegenerateZero

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω]

section
variable {A : Type*} [CommRing A] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

noncomputable def directionalDeriv (θ : A →+* Ω) (val w : σ → Ω) (P : MvPolynomial σ A) : Ω :=
  ∑ v, eval₂ θ val (pderiv v P) * w v

variable (θ : A →+* Ω) (val w : σ → Ω)

@[simp] theorem directionalDeriv_C (a : A) : directionalDeriv θ val w (C a) = 0 := by simp [directionalDeriv]

@[simp] theorem directionalDeriv_X (v : σ) : directionalDeriv θ val w (X v) = w v := by
  unfold directionalDeriv
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; rw [pderiv_X_of_ne hb.symm]; simp
  · simp

@[simp] theorem directionalDeriv_add (P Q : MvPolynomial σ A) : directionalDeriv θ val w (P + Q) = directionalDeriv θ val w P + directionalDeriv θ val w Q := by
  simp [directionalDeriv, add_mul, Finset.sum_add_distrib]

@[simp] theorem directionalDeriv_sub (P Q : MvPolynomial σ A) : directionalDeriv θ val w (P - Q) = directionalDeriv θ val w P - directionalDeriv θ val w Q := by
  simp [directionalDeriv, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem directionalDeriv_mul (P Q : MvPolynomial σ A) :
    directionalDeriv θ val w (P * Q) = eval₂ θ val P * directionalDeriv θ val w Q + eval₂ θ val Q * directionalDeriv θ val w P := by
  simp only [directionalDeriv, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

@[simp] theorem directionalDeriv_one : directionalDeriv θ val w (1 : MvPolynomial σ A) = 0 := by simp [directionalDeriv]

theorem directionalDeriv_sum {J : Type*} (s : Finset J) (P : J → MvPolynomial σ A) :
    directionalDeriv θ val w (∑ j ∈ s, P j) = ∑ j ∈ s, directionalDeriv θ val w (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [directionalDeriv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directionalDeriv_add, ih]

theorem directionalDeriv_pow_char (p : ℕ) [CharP Ω p] (P : MvPolynomial σ A) : directionalDeriv θ val w (P ^ p) = 0 := by
  unfold directionalDeriv
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Derivation.leibniz_pow, nsmul_eq_mul, eval₂_mul]
  have : eval₂ θ val (p : MvPolynomial σ A) = 0 := by
    rw [← coe_eval₂Hom, map_natCast, CharP.cast_eq_zero]
  rw [this, zero_mul, zero_mul]

theorem directionalDeriv_rename (r : τ → σ) (P : MvPolynomial τ A) :
    directionalDeriv θ val w (rename r P) = directionalDeriv θ (val ∘ r) (w ∘ r) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, directionalDeriv_add, directionalDeriv_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, rename_X, directionalDeriv_mul, directionalDeriv_mul, hP, directionalDeriv_X, directionalDeriv_X, eval₂_rename, eval₂_X, eval₂_X]; rfl

theorem eval₂_map_and_directionalDeriv_map {B : Type*} [CommRing B] (f : A →+* B) (θ' : B →+* Ω) (g : Ω →+* Ω) (h : ∀ a, θ' (f a) = g (θ a))
    (P : MvPolynomial σ A) :
    eval₂ θ' (g ∘ val) (map f P) = g (eval₂ θ val P) ∧ directionalDeriv θ' (g ∘ val) (g ∘ w) (map f P) = g (directionalDeriv θ val w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [h]
  | add P Q hP hQ => simp [hP.1, hP.2, hQ.1, hQ.2]
  | mul_X P v hP => simp [hP.1, hP.2]
end

section
variable {κ : Subfield Ω} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']

noncomputable def evalSeries (φ : MvPowerSeries ν κ) (z : ν → Ω) : Ω := ∑' d : ν →₀ ℕ, (φ d : Ω) * ∏ i, z i ^ d i

noncomputable def evalPartialDeriv (φ : MvPowerSeries ν κ) (z : ν → Ω) (i : ν) : Ω :=
  ∑' d : ν →₀ ℕ, ((φ d : Ω) * (d i : Ω)) * ∏ i', z i' ^ ((d - Finsupp.single i 1 : ν →₀ ℕ) i')

def reindex (e : ν ≃ ν') (φ : MvPowerSeries ν κ) : MvPowerSeries ν' κ := fun d => φ (Finsupp.equivMapDomain e.symm d)

theorem evalSeries_reindex (e : ν ≃ ν') (φ : MvPowerSeries ν κ) (z : ν' → Ω) : evalSeries (reindex e φ) z = evalSeries φ (z ∘ e) := by
  unfold evalSeries
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun d => ?_
  have h1 : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft e d) = d := by ext x; simp
  simp only [reindex, h1]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun i => by simp).symm

theorem evalPartialDeriv_reindex (e : ν ≃ ν') (φ : MvPowerSeries ν κ) (z : ν' → Ω) (i : ν) :
    evalPartialDeriv (reindex e φ) z (e i) = evalPartialDeriv φ (z ∘ e) i := by
  unfold evalPartialDeriv
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun d => ?_
  have h1 : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft e d) = d := by ext x; simp
  simp only [reindex, h1]
  congr 1
  · simp
  · refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
    simp [Finsupp.single_apply]
end

section
variable {κ L : Subfield Ω} {ι ρ : Type} {ν : ρ → Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [∀ l, Fintype (ν l)] [∀ l, DecidableEq (ν l)]

noncomputable def evalVars (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ) (y : ι → Ω) : ι ⊕ ρ → Ω :=
  Sum.elim y fun l => evalSeries (φ l) fun i => y (arg l i)

noncomputable def tangentVector (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ) (y u : ι → Ω) : ι ⊕ ρ → Ω :=
  Sum.elim u fun l => ∑ i, evalPartialDeriv (φ l) (fun i => y (arg l i)) i * u (arg l i)

def IsNondegenerateZero (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ) (G : ι → MvPolynomial (ι ⊕ ρ) L) (y : ι → Ω)
    (Lc : Set Ω) : Prop :=
  (∀ j, y j ∈ Lc) ∧ (∀ l i, ‖y (arg l i)‖ < 1) ∧ (∀ j, eval₂ L.subtype (evalVars arg φ y) (G j) = 0) ∧
    ∀ u, (∀ j, directionalDeriv L.subtype (evalVars arg φ y) (tangentVector arg φ y u) (G j) = 0) → u = 0

theorem jacobian_mulVec (S : PowerSeriesSystem κ L) (y u : Fin S.m → Ω) (j : Fin S.m) :
    (S.jacobian y).mulVec u j = directionalDeriv L.subtype (evalVars S.arg S.φ y) (tangentVector S.arg S.φ y u) (S.G j) := by
  have hv : evalVars S.arg S.φ y = Sum.elim y (S.seriesValue y) := rfl
  rw [hv]
  unfold directionalDeriv
  rw [Fintype.sum_sum_type]
  simp only [Matrix.mulVec, dotProduct, PowerSeriesSystem.jacobian, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    tangentVector, Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_assoc (eval₂ _ _ _), ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (S.arg l i)]
  · rw [if_pos rfl]; rfl
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

theorem isSimpleZero_iff_isNondegenerateZero (S : PowerSeriesSystem κ L) (y : Fin S.m → Ω) :
    S.IsSimpleZero y ↔ IsNondegenerateZero S.arg S.φ S.G y (closure (L : Set Ω)) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h u hu
    by_contra hne
    refine h ⟨u, hne, funext fun j => ?_⟩
    rw [jacobian_mulVec, hu j]; rfl
  · rintro h ⟨u, hne, hu⟩
    refine hne (h u fun j => ?_)
    rw [← jacobian_mulVec, hu]; rfl

theorem mem_sharpClosure_of_isNondegenerateZero {arg : ∀ l, ν l → ι} {φ : ∀ l, MvPowerSeries (ν l) κ} {G : ι → MvPolynomial (ι ⊕ ρ) L} {y : ι → Ω}
    (hS : IsNondegenerateZero arg φ G y (closure (L : Set Ω))) (j : ι) : y j ∈ sharpClosure κ L := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (ι ≃ Fin m) := ⟨_, ⟨Fintype.equivFin ι⟩⟩
  obtain ⟨r, ⟨f⟩⟩ : ∃ r, Nonempty (ρ ≃ Fin r) := ⟨_, ⟨Fintype.equivFin ρ⟩⟩
  have hc : ∀ l, ∃ n, Nonempty (ν l ≃ Fin n) := fun l => ⟨_, ⟨Fintype.equivFin _⟩⟩
  choose n hn using hc
  have c := fun l => (hn l).some
  let arg' : ∀ l : Fin r, Fin (n (f.symm l)) → Fin m := fun l i => e (arg _ ((c _).symm i))
  let φ' : ∀ l : Fin r, MvPowerSeries (Fin (n (f.symm l))) κ := fun l => reindex (c _) (φ (f.symm l))
  let y' : Fin m → Ω := fun a => y (e.symm a)
  have hz : ∀ l, (fun i => y' (arg' l i)) ∘ c (f.symm l) = fun i => y (arg (f.symm l) i) := fun l => by
    funext i; simp [y', arg']
  have hval : evalVars arg' φ' y' ∘ Sum.map e f = evalVars arg φ y := by
    funext v
    rcases v with a | l
    · simp [evalVars, y']
    · have : ∀ l', evalVars arg' φ' y' (Sum.inr l') = evalVars arg φ y (Sum.inr (f.symm l')) := fun l' => by
        simp only [evalVars, Sum.elim_inr, φ']
        rw [evalSeries_reindex, hz]
      have h2 := this (f l)
      rw [Equiv.symm_apply_apply] at h2
      exact h2
  have htan : ∀ u, tangentVector arg' φ' y' u ∘ Sum.map e f = tangentVector arg φ y (u ∘ e) := by
    intro u
    funext v
    rcases v with a | l
    · rfl
    · have : ∀ l', tangentVector arg' φ' y' u (Sum.inr l') = tangentVector arg φ y (u ∘ e) (Sum.inr (f.symm l')) := fun l' => by
        simp only [tangentVector, Sum.elim_inr, φ']
        refine (Fintype.sum_equiv (c (f.symm l')) _ _ fun i => ?_).symm
        rw [evalPartialDeriv_reindex, hz]
        simp [arg']
      have h2 := this (f l)
      rw [Equiv.symm_apply_apply] at h2
      exact h2
  have hG : IsNondegenerateZero arg' φ' (fun a => rename (Sum.map e f) (G (e.symm a))) y' (closure (L : Set Ω)) := by
    refine ⟨fun a => hS.1 _, fun l i => ?_, fun a => ?_, fun u hu => ?_⟩
    · have := hS.2.1 (f.symm l) ((c _).symm i)
      simpa [y', arg'] using this
    · rw [eval₂_rename, hval]; exact hS.2.2.1 _
    · have h0 : u ∘ e = 0 := hS.2.2.2 _ fun a => by
        have := hu (e a)
        rwa [directionalDeriv_rename, hval, htan, Equiv.symm_apply_apply] at this
      funext a
      simpa using congrFun h0 (e.symm a)
  exact ⟨⟨m, r, fun l => n (f.symm l), arg', φ', fun a => rename (Sum.map e f) (G (e.symm a))⟩, y', e j,
    (isSimpleZero_iff_isNondegenerateZero ⟨m, r, fun l => n (f.symm l), arg', φ', _⟩ y').2 hG, by simp [y']⟩
end

end Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros

end NondegenerateZero

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

theorem sharpClosure_subset_closure : sharpClosure κ L ⊆ closure (L : Set Ω) := by
  rintro z ⟨S, y, j, h, rfl⟩; exact h.1 j

section
variable {ι ρ μ : Type} {ν : ρ → Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype μ] [DecidableEq μ]
  [∀ l, Fintype (ν l)] [∀ l, DecidableEq (ν l)]

theorem mem_sharpClosure_of_nondegenerate_zero_with_params (c : μ → Ω) (hc : ∀ m, c m ∈ sharpClosure κ L) (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ)
    (G : ι → MvPolynomial ((ι ⊕ ρ) ⊕ μ) L) (y : ι → Ω) (hy : ∀ j, y j ∈ closure (L : Set Ω))
    (hs : ∀ l i, ‖y (arg l i)‖ < 1) (h0 : ∀ j, eval₂ L.subtype (Sum.elim (evalVars arg φ y) c) (G j) = 0)
    (hi : ∀ u, (∀ j, directionalDeriv L.subtype (Sum.elim (evalVars arg φ y) c) (Sum.elim (tangentVector arg φ y u) 0) (G j) = 0) → u = 0)
    (j : ι) : y j ∈ sharpClosure κ L := by
  choose S Y J hS hJ using hc
  have hG := fun m => (isSimpleZero_iff_isNondegenerateZero (S m) (Y m)).1 (hS m)
  let ν' : (ρ ⊕ Σ m, Fin (S m).r) → Type := fun l => match l with
    | .inl l => ν l
    | .inr x => Fin ((S x.1).n x.2)
  letI : ∀ l, Fintype (ν' l) := fun l => match l with
    | .inl l => inferInstanceAs (Fintype (ν l))
    | .inr x => inferInstanceAs (Fintype (Fin ((S x.1).n x.2)))
  letI : ∀ l, DecidableEq (ν' l) := fun l => match l with
    | .inl l => inferInstanceAs (DecidableEq (ν l))
    | .inr x => inferInstanceAs (DecidableEq (Fin ((S x.1).n x.2)))
  let arg' : ∀ l, ν' l → ι ⊕ Σ m, Fin (S m).m := fun l => match l with
    | .inl l => fun i => .inl (arg l i)
    | .inr x => fun i => .inr ⟨x.1, (S x.1).arg x.2 i⟩
  let φ' : ∀ l, MvPowerSeries (ν' l) κ := fun l => match l with
    | .inl l => φ l
    | .inr x => (S x.1).φ x.2
  let y' : (ι ⊕ Σ m, Fin (S m).m) → Ω := Sum.elim y fun x => Y x.1 x.2
  let r₂ : (ι ⊕ ρ) ⊕ μ → (ι ⊕ Σ m, Fin (S m).m) ⊕ (ρ ⊕ Σ m, Fin (S m).r) :=
    Sum.elim (Sum.map .inl .inl) fun m => .inl (.inr ⟨m, J m⟩)
  let r : ∀ m, Fin (S m).m ⊕ Fin (S m).r → (ι ⊕ Σ m, Fin (S m).m) ⊕ (ρ ⊕ Σ m, Fin (S m).r) :=
    fun m => Sum.map (fun a => .inr ⟨m, a⟩) fun l => .inr ⟨m, l⟩
  have v₂ : evalVars arg' φ' y' ∘ r₂ = Sum.elim (evalVars arg φ y) c := by
    funext v
    rcases v with (a | l) | m
    · rfl
    · rfl
    · exact (hJ m).symm
  have vm : ∀ m, evalVars arg' φ' y' ∘ r m = evalVars (S m).arg (S m).φ (Y m) := fun m => by
    funext v
    rcases v with a | l <;> rfl
  have tm : ∀ u m, tangentVector arg' φ' y' u ∘ r m = tangentVector (S m).arg (S m).φ (Y m) fun a => u (.inr ⟨m, a⟩) := fun u m => by
    funext v
    rcases v with a | l <;> rfl
  have key : IsNondegenerateZero arg' φ' (Sum.elim (fun j => rename r₂ (G j)) fun x => rename (r x.1) ((S x.1).G x.2)) y'
      (closure (L : Set Ω)) := by
    refine ⟨?_, ?_, ?_, fun u hu => ?_⟩
    · rintro (a | x)
      · exact hy a
      · exact (hG x.1).1 x.2
    · rintro (l | x) i
      · exact hs l i
      · exact (hG x.1).2.1 x.2 i
    · rintro (a | x)
      · rw [Sum.elim_inl, eval₂_rename, v₂]; exact h0 a
      · rw [Sum.elim_inr, eval₂_rename, vm]; exact (hG x.1).2.2.1 x.2
    · have h1 : ∀ m a, u (.inr ⟨m, a⟩) = 0 := fun m a =>
        congrFun ((hG m).2.2.2 (fun a => u (.inr ⟨m, a⟩)) fun b => by
          have := hu (.inr ⟨m, b⟩)
          rwa [Sum.elim_inr, directionalDeriv_rename, vm, tm] at this) a
      have t₂ : tangentVector arg' φ' y' u ∘ r₂ = Sum.elim (tangentVector arg φ y fun a => u (.inl a)) 0 := by
        funext v
        rcases v with (a | l) | m
        · rfl
        · rfl
        · exact h1 m _
      have h2 := hi (fun a => u (.inl a)) fun b => by
        have := hu (.inl b)
        rwa [Sum.elim_inl, directionalDeriv_rename, v₂, t₂] at this
      funext v
      rcases v with a | x
      · exact congrFun h2 a
      · exact h1 x.1 x.2
  exact mem_sharpClosure_of_isNondegenerateZero key (.inl j)
end

theorem mem_sharpClosure_of_simple_root_of_one_unknown {μ : Type} [Fintype μ] [DecidableEq μ] (c : μ → Ω) (hc : ∀ m, c m ∈ sharpClosure κ L) (z : Ω)
    (hz : z ∈ closure (L : Set Ω)) (G : MvPolynomial ((Unit ⊕ Empty) ⊕ μ) L)
    (h0 : ∀ v : (Unit ⊕ Empty) → Ω, v (.inl ()) = z → eval₂ L.subtype (Sum.elim v c) G = 0)
    (hi : ∀ v w : (Unit ⊕ Empty) → Ω, v (.inl ()) = z → directionalDeriv L.subtype (Sum.elim v c) (Sum.elim w 0) G = 0 →
      w (.inl ()) = 0) : z ∈ sharpClosure κ L :=
  mem_sharpClosure_of_nondegenerate_zero_with_params (ι := Unit) (ρ := Empty) (ν := fun _ => Empty) c hc (fun l => l.elim) (fun l => l.elim) (fun _ => G) (fun _ => z)
    (fun _ => hz) (fun l => l.elim) (fun _ => h0 _ rfl) (fun u hu => funext fun _ => hi _ _ rfl (hu ())) ()

theorem mem_sharpClosure_of_mem {z : Ω} (hz : z ∈ L) : z ∈ sharpClosure κ L :=
  mem_sharpClosure_of_simple_root_of_one_unknown (μ := Empty) (fun m => m.elim) (fun m => m.elim) z (subset_closure hz) (X (.inl (.inl ())) - C ⟨z, hz⟩)
    (fun v hv => by simp [hv]) fun v w _ h => by simpa using h

theorem mem_closure_iff_mem_topologicalClosure {z : Ω} : z ∈ closure (L : Set Ω) ↔ z ∈ L.topologicalClosure := Iff.rfl

def sharpClosureSubfield (κ L : Subfield Ω) : Subfield Ω where
  carrier := sharpClosure κ L
  one_mem' := mem_sharpClosure_of_mem L.one_mem
  zero_mem' := mem_sharpClosure_of_mem L.zero_mem
  add_mem' := fun {a b} ha hb =>
    mem_sharpClosure_of_simple_root_of_one_unknown (μ := Bool) (fun m => cond m a b) (fun m => by cases m; exacts [hb, ha]) (a + b)
      (mem_closure_iff_mem_topologicalClosure.2 (add_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha)) (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure hb))))
      (X (.inl (.inl ())) - (X (.inr true) + X (.inr false))) (fun v hv => by simp [hv]) fun v w _ h => by simpa using h
  mul_mem' := fun {a b} ha hb =>
    mem_sharpClosure_of_simple_root_of_one_unknown (μ := Bool) (fun m => cond m a b) (fun m => by cases m; exacts [hb, ha]) (a * b)
      (mem_closure_iff_mem_topologicalClosure.2 (mul_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha)) (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure hb))))
      (X (.inl (.inl ())) - X (.inr true) * X (.inr false)) (fun v hv => by simp [hv]) fun v w _ h => by simpa using h
  neg_mem' := fun {a} ha =>
    mem_sharpClosure_of_simple_root_of_one_unknown (μ := Unit) (fun _ => a) (fun _ => ha) (-a) (mem_closure_iff_mem_topologicalClosure.2 (neg_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha))))
      (X (.inl (.inl ())) + X (.inr ())) (fun v hv => by simp [hv]) fun v w _ h => by simpa using h
  inv_mem' := fun a ha => by
    by_cases h0 : a = 0
    · rw [h0, inv_zero]; exact mem_sharpClosure_of_mem L.zero_mem
    · exact mem_sharpClosure_of_simple_root_of_one_unknown (μ := Unit) (fun _ => a) (fun _ => ha) a⁻¹ (mem_closure_iff_mem_topologicalClosure.2 (inv_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha))))
        (X (.inl (.inl ())) * X (.inr ()) - 1) (fun v hv => by simp [hv, h0]) fun v w _ h => by simpa [h0] using h

noncomputable def liftCoeffs {σ μ : Type} [Fintype σ] {A B : Type*} [CommRing A] [CommRing B] (P : MvPolynomial σ A)
    (a : P.support → μ) : MvPolynomial (σ ⊕ μ) B :=
  ∑ d : P.support, X (.inr (a d)) * ∏ v, X (.inl v) ^ (d : σ →₀ ℕ) v

theorem eq_sum_coeff_mul_prod_X_pow {σ : Type} [Fintype σ] {A : Type*} [CommRing A] (P : MvPolynomial σ A) :
    P = ∑ d : P.support, C (P.coeff d) * ∏ v, X v ^ (d : σ →₀ ℕ) v := by
  rw [Finset.sum_coe_sort P.support fun d => C (P.coeff d) * ∏ v, (X v : MvPolynomial σ A) ^ d v]
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _]

theorem eval_liftCoeffs_and_directionalDeriv_liftCoeffs {σ μ : Type} [Fintype σ] [DecidableEq σ] [Fintype μ] [DecidableEq μ] {A B : Type*} [CommRing A]
    [CommRing B] (θ : A →+* Ω) (θ' : B →+* Ω) (P : MvPolynomial σ A) (a : P.support → μ) (c : μ → Ω)
    (hc : ∀ d, c (a d) = θ (P.coeff d)) (v w : σ → Ω) :
    eval₂ θ' (Sum.elim v c) (liftCoeffs P a) = eval₂ θ v P ∧
      directionalDeriv θ' (Sum.elim v c) (Sum.elim w 0) (liftCoeffs P a) = directionalDeriv θ v w P := by
  have m1 : ∀ d : σ →₀ ℕ, (∏ x, (X (.inl x) : MvPolynomial (σ ⊕ μ) B) ^ d x) =
      rename Sum.inl (map (Int.castRingHom B) (∏ x, (X x : MvPolynomial σ ℤ) ^ d x)) := fun d => by simp
  have m2 : ∀ d : σ →₀ ℕ, (∏ x, (X x : MvPolynomial σ A) ^ d x) =
      map (Int.castRingHom A) (∏ x, (X x : MvPolynomial σ ℤ) ^ d x) := fun d => by simp
  have d1 := fun Q : MvPolynomial σ ℤ =>
    eval₂_map_and_directionalDeriv_map (Int.castRingHom Ω) v w (Int.castRingHom B) θ' (RingHom.id Ω) (fun a => by simp) Q
  have d2 := fun Q : MvPolynomial σ ℤ =>
    eval₂_map_and_directionalDeriv_map (Int.castRingHom Ω) v w (Int.castRingHom A) θ (RingHom.id Ω) (fun a => by simp) Q
  simp only [RingHom.coe_id, Function.id_comp, id] at d1 d2
  constructor
  · conv_rhs => rw [eq_sum_coeff_mul_prod_X_pow P]
    simp [liftCoeffs, eval₂_sum, eval₂_prod, hc]
  · conv_rhs => rw [eq_sum_coeff_mul_prod_X_pow P]
    rw [liftCoeffs, directionalDeriv_sum, directionalDeriv_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [directionalDeriv_mul, directionalDeriv_mul, directionalDeriv_X, directionalDeriv_C, eval₂_X, eval₂_C, m1, m2, directionalDeriv_rename, Sum.elim_comp_inl, Sum.elim_comp_inl,
      (d1 _).2, (d2 _).2]
    simp [hc]

theorem mem_sharpClosure_of_coeffs_subset_sharpClosure {ι ρ : Type} {ν : ρ → Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ l, Fintype (ν l)] [∀ l, DecidableEq (ν l)] {L' : Subfield Ω} (hL : (L' : Set Ω) ⊆ sharpClosure κ L)
    {arg : ∀ l, ν l → ι} {φ : ∀ l, MvPowerSeries (ν l) κ} {G : ι → MvPolynomial (ι ⊕ ρ) L'} {y : ι → Ω}
    (h : IsNondegenerateZero arg φ G y (closure (L : Set Ω))) (j : ι) : y j ∈ sharpClosure κ L := by
  classical
  let c : (Σ j, (G j).support) → Ω := fun x => ((G x.1).coeff x.2 : L')
  have sp := fun j => eval_liftCoeffs_and_directionalDeriv_liftCoeffs L'.subtype L.subtype (G j) (fun d => (⟨j, d⟩ : Σ j, (G j).support)) c fun _ => rfl
  refine mem_sharpClosure_of_nondegenerate_zero_with_params c (fun x => hL ((G x.1).coeff x.2).2) arg φ (fun j => liftCoeffs (G j) fun d => ⟨j, d⟩) y h.1 h.2.1
    (fun j => ?_) (fun u hu => h.2.2.2 u fun j => ?_) j
  · rw [(sp j _ 0).1]; exact h.2.2.1 j
  · rw [← (sp j _ _).2]; exact hu j

end Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
