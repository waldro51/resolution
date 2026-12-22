module

public import Desingularization.LogResolution.OrthonormalPBasis.CoeffPowRoot

@[expose] public section

section AdditivePolynomial

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

section
variable {κ : Type u} [Field κ] {σ : Type}

lemma algHom_apply_aeval {τ : Type} {B : Type*} [CommRing B] [Algebra κ B] (φ : MvPolynomial σ κ →ₐ[κ] B)
    (χ : τ → MvPolynomial σ κ) (q : MvPolynomial τ κ) :
    φ (aeval χ q) = aeval (fun j => φ (χ j)) q := by
  rw [← AlgHom.comp_apply, comp_aeval]

def IsAdditive (q : MvPolynomial σ κ) : Prop :=
  aeval (fun j => (X (Sum.inl j) + X (Sum.inr j) : MvPolynomial (σ ⊕ σ) κ)) q =
    rename Sum.inl q + rename Sum.inr q

lemma aeval_add_of_isAdditive {q : MvPolynomial σ κ} (hq : IsAdditive q) {R : Type*} [CommRing R] [Algebra κ R]
    (u v : σ → R) : aeval (u + v) q = aeval u q + aeval v q := by
  have h := congrArg (aeval (Sum.elim u v)) hq
  rw [map_add, aeval_rename, aeval_rename, algHom_apply_aeval] at h
  have e1 : (fun j => aeval (Sum.elim u v)
      (X (Sum.inl j) + X (Sum.inr j) : MvPolynomial (σ ⊕ σ) κ)) = u + v := by
    funext j; simp
  rw [e1] at h
  rw [h]; rfl

lemma isAdditive_aeval {τ : Type} (χ : τ → MvPolynomial σ κ) (hχ : ∀ j, IsAdditive (χ j))
    (q : MvPolynomial τ κ) (hq : IsAdditive q) : IsAdditive (aeval χ q) := by
  unfold IsAdditive
  rw [algHom_apply_aeval, algHom_apply_aeval (rename Sum.inl), algHom_apply_aeval (rename Sum.inr)]
  have e1 : (fun j => aeval (fun j => (X (Sum.inl j) + X (Sum.inr j) : MvPolynomial (σ ⊕ σ) κ))
      (χ j)) = (fun j => rename Sum.inl (χ j)) + (fun j => rename Sum.inr (χ j)) := by
    funext j; exact hχ j
  rw [e1, aeval_add_of_isAdditive hq]

lemma isAdditive_X (j : σ) : IsAdditive (X j : MvPolynomial σ κ) := by
  simp [IsAdditive]

lemma isAdditive_sub {q q' : MvPolynomial σ κ} (h : IsAdditive q) (h' : IsAdditive q') : IsAdditive (q - q') := by
  unfold IsAdditive at *; rw [map_sub, h, h', map_sub, map_sub]; ring

lemma isAdditive_C_mul {q : MvPolynomial σ κ} (h : IsAdditive q) (a : κ) : IsAdditive (C a * q) := by
  unfold IsAdditive at *; rw [map_mul, h, map_mul, map_mul]; simp; ring

lemma isAdditive_X_pow_prime_pow {p : ℕ} [Fact p.Prime] [CharP κ p] (j : σ) (k : ℕ) :
    IsAdditive (X j ^ p ^ k : MvPolynomial σ κ) := by
  unfold IsAdditive
  simp only [map_pow, aeval_X, rename_X]
  exact add_pow_char_pow (X (Sum.inl j) : MvPolynomial (σ ⊕ σ) κ) (X (Sum.inr j)) p k

end

section
variable (p : ℕ) {κ : Type u} [Field κ]

lemma map_evalAdditivePolynomial {σ : Type} {B : Type u} [CommRing B] [Algebra κ B] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (φ : MvPolynomial σ κ →ₐ[κ] B) (y : Fin r → MvPolynomial σ κ) :
    φ (evalAdditivePolynomial p d α y) = evalAdditivePolynomial p d α (fun l => φ (y l)) := by
  simp [evalAdditivePolynomial, map_sum, map_mul, map_pow]

def HasAdditiveNormalForm {s : ℕ} (L : MvPolynomial (Fin s) κ) : Prop :=
  ∃ (r e : ℕ) (ψ : Fin (r + e) → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin (r + e)) κ)
    (d' : Fin r → ℕ) (α' : Fin r → ℕ → κ), 0 < r ∧ r + e = s ∧ IsAnisotropicPrincipalPart p d' α' ∧
    (∀ i, aeval ψ' (ψ i) = X i) ∧ (∀ i, aeval ψ (ψ' i) = X i) ∧ (∀ i, IsAdditive (ψ i)) ∧
    L = evalAdditivePolynomial p d' α' (fun l => ψ (Fin.castAdd e l))

lemma hasAdditiveNormalForm_aeval_of_isAdditive {s : ℕ} (L : MvPolynomial (Fin s) κ) (hL : HasAdditiveNormalForm p L) (χ φ : Fin s → MvPolynomial (Fin s) κ)
    (h1 : ∀ i, aeval φ (χ i) = X i) (h2 : ∀ i, aeval χ (φ i) = X i) (hχ : ∀ i, IsAdditive (χ i)) :
    HasAdditiveNormalForm p (aeval χ L) := by
  obtain ⟨r, e, ψ, ψ', d', α', hr, hre, hA, hi1, hi2, hadd, hLe⟩ := hL
  refine ⟨r, e, fun i => aeval χ (ψ i), fun i => aeval ψ' (φ i), d', α', hr, hre, hA, ?_, ?_,
    fun i => isAdditive_aeval χ hχ _ (hadd i), ?_⟩
  · intro i
    rw [algHom_apply_aeval]
    have : (fun j => aeval (fun i => aeval ψ' (φ i)) (χ j)) = ψ' := by
      funext j; rw [← algHom_apply_aeval (aeval ψ') φ (χ j), h1, aeval_X]
    rw [this, hi1]
  · intro i
    rw [algHom_apply_aeval]
    have : (fun j => aeval (fun i => aeval χ (ψ i)) (ψ' j)) = χ := by
      funext j; rw [← algHom_apply_aeval (aeval χ) ψ (ψ' j), hi2, aeval_X]
    rw [this, h2]
  · rw [hLe, map_evalAdditivePolynomial]

end
end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end AdditivePolynomial

section AnisotropicNormalForm

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

def VariableOccurs (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) : Prop := ∃ i ≤ d l, α l i ≠ 0

lemma sum_eq_sum_equivFin_of_support_subset {M : Type*} [AddCommMonoid M] (S : Finset (Fin s)) (g : Fin s → M)
    (hg : ∀ l, l ∉ S → g l = 0) : ∑ l, g l = ∑ l' : Fin S.card, g (S.equivFin.symm l') := by
  rw [Equiv.sum_comp S.equivFin.symm (fun x => g x), Finset.sum_coe_sort S g]
  exact (Finset.sum_subset (Finset.subset_univ S) (fun l _ h => hg l h)).symm

lemma hasAdditiveNormalForm_of_anisotropic (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (hnz : ∃ l, VariableOccurs d α l)
    (hAn : ∀ x : Fin s → κ, (∀ l, ¬ VariableOccurs d α l → x l = 0) →
      ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0) :
    HasAdditiveNormalForm p (evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ)) := by
  classical
  set S := Finset.univ.filter (VariableOccurs d α) with hS
  have hmem : ∀ l, l ∈ S ↔ VariableOccurs d α l := fun l => by simp [hS]
  set r := S.card
  have hr : r ≤ s := by
    have := Finset.card_le_univ S; simpa using this
  set e := s - r
  have hc : Fintype.card {x // x ∉ S} = e := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let eS : S ≃ Fin r := S.equivFin
  let eC : {x // x ∉ S} ≃ Fin e := Fintype.equivFinOfCardEq hc
  let π : Fin s ≃ Fin (r + e) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eS eC).trans finSumFinEquiv)
  set u : Fin r → Fin s := fun l => (S.equivFin.symm l : Fin s) with hu
  have hπ : ∀ l, π.symm (Fin.castAdd e l) = u l := by
    intro l; simp [π, eS, u]
  have huS : ∀ l, VariableOccurs d α (u l) := fun l => (hmem _).1 (S.equivFin.symm l).2
  refine ⟨r, e, fun i => X (π.symm i), fun j => X (π j), fun l => d (u l), fun l => α (u l),
    ?_, ?_, ?_, ?_, ?_, fun i => isAdditive_X _, ?_⟩
  · obtain ⟨l, hl⟩ := hnz
    exact Finset.card_pos.2 ⟨l, (hmem l).2 hl⟩
  · omega
  · intro x hx
    let y : Fin s → κ := fun l => if h : l ∈ S then x (S.equivFin ⟨l, h⟩) else 0
    have hy0 : ∀ l, ¬ VariableOccurs d α l → y l = 0 := fun l hl => by
      simp only [y]; rw [dif_neg (fun h => hl ((hmem l).1 h))]
    have hyu : ∀ l', y (u l') = x l' := fun l' => by
      simp only [y, u]; rw [dif_pos (S.equivFin.symm l').2]; simp
    have hsum : ∑ l, α l (d l) * y l ^ p ^ d l = 0 := by
      rw [sum_eq_sum_equivFin_of_support_subset S]
      · refine (Finset.sum_congr rfl fun l' _ => ?_).trans hx
        show _ = α (u l') (d (u l')) * x l' ^ p ^ d (u l')
        rw [← hyu l']
      · intro l hl
        rw [hy0 l (fun h => hl ((hmem l).2 h)), zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    have := hAn y hy0 hsum
    funext l'; rw [← hyu l', this]; rfl
  · intro i; simp
  · intro i; simp
  · simp only [hπ]
    unfold evalAdditivePolynomial
    rw [sum_eq_sum_equivFin_of_support_subset S]
    intro l hl
    have hna : ¬ VariableOccurs d α l := fun h => hl ((hmem l).2 h)
    refine Finset.sum_eq_zero fun i hi => ?_
    have : α l i = 0 := by
      by_contra h; exact hna ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), h⟩
    rw [this, map_zero, zero_mul]

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end AnisotropicNormalForm

section AdditiveCoordinateChange

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

noncomputable def coordinateChange (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (l : Fin s) :
    MvPolynomial (Fin s) κ :=
  (if l = l₀ then 0 else X l) + C (x l) * X l₀ ^ p ^ (d l₀ - d l)

noncomputable def coordinateChangeInv (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (l : Fin s) :
    MvPolynomial (Fin s) κ :=
  if l = l₀ then C (x l₀)⁻¹ * X l₀ else
    X l - C (x l * (x l₀)⁻¹ ^ p ^ (d l₀ - d l)) * X l₀ ^ p ^ (d l₀ - d l)

variable {p}

lemma isAdditive_coordinateChangeInv (d : Fin s → ℕ) (x : Fin s → κ) (l₀ i : Fin s) : IsAdditive (coordinateChangeInv p d x l₀ i) := by
  unfold coordinateChangeInv
  split_ifs
  · exact isAdditive_C_mul (isAdditive_X _) _
  · exact isAdditive_sub (isAdditive_X _) (isAdditive_C_mul (isAdditive_X_pow_prime_pow (p := p) _ _) _)

lemma aeval_coordinateChange_coordinateChangeInv (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (h0 : x l₀ ≠ 0) (i : Fin s) :
    aeval (coordinateChange p d x l₀) (coordinateChangeInv p d x l₀ i) = X i := by
  have hinv : ∀ q : ℕ, (C (x l₀)⁻¹ : MvPolynomial (Fin s) κ) ^ q * C (x l₀) ^ q = 1 := by
    intro q; rw [← mul_pow, ← C_mul, inv_mul_cancel₀ h0, C_1, one_pow]
  have hl₀ : coordinateChange p d x l₀ l₀ = C (x l₀) * X l₀ := by simp [coordinateChange]
  unfold coordinateChangeInv
  split_ifs with hi
  · subst hi
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, hl₀]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
  · simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hl₀, C_mul, C_pow]
    simp only [coordinateChange, if_neg hi, zero_add]
    linear_combination (-(C (x i) * X l₀ ^ p ^ (d l₀ - d i))) * hinv (p ^ (d l₀ - d i))

lemma aeval_coordinateChangeInv_coordinateChange (d : Fin s → ℕ) (x : Fin s → κ) (l₀ : Fin s) (h0 : x l₀ ≠ 0) (i : Fin s) :
    aeval (coordinateChangeInv p d x l₀) (coordinateChange p d x l₀ i) = X i := by
  have hc : coordinateChangeInv p d x l₀ l₀ = C (x l₀)⁻¹ * X l₀ := by simp [coordinateChangeInv]
  unfold coordinateChange
  split_ifs with hi
  · subst hi
    simp only [map_add, map_zero, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hc,
      Nat.sub_self, pow_zero, pow_one, zero_add]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h0, C_1, one_mul]
  · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq, hc]
    simp only [coordinateChangeInv, if_neg hi, C_mul, C_pow]
    ring

variable (p) in
noncomputable def pivotCoeff (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s) (k : ℕ) : κ :=
  ∑ l, if d l₀ - d l ≤ k then α l (k - (d l₀ - d l)) * x l ^ p ^ (k - (d l₀ - d l)) else 0

noncomputable def additiveComponent (p : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s)
    (t : MvPolynomial (Fin s) κ) : MvPolynomial (Fin s) κ :=
  ∑ i ∈ Finset.range (d l + 1), C (α l i) * t ^ p ^ i

lemma evalAdditivePolynomial_eq_sum_additiveComponent (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (y : Fin s → MvPolynomial (Fin s) κ) :
    evalAdditivePolynomial p d α y = ∑ l, additiveComponent p d α l (y l) := by
  simp [evalAdditivePolynomial, additiveComponent, algebraMap_eq]

lemma additiveComponent_add (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (a b : MvPolynomial (Fin s) κ) :
    additiveComponent p d α l (a + b) = additiveComponent p d α l a + additiveComponent p d α l b := by
  simp only [additiveComponent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char_pow, mul_add]

lemma additiveComponent_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) : additiveComponent p d α l 0 = 0 := by
  simp [additiveComponent, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

lemma sum_range_eq_sum_range_add_of_eq_zero {M : Type*} [AddCommMonoid M] (e n : ℕ) (f g : ℕ → M) (hg0 : ∀ k < e, g k = 0)
    (hg : ∀ i, g (e + i) = f i) :
    ∑ i ∈ Finset.range n, f i = ∑ k ∈ Finset.range (e + n), g k := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => hg0 k (Finset.mem_range.1 hk)), zero_add]
  exact Finset.sum_congr rfl fun i _ => (hg i).symm

lemma additiveComponent_C_mul_X_pow (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ l : Fin s)
    (hmax : x l ≠ 0 → d l ≤ d l₀) :
    additiveComponent p d α l (C (x l) * X l₀ ^ p ^ (d l₀ - d l)) = ∑ k ∈ Finset.range (d l₀ + 1),
      C (if d l₀ - d l ≤ k then α l (k - (d l₀ - d l)) * x l ^ p ^ (k - (d l₀ - d l)) else 0) *
        X l₀ ^ p ^ k := by
  have hq : ∀ i, p ^ i ≠ 0 := fun i => pow_ne_zero _ hp.out.ne_zero
  by_cases hx : x l = 0
  · rw [hx]
    simp only [additiveComponent, map_zero, zero_mul, zero_pow (hq _), mul_zero, ite_self, Finset.sum_const_zero]
  · have hle := hmax hx
    have he : d l₀ + 1 = (d l₀ - d l) + (d l + 1) := by omega
    rw [he, additiveComponent]
    apply sum_range_eq_sum_range_add_of_eq_zero
    · intro k hk; rw [if_neg (by omega), C_0, zero_mul]
    · intro i
      rw [if_pos (by omega), Nat.add_sub_cancel_left, mul_pow, ← pow_mul, ← pow_add, C_mul, C_pow]
      ring

lemma pivotCoeff_eq_zero_of_sum_eq_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀) (hiso : ∑ l, α l (d l) * x l ^ p ^ d l = 0) :
    pivotCoeff p d α x l₀ (d l₀) = 0 := by
  rw [← hiso, pivotCoeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (Nat.sub_le _ _)]
  by_cases hx : x l = 0
  · simp [hx, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  · rw [Nat.sub_sub_self (hmax l hx)]

lemma sum_eq_sum_ite_add {M : Type*} [AddCommMonoid M] (l₀ : Fin s) (f : Fin s → M) :
    ∑ l, f l = (∑ l, if l = l₀ then 0 else f l) + f l₀ := by
  have : ∀ l, f l = (if l = l₀ then 0 else f l) + (if l = l₀ then f l₀ else 0) := by
    intro l; split_ifs with h <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl fun l _ => this l]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, if_pos (Finset.mem_univ _)]

noncomputable def reducedDegrees (d : Fin s → ℕ) (l₀ : Fin s) : Fin s → ℕ := fun l => if l = l₀ then d l₀ - 1 else d l

variable (p) in
noncomputable def reducedCoeffs (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s) :
    Fin s → ℕ → κ := fun l => if l = l₀ then pivotCoeff p d α x l₀ else α l

lemma evalAdditivePolynomial_coordinateChange (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀) (hiso : ∑ l, α l (d l) * x l ^ p ^ d l = 0) :
    evalAdditivePolynomial p d α (coordinateChange p d x l₀) = evalAdditivePolynomial p (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) X := by
  rw [evalAdditivePolynomial_eq_sum_additiveComponent, evalAdditivePolynomial_eq_sum_additiveComponent]
  simp only [coordinateChange, additiveComponent_add]
  rw [Finset.sum_add_distrib, sum_eq_sum_ite_add l₀ (fun l => additiveComponent p (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) l (X l))]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact additiveComponent_zero _ _ _
    · simp [additiveComponent, reducedDegrees, reducedCoeffs, h]
  · rw [Finset.sum_congr rfl fun l _ => additiveComponent_C_mul_X_pow d α x l₀ l (hmax l), Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum]
    have hb := pivotCoeff_eq_zero_of_sum_eq_zero d α x l₀ hmax hiso
    simp only [additiveComponent, reducedDegrees, reducedCoeffs, if_true]
    change ∑ k ∈ Finset.range (d l₀ + 1), C (pivotCoeff p d α x l₀ k) * X l₀ ^ p ^ k = _
    rcases Nat.eq_zero_or_pos (d l₀) with h0 | h0
    · rw [h0]
    · rw [Finset.sum_range_succ, show d l₀ - 1 + 1 = d l₀ by omega, hb, C_0, zero_mul, add_zero]

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end AdditiveCoordinateChange

section OccurringVariables

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

open Classical in
noncomputable def occurringDegreeSum (d : Fin s → ℕ) (α : Fin s → ℕ → κ) : ℕ :=
  ∑ l, if VariableOccurs d α l then d l + 1 else 0

lemma occurringDegreeSum_reduced_lt (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (x : Fin s → κ) (l₀ : Fin s)
    (hx0 : ∀ l, ¬ VariableOccurs d α l → x l = 0) (hxl₀ : x l₀ ≠ 0) (hb : pivotCoeff p d α x l₀ (d l₀) = 0) :
    occurringDegreeSum (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) < occurringDegreeSum d α := by
  classical
  unfold occurringDegreeSum
  apply Finset.sum_lt_sum
  · intro l _
    by_cases h : l = l₀
    · subst h
      have ha : VariableOccurs d α l := by by_contra hc; exact hxl₀ (hx0 _ hc)
      rw [if_pos ha]
      split_ifs <;> simp [reducedDegrees] <;> omega
    · have e1 : VariableOccurs (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) l ↔ VariableOccurs d α l := by simp [VariableOccurs, reducedDegrees, reducedCoeffs, h]
      simp only [e1, reducedDegrees, if_neg h, le_refl]
  · refine ⟨l₀, Finset.mem_univ _, ?_⟩
    have ha : VariableOccurs d α l₀ := by by_contra hc; exact hxl₀ (hx0 _ hc)
    rw [if_pos ha]
    split_ifs with h2
    · obtain ⟨i, hi, hne⟩ := h2
      simp only [reducedDegrees, reducedCoeffs, if_true] at hi hne ⊢
      rcases Nat.eq_zero_or_pos (d l₀) with h0 | h0
      · exfalso; apply hne; rw [show i = d l₀ by omega]; exact hb
      · omega
    · omega

lemma evalAdditivePolynomial_eq_zero_of_not_variableOccurs (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (h : ∀ l, ¬ VariableOccurs d α l) {R : Type u}
    [CommRing R] [Algebra κ R] (y : Fin s → R) : evalAdditivePolynomial p d α y = 0 := by
  unfold evalAdditivePolynomial
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => ?_
  have : α l i = 0 := by
    by_contra hc; exact h l ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), hc⟩
  rw [this, map_zero, zero_mul]

lemma coeff_evalAdditivePolynomial_X (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (i : ℕ) (hi : i ≤ d l) :
    AddMonoidAlgebra.coeff (evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ)) (Finsupp.single l (p ^ i)) = α l i := by
  classical
  have hq : ∀ j, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.out.ne_zero
  unfold evalAdditivePolynomial
  simp only [algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_sum, coeff_monomial, mul_one]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg]
    intro h
    rw [Finsupp.single_eq_single_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hj (Nat.pow_right_injective hp.out.two_le h)
    · exact hq _ h
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro h
    rw [Finsupp.single_eq_single_iff] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hl' h
    · exact hq _ h
  · intro h; exact absurd (Finset.mem_univ l) h

lemma evalAdditivePolynomial_X_ne_zero (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) (h : VariableOccurs d α l) :
    evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ) ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := h
  intro h0; apply hne
  rw [← coeff_evalAdditivePolynomial_X d α l i hi, h0, MvPolynomial.coeff_zero, Finsupp.zero_apply]

theorem hasAdditiveNormalForm_of_exists_variableOccurs : ∀ (n : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ), occurringDegreeSum d α ≤ n → (∃ l, VariableOccurs d α l) →
    HasAdditiveNormalForm p (evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d α hμ hnz
  by_cases hAn : ∀ x : Fin s → κ, (∀ l, ¬ VariableOccurs d α l → x l = 0) →
      ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0
  · exact hasAdditiveNormalForm_of_anisotropic d α hnz hAn
  · push Not at hAn
    obtain ⟨x, hx0, hiso, hxne⟩ := hAn
    classical
    have hT : (Finset.univ.filter fun l => x l ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hxne
      exact ⟨l, by simpa using hl⟩
    obtain ⟨l₀, hl₀, hmax'⟩ := Finset.exists_max_image _ d hT
    have hxl₀ : x l₀ ≠ 0 := by simpa using hl₀
    have hmax : ∀ l, x l ≠ 0 → d l ≤ d l₀ := fun l hl => hmax' l (by simpa using hl)
    have heq := evalAdditivePolynomial_coordinateChange d α x l₀ hmax hiso
    have hb := pivotCoeff_eq_zero_of_sum_eq_zero d α x l₀ hmax hiso
    have hlt := occurringDegreeSum_reduced_lt d α x l₀ hx0 hxl₀ hb
    have hback : aeval (coordinateChangeInv p d x l₀) (evalAdditivePolynomial p (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) (X : Fin s → MvPolynomial (Fin s) κ)) =
        evalAdditivePolynomial p d α (X : Fin s → MvPolynomial (Fin s) κ) := by
      rw [← heq, map_evalAdditivePolynomial]
      congr 1; funext l; exact aeval_coordinateChangeInv_coordinateChange d x l₀ hxl₀ l
    have hnz₂ : ∃ l, VariableOccurs (reducedDegrees d l₀) (reducedCoeffs p d α x l₀) l := by
      by_contra hno
      push Not at hno
      obtain ⟨l, hl⟩ := hnz
      apply evalAdditivePolynomial_X_ne_zero d α l hl
      rw [← hback, evalAdditivePolynomial_eq_zero_of_not_variableOccurs _ _ hno, map_zero]
    have hG := ih _ (lt_of_lt_of_le hlt hμ) _ _ le_rfl hnz₂
    have hG2 := hasAdditiveNormalForm_aeval_of_isAdditive p _ hG (coordinateChangeInv p d x l₀) (coordinateChange p d x l₀) (aeval_coordinateChange_coordinateChangeInv d x l₀ hxl₀)
      (aeval_coordinateChangeInv_coordinateChange d x l₀ hxl₀) (isAdditive_coordinateChangeInv d x l₀)
    rwa [hback] at hG2

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end OccurringVariables

section AdditiveNormalForm

open MvPolynomial Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem additivePolynomialNormalForm {p : ℕ} [Fact p.Prime] : AdditivePolynomialNormalForm.{u} p := by
  intro κ _ _ s d α hnz
  obtain ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, hadd, hL⟩ :=
    hasAdditiveNormalForm_of_exists_variableOccurs (p := p) (occurringDegreeSum d α) d α le_rfl (by obtain ⟨l, i, hi, h⟩ := hnz; exact ⟨l, i, hi, h⟩)
  refine ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, fun R _ _ y y' =>
    ⟨fun i => aeval_add_of_isAdditive (hadd i) y y', ?_⟩⟩
  have key := congrArg (aeval y) hL
  rw [map_evalAdditivePolynomial, map_evalAdditivePolynomial] at key
  simpa using key

end Desingularization.LogResolution.AdditivePolynomials

end AdditiveNormalForm
