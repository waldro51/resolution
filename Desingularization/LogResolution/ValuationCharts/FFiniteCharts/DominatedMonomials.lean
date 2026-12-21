module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts

@[expose] public section

section MonomialDivisibility

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : ValuationChart w K)

def XDvdInRing (i : Fin C.r) (f : Ω) : Prop := ∃ a ∈ C.R, f = a * C.x i

theorem memIdealSpan_singleton_iff (i : Fin C.r) (f : Ω) :
    MemIdealSpan C.R (fun j : ({Sum.inl i} : Finset (Fin C.r ⊕ Fin C.c)) => C.params j) f ↔ XDvdInRing C i f := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a ⟨Sum.inl i, Finset.mem_singleton_self _⟩, ha _, ?_⟩
    rw [Fintype.sum_eq_single ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      (fun j hj => absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj)]
    rfl
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ => a, fun _ => ha, ?_⟩
    rw [Fintype.sum_eq_single ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      (fun j hj => absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj)]
    rfl

theorem xDvdInRing_or_of_mul (hC : CoordIdealIsPrime k Ω w) {i : Fin C.r} {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R)
    (h : XDvdInRing C i (f * g)) : XDvdInRing C i f ∨ XDvdInRing C i g := by
  have := (hC K C {Sum.inl i}).1 f hf g hg
  rw [memIdealSpan_singleton_iff, memIdealSpan_singleton_iff, memIdealSpan_singleton_iff] at this
  exact this h

theorem not_xDvdInRing_of_ne (hC : CoordIdealIsPrime k Ω w) {i j : Fin C.r} (hij : j ≠ i) : ¬ XDvdInRing C i (C.x j) := by
  have := (hC K C {Sum.inl i}).2 (Sum.inl j) (by simpa using hij)
  rw [memIdealSpan_singleton_iff] at this
  exact this

theorem not_xDvdInRing_one (i : Fin C.r) : ¬ XDvdInRing C i 1 := by
  rintro ⟨a, ha, h⟩
  have h1 := congrArg w h
  rw [map_one, map_mul] at h1
  have hlt : w a * w (C.x i) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by simp) (C.valuation_le_one ha)) (C.x_mem i).2
  exact hlt.ne h1.symm

theorem xDvdInRing_mul_left {i : Fin C.r} {f : Ω} (g : Ω) (hg : g ∈ C.R) (h : XDvdInRing C i f) : XDvdInRing C i (g * f) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨g * a, mul_mem hg ha, by ring⟩

theorem ne_zero_and_xDvdInRing_of_pow (hC : CoordIdealIsPrime k Ω w) {i j : Fin C.r} (n : ℕ) (h : XDvdInRing C i (C.x j ^ n)) :
    n ≠ 0 ∧ XDvdInRing C i (C.x j) := by
  induction n with
  | zero => rw [pow_zero] at h; exact absurd h (not_xDvdInRing_one C i)
  | succ n ih =>
    refine ⟨n.succ_ne_zero, ?_⟩
    rw [pow_succ] at h
    rcases xDvdInRing_or_of_mul C hC (pow_mem (C.x_mem j).1 n) (C.x_mem j).1 h with h | h
    · exact (ih h).2
    · exact h

theorem exists_xDvdInRing_of_prod (hC : CoordIdealIsPrime k Ω w) {i : Fin C.r} (s : Finset (Fin C.r)) (n : Fin C.r → ℕ)
    (h : XDvdInRing C i (∏ j ∈ s, C.x j ^ n j)) : ∃ j ∈ s, n j ≠ 0 ∧ XDvdInRing C i (C.x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact absurd h (not_xDvdInRing_one C i)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases xDvdInRing_or_of_mul C hC (pow_mem (C.x_mem a).1 _) (prod_mem fun j _ => pow_mem (C.x_mem j).1 _) h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, ne_zero_and_xDvdInRing_of_pow C hC _ h⟩
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

theorem exponent_nonneg_of_prod_mem (hC : CoordIdealIsPrime k Ω w) (a : Fin C.r → ℤ) (h : (∏ i, C.x i ^ a i) ∈ C.R)
    (i : Fin C.r) : 0 ≤ a i := by
  by_contra hi
  replace hi := lt_of_not_ge hi
  have hpq : (∏ j, C.x j ^ a j) = (∏ j, C.x j ^ (a j).toNat) / ∏ j, C.x j ^ (-a j).toNat := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (C.monomialCoords_ne_zero j)]
    congr 1
    omega
  have hq0 : (∏ j, C.x j ^ (-a j).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.monomialCoords_ne_zero j)
  have hP : (∏ j, C.x j ^ (a j).toNat) = (∏ j, C.x j ^ a j) * ∏ j, C.x j ^ (-a j).toNat := by
    rw [hpq, div_mul_cancel₀ _ hq0]
  have hd : XDvdInRing C i (∏ j, C.x j ^ (a j).toNat) := by
    rw [hP]
    apply xDvdInRing_mul_left C _ h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    obtain ⟨n, hn⟩ : ∃ n, (-a i).toNat = n + 1 := ⟨(-a i).toNat - 1, by omega⟩
    rw [hn]
    refine ⟨C.x i ^ n * ∏ j ∈ Finset.univ.erase i, C.x j ^ (-a j).toNat,
      mul_mem (pow_mem (C.x_mem i).1 _) (prod_mem fun j _ => pow_mem (C.x_mem j).1 _), ?_⟩
    ring
  obtain ⟨j, -, hj, hdj⟩ := exists_xDvdInRing_of_prod C hC _ _ hd
  by_cases hji : j = i
  · subst hji; omega
  · exact not_xDvdInRing_of_ne C hC hji hdj

theorem valuation_eq_one_of_mul {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R) (h : w (f * g) = 1) : w f = 1 := by
  rw [map_mul] at h
  refine le_antisymm (C.valuation_le_one hf) ?_
  rw [← h]
  exact mul_le_of_le_one_right (by simp) (C.valuation_le_one hg)

theorem ne_zero_of_valuation_eq_one {e : Ω} (he1 : w e = 1) : e ≠ 0 := fun h0 => by simp [h0] at he1

theorem isMonomial_of_mul_eq_unit_mul_prod (hC : CoordIdealIsPrime k Ω w) : ∀ (n : ℕ) (f g e : Ω) (a : Fin C.r → ℕ),
    f ∈ C.R → g ∈ C.R → e ∈ C.R → w e = 1 → ∑ i, a i = n → f * g = e * ∏ i, C.x i ^ a i →
    C.IsMonomial f := by
  intro n
  induction n with
  | zero =>
    intro f g e a hf hg he he1 hn h
    have ha : ∀ i, a i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
    simp only [ha, pow_zero, Finset.prod_const_one, mul_one] at h
    exact C.isMonomial_of_valuation_eq_one hf (valuation_eq_one_of_mul C hf hg (by rw [h, he1]))
  | succ n ih =>
    intro f g e a hf hg he he1 hn h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      simp [hc] at hn
    classical
    let a' : Fin C.r → ℕ := a - Pi.single i 1
    have haa : a = a' + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [a']; omega
      · simp [a', hj]
    have hsum : ∑ j, a' j = n := by
      have : ∑ j, a j = ∑ j, a' j + 1 := by
        conv_lhs => rw [haa]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib]
        simp
      omega
    have hprod : (∏ j, C.x j ^ a j) = (∏ j, C.x j ^ a' j) * C.x i := by
      conv_lhs => rw [haa]
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
      simp
    rw [hprod, ← mul_assoc] at h
    have hR' : e * ∏ j, C.x j ^ a' j ∈ C.R := mul_mem he (prod_mem fun j _ => pow_mem (C.x_mem j).1 _)
    rcases xDvdInRing_or_of_mul C hC hf hg ⟨_, hR', h⟩ with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · have h' : b * g = e * ∏ j, C.x j ^ a' j := by
        apply mul_right_cancel₀ (C.monomialCoords_ne_zero i)
        rw [← h]; ring
      exact (ih b g e a' hb hg he he1 hsum h').mul (C.isMonomial_monomialCoords i)
    · have h' : f * b = e * ∏ j, C.x j ^ a' j := by
        apply mul_right_cancel₀ (C.monomialCoords_ne_zero i)
        rw [← h]; ring
      exact ih f b e a' hf hb he he1 hsum h'

theorem isMonomial_of_mul (hC : CoordIdealIsPrime k Ω w) {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R)
    (h : C.IsMonomial (f * g)) : C.IsMonomial f := by
  obtain ⟨e, he, he1, a, hfg⟩ := h
  have hmem : (∏ i, C.x i ^ a i) ∈ C.R := by
    rw [show (∏ i, C.x i ^ a i) = e⁻¹ * (f * g) by rw [hfg, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one he1)]]
    exact mul_mem (C.inv_mem he he1) (mul_mem hf hg)
  have ha := exponent_nonneg_of_prod_mem C hC a hmem
  refine isMonomial_of_mul_eq_unit_mul_prod C hC _ f g e (fun i => (a i).toNat) hf hg he he1 rfl ?_
  rw [hfg]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem exists_prod_monomialCoords_pow_div_mem (hC : CoordIdealIsPrime k Ω w) {b : Ω} (hb : b ∈ C.R) (h : C.IsMonomial b) :
    ∃ N : ℕ, (∏ i, C.x i) ^ N / b ∈ C.R := by
  obtain ⟨e, he, he1, a, rfl⟩ := h
  have e0 := ne_zero_of_valuation_eq_one he1
  have hmem : (∏ i, C.x i ^ a i) ∈ C.R := by
    rw [show (∏ i, C.x i ^ a i) = e⁻¹ * (e * ∏ i, C.x i ^ a i) by rw [inv_mul_cancel_left₀ e0]]
    exact mul_mem (C.inv_mem he he1) hb
  have ha := exponent_nonneg_of_prod_mem C hC a hmem
  refine ⟨∑ i, (a i).toNat, ?_⟩
  have hle : ∀ i, (a i).toNat ≤ ∑ j, (a j).toNat :=
    fun i => Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hP : (∏ i, C.x i ^ a i) = ∏ i, C.x i ^ (a i).toNat :=
    Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]
  have hM0 : (∏ i, C.x i ^ (a i).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.monomialCoords_ne_zero j)
  have hN : (∏ i, C.x i) ^ (∑ j, (a j).toNat) =
      (∏ i, C.x i ^ (∑ j, (a j).toNat - (a i).toNat)) * ∏ i, C.x i ^ (a i).toNat := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hle i)]
  rw [hP, hN, mul_comm e, mul_comm _ e, mul_div_mul_right _ _ hM0, div_eq_mul_inv]
  exact mul_mem (prod_mem fun i _ => pow_mem (C.x_mem i).1 _) (C.inv_mem he he1)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

end MonomialDivisibility

section DominatedMonomials

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem laurentMonomial_sum {ι κ : Type} [Fintype ι] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (s : Finset κ)
    (A : κ → ι → ℤ) : laurentMonomial u (∑ j ∈ s, A j) = ∏ j ∈ s, laurentMonomial u (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hu, ih]

variable {C C' : ValuationChart w K}

theorem exists_unit_mul_laurentMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') :
    ∃ (e : Fin C.r → Ω) (A : Fin C.r → Fin C'.r → ℤ), (∀ i, e i ∈ C'.R ∧ w (e i) = 1) ∧
      (∀ i j, 0 ≤ A i j) ∧ ∀ i, C.x i = e i * laurentMonomial C'.x (A i) := by
  choose e he he1 A hA using hLE.2
  refine ⟨e, A, fun i => ⟨he i, he1 i⟩, fun i j => exponent_nonneg_of_prod_mem C' hC (A i) ?_ j, hA⟩
  have : laurentMonomial C'.x (A i) = (e i)⁻¹ * C.x i := by
    rw [hA i, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one (he1 i))]
    rfl
  show laurentMonomial C'.x (A i) ∈ C'.R
  rw [this]
  exact mul_mem (C'.inv_mem (he i) (he1 i)) (hLE.centerRing_le (C.x_mem i).1)

theorem inj {e : Fin C.r → Ω} {A : Fin C.r → Fin C'.r → ℤ} (he1 : ∀ i, w (e i) = 1)
    (hA : ∀ i, C.x i = e i * laurentMonomial C'.x (A i)) (v : Fin C.r → ℤ) (hv : ∀ j, ∑ i, v i * A i j = 0) :
    v = 0 := by
  apply C.valIndep.2
  have hx : ∀ i, w (C.x i) = w (laurentMonomial C'.x (A i)) := fun i => by rw [hA i, map_mul, he1 i, one_mul]
  have hsum : (∑ i, v i • A i) = 0 := by
    funext j
    simp [Finset.sum_apply, hv j]
  calc ∏ i, w (C.x i) ^ v i = ∏ i, w (laurentMonomial C'.x (A i)) ^ v i := by simp_rw [hx]
    _ = w (∏ i, laurentMonomial C'.x (A i) ^ v i) := by rw [map_prod]; simp [map_zpow₀]
    _ = w (laurentMonomial C'.x (∑ i, v i • A i)) := by
      congr 1
      rw [laurentMonomial_sum C'.monomialCoords_ne_zero]
      exact Finset.prod_congr rfl fun i _ => (laurentMonomial_zsmul _ _).symm
    _ = 1 := by rw [hsum, laurentMonomial_zero, map_one]

theorem exists_exponent_ne_zero {e : Fin C.r → Ω} {A : Fin C.r → Fin C'.r → ℤ} (he1 : ∀ i, w (e i) = 1)
    (hA : ∀ i, C.x i = e i * laurentMonomial C'.x (A i)) (j : Fin C'.r) : ∃ i, A i j ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  classical
  have hr : C.r = C'.r := by rw [C.r_eq, C'.r_eq]
  let M : Matrix (Fin C.r) (Fin C.r) ℤ := Matrix.of fun i l => A i (Fin.cast hr l)
  have hdet : M.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.cast hr.symm j) (fun i => by simp [M, hc i])
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  apply hv0
  apply inj he1 hA v
  intro l
  have := congrFun hv (Fin.cast hr.symm l)
  simpa [Matrix.vecMul, dotProduct, M] using this

theorem prod_div_prod_mem_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') :
    (∏ i, C.x i) / ∏ j, C'.x j ∈ C'.R := by
  obtain ⟨e, A, he, hA0, hA⟩ := exists_unit_mul_laurentMonomial_of_isDominatedBy hC hLE
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i, A i := ⟨_, rfl⟩
  have hS : ∀ j, 1 ≤ S j := by
    intro j
    obtain ⟨i, hi⟩ := exists_exponent_ne_zero (fun i => (he i).2) hA j
    have h1 : A i j ≤ S j := by
      rw [hSdef, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => A i j) (fun i _ => hA0 i j) (Finset.mem_univ i)
    have := hA0 i j
    omega
  have hprod : (∏ i, C.x i) = (∏ i, e i) * laurentMonomial C'.x S := by
    rw [hSdef, laurentMonomial_sum C'.monomialCoords_ne_zero, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hA i
  have hx' : (∏ j, C'.x j) = laurentMonomial C'.x (fun _ => 1) := by simp [laurentMonomial]
  have hS' : laurentMonomial C'.x S = laurentMonomial C'.x (S - fun _ => 1) * laurentMonomial C'.x (fun _ => 1) := by
    rw [← laurentMonomial_add C'.monomialCoords_ne_zero, sub_add_cancel]
  rw [hprod, hx', hS', ← mul_assoc, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero C'.monomialCoords_ne_zero _)]
  refine mul_mem (prod_mem fun i _ => (he i).1) (laurentMonomial_mem (fun j => (C'.x_mem j).1) fun j => ?_)
  have := hS j
  simp only [Pi.sub_apply]
  omega

theorem isMultipleOfFullMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) : C'.IsMultipleOfFullMonomial ψ := by
  have hP : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.monomialCoords_ne_zero i
  have hP' : (∏ j, C'.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => C'.monomialCoords_ne_zero j
  have : ψ / ∏ j, C'.x j = ψ / (∏ i, C.x i) * ((∏ i, C.x i) / ∏ j, C'.x j) := by
    field_simp
  unfold ValuationChart.IsMultipleOfFullMonomial
  rw [this]
  exact mul_mem (hLE.centerRing_le h) (prod_div_prod_mem_of_isDominatedBy hC hLE)

theorem isAdaptedMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') {ψ : Ω} (h : C.IsAdaptedMonomial ψ) : C'.IsAdaptedMonomial ψ :=
  ⟨hLE.isMonomial h.1, fun h1 => hLE.centerRing_le (h.2.1 h1), fun h1 => isMultipleOfFullMonomial_of_isDominatedBy hC hLE (h.2.2 h1)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

theorem monomialProperties_of_coordIdealIsPrime {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hC : CoordIdealIsPrime k Ω w) : MonomialProperties k Ω w := by
  intro K C
  exact ⟨fun a h i => exponent_nonneg_of_prod_mem C hC a h i, fun f hf g hg h => isMonomial_of_mul C hC hf hg h,
    fun b hb h => exists_prod_monomialCoords_pow_div_mem C hC hb h, fun C' hLE => ⟨fun ψ => isMultipleOfFullMonomial_of_isDominatedBy hC hLE, fun ψ => isAdaptedMonomial_of_isDominatedBy hC hLE⟩⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end DominatedMonomials
