module

public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ApproximatingSubalgebra
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ValuationClosure
public import Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.CharP.Subring

@[expose] public section

section PBasisCombinations

open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisCombination

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem sum_mul_pow_eq_of_eq_sum_mul_pow {ι ι' : Type*} [Fintype ι] [Fintype ι'] (u : ι → Ω) (v : ι' → Ω) (E : Matrix ι' ι Ω)
    (hv : ∀ I, v I = ∑ J, u J * E I J ^ p) (c : ι' → Ω) :
    ∑ I, v I * c I ^ p = ∑ J, u J * (∑ I, E I J * c I) ^ p := by
  simp_rw [hv, Finset.sum_mul, sum_pow_char, mul_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring

theorem mul_eq_smul_one_of_sum_mul_pow {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] (F : Subring Ω) (u : ι → Ω)
    (v : ι' → Ω) (huniq : ∀ a : ι → Ω, (∀ J, a J ∈ F) → ∑ J, u J * a J ^ p = 0 → ∀ J, a J = 0)
    (C : Matrix ι ι' Ω) (E : Matrix ι' ι Ω) (hC : ∀ J I, C J I ∈ F) (hE : ∀ I J, E I J ∈ F) (β : Ω) (hβ : β ∈ F)
    (h1 : ∀ J, β ^ p * u J = ∑ I, v I * C J I ^ p) (h2 : ∀ I, v I = ∑ J, u J * E I J ^ p) :
    C * E = β • (1 : Matrix ι ι Ω) := by
  ext J J'
  have hmem : ∀ J', (C * E) J J' - (if J = J' then β else 0) ∈ F := by
    intro J'
    refine F.sub_mem ?_ ?_
    · rw [Matrix.mul_apply]; exact F.sum_mem fun I _ => F.mul_mem (hC _ _) (hE _ _)
    · split_ifs; exacts [hβ, F.zero_mem]
  have hsum : ∑ J', u J' * ((C * E) J J' - (if J = J' then β else 0)) ^ p = 0 := by
    have e1 := sum_mul_pow_eq_of_eq_sum_mul_pow u v E h2 (fun I => C J I)
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    have e2 : ∑ J', u J' * (if J = J' then β else 0) ^ p = β ^ p * u J := by
      rw [Finset.sum_eq_single J]
      · simp [mul_comm]
      · intro b _ hb; simp [Ne.symm hb, zero_pow (Fact.out : p.Prime).ne_zero]
      · simp
    rw [e2, h1 J, e1]
    simp_rw [Matrix.mul_apply, mul_comm (C J _)]
    ring
  have := huniq _ hmem hsum J'
  rw [sub_eq_zero] at this
  rw [this, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem card_le_card_of_mul_eq_smul_one {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] (C : Matrix ι ι' Ω)
    (E : Matrix ι' ι Ω) (β : Ω) (hβ : β ≠ 0) (h : C * E = β • (1 : Matrix ι ι Ω)) :
    Fintype.card ι ≤ Fintype.card ι' := by
  have h1 : C * (β⁻¹ • E) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have := Matrix.rank_mul_le_left C (β⁻¹ • E)
  rw [h1, Matrix.rank_one] at this
  exact this.trans (Matrix.rank_le_card_width C)

theorem det_mem_and_adjugate_mem {R : Type*} [CommRing R] (F : Subring R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (h : ∀ i j, M i j ∈ F) : M.det ∈ F ∧ ∀ i j, M.adjugate i j ∈ F := by
  let M' : Matrix ι ι F := Matrix.of fun i j => ⟨M i j, h i j⟩
  have e : M = F.subtype.mapMatrix M' := by ext; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [e, ← RingHom.map_det]; exact SetLike.coe_mem _
  · rw [e, ← RingHom.map_adjugate]; exact SetLike.coe_mem _

theorem det_pow_mul_eq_sum_adjugate_pow {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (u : ι → Ω)
    (v : ι' → Ω) (C : Matrix ι ι' Ω) (e : ι' ≃ ι) (β : Ω) (h1 : ∀ J, β ^ p * u J = ∑ I, v I * C J I ^ p)
    (I' : ι') : (C.submatrix id e.symm).det ^ p * v I' =
      ∑ J, u J * ((C.submatrix id e.symm).adjugate (e I') J * β) ^ p := by
  set C' := C.submatrix id e.symm
  have h2 : ∀ J, u J * (C'.adjugate (e I') J * β) ^ p = ∑ I, v I * (C'.adjugate (e I') J * C J I) ^ p := by
    intro J
    rw [mul_pow, mul_comm, mul_assoc, h1 J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_pow]; ring
  rw [Finset.sum_congr rfl fun J _ => h2 J, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← sum_pow_char]
  have h3 : ∀ I, ∑ J, C'.adjugate (e I') J * C J I = if I' = I then C'.det else 0 := by
    intro I
    have := congrFun (congrFun (Matrix.adjugate_mul C') (e I')) (e I)
    rw [Matrix.mul_apply] at this
    simp only [C', Matrix.submatrix_apply, id, Equiv.symm_apply_apply] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply]
    simp [e.injective.eq_iff, C']
  simp_rw [h3]
  rw [Finset.sum_eq_single I']
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb, zero_pow (Fact.out : p.Prime).ne_zero]
  · simp

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField κ Ω}

def IsPBasisCombination (A : Subalgebra κ K) {n : ℕ} (t0 : Fin n → K) (f : Ω) : Prop :=
  ∃ b : (Fin n → Fin p) → K, (∀ I, b I ∈ A) ∧ f = ∑ I, (∏ i, (t0 i : Ω) ^ (I i : ℕ)) * (b I : Ω) ^ p

variable (A : Subalgebra κ K) {n : ℕ} (t0 : Fin n → K)

theorem isPBasisCombination_zero : IsPBasisCombination (p := p) A t0 0 :=
  ⟨0, fun _ => A.zero_mem, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem isPBasisCombination_add {f g : Ω} (hf : IsPBasisCombination (p := p) A t0 f) (hg : IsPBasisCombination (p := p) A t0 g) : IsPBasisCombination (p := p) A t0 (f + g) := by
  obtain ⟨b, hb, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := hg
  refine ⟨b + c, fun I => A.add_mem (hb I) (hc I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.add_apply, IntermediateField.coe_add, add_pow_char]; ring

theorem isPBasisCombination_pow_mul {f : Ω} (hf : IsPBasisCombination (p := p) A t0 f) {α : K} (hα : α ∈ A) : IsPBasisCombination (p := p) A t0 ((α : Ω) ^ p * f) := by
  obtain ⟨b, hb, rfl⟩ := hf
  refine ⟨fun I => α * b I, fun I => A.mul_mem hα (hb I), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [IntermediateField.coe_mul, mul_pow]; ring

theorem isPBasisCombination_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsPBasisCombination (p := p) A t0 (f i)) :
    IsPBasisCombination (p := p) A t0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPBasisCombination_zero A t0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPBasisCombination_add A t0 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField κ Ω}

theorem exists_pow_mul_mem_of_forall_eq_div_pow {A₀ A : Subalgebra κ K} {m : K} (hm0 : m ≠ 0) (hmA : m ∈ A₀)
    (hden : ∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k) {f : K} (hf : f ∈ A) :
    ∃ k : ℕ, ∀ k', k ≤ k' → m ^ k' * f ∈ A₀ := by
  obtain ⟨k, a, ha, rfl⟩ := hden f hf
  refine ⟨k, fun k' hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : m ^ (k + j) * (a / m ^ k) = m ^ j * a := by
    rw [pow_add]; field_simp
  rw [this]; exact A₀.mul_mem (A₀.pow_mem hmA _) ha

theorem exists_pPowerExpansion_of_pow_mul_mem {A₀ : Subalgebra κ K} {N : ℕ} {τ : Fin N → K} {b₀ m f : K}
    (hB1 : ∀ a ∈ A₀, ∃ c : (Fin N → Fin p) → K, (∀ I, c I ∈ A₀) ∧
      b₀ ^ p * a = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * c I ^ p) {k : ℕ} (hk : m ^ k * f ∈ A₀) (hmA : m ∈ A₀) :
    ∃ c : (Fin N → Fin p) → K, (∀ I, c I ∈ A₀) ∧
      ((b₀ * m ^ k : K) : Ω) ^ p * (f : Ω) = ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (c I : Ω) ^ p := by
  obtain ⟨c, hc, e⟩ := hB1 _ (A₀.mul_mem (A₀.pow_mem hmA ((p - 1) * k)) hk)
  refine ⟨c, hc, ?_⟩
  have e2 : (b₀ * m ^ k) ^ p * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * c I ^ p := by
    rw [← e]
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hexp : k * p = (p - 1) * k + k := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    have : (m ^ k) ^ p = m ^ ((p - 1) * k) * m ^ k := by
      rw [← pow_mul, ← pow_add, hexp]
    rw [mul_pow, this]; ring
  have := congrArg (fun z : K => (z : Ω)) e2
  push_cast at this
  exact this

theorem mem_closureSubfield_of_mem (w : Valuation Ω ℝ≥0) {y : Ω} (hy : y ∈ (K : Set Ω)) : y ∈ closureSubfield w (K : Set Ω) :=
  Subfield.subset_closure fun ε hε => ⟨y, hy, by simpa using hε⟩

theorem eq_of_sum_mul_pow_eq (F : Subring Ω) {ι : Type*} [Fintype ι] (u : ι → Ω)
    (huniq : ∀ a : ι → Ω, (∀ J, a J ∈ F) → ∑ J, u J * a J ^ p = 0 → ∀ J, a J = 0) (a b : ι → Ω)
    (ha : ∀ J, a J ∈ F) (hb : ∀ J, b J ∈ F) (h : ∑ J, u J * a J ^ p = ∑ J, u J * b J ^ p) : ∀ J, a J = b J := by
  intro J
  have := huniq (fun J => a J - b J) (fun J => F.sub_mem (ha J) (hb J)) (by
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib, h, sub_self]) J
  exact sub_eq_zero.1 this

theorem eq_zero_of_sum_monomial_mul_pow_eq_zero {N : ℕ} {τ : Fin N → K} (hpb : ThickLocalUniformization.IsPBasis p τ) (a : (Fin N → Fin p) → Ω)
    (ha : ∀ I, a I ∈ K.toSubfield.toSubring) (h0 : ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * a I ^ p = 0) :
    ∀ I, a I = 0 := by
  let a' : (Fin N → Fin p) → K := fun I => ⟨a I, ha I⟩
  have e : (0 : K) = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a' I ^ p := by
    apply Subtype.ext
    push_cast
    exact h0.symm
  have e0 : (0 : K) = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * (0 : (Fin N → Fin p) → K) I ^ p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨z, -, hz⟩ := hpb 0
  have h1 := hz a' e
  have h2 := hz 0 e0
  intro I
  have := congrFun (h1.trans h2.symm) I
  exact congrArg (fun z : K => (z : Ω)) this

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem exists_denominator_dvd_pow_card {ι0 ιτ : Type} [Fintype ι0] [Fintype ιτ] [DecidableEq ι0] [DecidableEq ιτ]
    (u : ι0 → Ω) (v : ιτ → Ω) (F : Subring Ω) (Kr : Subfield Ω) (Sr Ar : Subring Ω)
    (hKF : ∀ x ∈ Kr, x ∈ F) (hAK : ∀ x ∈ Ar, x ∈ Kr)
    (huF : ∀ a : ι0 → Ω, (∀ J, a J ∈ F) → ∑ J, u J * a J ^ p = 0 → ∀ J, a J = 0)
    (hvK : ∀ a : ιτ → Ω, (∀ I, a I ∈ Kr.toSubring) → ∑ I, v I * a I ^ p = 0 → ∀ I, a I = 0)
    (β : Ω) (hβ0 : β ≠ 0) (hβA : β ∈ Ar)
    (Em : Matrix ι0 ιτ Ω) (hEA : ∀ J I, Em J I ∈ Ar) (hE : ∀ J, β ^ p * u J = ∑ I, v I * Em J I ^ p)
    (Cm : Matrix ιτ ι0 Ω) (hCK : ∀ I J, Cm I J ∈ Kr) (hCS : ∀ I J, Cm I J ∈ Sr)
    (hC : ∀ I, v I = ∑ J, u J * Cm I J ^ p) :
    ∃ ε ∈ Ar, ε ≠ 0 ∧ (∃ δ ∈ Sr, ε * δ = β ^ Fintype.card ι0) ∧
      ∀ I, ∃ a : ι0 → Ω, (∀ J, a J ∈ Ar) ∧ ε ^ p * v I = ∑ J, u J * a J ^ p := by
  have hEC := mul_eq_smul_one_of_sum_mul_pow F u v huF Em Cm (fun J I => hKF _ (hAK _ (hEA J I))) (fun I J => hKF _ (hCK I J))
    β (hKF _ (hAK _ hβA)) hE hC
  have hβK : β⁻¹ ∈ Kr := Kr.inv_mem (hAK _ hβA)
  have hCE := mul_eq_smul_one_of_sum_mul_pow Kr.toSubring v u hvK Cm (β⁻¹ • Em) (fun I J => hCK I J)
    (fun J I => by rw [Matrix.smul_apply, smul_eq_mul]; exact Kr.mul_mem hβK (hAK _ (hEA J I))) 1 Kr.one_mem
    (fun I => by rw [one_pow, one_mul]; exact hC I)
    (fun J => by
      simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_assoc, mul_comm _ (β⁻¹ ^ p), mul_assoc,
        ← Finset.mul_sum, ← hE J, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hβ0), one_mul])
  have c1 := card_le_card_of_mul_eq_smul_one Em Cm β hβ0 hEC
  have c2 := card_le_card_of_mul_eq_smul_one Cm (β⁻¹ • Em) 1 one_ne_zero hCE
  let e : ιτ ≃ ι0 := Fintype.equivOfCardEq (le_antisymm c2 c1)
  let Em' := Em.submatrix id e.symm
  let Cm' := Cm.submatrix e.symm id
  have key : ∀ J J', (Em' * Cm') J J' = (Em * Cm) J J' := fun J J' => by
    simp only [Matrix.mul_apply, Em', Cm', Matrix.submatrix_apply, id]
    exact Equiv.sum_comp e.symm (fun I => Em J I * Cm I J')
  have hEC' : Em' * Cm' = β • (1 : Matrix ι0 ι0 Ω) := by
    ext J J'; rw [key, hEC]
  have hdet : Em'.det * Cm'.det = β ^ Fintype.card ι0 := by
    rw [← Matrix.det_mul, hEC', Matrix.det_smul, Matrix.det_one, mul_one]
  have hEm'A : ∀ J L, Em' J L ∈ Ar := fun J L => hEA J (e.symm L)
  obtain ⟨hdA, hadjA⟩ := det_mem_and_adjugate_mem Ar Em' hEm'A
  refine ⟨Em'.det, hdA, ?_, ⟨Cm'.det, (det_mem_and_adjugate_mem Sr Cm' (fun L J => hCS _ _)).1, hdet⟩, fun I => ?_⟩
  · intro h0
    rw [h0, zero_mul] at hdet
    exact pow_ne_zero _ hβ0 hdet.symm
  · refine ⟨fun J => Em'.adjugate (e I) J * β, fun J => Ar.mul_mem (hadjA _ _) hβA, ?_⟩
    exact det_pow_mul_eq_sum_adjugate_pow u v Em e β hE I

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem isMonomialInCompletion_pow (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    {m : Ω} (hm : IsMonomialInCompletion w R x m) (n : ℕ) : IsMonomialInCompletion w R x (m ^ n) := by
  induction n with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ n ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

theorem isMonomialInCompletion_of_mul_eq_pow {κ : Subfield Ω} (K : IntermediateField κ Ω) {N : ℕ} {τ : Fin N → Ω}
    (d : RegularLocalChartData p w κ τ) (hF : CompletionIsRegularInClosure p w K d) {β ε δ : Ω}
    (hβ : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β) (hβ0 : β ≠ 0)
    (hε : ε ∈ adicCompletion w d.R.toSubring) (hδ : δ ∈ adicCompletion w d.R.toSubring) (c : ℕ) (h : ε * δ = β ^ c) :
    IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ε := by
  obtain ⟨kβ, hq⟩ := exists_pow_prod_div_mem_adicCompletion w d.R.toSubring (regularLocalChartData_valuation_le_one d) (fun i => ((d.x i : d.R) : Ω)) (regularLocalChartData_boundaryCoord_ne_zero d)
    (fun i => (d.x i).2) hβ
  have hdvd : (⟨ε, hε⟩ : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∣ (∏ i, boundaryCoordInCompletion p w d i) ^ (kβ * c) := by
    refine ⟨⟨δ, hδ⟩ * ⟨_, hq⟩ ^ c, Subtype.ext ?_⟩
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul, SubmonoidClass.coe_finsetProd, boundaryCoordInCompletion]
    rw [← mul_assoc, h, ← mul_pow, mul_div_cancel₀ _ hβ0, pow_mul]
  exact isMonomialInCompletion_of_dvd_prod_boundaryCoord_pow p w K d hF ⟨ε, hε⟩ _ hdvd

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisCombination

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisCombination

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem existsMonomialPPowerDenominator : ExistsMonomialPPowerDenominator p Ω w := by
  classical
  intro κ K hFFin _ _ A₀ _ _ _ N τ d hτA hpb hA₀S _ _ _ hHF hb A m t0 hAfg hA₀A hmA₀ hmm hden hAS ht0A _ hSpS hPIndep hSpK
  obtain ⟨b₀, ⟨hb₀A, _, hB1⟩, hb₀m⟩ := hb
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hm0Ω : (m : Ω) ≠ 0 := ne_zero_of_isMonomialInCompletion w d.R.toSubring _ hx0 hmm
  have hm0 : m ≠ 0 := fun h => hm0Ω (by rw [h]; rfl)
  have hPA : ∀ J : Fin (d.r + d.c + d.s) → Fin p, (∏ i, t0 i ^ (J i : ℕ)) ∈ A :=
    fun J => A.prod_mem fun i _ => A.pow_mem (ht0A i) _
  choose kJ hkJ using fun J => exists_pow_mul_mem_of_forall_eq_div_pow hm0 hmA₀ hden (hPA J)
  have hk : ∀ J : Fin (d.r + d.c + d.s) → Fin p, m ^ (∑ J', kJ J') * (∏ i, t0 i ^ (J i : ℕ)) ∈ A₀ := fun J =>
    hkJ J _ (Finset.single_le_sum (f := kJ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ J))
  set k := ∑ J', kJ J'
  choose Ê hÊA hÊ using fun J => exists_pPowerExpansion_of_pow_mul_mem hB1 (hk J) hmA₀
  have hvK : ∀ I : Fin N → Fin p, (∏ i, (τ i : Ω) ^ (I i : ℕ)) ∈ (K : Set Ω) := fun I => by
    have := (∏ i, τ i ^ (I i : ℕ) : K).2
    push_cast at this; exact this
  have hvS : ∀ I : Fin N → Fin p, (∏ i, (τ i : Ω) ^ (I i : ℕ)) ∈ adicCompletion w d.R.toSubring := fun I => by
    have := hA₀S (∏ i, τ i ^ (I i : ℕ)) (A₀.prod_mem fun i _ => A₀.pow_mem (hτA i) _)
    push_cast at this; exact this
  choose CK hCK hCKe using fun I => hSpK _ (hvK I)
  choose CS hCS hCSe using fun I => hSpS _ (hvS I)
  have hHF' := hHF
  obtain ⟨_, -, -, -, -, -, -, hSF⟩ := hHF'
  let F := (closureSubfield w (K : Set Ω)).toSubring
  have huF : ∀ a : (Fin (d.r + d.c + d.s) → Fin p) → Ω, (∀ J, a J ∈ F) →
      ∑ J, (∏ i, (t0 i : Ω) ^ (J i : ℕ)) * a J ^ p = 0 → ∀ J, a J = 0 := fun a ha => hPIndep a ha
  have hCeq : ∀ I J, CK I J = CS I J := fun I => eq_of_sum_mul_pow_eq F _ huF (CK I) (CS I)
    (fun J => mem_closureSubfield_of_mem w (hCK I J)) (fun J => hSF (hCS I J)) (by
      have e1 := hCKe I; have e2 := hCSe I
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at e1 e2
      rw [← e1, ← e2])
  let Ar : Subring Ω := (A₀.map K.val).toSubring
  have hAr : ∀ a : K, a ∈ A₀ → (a : Ω) ∈ Ar := fun a ha => Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
  have hArK : ∀ x ∈ Ar, x ∈ K.toSubfield := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx; exact y.2
  have hβA : (((b₀ * m ^ k : K)) : Ω) ∈ Ar := hAr _ (A₀.mul_mem hb₀A (A₀.pow_mem hmA₀ _))
  have hβm : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (((b₀ * m ^ k : K)) : Ω) := by
    push_cast
    exact isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ hx0 hb₀m (isMonomialInCompletion_pow w _ (regularLocalChartData_valuation_le_one d) _ hx0 hmm k)
  have hβ0 : (((b₀ * m ^ k : K)) : Ω) ≠ 0 := ne_zero_of_isMonomialInCompletion w d.R.toSubring _ hx0 hβm
  obtain ⟨ε, hεA, hε0, ⟨δ, hδS, hεδ⟩, hadj⟩ := exists_denominator_dvd_pow_card (p := p)
    (fun J : Fin (d.r + d.c + d.s) → Fin p => ∏ i, (t0 i : Ω) ^ (J i : ℕ))
    (fun I : Fin N → Fin p => ∏ i, (τ i : Ω) ^ (I i : ℕ)) F K.toSubfield (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) Ar
    (fun x hx => mem_closureSubfield_of_mem w hx) hArK huF (fun a ha h0 => eq_zero_of_sum_monomial_mul_pow_eq_zero hpb a ha h0) _ hβ0 hβA
    (Matrix.of fun J I => (Ê J I : Ω)) (fun J I => hAr _ (hÊA J I))
    (fun J => by
      have := hÊ J; push_cast at this; simp only [Matrix.of_apply]; exact this)
    (Matrix.of fun I J => CK I J) (fun I J => hCK I J) (fun I J => by
      simp only [Matrix.of_apply]; rw [hCeq]; exact hCS I J)
    (fun I => by
      have e1 := hCKe I; simp only [PBasisAndFrobeniusFiniteness.pMonomial] at e1; simp only [Matrix.of_apply]; exact e1)
  have hεS : ε ∈ adicCompletion w d.R.toSubring := by
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hεA; exact hA₀S y hy
  have hεm := isMonomialInCompletion_of_mul_eq_pow w K d hHF hβm hβ0 hεS hδS _ hεδ
  obtain ⟨εK, hεK, hεKe⟩ := Subalgebra.mem_map.1 hεA
  change (εK : Ω) = ε at hεKe
  have hadjMS : ∀ I : Fin N → Fin p, IsPBasisCombination (p := p) A t0 ((εK : Ω) ^ p * ∏ i, (τ i : Ω) ^ (I i : ℕ)) := fun I => by
    obtain ⟨a, ha, he⟩ := hadj I
    choose aK haK haKe using fun J => Subalgebra.mem_map.1 (ha J)
    refine ⟨aK, fun J => hA₀A (haK J), ?_⟩
    rw [hεKe, he]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← haKe J]; rfl
  have hPBasisCombinationOfLargePow : ∀ f ∈ A, ∃ kf : ℕ, ∀ k', kf ≤ k' →
      IsPBasisCombination (p := p) A t0 ((((εK * (b₀ * m ^ k')) : K) : Ω) ^ p * (f : Ω)) := by
    intro f hf
    obtain ⟨kf, hkf⟩ := exists_pow_mul_mem_of_forall_eq_div_pow hm0 hmA₀ hden hf
    refine ⟨kf, fun k' hk' => ?_⟩
    obtain ⟨γ, hγ, hγe⟩ := exists_pPowerExpansion_of_pow_mul_mem hB1 (hkf k' hk') hmA₀
    have e : (((εK * (b₀ * m ^ k')) : K) : Ω) ^ p * (f : Ω) =
        ∑ I, (γ I : Ω) ^ p * ((εK : Ω) ^ p * ∏ i, (τ i : Ω) ^ (I i : ℕ)) := by
      rw [IntermediateField.coe_mul, mul_pow, mul_assoc, hγe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [e]
    exact isPBasisCombination_sum A t0 _ _ fun I _ => isPBasisCombination_pow_mul A t0 (hadjMS I) (hA₀A (hγ I))
  have hκ' : PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p κ := hFFin
  obtain ⟨n', g, hgA, hall⟩ := Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators.exists_fin_hasPBasisComponentsIn_of_fg (p := p) hκ' A hAfg
  have hQA : ∀ J : Fin n' → Fin p, PBasisAndFrobeniusFiniteness.pMonomial p g J ∈ A :=
    fun J => A.prod_mem fun i _ => A.pow_mem (hgA i) _
  choose kQ hkQ using fun J => hPBasisCombinationOfLargePow _ (hQA J)
  set kk := ∑ J, kQ J
  have hkk : ∀ J, kQ J ≤ kk := fun J =>
    Finset.single_le_sum (f := kQ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)
  refine ⟨εK * (b₀ * m ^ kk), A.mul_mem (hA₀A hεK) (A.mul_mem (hA₀A hb₀A) (A.pow_mem (hA₀A hmA₀) _)), ?_, ?_,
    fun a ha => ?_⟩
  · refine mul_ne_zero (fun h => hε0 ?_) (mul_ne_zero ‹b₀ ≠ 0› (pow_ne_zero _ hm0))
    rw [← hεKe, h]; rfl
  · push_cast
    rw [hεKe]
    exact isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ hx0 hεm (isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ hx0 hb₀m (isMonomialInCompletion_pow w _ (regularLocalChartData_valuation_le_one d) _ hx0 hmm kk))
  · obtain ⟨y, hy, rfl⟩ := hall a ha
    have e : (((εK * (b₀ * m ^ kk)) : K) : Ω) ^ p * ((∑ J, (PBasisAndFrobeniusFiniteness.pMonomial p g J : K) * y J ^ p : K) : Ω) =
        ∑ J, (y J : Ω) ^ p * ((((εK * (b₀ * m ^ kk)) : K) : Ω) ^ p * ((PBasisAndFrobeniusFiniteness.pMonomial p g J : K) : Ω)) := by
      rw [IntermediateField.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      push_cast; ring
    rw [e]
    exact isPBasisCombination_sum A t0 _ _ fun J _ => isPBasisCombination_pow_mul A t0 (hkQ J kk (hkk J)) (hy J)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

end PBasisCombinations

open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PIndependenceInClosure

section

section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [IsLocalRing R]

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis in
theorem isPBasisPowUnique_add_sq_mul_of_mem_maximalIdeal {n : ℕ} (t t0 : Fin n → R) (hB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (μ : R)
    (hμ : μ ∈ maximalIdeal R) (h : Fin n → R) (ht0 : ∀ i, t0 i = t i + μ ^ 2 * h i) : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p t0 := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  let d : Fin n → Derivation (ZMod p) R R := fun j => derivationZModOfInt (dualDerivation hB j)
  have hdt : ∀ i j, d j (t i) = if i = j then 1 else 0 := fun i j => by
    simp only [d, derivationZModOfInt_apply, dualDerivation_apply_basis]
  have hB' : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p (fun i => t ((Equiv.refl (Fin n)).symm i)) := isPBasisPowUnique_of_isPBasis _ t hB
  apply Desingularization.LogResolution.PBasisDerivation.isPBasisPowUnique_of_isUnit_det hB' d hdt
  have hent : ∀ i j, d j (t0 i) = (if i = j then 1 else 0) + μ * (2 * h i * d j μ + μ * d j (h i)) := by
    intro i j
    rw [ht0 i, map_add, hdt, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul]
    ring
  have hmap : (residue R).mapMatrix (Matrix.of fun i j => d j (t0 i)) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hent, map_add, map_mul,
      (residue_eq_zero_iff μ).2 hμ, zero_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  have hdet : residue R (Matrix.of fun i j => d j (t0 i)).det = 1 := by
    rw [RingHom.map_det, hmap, Matrix.det_one]
  by_contra hn
  have : (Matrix.of fun i j => d j (t0 i)).det ∈ maximalIdeal R := (mem_maximalIdeal _).2 hn
  rw [← residue_eq_zero_iff] at this
  rw [this] at hdet
  exact zero_ne_one hdet

end

section
variable {Ω : Type u} [Field Ω]

theorem card_le_of_linearIndependent_of_mem_span (K1 : Subfield Ω) {ι ι' : Type} [Fintype ι] [Fintype ι'] (u : ι → Ω) (v : ι' → Ω)
    (hu : LinearIndependent K1 u) (huv : ∀ i, u i ∈ Submodule.span K1 (Set.range v)) :
    Fintype.card ι ≤ Fintype.card ι' := by
  set V := Submodule.span K1 (Set.range v)
  let u' : ι → V := fun i => ⟨u i, huv i⟩
  have hu' : LinearIndependent K1 u' := LinearIndependent.of_comp V.subtype hu
  have : FiniteDimensional K1 V := FiniteDimensional.span_of_finite K1 (Set.finite_range v)
  calc Fintype.card ι ≤ Module.finrank K1 V := hu'.fintype_card_le_finrank
    _ ≤ Fintype.card ι' := finrank_range_le_card v

theorem span_le_span_and_linearIndependent_of_card_le (K1 : Subfield Ω) {ι ι' : Type} [Fintype ι] [Fintype ι'] (u : ι → Ω) (v : ι' → Ω)
    (hu : LinearIndependent K1 u) (huv : ∀ i, u i ∈ Submodule.span K1 (Set.range v))
    (hc : Fintype.card ι' ≤ Fintype.card ι) :
    Submodule.span K1 (Set.range v) ≤ Submodule.span K1 (Set.range u) ∧ LinearIndependent K1 v := by
  have hle : Submodule.span K1 (Set.range u) ≤ Submodule.span K1 (Set.range v) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 huv)
  have : FiniteDimensional K1 (Submodule.span K1 (Set.range v)) :=
    FiniteDimensional.span_of_finite K1 (Set.finite_range v)
  have h1 : Module.finrank K1 (Submodule.span K1 (Set.range u)) = Fintype.card ι := finrank_span_eq_card hu
  have h2 : Module.finrank K1 (Submodule.span K1 (Set.range v)) ≤ Fintype.card ι' := finrank_range_le_card v
  have heq : Submodule.span K1 (Set.range u) = Submodule.span K1 (Set.range v) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨heq.ge, ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  have h3 := Submodule.finrank_mono hle
  change Fintype.card ι' = Module.finrank K1 (Submodule.span K1 (Set.range v))
  omega

end

end

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem closureSubfield_le_valuationClosure {κ : Subfield Ω} (K : IntermediateField κ Ω) :
    closureSubfield w (K : Set Ω) ≤ CoefficientFields.valuationClosure w K.toSubfield := by
  unfold closureSubfield
  rw [Subfield.closure_le]
  intro x hx ε hε
  exact hx ε hε

theorem eq_zero_of_sum_monomial_mul_pow_eq_zero {κ : Subfield Ω} (K : IntermediateField κ Ω) {N : ℕ} (τ : Fin N → K) (hpb : ThickLocalUniformization.IsPBasis p τ)
    (a : (Fin N → Fin p) → K) (h : ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p = 0) : ∀ I, a I = 0 := by
  obtain ⟨c, -, hc⟩ := hpb 0
  have h1 := hc a h.symm
  have h2 := hc 0 (by simp [zero_pow hp.out.ne_zero])
  intro I
  rw [h1, ← h2]
  rfl

theorem pIndependentWithin_closureSubfield_of_isThick {κ : Subfield Ω} (K : IntermediateField κ Ω) (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w K))
    {N : ℕ} (τ : Fin N → K) (hpb : ThickLocalUniformization.IsPBasis p τ) :
    PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (fun i => (τ i : Ω)) := by
  intro a ha hsum I₀
  by_contra hne
  set e := Fintype.equivFin (Fin N → Fin p) with he
  let b : Fin (Fintype.card (Fin N → Fin p)) → K := fun k => ∏ i, τ i ^ (e.symm k i : ℕ)
  have hbe : ∀ I, b (e I) = ∏ i, τ i ^ (I i : ℕ) := fun I => by simp [b]
  have hb : ThickLocalUniformization.IsPIndependent p b := by
    intro α hα k
    have key : ∑ I, (∏ i, τ i ^ (I i : ℕ)) * α (e I) ^ p = 0 := by
      rw [← hα, ← Equiv.sum_comp e]
      simp only [hbe]
    have := eq_zero_of_sum_monomial_mul_pow_eq_zero K τ hpb (fun I => α (e I)) key (e.symm k)
    simpa using this
  obtain ⟨c, hc, hcb⟩ := hth _ b hb
  set η := w (a I₀) with hη
  have hη0 : 0 < η := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hne)
  set B : ℝ≥0 := max 1 (Finset.univ.sup fun I : Fin N → Fin p => w (∏ i, (τ i : Ω) ^ (I i : ℕ))) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  have hBI : ∀ I : Fin N → Fin p, w (∏ i, (τ i : Ω) ^ (I i : ℕ)) ≤ B := fun I =>
    (Finset.le_sup (f := fun I : Fin N → Fin p => w (∏ i, (τ i : Ω) ^ (I i : ℕ))) (Finset.mem_univ I)).trans
      (le_max_right _ _)
  have hcη : 0 < c * η ^ p := mul_pos hc (pow_pos hη0 _)
  set δ : ℝ≥0 := min (min η 1) (c * η ^ p / B) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hη0 one_pos) (div_pos hcη hB0)
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : B * δ ^ p ≤ c * η ^ p := by
    calc B * δ ^ p ≤ B * δ := by gcongr; exact pow_le_of_le_one zero_le hδ1 hp.out.ne_zero
      _ ≤ B * (c * η ^ p / B) := by gcongr; exact min_le_right _ _
      _ = c * η ^ p := mul_div_cancel₀ _ hB0.ne'
  have hap : ∀ I, ∃ y ∈ K.toSubfield, w (a I - y) < δ := fun I => (closureSubfield_le_valuationClosure w K (ha I)) δ hδ0
  choose α hαK hα using hap
  let α' : (Fin N → Fin p) → K := fun I => ⟨α I, hαK I⟩
  have h1 := hcb (fun k => α' (e.symm k)) (e I₀)
  have hL : Desingularization.restrict w K (α' (e.symm (e I₀))) = w (α I₀) := by simp [α']; rfl
  have hR : Desingularization.restrict w K (∑ j, b j * α' (e.symm j) ^ p) = w (∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * α I ^ p) := by
    change w ((∑ j, b j * α' (e.symm j) ^ p : K) : Ω) = _
    rw [← Equiv.sum_comp e]
    simp only [hbe, Equiv.symm_apply_apply]
    push_cast
    rfl
  rw [hL, hR] at h1
  have hdiff : ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * α I ^ p =
      ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (α I - a I) ^ p := by
    have : ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (α I - a I) ^ p =
        ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * α I ^ p - ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * a I ^ p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [sub_pow_char, mul_sub]
    rw [this, hsum, sub_zero]
  have hlt : w (∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (α I - a I) ^ p) < c * η ^ p := by
    refine Valuation.map_sum_lt w hcη.ne' fun I _ => ?_
    rw [map_mul, map_pow]
    have hx : w (α I - a I) < δ := by rw [Valuation.map_sub_swap]; exact hα I
    calc w (∏ i, (τ i : Ω) ^ (I i : ℕ)) * w (α I - a I) ^ p ≤ B * w (α I - a I) ^ p := by
          gcongr; exact hBI I
      _ < B * δ ^ p := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx zero_le hp.out.ne_zero) hB0
      _ ≤ c * η ^ p := hδc
  have hαη : w (α I₀) = η := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le (hα I₀) hδη
  rw [hαη, hdiff] at h1
  exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)

end

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

noncomputable def frobeniusImage (F : Subfield Ω) : Subfield Ω := F.map (frobenius Ω p)

theorem mem_frobeniusImage {F : Subfield Ω} {c : Ω} : c ∈ frobeniusImage (p := p) F ↔ ∃ a ∈ F, a ^ p = c := by
  simp [frobeniusImage, Subfield.mem_map, frobenius_def]

theorem subfield_smul_eq_mul (K1 : Subfield Ω) (c : K1) (x : Ω) : c • x = (c : Ω) * x := rfl

theorem linearIndependent_monomials_of_pIndependentWithin (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω) (h : PIndependentWithin p (F : Set Ω) t) :
    LinearIndependent (frobeniusImage (p := p) F) (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg I
  choose a ha hap using fun J => (mem_frobeniusImage (p := p)).1 (g J).2
  have h0 := h a ha (by
    rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [subfield_smul_eq_mul, hap J, mul_comm])
  apply Subtype.ext
  rw [← hap I, h0 I]; simp [hp.out.ne_zero]

theorem pIndependentWithin_of_linearIndependent (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω)
    (h : LinearIndependent (frobeniusImage (p := p) F) (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ))) :
    PIndependentWithin p (F : Set Ω) t := by
  rw [Fintype.linearIndependent_iff] at h
  intro a ha hs I
  have h0 := h (fun J => ⟨a J ^ p, (mem_frobeniusImage (p := p)).2 ⟨a J, ha J, rfl⟩⟩) (by
    rw [← hs]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [subfield_smul_eq_mul, mul_comm]) I
  have : a I ^ p = 0 := congrArg Subtype.val h0
  exact pow_eq_zero_iff (hp.out.ne_zero) |>.1 this

theorem sum_monomial_mul_pow_mem_span (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω) (a : (Fin n → Fin p) → Ω) (ha : ∀ I, a I ∈ F) :
    ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p ∈
      Submodule.span (frobeniusImage (p := p) F) (Set.range (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ))) := by
  refine Submodule.sum_mem _ fun I _ => ?_
  have : (∏ i, t i ^ (I i : ℕ)) * a I ^ p =
      (⟨a I ^ p, (mem_frobeniusImage (p := p)).2 ⟨a I, ha I, rfl⟩⟩ : frobeniusImage (p := p) F) • (∏ i, t i ^ (I i : ℕ)) := by
    rw [subfield_smul_eq_mul, mul_comm]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

theorem exists_eq_sum_monomial_mul_pow_of_mem_span (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω) {f : Ω}
    (hf : f ∈ Submodule.span (frobeniusImage (p := p) F) (Set.range (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ)))) :
    ∃ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ F) ∧ f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  choose a ha hap using fun J => (mem_frobeniusImage (p := p)).1 (c J).2
  refine ⟨a, ha, ?_⟩
  rw [← hc]; refine Finset.sum_congr rfl fun J _ => ?_
  rw [subfield_smul_eq_mul, hap J, mul_comm]

theorem pIndependentWithin_mono {S T : Set Ω} (hTS : T ⊆ S) {n : ℕ} {t : Fin n → Ω} (h : PIndependentWithin p S t) : PIndependentWithin p T t :=
  fun a ha hs => h a (fun I => hTS (ha I)) hs

theorem card_fin_fun_fin_eq_pow (n : ℕ) : Fintype.card (Fin n → Fin p) = p ^ n := by simp

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem subset_closureSubfield (K : Set Ω) : K ⊆ (closureSubfield w K : Set Ω) := fun x hx =>
  Subfield.subset_closure (fun ε hε => ⟨x, hx, by simpa using hε⟩)

theorem coe_append_append {A : Type*} [SetLike A Ω] {S : A} {a b c : ℕ} (x : Fin a → S) (y : Fin b → S) (z : Fin c → S) :
    (fun i => ((Fin.append (Fin.append x y) z i : S) : Ω)) =
      Fin.append (Fin.append (fun i => (x i : Ω)) (fun i => (y i : Ω))) (fun i => (z i : Ω)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  · simp [Fin.append_right]

end

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem approximantsArePBasis : ApproximantsArePBasis p Ω w := by
  intro κ K hFF hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF t0 ht0S ht0c
  obtain ⟨hreg, -, hmax, -, -, -, hSsp, hCompletionSubClosure⟩ := hF
  set F : Subfield Ω := closureSubfield w (K : Set Ω) with hFdef
  have hKF : (K : Set Ω) ⊆ (F : Set Ω) := subset_closureSubfield (w := w) _
  set S := completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) with hSdef
  have happ := coe_append_append (S := d.R) d.x d.y d.W
  set tt : Fin (d.r + d.c + d.s) → Ω := fun i => ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω) with htt
  have hspF : PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) tt := by rw [happ]; exact hsp.1
  have hinF : PIndependentWithin p (F : Set Ω) tt := by rw [happ]; exact hsp.2
  have hspS : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) tt := by rw [happ]; exact hSsp
  let tS : Fin (d.r + d.c + d.s) → S := fun i => ⟨tt i, mem_adicCompletion_of_mem w _ (Fin.append (Fin.append d.x d.y) d.W i).2⟩
  have hB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p tS := by
    intro f
    obtain ⟨a, ha, hfa⟩ := hspS f.1 f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
      rw [hfa]; simp [PBasisAndFrobeniusFiniteness.pMonomial, tS]
    · intro b hb
      funext I
      apply Subtype.ext
      have hb' : (f : Ω) = ∑ J, (∏ i, tt i ^ (J i : ℕ)) * (b J : Ω) ^ p := by
        rw [hb]; simp [PBasisAndFrobeniusFiniteness.pMonomial, tS]
      have hz := hinF (fun J => (b J : Ω) - a J) (fun J => F.sub_mem (hCompletionSubClosure (b J).2) (hCompletionSubClosure (ha J))) (by
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
        rw [← hb', ← hfa, sub_self]) I
      exact sub_eq_zero.1 hz
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  haveI := hreg
  let μS : S := ⟨∏ i, ((d.x i : d.R) : Ω), show _ ∈ adicCompletion w d.R.toSubring from
    mem_adicCompletion_of_mem w _ (d.R.toSubring.prod_mem fun i _ => (d.x i).2)⟩
  have hμm : μS ∈ maximalIdeal S := (hmax μS).2 (regularLocalChartData_valuation_prod_lt_one d)
  let hS : Fin (d.r + d.c + d.s) → S := fun i => ⟨_, ht0c i⟩
  let t0S : Fin (d.r + d.c + d.s) → S := fun i => ⟨t0 i, ht0S i⟩
  have ht0 : ∀ i, t0S i = tS i + μS ^ 2 * hS i := fun i => by
    apply Subtype.ext
    change (t0 i : Ω) = tt i + (∏ i, ((d.x i : d.R) : Ω)) ^ 2 * (((t0 i : Ω) - tt i) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hμ0)]; ring
  have hJ := isPBasisPowUnique_add_sq_mul_of_mem_maximalIdeal tS t0S hB μS hμm hS ht0
  have ha : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (fun i => (t0 i : Ω)) := by
    intro f hf
    obtain ⟨a, hfa⟩ := hJ.1 ⟨f, hf⟩
    refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
    have := congrArg Subtype.val hfa
    simpa [PBasisAndFrobeniusFiniteness.pMonomial, t0S] using this
  have hb : PIndependentWithin p (F : Set Ω) (fun i => (t0 i : Ω)) := by
    refine pIndependentWithin_of_linearIndependent F _ (span_le_span_and_linearIndependent_of_card_le _ _ _ (linearIndependent_monomials_of_pIndependentWithin F tt hinF) (fun J => ?_) le_rfl).2
    have hmem : (∏ i, tt i ^ (J i : ℕ)) ∈ adicCompletion w d.R.toSubring :=
      mem_adicCompletion_of_mem w _ (d.R.toSubring.prod_mem fun i _ => d.R.toSubring.pow_mem
        (Fin.append (Fin.append d.x d.y) d.W i).2 _)
    obtain ⟨a, haS, hfa⟩ := ha _ hmem
    rw [hfa]; exact sum_monomial_mul_pow_mem_span F _ a fun I => hCompletionSubClosure (haS I)
  refine ⟨ha, hb, ?_⟩
  have hτF := pIndependentWithin_closureSubfield_of_isThick w K hth τ hpb
  have hc1 := card_le_of_linearIndependent_of_mem_span _ _ _ (linearIndependent_monomials_of_pIndependentWithin F _ hτF) (fun J => by
    have hmem : (∏ i, (τ i : Ω) ^ (J i : ℕ)) ∈ (F : Set Ω) := hKF (by
      have : ((∏ i, τ i ^ (J i : ℕ) : K) : Ω) = ∏ i, (τ i : Ω) ^ (J i : ℕ) := by simp
      rw [← this]; exact (∏ i, τ i ^ (J i : ℕ) : K).2)
    obtain ⟨a, haF, hfa⟩ := hspF _ hmem
    rw [hfa]; exact sum_monomial_mul_pow_mem_span F tt a haF)
  rw [card_fin_fun_fin_eq_pow, card_fin_fun_fin_eq_pow] at hc1
  have hNn : N ≤ d.r + d.c + d.s := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hc1
  have hKsp : ∀ f ∈ (K : Set Ω), f ∈ Submodule.span (frobeniusImage (p := p) K.toSubfield)
      (Set.range (fun I : Fin N → Fin p => ∏ i, (τ i : Ω) ^ (I i : ℕ))) := by
    intro f hf
    obtain ⟨a, hfa, -⟩ := hpb ⟨f, hf⟩
    have : f = ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (a I : Ω) ^ p := by
      have := congrArg Subtype.val hfa; simpa using this
    rw [this]; exact sum_monomial_mul_pow_mem_span K.toSubfield _ _ fun I => (a I).2
  have hc2 := span_le_span_and_linearIndependent_of_card_le (frobeniusImage (p := p) K.toSubfield) _ _
    (linearIndependent_monomials_of_pIndependentWithin K.toSubfield _ (pIndependentWithin_mono hKF hb)) (fun J => hKsp _ (by
      have : ((∏ i, t0 i ^ (J i : ℕ) : K) : Ω) = ∏ i, (t0 i : Ω) ^ (J i : ℕ) := by simp
      rw [← this]; exact (∏ i, t0 i ^ (J i : ℕ) : K).2))
    (by rw [card_fin_fun_fin_eq_pow, card_fin_fun_fin_eq_pow]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hNn)
  intro f hf
  exact exists_eq_sum_monomial_mul_pow_of_mem_span K.toSubfield _ (hc2.1 (hKsp f hf))

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PIndependenceInClosure
