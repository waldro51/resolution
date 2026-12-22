module

public import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
public import Desingularization.CompleteValuedFields.FormalPartialDeriv
public import Desingularization.LogResolution.UniformizationStates.BestApproximation

@[expose] public section

section JacobianUnitBall

section ShiftedPart

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def supportVar (I : Fin j →₀ ℕ) (h : I ≠ 0) : Fin j :=
  (Finsupp.support_nonempty_iff.2 h).choose

lemma supportVar_mem_support (I : Fin j →₀ ℕ) (h : I ≠ 0) : supportVar I h ∈ I.support :=
  (Finsupp.support_nonempty_iff.2 h).choose_spec

lemma add_single_ne_zero (l : Fin j) (J : Fin j →₀ ℕ) : J + Finsupp.single l 1 ≠ 0 := by
  intro h
  have := congrArg (fun I : Fin j →₀ ℕ => I l) h
  simp at this

noncomputable def shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun J =>
  if supportVar (J + Finsupp.single l 1) (add_single_ne_zero l J) = l then coeff (J + Finsupp.single l 1) f else 0

lemma coeff_shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) (J : Fin j →₀ ℕ) :
    coeff J (shiftedPart f l) = if supportVar (J + Finsupp.single l 1) (add_single_ne_zero l J) = l then
      coeff (J + Finsupp.single l 1) f else 0 := rfl

lemma norm_coeff_shiftedPart_le (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) (J : Fin j →₀ ℕ) :
    ‖coeff J (shiftedPart f l)‖ ≤ ‖coeff (J + Finsupp.single l 1) f‖ := by
  rw [coeff_shiftedPart]; split_ifs <;> simp

lemma hasBoundedCoeffs_shiftedPart {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (shiftedPart f l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le fun J => (norm_coeff_shiftedPart_le f l J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _)

lemma supNorm_shiftedPart_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (shiftedPart f l) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun J =>
    (norm_coeff_shiftedPart_le f l J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _)

lemma supportVar_single (l : Fin j) (h : Finsupp.single l 1 ≠ 0) : supportVar (Finsupp.single l 1) h = l := by
  have := supportVar_mem_support _ h
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at this
  by_contra h'
  exact this (if_neg (Ne.symm h'))

lemma constantCoeff_shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) :
    constantCoeff (shiftedPart f l) = coeff (Finsupp.single l 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftedPart]
  simp only [zero_add]
  rw [if_pos (supportVar_single l _)]

lemma coeff_X_mul (l : Fin j) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (X l * g) = if Finsupp.single l 1 ≤ I then coeff (I - Finsupp.single l 1) g else 0 := by
  rw [X_def, coeff_monomial_mul, one_mul]

theorem eq_C_add_sum_X_mul_shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    f = C (constantCoeff f) + ∑ l, X l * shiftedPart f l := by
  classical
  ext I
  rw [map_add, map_sum, coeff_C]
  simp_rw [coeff_X_mul, coeff_shiftedPart]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply]
    rw [Finset.sum_eq_zero, add_zero]
    intro l _
    rw [if_neg]
    intro h
    have := h l
    simp at this
  · rw [if_neg hI, zero_add]
    have key : ∀ l, (if Finsupp.single l 1 ≤ I then
        (if supportVar (I - Finsupp.single l 1 + Finsupp.single l 1) (add_single_ne_zero l _) = l then
          coeff (I - Finsupp.single l 1 + Finsupp.single l 1) f else 0) else 0) =
        if supportVar I hI = l then coeff I f else 0 := by
      intro l
      by_cases hl : Finsupp.single l 1 ≤ I
      · rw [if_pos hl]
        have e : I - Finsupp.single l 1 + Finsupp.single l 1 = I := tsub_add_cancel_of_le hl
        simp only [e]
      · rw [if_neg hl, if_neg]
        rintro rfl
        apply hl
        have hm := supportVar_mem_support I hI
        rw [Finsupp.mem_support_iff] at hm
        intro m
        by_cases hm' : m = supportVar I hI
        · subst hm'; simp; omega
        · simp [Ne.symm hm']
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_ite_eq]
    simp
end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)

def IsContractive (ψ : O →+* P) : Prop :=
  (∀ f : O, ‖ψ f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ ∀ b : P, ψ (algebraMap P O b) = b

include hO in
lemma eq_algebraMap_add_sum_X_mul_shiftedPart (f : O) : f = algebraMap P O (constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
    ∑ l, (⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ : O) *
      ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (hasBoundedCoeffs_shiftedPart ((hO _).1 f.2) l)⟩ := by
  apply Subtype.ext
  simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, AddSubmonoidClass.coe_finset_sum]
  simp only [Subalgebra.coe_mul]
  exact eq_C_add_sum_X_mul_shiftedPart _

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖t i‖ ≤ C) : ‖∑ i ∈ s, t i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

include hO in
theorem norm_sub_constantCoeff_le_mul_supNorm {ψ : O →+* P} (hψ : IsContractive ψ) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r) (f : O) :
    ‖ψ f - constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ r * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (hO _).1 f.2
  have hψf : ψ f = constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ∑ l, ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ *
      ψ ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (hasBoundedCoeffs_shiftedPart hf l)⟩ := by
    conv_lhs => rw [eq_algebraMap_add_sum_X_mul_shiftedPart hO f]
    rw [map_add, hψ.2, map_sum]; simp only [map_mul]
  rw [hψf, add_sub_cancel_left]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg hr (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hX l) ((hψ.1 _).trans (supNorm_shiftedPart_le hf l)) (norm_nonneg _) hr

include hO in
theorem norm_map_sub_firstOrder_le {ψ : O →+* P} (hψ : IsContractive ψ) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r) (f : O) :
    ‖ψ f - constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
      ∑ l, coeff (Finsupp.single l 1) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤
      r ^ 2 * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (hO _).1 f.2
  have hψf : ψ f = constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ∑ l, ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ *
      ψ ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (hasBoundedCoeffs_shiftedPart hf l)⟩ := by
    conv_lhs => rw [eq_algebraMap_add_sum_X_mul_shiftedPart hO f]
    rw [map_add, hψ.2, map_sum]; simp only [map_mul]
  rw [hψf, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg (sq_nonneg r) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun l _ => ?_
  rw [mul_comm (coeff _ _), ← mul_sub, norm_mul]
  have h1 := norm_sub_constantCoeff_le_mul_supNorm hO hψ hr hX ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (hasBoundedCoeffs_shiftedPart hf l)⟩
  simp only at h1
  rw [constantCoeff_shiftedPart] at h1
  calc _ ≤ r * (r * Desingularization.NonarchimedeanAnalysis.supNorm (shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l)) := mul_le_mul (hX l) h1 (norm_nonneg _) hr
    _ ≤ r * (r * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (supNorm_shiftedPart_le hf l) hr) hr
    _ = _ := by ring

noncomputable def geometricSeries (b : P) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I =>
  if ∀ m, m ≠ l → I m = 0 then b ^ I l else 0

lemma coeff_geometricSeries (b : P) (l : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (geometricSeries b l) = if ∀ m, m ≠ l → I m = 0 then b ^ I l else 0 := rfl

lemma one_sub_mul_geometricSeries (b : P) (l : Fin j) : (1 - C b * X l) * geometricSeries b l = 1 := by
  ext I
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_mul, coeff_one, coeff_geometricSeries,
    coeff_geometricSeries]
  have hsub : ∀ m, m ≠ l → (I - Finsupp.single l 1 : Fin j →₀ ℕ) m = I m := fun m hm => by
    rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hm), Nat.sub_zero]
  by_cases hA : ∀ m, m ≠ l → I m = 0
  · have hA' : ∀ m, m ≠ l → (I - Finsupp.single l 1 : Fin j →₀ ℕ) m = 0 := fun m hm => by
      rw [hsub m hm, hA m hm]
    rw [if_pos hA]
    by_cases hl : I l = 0
    · have hI : I = 0 := by
        ext m; by_cases hm : m = l
        · subst hm; simpa using hl
        · simpa using hA m hm
      subst hI
      rw [if_neg, if_pos rfl]
      · simp
      · intro h; have := h l; simp at this
    · have hle : Finsupp.single l 1 ≤ I := by
        intro m; by_cases hm : m = l
        · subst hm; simp; omega
        · simp [Finsupp.single_apply, Ne.symm hm]
      have hI : I ≠ 0 := fun h => hl (by rw [h]; rfl)
      rw [if_pos hle, if_pos hA', if_neg hI]
      have : (I - Finsupp.single l 1 : Fin j →₀ ℕ) l = I l - 1 := by simp
      rw [this, ← pow_succ', Nat.sub_add_cancel (by omega), sub_self]
  · have hA' : ¬ ∀ m, m ≠ l → (I - Finsupp.single l 1 : Fin j →₀ ℕ) m = 0 := fun h =>
      hA fun m hm => by rw [← hsub m hm]; exact h m hm
    have hI : I ≠ 0 := fun h => hA fun m _ => by rw [h]; rfl
    rw [if_neg hA, if_neg hI, if_neg hA']
    split_ifs <;> simp

lemma hasBoundedCoeffs_geometricSeries {b : P} (hb : ‖b‖ ≤ 1) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (geometricSeries b l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := 1) fun I => by
    rw [coeff_geometricSeries]
    split_ifs
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    · simp

include hO in
theorem norm_map_X_lt_one {ψ : O →+* P} (hC : ∀ b : P, ψ (algebraMap P O b) = b) (l : Fin j) :
    ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ < 1 := by
  set y := ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩
  by_contra hy
  push Not at hy
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  have hb : ‖y⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  have hu : (1 - algebraMap P O y⁻¹ * ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩) *
      (⟨geometricSeries y⁻¹ l, (hO _).2 (hasBoundedCoeffs_geometricSeries hb l)⟩ : O) = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one,
      Subalgebra.coe_algebraMap]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    exact one_sub_mul_geometricSeries _ _
  have := congrArg ψ hu
  rw [map_mul, map_sub, map_one, map_mul, hC, inv_mul_cancel₀ hy0, sub_self, zero_mul] at this
  exact zero_ne_one this
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end ShiftedPart

section JacobianUnitBall

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBallSubring : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma norm_adjugate_apply_le_one {n : Type} [Fintype n] [DecidableEq n] (L : Matrix n n P)
    (hL : ∀ a b, ‖L a b‖ ≤ 1) (a b : n) : ‖L.adjugate a b‖ ≤ 1 := by
  let L' : Matrix n n (unitBallSubring (P := P)) := fun a b => ⟨L a b, hL a b⟩
  have hL' : L = (unitBallSubring (P := P)).subtype.mapMatrix L' := by ext a b; rfl
  rw [hL', ← RingHom.map_adjugate]
  exact (L'.adjugate a b).2
end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)

lemma constantCoeff_jacobian (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ) = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

include hO in
theorem map_X_eq_zero_of_map_eq_zero {ψ : O →+* P} (hψ : IsContractive ψ) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ i))
    (h0 : ∀ i, constantCoeff (σ i) = 0) (hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ)‖ = 1)
    (hσO : ∀ i, σ i ∈ O) (hz : ∀ i, ψ ⟨σ i, hσO i⟩ = 0) (l : Fin j) :
    ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ = 0 := by
  have : Nonempty (Fin j) := ⟨l⟩
  set a : Fin j → P := fun m => ψ ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩ with ha
  obtain ⟨l0, hl0⟩ := Finite.exists_max fun m => ‖a m‖
  set r := ‖a l0‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := norm_map_X_lt_one hO hψ.2 l0
  have hX : ∀ m, ‖a m‖ ≤ r := hl0
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)
  have hLa : ∀ i, ‖(L.mulVec a) i‖ ≤ r ^ 2 := by
    intro i
    have h2 := norm_map_sub_firstOrder_le hO hψ hr0 hX ⟨σ i, hσO i⟩
    simp only at h2
    rw [hz i, h0 i, sub_zero, zero_sub, norm_neg] at h2
    have hs : Desingularization.NonarchimedeanAnalysis.supNorm (σ i) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hσ i)
    refine le_trans ?_ ((h2.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg r))).trans (by rw [mul_one]))
    rfl
  have hdet : ‖L.det‖ = 1 := by rw [← hjac, constantCoeff_jacobian]
  have hLle : ∀ a b, ‖L a b‖ ≤ 1 := fun a b => hσ a _
  have key : L.det • a = L.adjugate.mulVec (L.mulVec a) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbound : ∀ m, ‖a m‖ ≤ r ^ 2 := by
    intro m
    have := congrFun key m
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← one_mul ‖a m‖, ← hdet, ← norm_mul, this]
    show ‖∑ i, L.adjugate m i * (L.mulVec a) i‖ ≤ _
    refine norm_sum_le_of_forall_le _ _ (sq_nonneg r) fun i _ => ?_
    rw [norm_mul]
    calc _ ≤ 1 * r ^ 2 := mul_le_mul (norm_adjugate_apply_le_one L hLle _ _) (hLa i) (norm_nonneg _) zero_le_one
      _ = r ^ 2 := one_mul _
  have hr : r = 0 := by
    have := hbound l0
    nlinarith
  have := hX l
  rw [hr] at this
  exact norm_le_zero_iff.1 this
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end JacobianUnitBall

end JacobianUnitBall

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P)

def IsOrthonormal {t : ℕ} (b : Fin t → P) : Prop :=
  (∀ l, ‖b l‖ ≤ 1) ∧ ∀ c : Fin t → P, (∀ l, c l ∈ K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * b l‖

def InSpan {t : ℕ} (b : Fin t → P) (z : P) : Prop :=
  ∃ a : Fin t → P, (∀ l, a l ∈ K') ∧ z = ∑ l, a l * b l

variable {K'}

lemma InSpan.trans {t t' : ℕ} {b : Fin t → P} {b' : Fin t' → P} {z : P} (hz : InSpan K' b z)
    (hb : ∀ l, InSpan K' b' (b l)) : InSpan K' b' z := by
  choose a' ha' hb' using hb
  obtain ⟨a, ha, rfl⟩ := hz
  refine ⟨fun k => ∑ l, a l * a' l k, fun k => K'.sum_mem fun l _ => K'.mul_mem (ha l) (ha' l k), ?_⟩
  simp_rw [Finset.sum_mul, hb', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma inSpan_self {t : ℕ} (b : Fin t → P) (l : Fin t) : InSpan K' b (b l) := by
  classical
  refine ⟨Pi.single l 1, fun m => ?_, ?_⟩
  · by_cases h : m = l
    · subst h; simp [K'.one_mem]
    · simp [Pi.single_apply, h, K'.zero_mem]
  · rw [Finset.sum_eq_single l (fun m _ hm => by simp [Pi.single_apply, hm]) (by simp)]
    simp

lemma norm_fun_fin_one (z : P) : ‖(fun _ : Fin 1 => z)‖ = ‖z‖ := pi_norm_const z

theorem exists_best_approximation (hK : Desingularization.AbsorbingWords.SphericallyComplete K') {t : ℕ} (b : Fin t → P) (y : P) :
    ∃ c : Fin t → P, (∀ l, c l ∈ K') ∧ ∀ c' : Fin t → P, (∀ l, c' l ∈ K') →
      ‖y - ∑ l, c l * b l‖ ≤ ‖y - ∑ l, c' l * b l‖ := by
  obtain ⟨c, hc⟩ := BestApproximation.exists_forall_norm_sub_sum_smul_le K' hK t (fun l _ => b l) (fun _ : Fin 1 => y)
  have conv : ∀ c : Fin t → K', ((fun _ : Fin 1 => y) - ∑ i, (c i : P) • (fun _ : Fin 1 => b i)) =
      fun _ => y - ∑ i, (c i : P) * b i := by
    intro c; funext x; simp [Finset.sum_apply]
  refine ⟨fun l => c l, fun l => (c l).2, fun c' hc' => ?_⟩
  have := hc (fun l => ⟨c' l, hc' l⟩)
  rw [conv, conv, norm_fun_fin_one, norm_fun_fin_one] at this
  exact this
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {AA : Subring P}

theorem exists_isOrthonormal_extension (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hKA : K'.toSubring ≤ AA)
    (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) {t : ℕ} (b : Fin t → P) (hb : IsOrthonormal K' b)
    (hbA : ∀ l, b l ∈ AA) (y : P) (hy : y ∈ AA) :
    ∃ (t' : ℕ) (b' : Fin t' → P), IsOrthonormal K' b' ∧ (∀ l, b' l ∈ AA) ∧ (∀ l, InSpan K' b' (b l)) ∧
      InSpan K' b' y := by
  obtain ⟨c, hc, hmin⟩ := exists_best_approximation hK b y
  set d := y - ∑ l, c l * b l with hd
  by_cases hd0 : d = 0
  · refine ⟨t, b, hb, hbA, fun l => inSpan_self b l, c, hc, ?_⟩
    rw [← sub_eq_zero]; exact hd0
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖d‖ (norm_nonneg _)
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  set bn := lam⁻¹ * d with hbn
  have hdA : d ∈ AA := AA.sub_mem hy (AA.sum_mem fun l _ => AA.mul_mem (hKA (hc l)) (hbA l))
  have hbnA : bn ∈ AA := AA.mul_mem (hKA (K'.inv_mem hlamK)) hdA
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨t + 1, Fin.snoc b bn, ⟨fun l => ?_, fun c' hc' l => ?_⟩, fun l => ?_, fun l => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last, hbn1]
    · rw [Fin.snoc_castSucc]; exact hb.1 i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set s := ∑ i : Fin t, c' (Fin.castSucc i) * b i
    set γ := c' (Fin.last t)
    have hγK : γ ∈ K' := hc' _
    have hγ : ‖γ‖ ≤ ‖s + γ * bn‖ := by
      by_cases hγ0 : γ = 0
      · rw [hγ0, norm_zero]; exact norm_nonneg _
      have e : s + γ * bn = (γ * lam⁻¹) * (y - ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l) := by
        have : ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l =
            ∑ l, c l * b l - lam * γ⁻¹ * s := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hbn]
        field_simp
        rw [hd]; ring
      have hmin' := hmin (fun l => c l - lam * γ⁻¹ * c' (Fin.castSucc l))
        (fun l => K'.sub_mem (hc l) (K'.mul_mem (K'.mul_mem hlamK (K'.inv_mem hγK)) (hc' _)))
      rw [e, norm_mul, norm_mul, norm_inv, hlam]
      calc ‖γ‖ = ‖γ‖ * ‖d‖⁻¹ * ‖d‖ := by field_simp [norm_ne_zero_iff.2 hd0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (by positivity)
    have hs : ‖s‖ ≤ ‖s + γ * bn‖ := by
      have : ‖s‖ = ‖(s + γ * bn) + -(γ * bn)‖ := by congr 1; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg, norm_mul, hbn1, mul_one]; exact hγ
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact hγ
    · exact (hb.2 (fun i => c' (Fin.castSucc i)) (fun i => hc' _) i).trans hs
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last]; exact hbnA
    · rw [Fin.snoc_castSucc]; exact hbA i
  · have := inSpan_self (K' := K') (Fin.snoc (α := fun _ => P) b bn) (Fin.castSucc l)
    rwa [Fin.snoc_castSucc] at this
  · refine ⟨Fin.snoc (α := fun _ => P) c lam, fun l => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [Fin.snoc_last]; exact hlamK
      · rw [Fin.snoc_castSucc]; exact hc i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hbn, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hd]; ring

theorem exists_isOrthonormal_spanning (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hKA : K'.toSubring ≤ AA)
    (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) : ∀ (s : ℕ) (m : Fin s → P), (∀ i, m i ∈ AA) →
    ∃ (t : ℕ) (b : Fin t → P), IsOrthonormal K' b ∧ (∀ l, b l ∈ AA) ∧ ∀ i, InSpan K' b (m i) := by
  intro s
  induction s with
  | zero => intro m _; exact ⟨0, Fin.elim0, ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩,
      fun l => l.elim0, fun i => i.elim0⟩
  | succ s ih =>
    intro m hm
    obtain ⟨t, b, hb, hbA, hsp⟩ := ih (fun i => m (Fin.castSucc i)) fun i => hm _
    obtain ⟨t', b', hb', hbA', hbb, hy⟩ := exists_isOrthonormal_extension hK hKA hval b hb hbA (m (Fin.last s)) (hm _)
    refine ⟨t', b', hb', hbA', fun i => ?_⟩
    exact Fin.lastCases hy (fun i => (hsp i).trans hbb) i
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
