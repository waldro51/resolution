module

public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.LogResolution.OrthonormalPBasis.PBasisMonomial

@[expose] public section

section BoundedTaylorMap

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}

def boundedSubring : Subring (MvPowerSeries (Fin n) Ω) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := by
    rintro f g ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨max C₁ 0 * max C₂ 0, fun I => ?_⟩
    classical
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    rw [norm_mul]
    exact mul_le_mul ((h₁ _).trans (le_max_left _ _)) ((h₂ _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  one_mem' := ⟨1, fun I => by
    classical
    rw [coeff_one]; split_ifs <;> simp⟩
  add_mem' := by
    rintro f g ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun I => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ I) (h₂ I))⟩
  zero_mem' := ⟨0, fun I => by simp⟩
  neg_mem' := by
    rintro f ⟨C, h⟩
    exact ⟨C, fun I => by rw [map_neg, norm_neg]; exact h I⟩

theorem bddAbove_weighted_coeff_norm_of_mem_boundedSubring (f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : BddAbove (Set.range fun I : Fin n →₀ ℕ =>
      ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree) := by
  obtain ⟨C, hC⟩ := f.2
  refine ⟨C, ?_⟩
  rintro _ ⟨I, rfl⟩
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (hC I)

theorem iSup_weighted_coeff_norm_eq_of_le_constantCoeff (g : MvPowerSeries (Fin n) Ω) (c : ℝ) (h0 : ‖coeff 0 g‖ = c)
    (h : ∀ I, ‖coeff I g‖ ≤ c) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ⨆ I : Fin n →₀ ℕ, ‖coeff I g‖ * r ^ I.degree = c := by
  have hb : BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I g‖ * r ^ I.degree) :=
    ⟨c, by
      rintro _ ⟨I, rfl⟩
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (h I)⟩
  refine le_antisymm (ciSup_le fun I =>
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (h I)) ?_
  refine le_ciSup_of_le hb 0 ?_
  simp [← h0]

end

section
variable {Kb Ω : Type u} [NormedField Kb] [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}

noncomputable def boundedTaylorMap (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) : Kb →+* (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) :=
  RingHom.codRestrict ((MvPowerSeries.map ι).comp tay) boundedSubring fun x =>
    ⟨‖x‖, fun I => by simp only [RingHom.comp_apply, coeff_map, hι]; exact htay x I⟩

theorem coe_boundedTaylorMap (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (y : Kb) :
    (boundedTaylorMap tay htay ι hι y : MvPowerSeries (Fin n) Ω) = MvPowerSeries.map ι (tay y) := rfl

end

section
theorem inv_map_eq_map_inv {K L : Type u} [Field K] [Field L] (f : K →+* L) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) : (M.map f)⁻¹ = M⁻¹.map f := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hM, Matrix.map_one f (map_zero f) (map_one f)]

theorem isUnit_det_of_lowerTriangular {K : Type u} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M (fun i j h => ht i j h)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)

end

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end BoundedTaylorMap

section WindowEstimate

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

def WindowEstimate {E : Type u} [NormedField E] (F : PerfectPBasisTriangularFrame p E) (e : ℕ) (C₀ t₀ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

noncomputable def taylorMatrixQuotientEntry {Kb Ω : Type u} [Field Kb] [Field Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (a l : Fin m) : MvPowerSeries (Fin n) Ω :=
  ∑ c, MvPowerSeries.map ι₁ (tay (M a c)) * MvPowerSeries.map ι₂ (tay (M⁻¹ c l))

def WeightedCoeffBounded {Kb Ω : Type u} [Field Kb] [NormedField Ω] {n m : ℕ}
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (ι₁ ι₂ : Kb →+* Ω) (M : Matrix (Fin m) (Fin m) Kb)
    (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), ‖coeff I (taylorMatrixQuotientEntry tay ι₁ ι₂ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β ∧
    ‖coeff I (taylorMatrixQuotientEntry tay ι₂ ι₁ M a l)‖ * Real.exp (-μ) ^ I.degree ≤ β

section
variable {Kb Ω H : Type u} [NormedField Kb] [NormedField Ω] [IsUltrametricDist Ω] [NormedField H]
  {n m : ℕ} (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  (ψ : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) →+* H) (r : ℝ)
  (hψ : ∀ f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)),
    ‖ψ f‖ = ⨆ I : Fin n →₀ ℕ, ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree)

include hψ in
theorem norm_mul_inv_apply_eq_iSup_taylorMatrixQuotientEntry (M : Matrix (Fin m) (Fin m) Kb) (hM : IsUnit M.det) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) :
    ‖(M.map (ψ.comp (boundedTaylorMap tay htay ιa ha)) * (M.map (ψ.comp (boundedTaylorMap tay htay ιb hb)))⁻¹) a l‖ =
      ⨆ I : Fin n →₀ ℕ, ‖coeff I (taylorMatrixQuotientEntry tay ιa ιb M a l)‖ * r ^ I.degree := by
  rw [inv_map_eq_map_inv _ M hM, Matrix.mul_apply]
  have e : ∑ c, (M.map (ψ.comp (boundedTaylorMap tay htay ιa ha))) a c * (M⁻¹.map (ψ.comp (boundedTaylorMap tay htay ιb hb))) c l
      = ψ (∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l)) := by
    simp [map_sum, map_mul]
  rw [e, hψ]
  congr 1
  ext I
  congr 3
  simp [taylorMatrixQuotientEntry, coe_boundedTaylorMap]

include htay in
theorem hasBoundedCoeffs_taylorMatrixQuotientEntry (M : Matrix (Fin m) (Fin m) Kb) (ιa ιb : Kb →+* Ω)
    (ha : ∀ x, ‖ιa x‖ = ‖x‖) (hb : ∀ x, ‖ιb x‖ = ‖x‖) (a l : Fin m) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorMatrixQuotientEntry tay ιa ιb M a l) := by
  have h := (∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l)).2
  have e : ((∑ c, boundedTaylorMap tay htay ιa ha (M a c) * boundedTaylorMap tay htay ιb hb (M⁻¹ c l) :
      (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) : MvPowerSeries (Fin n) Ω) = taylorMatrixQuotientEntry tay ιa ιb M a l := by
    simp [taylorMatrixQuotientEntry, coe_boundedTaylorMap]
  rw [e] at h
  exact h

end

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end WindowEstimate

section WeightedCoeffBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

theorem bddAbove_weighted_coeff_norm_of_hasBoundedCoeffs {Ω : Type u} [NormedField Ω] {n : ℕ} (f : MvPowerSeries (Fin n) Ω) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I f‖ * r ^ I.degree) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  rintro _ ⟨I, rfl⟩
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (hC I)

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end WeightedCoeffBound
