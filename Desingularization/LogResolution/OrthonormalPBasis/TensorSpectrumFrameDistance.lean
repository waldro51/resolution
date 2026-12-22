module

public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.LogResolution.UniformizationStates.TriangularFrames
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrum
public import Desingularization.CompleteValuedFields.NormedFieldRingHomNorm

@[expose] public section

section PBasisMonomial

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def pBasisMonomial {E : Type u} [CommRing E] {σ : Type} [Fintype σ] (u : σ → E) (I : σ → Fin p) : E :=
  ∏ s, u s ^ (I s : ℕ)

theorem map_pBasisMonomial {E H : Type u} [CommRing E] [CommRing H] {σ : Type} [Fintype σ] (Φ : E →+* H)
    (u : σ → E) (I : σ → Fin p) : Φ (pBasisMonomial u I) = pBasisMonomial (fun s => Φ (u s)) I := by
  simp [pBasisMonomial, map_prod, map_pow]

theorem norm_le_one_of_isOrthonormalPBasis {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E}
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (s : σ) : ‖u s‖ ≤ 1 :=
  (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 s

theorem norm_pBasisMonomial_le_one {E : Type u} [NormedField E] {σ : Type} [Fintype σ] {u : σ → E}
    (hu : ∀ s, ‖u s‖ ≤ 1) (I : σ → Fin p) : ‖pBasisMonomial u I‖ ≤ 1 := by
  rw [pBasisMonomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu s)

theorem eq_of_sum_pBasisMonomial_mul_pow_eq {E : Type u} [NormedField E] [CharP E p] {σ : Type} [Fintype σ] [DecidableEq σ]
    {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x y : (σ → Fin p) → E)
    (h : ∑ I, pBasisMonomial u I * x I ^ p = ∑ I, pBasisMonomial u I * y I ^ p) : x = y := by
  funext J
  have h1 := (hu.2 (x - y) J).1
  have h2 : ∑ I, (∏ m, u m ^ (I m : ℕ)) * (x - y) I ^ p = 0 := by
    simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  rw [h2, norm_zero] at h1
  have h3 : ‖(x - y) J‖ = 0 := by
    have := pow_eq_zero_iff (n := p) (a := ‖(x - y) J‖) hp.out.ne_zero
    exact this.mp (le_antisymm h1 (by positivity))
  rw [norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h3
  exact h3

theorem isAlmostOrthonormalPBasis_map_of_isOrthonormalPBasis {E H : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField H]
    [IsUltrametricDist H] [CharP H p] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (z : σ → E) (f : τ → E) (Φ : E →+* H) (hΦ : ∀ y, ‖Φ y‖ ≤ ‖y‖)
    (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hf : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p f) (ρ : ℝ) (h : IsAlmostOrthonormalPBasis p (fun s => Φ (z s)) ρ) :
    IsAlmostOrthonormalPBasis p (fun s => Φ (f s)) ρ := by
  choose A hA using fun I : τ → Fin p => hz.1 (pBasisMonomial f I)
  choose B hB using fun J : σ → Fin p => hf.1 (pBasisMonomial z J)
  have hfle := norm_le_one_of_isOrthonormalPBasis hf
  have hzle := norm_le_one_of_isOrthonormalPBasis hz
  have hAn : ∀ I J, ‖A I J‖ ≤ 1 := fun I J => by
    have h1 := (hz.2 (A I) J).1
    rw [← hA I] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h1.trans (norm_pBasisMonomial_le_one hfle I))
  have hBn : ∀ J I, ‖B J I‖ ≤ 1 := fun J I => by
    have h1 := (hf.2 (B J) I).1
    rw [← hB J] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h1.trans (norm_pBasisMonomial_le_one hzle J))
  have hAB : ∀ I, (fun K => ∑ J, A I J * B J K) = fun K => if I = K then 1 else 0 := by
    intro I
    apply eq_of_sum_pBasisMonomial_mul_pow_eq hf
    have e1 : pBasisMonomial f I = ∑ K, pBasisMonomial f K * (∑ J, A I J * B J K) ^ p := by
      conv_lhs => rw [show pBasisMonomial f I = ∑ J, pBasisMonomial z J * A I J ^ p from hA I]
      simp_rw [show ∀ J, pBasisMonomial z J = ∑ K, pBasisMonomial f K * B J K ^ p from hB]
      simp only [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => by ring
    rw [← e1]
    simp [ite_pow, Finset.sum_ite_eq, zero_pow hp.out.ne_zero]
  have hmo : ∀ {κ : Type} [Fintype κ] (u : κ → E) (I : κ → Fin p), Φ (pBasisMonomial u I) = pBasisMonomial (fun s => Φ (u s)) I :=
    fun u I => map_pBasisMonomial Φ u I
  refine ⟨fun s => (hΦ _).trans (hfle s), fun y => ?_, fun a K => ?_⟩
  · obtain ⟨c, hc⟩ := h.2.1 y
    refine ⟨fun I => ∑ J, Φ (B J I) * c J, ?_⟩
    rw [hc]
    have e : ∀ J, pBasisMonomial (fun s => Φ (z s)) J = ∑ I, pBasisMonomial (fun s => Φ (f s)) I * Φ (B J I) ^ p := by
      intro J
      rw [← hmo, hB J, map_sum]
      simp only [map_mul, map_pow]
      exact Finset.sum_congr rfl fun I _ => by rw [← hmo f I]; rfl
    change ∑ J, pBasisMonomial (fun s => Φ (z s)) J * c J ^ p = ∑ I, pBasisMonomial (fun s => Φ (f s)) I * (∑ J, Φ (B J I) * c J) ^ p
    simp_rw [e]
    simp only [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  · set c : (σ → Fin p) → H := fun J => ∑ I, Φ (A I J) * a I with hc
    have eS : ∑ I, (∏ s, Φ (f s) ^ (I s : ℕ)) * a I ^ p = ∑ J, (∏ s, Φ (z s) ^ (J s : ℕ)) * c J ^ p := by
      change ∑ I, pBasisMonomial (fun s => Φ (f s)) I * a I ^ p = ∑ J, pBasisMonomial (fun s => Φ (z s)) J * c J ^ p
      have e : ∀ I, pBasisMonomial (fun s => Φ (f s)) I = ∑ J, pBasisMonomial (fun s => Φ (z s)) J * Φ (A I J) ^ p := by
        intro I
        rw [← hmo, hA I, map_sum]
        simp only [map_mul, map_pow]
        exact Finset.sum_congr rfl fun J _ => by rw [← hmo z J]; rfl
      simp_rw [e, hc]
      simp only [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
    have eK : a K = ∑ J, Φ (B J K) * c J := by
      have h1 : ∑ J, Φ (B J K) * c J = ∑ I, a I * Φ (∑ J, A I J * B J K) := by
        simp only [hc, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
      rw [h1]
      have h2 : ∀ I, ∑ J, A I J * B J K = if I = K then 1 else 0 := fun I => congrFun (hAB I) K
      simp [h2, Finset.sum_ite_eq']
    have hne : Nonempty (σ → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
    obtain ⟨J, -, hJ⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ fun J => Φ (B J K) * c J
    have h3 : ‖a K‖ ≤ ‖c J‖ := by
      rw [eK]
      refine hJ.trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hΦ _).trans (hBn J K))
    rw [eS]
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 p).trans (h.2.2 c J)

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end PBasisMonomial

section WeightedCoeffBound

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

end WeightedCoeffBound

section TaylorWindowData

section TensorSpectrum

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

section
variable {Kb : Type u} [Field Kb] (Kc : Subfield Kb)

noncomputable def tensorProductMap {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) :
    Kb ⊗[Kc] Kb →+* Ω :=
  letI : Algebra Kc Ω := (ι₁.comp Kc.subtype).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ ι₁ with commutes' := fun _ => rfl } : Kb →ₐ[Kc] Ω)
    ({ ι₂ with commutes' := fun c => (h c c.2).symm } : Kb →ₐ[Kc] Ω)).toRingHom

theorem tensorProductMap_tmul {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a b : Kb) :
    tensorProductMap Kc ι₁ ι₂ h (a ⊗ₜ b) = ι₁ a * ι₂ b := rfl

theorem ringHom_tensorProduct_ext {Ω : Type u} [Field Ω] (f g : Kb ⊗[Kc] Kb →+* Ω)
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) (t : Kb ⊗[Kc] Kb) : f t = g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add s t hs ht => rw [map_add, map_add, hs, ht]

end

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb)

theorem norm_tensorProductMap_mem_tensorSpectrum {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (ι₁ ι₂ : Kb →+* Ω)
    (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) :
    (fun t => ‖tensorProductMap Kc ι₁ ι₂ h t‖) ∈ tensorSpectrum Kc Kb Kb := by
  refine ⟨fun a b => by simp [map_mul], fun a b => by
      beta_reduce
      rw [map_add]
      exact IsUltrametricDist.norm_add_le_max _ _,
    fun a b => by
      beta_reduce
      rw [tensorProductMap_tmul, norm_mul, h₁, h₂]⟩

theorem exists_isometric_embeddings_of_mem_tensorSpectrum (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (x : Kb ⊗[Kc] Kb → ℝ) (hx : x ∈ tensorSpectrum Kc Kb Kb) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω)
      (_ : IsAlgClosed Ω) (ι₁ ι₂ : Kb →+* Ω) (_ : ∀ x, ‖ι₁ x‖ = ‖x‖) (_ : ∀ x, ‖ι₂ x‖ = ‖x‖)
      (h : ∀ y ∈ Kc, ι₁ y = ι₂ y), ∀ t, x t = ‖tensorProductMap Kc ι₁ ι₂ h t‖ := by
  obtain ⟨K, iK, iKU, ψ, hψ⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_normedField_norm_comp_eq x (TowerConnectedness.apply_mul_of_mem_tensorSpectrum hx) (TowerConnectedness.apply_add_le_max_of_mem_tensorSpectrum hx)
    (TowerConnectedness.apply_one_of_mem_tensorSpectrum hx) (TowerConnectedness.apply_zero_of_mem_tensorSpectrum hx) (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx)
  obtain ⟨S, iS, iSU, iSC, iSA, f, hf⟩ := hAmb K
  let g : Kb ⊗[Kc] Kb →+* S := f.comp ψ
  have hg : ∀ t, ‖g t‖ = x t := fun t => by simp [g, hf, hψ]
  let ι₁ : Kb →+* S := g.comp Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : Kb →+* S := g.comp (Algebra.TensorProduct.includeRight : Kb →ₐ[Kc] Kb ⊗[Kc] Kb).toRingHom
  have h₁ : ∀ y, ‖ι₁ y‖ = ‖y‖ := fun y => by
    simp only [ι₁, RingHom.comp_apply, hg, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    simp
  have h₂ : ∀ y, ‖ι₂ y‖ = ‖y‖ := fun y => by
    simp only [ι₂, RingHom.comp_apply, hg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    simp
  have h : ∀ y ∈ Kc, ι₁ y = ι₂ y := fun y hy => by
    simp only [ι₁, ι₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    congr 1
    have e1 := Algebra.TensorProduct.algebraMap_apply (R := Kc) (A := Kb) (B := Kb) (⟨y, hy⟩ : Kc)
    have e2 := Algebra.TensorProduct.algebraMap_apply' (R := Kc) (A := Kb) (B := Kb) (⟨y, hy⟩ : Kc)
    exact e1.symm.trans e2
  refine ⟨S, iS, iSU, iSC, iSA, ι₁, ι₂, h₁, h₂, h, fun t => ?_⟩
  rw [← hg t]
  congr 1
  refine ringHom_tensorProduct_ext Kc g (tensorProductMap Kc ι₁ ι₂ h) (fun a b => ?_) t
  rw [tensorProductMap_tmul]
  simp only [ι₁, ι₂, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end TensorSpectrum

section WeightedTensorCoeffBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb) {n m : ℕ}
  (tay : Kb →+* MvPowerSeries (Fin n) Kb) (M : Matrix (Fin m) (Fin m) Kb)

noncomputable def tensorEntryCoeff (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.1 (tay (M a c)) ⊗ₜ[Kc] coeff q.2 (tay (M⁻¹ c l))

noncomputable def tensorEntryCoeffSwap (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.2 (tay (M⁻¹ c l)) ⊗ₜ[Kc] coeff q.1 (tay (M a c))

theorem tensorProductMap_tensorEntryCoeff {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    tensorProductMap Kc ι₁ ι₂ h (tensorEntryCoeff Kc tay M a l I) = coeff I (taylorMatrixQuotientEntry tay ι₁ ι₂ M a l) := by
  simp only [tensorEntryCoeff, taylorMatrixQuotientEntry, map_sum, tensorProductMap_tmul, coeff_mul, coeff_map]

theorem tensorProductMap_tensorEntryCoeffSwap {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    tensorProductMap Kc ι₁ ι₂ h (tensorEntryCoeffSwap Kc tay M a l I) = coeff I (taylorMatrixQuotientEntry tay ι₂ ι₁ M a l) := by
  simp only [tensorEntryCoeffSwap, taylorMatrixQuotientEntry, map_sum, tensorProductMap_tmul, coeff_mul, coeff_map]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem sum_le_of_mem_tensorSpectrum {x : Kb ⊗[Kc] Kb → ℝ} (hx : x ∈ tensorSpectrum Kc Kb Kb) {ι : Type*} (s : Finset ι)
    (f : ι → Kb ⊗[Kc] Kb) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, x (f i) ≤ C) : x (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, TowerConnectedness.apply_zero_of_mem_tensorSpectrum hx]; exact hC
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (TowerConnectedness.apply_add_le_max_of_mem_tensorSpectrum hx _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def entryNormBound (M : Matrix (Fin m) (Fin m) Kb) : ℝ := 1 + ∑ a, ∑ c, ‖M a c‖

theorem norm_apply_le_entryNormBound (M : Matrix (Fin m) (Fin m) Kb) (a c) : ‖M a c‖ ≤ entryNormBound M := by
  have h1 : ‖M a c‖ ≤ ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun c => ‖M a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  have h2 : ∑ c, ‖M a c‖ ≤ ∑ a, ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun a => ∑ c, ‖M a c‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  unfold entryNormBound; linarith

theorem one_le_entryNormBound (M : Matrix (Fin m) (Fin m) Kb) : 1 ≤ entryNormBound M := by
  unfold entryNormBound
  have : 0 ≤ ∑ a, ∑ c, ‖M a c‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem tensorEntryCoeff_le_entryNormBound_mul (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) {x : Kb ⊗[Kc] Kb → ℝ}
    (hx : x ∈ tensorSpectrum Kc Kb Kb) (a l I) :
    x (tensorEntryCoeff Kc tay M a l I) ≤ entryNormBound M * entryNormBound M⁻¹ ∧ x (tensorEntryCoeffSwap Kc tay M a l I) ≤ entryNormBound M * entryNormBound M⁻¹ := by
  have h0 : 0 ≤ entryNormBound M * entryNormBound M⁻¹ := mul_nonneg (by linarith [one_le_entryNormBound M]) (by linarith [one_le_entryNormBound M⁻¹])
  unfold tensorEntryCoeff tensorEntryCoeffSwap
  constructor
  · refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    exact mul_le_mul ((htay _ _).trans (norm_apply_le_entryNormBound M a c)) ((htay _ _).trans (norm_apply_le_entryNormBound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_entryNormBound M])
  · refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, mul_comm]
    exact mul_le_mul ((htay _ _).trans (norm_apply_le_entryNormBound M a c)) ((htay _ _).trans (norm_apply_le_entryNormBound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_entryNormBound M])

def WeightedTensorCoeffBounded (x : Kb ⊗[Kc] Kb → ℝ) (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), x (tensorEntryCoeff Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β ∧
    x (tensorEntryCoeffSwap Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β

theorem weightedTensorCoeffBounded_iff {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (x : Kb ⊗[Kc] Kb → ℝ) (hx : ∀ t, x t = ‖tensorProductMap Kc ι₁ ι₂ h t‖) (μ β : ℝ) :
    WeightedTensorCoeffBounded Kc tay M x μ β ↔ WeightedCoeffBounded tay ι₁ ι₂ M μ β := by
  unfold WeightedTensorCoeffBounded WeightedCoeffBounded
  simp only [hx, tensorProductMap_tensorEntryCoeff, tensorProductMap_tensorEntryCoeffSwap]

end

theorem mul_exp_pow_le_interpolate {y B μ q K : ℝ} (hy0 : 0 ≤ y) (hyB : y ≤ B) (hB : 1 ≤ B) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (d : ℕ) (h : y * Real.exp (-μ) ^ d ≤ Real.exp K) :
    y * Real.exp (-(q * μ)) ^ d ≤ Real.exp (q * K + (1 - q) * Real.log B) := by
  set E := Real.exp (-μ) ^ d with hE
  have hE0 : 0 ≤ E := by positivity
  have e1 : Real.exp (-(q * μ)) ^ d = E ^ q := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_mul]; ring_nf
  have e2 : y = y ^ q * y ^ (1 - q) := by
    rw [← Real.rpow_add' hy0 (by norm_num : q + (1 - q) ≠ 0)]; simp
  have hB0 : 0 < B := by linarith
  calc y * Real.exp (-(q * μ)) ^ d = (y * E) ^ q * y ^ (1 - q) := by
        rw [e1, Real.mul_rpow hy0 hE0]; nth_rewrite 1 [e2]; ring
    _ ≤ Real.exp K ^ q * B ^ (1 - q) := by
        apply mul_le_mul (Real.rpow_le_rpow (by positivity) h hq0)
          (Real.rpow_le_rpow hy0 hyB (by linarith)) (by positivity) (by positivity)
    _ = Real.exp (q * K + (1 - q) * Real.log B) := by
        rw [← Real.exp_mul, Real.rpow_def_of_pos hB0, ← Real.exp_add]; ring_nf

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end WeightedTensorCoeffBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries Filter Topology
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

theorem le_one_of_forall_mul_exp_pow_le_exp {y q μ₁ Cc : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ)
    (h : ∀ k : ℕ, y * Real.exp (-(q ^ k * μ₁)) ^ d ≤ Real.exp (Cc * (q ^ k * μ₁))) : y ≤ 1 := by
  have ht : Tendsto (fun k : ℕ => q ^ k * μ₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const μ₁
  have h1 : Tendsto (fun k : ℕ => y * Real.exp (-(q ^ k * μ₁)) ^ d) atTop
      (𝓝 (y * Real.exp (-0) ^ d)) :=
    ((continuous_const.mul ((Real.continuous_exp.comp continuous_neg).pow d)).tendsto 0).comp ht
  have h2 : Tendsto (fun k : ℕ => Real.exp (Cc * (q ^ k * μ₁))) atTop (𝓝 (Real.exp (Cc * 0))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).comp ht
  have := le_of_tendsto_of_tendsto' h1 h2 h
  simpa using this

structure TaylorWindowData (p : ℕ) (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField Kb] [IsUltrametricDist Kb] (Kc : Subfield Kb) (n : ℕ) where
  F : PerfectPBasisTriangularFrame p E
  e : ℕ
  C₀ : ℝ
  t₀ : ℝ
  hC₀ : 0 < C₀
  ht₀ : 0 < t₀
  hW : WindowEstimate F e C₀ t₀
  T : E →+* Kb
  hT : ∀ x, ‖T x‖ = ‖x‖
  embedding_mem_of_mem : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc
  z : Fin n → Kb
  hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z
  b : Fin e → Kb
  hf : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b)
  taylor : Kb →+* MvPowerSeries (Fin n) Kb
  htay : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  htay0 : ∀ x, constantCoeff (taylor x) = x
  htayz : ∀ s, taylor (z s) = C (z s) + X s
  hK : ∀ x ∈ Kc, ∀ I (Ω : Type u) [Field Ω] (ι₁ ι₂ : Kb →+* Ω), (∀ y ∈ Kc, ι₁ y = ι₂ y) →
      ι₁ (coeff I (taylor x)) = ι₂ (coeff I (taylor x))

namespace TaylorWindowData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TaylorWindowData p E Kb Kc n)

noncomputable def frameMatrix : Matrix (Fin S.F.m) (Fin S.F.m) Kb := S.F.M.map S.T

end TaylorWindowData

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end TaylorWindowData

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

theorem exists_isSeparable_primitive_element_of_finset {Kb : Type u} [Field Kb] (Kc : Subfield Kb) (s : Finset Kb)
    (hs : ∀ a ∈ s, IsSeparable Kc a) : ∃ θ : Kb, IsSeparable Kc θ ∧
      (∀ a ∈ s, a ∈ Kc ⊔ Subfield.closure {θ}) ∧ ∀ x ∈ Kc ⊔ Subfield.closure {θ}, IsSeparable Kc x := by
  set L := IntermediateField.adjoin Kc (s : Set Kb)
  haveI : FiniteDimensional Kc L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  haveI : Algebra.IsSeparable Kc L := (IntermediateField.isSeparable_adjoin_iff_isSeparable Kc Kb).mpr hs
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Kc L
  have hL : IntermediateField.adjoin Kc {(α : Kb)} = L := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have sepL : ∀ x ∈ L, IsSeparable Kc x := fun x hx => by
    have := Algebra.IsSeparable.isSeparable Kc (⟨x, hx⟩ : L)
    unfold IsSeparable at this ⊢
    rwa [IntermediateField.minpoly_eq] at this
  have hr : Set.range (algebraMap Kc Kb) = (Kc : Set Kb) := by
    ext y
    constructor
    · rintro ⟨c, rfl⟩; exact c.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  have hK1 : Kc ⊔ Subfield.closure {(α : Kb)} = (IntermediateField.adjoin Kc {(α : Kb)}).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, hr, Subfield.closure_eq]
  have mem : ∀ x, x ∈ Kc ⊔ Subfield.closure {(α : Kb)} ↔ x ∈ L := by
    intro x
    rw [hK1]
    change x ∈ IntermediateField.adjoin Kc {(α : Kb)} ↔ x ∈ L
    rw [hL]
  refine ⟨α, sepL _ α.2, fun a ha => (mem a).mpr (IntermediateField.subset_adjoin Kc _ ha),
    fun x hx => sepL x ((mem x).mp hx)⟩

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor
