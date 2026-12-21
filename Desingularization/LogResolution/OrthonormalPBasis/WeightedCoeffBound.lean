import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
import Desingularization.LogResolution.OrthonormalPBasis.PBasisMonomial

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

theorem matrixStableUnderIsometries_iff_exists_windowEstimate {E : Type u} [NormedField E] (F : PerfectPBasisTriangularFrame p E) (e : ℕ) :
    F.MatrixStableUnderIsometries e ↔ ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ WindowEstimate F e C₀ t₀ := Iff.rfl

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

theorem weightedCoeffBounded_of_windowEstimate {E Kb Ω : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [CharP Ω p]
    (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) (F : PerfectPBasisTriangularFrame p E) (e : ℕ) (C₀ t₀ : ℝ) (hW : WindowEstimate F e C₀ t₀) (T : E →+* Kb)
    (hT : ∀ x, ‖T x‖ = ‖x‖) (Kc : Subfield Kb) (hBP : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc) (n : ℕ)
    (z : Fin n → Kb) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (b : Fin e → Kb)
    (hf : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b))
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (htay0 : ∀ x, constantCoeff (tay x) = x) (htayz : ∀ s, tay (z s) = C (z s) + X s)
    (hK : ∀ x ∈ Kc, ∀ I (ι₁ ι₂ : Kb →+* Ω), (∀ y ∈ Kc, ι₁ y = ι₂ y) →
      ι₁ (coeff I (tay x)) = ι₂ (coeff I (tay x)))
    (ι₁ ι₂ : Kb →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖)
    (hag : ∀ y ∈ Kc, ι₁ y = ι₂ y) (μ : ℝ) (hμ : 0 ≤ μ)
    (hg : WeightedCoeffBounded tay ι₁ ι₂ (F.M.map T) μ (Real.exp t₀)) :
    WeightedCoeffBounded tay ι₁ ι₂ (F.M.map T) μ (Real.exp (C₀ * (n * p * μ))) := by
  have hCKb : CharP Kb p := charP_of_injective_ringHom T.injective p
  set r := Real.exp (-μ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨H, iH, iU, ψ, hψ, hpb⟩ := hOm Ω n r (boundedSubring) hr0 hr1 (fun f => Iff.rfl)
  set P₁ := boundedTaylorMap tay htay ι₁ h₁
  set P₂ := boundedTaylorMap tay htay ι₂ h₂
  have hCH : CharP H p := charP_of_injective_ringHom ((ψ.comp P₁).comp T).injective p
  have hiso : ∀ (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (y : Kb), ‖ψ (boundedTaylorMap tay htay ι hι y)‖ = ‖y‖ := by
    intro ι hι y
    rw [hψ, coe_boundedTaylorMap]
    refine iSup_weighted_coeff_norm_eq_of_le_constantCoeff _ _ ?_ (fun I => by rw [coeff_map, hι]; exact htay y I) hr0.le hr1
    rw [coeff_map, hι, coeff_zero_eq_constantCoeff_apply, htay0]
  have hfac : r⁻¹ ^ (n * p) = Real.exp (n * p * μ) := by
    rw [hr, Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hapb : ∀ (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖),
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => ((ψ.comp (boundedTaylorMap tay htay ι hι)).comp T) (F.u s))
        (fun s => (ψ.comp (boundedTaylorMap tay htay ι hι)) (b s))) (Real.exp (n * p * μ)) := by
    intro ι hι
    have e : Sum.elim (fun s => ((ψ.comp (boundedTaylorMap tay htay ι hι)).comp T) (F.u s))
        (fun s => (ψ.comp (boundedTaylorMap tay htay ι hι)) (b s)) =
        fun s => (ψ.comp (boundedTaylorMap tay htay ι hι)) (Sum.elim (fun s => T (F.u s)) b s) := by
      funext s; cases s <;> rfl
    rw [e]
    refine isAlmostOrthonormalPBasis_map_of_isOrthonormalPBasis z _ (ψ.comp (boundedTaylorMap tay htay ι hι)) (fun y => (hiso ι hι y).le) hz hf _ ?_
    have := hpb (fun s => ι (z s)) (fun s => boundedTaylorMap tay htay ι hι (z s))
      (fun s => by rw [hι]; exact norm_le_one_of_isOrthonormalPBasis hz s)
      (fun s => by rw [coe_boundedTaylorMap, htayz, map_add, map_C, map_X])
    rw [hfac] at this
    exact this
  set M := F.M.map T with hMdef
  have hdet : IsUnit M.det := isUnit_det_of_lowerTriangular M (fun a => by
      simp only [hMdef, Matrix.map_apply]; exact (map_ne_zero T).mpr (F.diag a).2)
    (fun a l h => by simp only [hMdef, Matrix.map_apply, F.tri a l h, map_zero])
  have eM : ∀ Φ : Kb →+* H, F.M.map (Φ.comp T) = M.map Φ := fun Φ => by ext; rfl
  have hent := norm_mul_inv_apply_eq_iSup_taylorMatrixQuotientEntry tay htay ψ r hψ M hdet
  have hW' := hW H ((ψ.comp P₁).comp T) ((ψ.comp P₂).comp T) (fun s => (ψ.comp P₁) (b s))
    (fun s => (ψ.comp P₂) (b s)) (n * p * μ)
    (fun x => ⟨(hiso ι₁ h₁ _).trans (hT x), (hiso ι₂ h₂ _).trans (hT x)⟩)
    (fun x hx => by
      show ψ (P₁ (T x)) = ψ (P₂ (T x))
      congr 1
      apply Subtype.ext
      rw [coe_boundedTaylorMap, coe_boundedTaylorMap]
      ext I
      rw [coeff_map, coeff_map]
      exact hK _ (hBP x hx) I ι₁ ι₂ hag)
    (by positivity) (hapb ι₁ h₁) (hapb ι₂ h₂)
    (by
      rw [eM, eM]
      intro a l
      rw [hent ι₁ ι₂ h₁ h₂, hent ι₂ ι₁ h₂ h₁]
      exact ⟨ciSup_le fun I => (hg a l I).1, ciSup_le fun I => (hg a l I).2⟩)
  rw [eM, eM] at hW'
  intro a l I
  have w := hW' a l
  rw [hent ι₁ ι₂ h₁ h₂, hent ι₂ ι₁ h₂ h₁] at w
  exact ⟨(le_ciSup (bddAbove_weighted_coeff_norm_of_hasBoundedCoeffs _ (hasBoundedCoeffs_taylorMatrixQuotientEntry tay htay M ι₁ ι₂ h₁ h₂ a l) hr0.le hr1) I).trans w.1,
    (le_ciSup (bddAbove_weighted_coeff_norm_of_hasBoundedCoeffs _ (hasBoundedCoeffs_taylorMatrixQuotientEntry tay htay M ι₂ ι₁ h₂ h₁ a l) hr0.le hr1) I).trans w.2⟩

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end WeightedCoeffBound
