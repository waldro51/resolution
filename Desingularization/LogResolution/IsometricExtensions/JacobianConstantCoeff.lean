module

public import Desingularization.LogResolution.IsometricExtensions.BaseVerticalExponents

@[expose] public section

section RenameBaseExponent

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

def IsBaseExponent (K : Fin n →₀ ℕ) : Prop := ∀ x : Fin n, j ≤ (x : ℕ) → K x = 0

lemma embDomain_baseExponent {K : Fin n →₀ ℕ} (hK : IsBaseExponent (j := j) K) :
    Finsupp.embDomain (baseEmbedding hj) (baseExponent hj K) = K := by
  ext x
  by_cases h : (x : ℕ) < j
  · have : x = baseEmbedding hj ⟨x, h⟩ := rfl
    rw [this, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_apply_of_injective (baseEmbedding hj).injective, baseExponent_apply]
    rfl
  · rw [Finsupp.embDomain_of_notMem_range, hK x (not_lt.1 h)]
    rintro ⟨m, hm⟩
    apply h
    rw [← hm]
    exact m.2

lemma isBaseExponent_embDomain (L : Fin j →₀ ℕ) : IsBaseExponent (j := j) (Finsupp.embDomain (baseEmbedding hj) L) := by
  intro x hx
  rw [Finsupp.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  have : (x : ℕ) < j := by
    rw [← hm]
    exact m.2
  omega

lemma mem_range_mapDomain_iff_isBaseExponent (K : Fin n →₀ ℕ) :
    K ∈ Set.range (Finsupp.mapDomain (baseEmbedding hj)) ↔ IsBaseExponent (j := j) K := by
  constructor
  · rintro ⟨L, rfl⟩
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact isBaseExponent_embDomain hj L
  · intro h
    refine ⟨baseExponent hj K, ?_⟩
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact embDomain_baseExponent hj h

lemma coeff_rename_of_not_isBaseExponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin n →₀ ℕ} (hK : ¬ IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = 0 :=
  coeff_rename_eq_zero _ _ (fun h => hK ((mem_range_mapDomain_iff_isBaseExponent hj K).1 h))

lemma coeff_rename_of_isBaseExponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin n →₀ ℕ} (hK : IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = coeff (baseExponent hj K) f := by
  conv_lhs => rw [← embDomain_baseExponent hj hK]
  exact coeff_embDomain_rename _ _ _

lemma eq_rename_killCompl_of_varsSubset {f : MvPowerSeries (Fin n) P}
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) : f = rename (baseEmbedding hj) (killCompl (baseEmbedding hj) f) := by
  ext K
  by_cases hK : IsBaseExponent (j := j) K
  · rw [coeff_rename_of_isBaseExponent hj _ hK, coeff_killCompl, embDomain_baseExponent hj hK]
  · rw [coeff_rename_of_not_isBaseExponent hj _ hK]
    by_contra h
    apply hK
    intro x hx
    by_contra h2
    have := hf K h x (Finsupp.mem_support_iff.2 h2)
    simp only [Set.mem_setOf_eq] at this
    omega

lemma killCompl_rename (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : killCompl (baseEmbedding hj) (rename (baseEmbedding hj) f) = f :=
  killCompl_rename_app f

lemma killCompl_comp_rename (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) f)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))) f := by
  ext J
  rw [coeff_killCompl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  rw [← (Finsupp.embDomain_injective (baseEmbedding hj)).tsum_eq
    (f := fun I => coeff I (rename (baseEmbedding hj) f) * coeff (Finsupp.embDomain (baseEmbedding hj) J) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I))]
  · refine tsum_congr fun I => ?_
    rw [coeff_embDomain_rename, ← coeff_killCompl]
    congr 2
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [Finsupp.prod_embDomain]
    simp only [Finsupp.prod, map_prod, map_pow]
  · intro I hI
    by_contra h
    apply hI
    simp only
    rw [coeff_rename_of_not_isBaseExponent hj, zero_mul]
    intro hB
    exact h ⟨baseExponent hj I, embDomain_baseExponent hj hB⟩

lemma evalTsum_rename (a : Fin n → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (rename (baseEmbedding hj) f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a (baseEmbedding hj m)) f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [← (Finsupp.embDomain_injective (baseEmbedding hj)).tsum_eq
    (f := fun I => coeff I (rename (baseEmbedding hj) f) * I.prod fun m e => a m ^ e)]
  · refine tsum_congr fun I => ?_
    rw [coeff_embDomain_rename, Finsupp.prod_embDomain]
  · intro I hI
    by_contra h
    apply hI
    simp only
    rw [coeff_rename_of_not_isBaseExponent hj, zero_mul]
    intro hB
    exact h ⟨baseExponent hj I, embDomain_baseExponent hj hB⟩

lemma coeff_formalPartialDeriv {σ : Type} (m : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) = ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) f := rfl

lemma isBaseExponent_add_single_iff (K : Fin n →₀ ℕ) (l : Fin j) :
    IsBaseExponent (j := j) (K + Finsupp.single (baseEmbedding hj l) 1) ↔ IsBaseExponent (j := j) K := by
  have hl : ((baseEmbedding hj l : Fin n) : ℕ) < j := l.2
  constructor
  · intro h x hx
    have := h x hx
    rw [Finsupp.add_apply] at this
    omega
  · intro h x hx
    rw [Finsupp.add_apply, h x hx, Finsupp.single_apply, if_neg (by rintro rfl; omega)]
    rfl

lemma baseExponent_single (l : Fin j) (c : ℕ) : baseExponent hj (Finsupp.single (baseEmbedding hj l) c) = Finsupp.single l c := by
  ext m
  rw [baseExponent_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr ⟨fun h => (baseEmbedding hj).injective h, fun h => by rw [h]; rfl⟩ rfl rfl

lemma formalPartialDeriv_rename_baseEmbedding (l : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (baseEmbedding hj l) (rename (baseEmbedding hj) f) = rename (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l f) := by
  ext K
  rw [coeff_formalPartialDeriv]
  by_cases hK : IsBaseExponent (j := j) K
  · have h2 := (isBaseExponent_add_single_iff hj K l).2 hK
    rw [coeff_rename_of_isBaseExponent hj _ h2, coeff_rename_of_isBaseExponent hj _ hK, coeff_formalPartialDeriv, baseExponent_add, baseExponent_single]
    rfl
  · have h2 : ¬ IsBaseExponent (j := j) (K + Finsupp.single (baseEmbedding hj l) 1) := fun h =>
      hK ((isBaseExponent_add_single_iff hj K l).1 h)
    rw [coeff_rename_of_not_isBaseExponent hj _ h2, coeff_rename_of_not_isBaseExponent hj _ hK, mul_zero]

lemma formalPartialDeriv_rename_of_le {l : Fin n} (hl : j ≤ (l : ℕ)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (rename (baseEmbedding hj) f) = 0 := by
  ext K
  rw [coeff_formalPartialDeriv, map_zero, coeff_rename_of_not_isBaseExponent hj, mul_zero]
  intro h
  have := h l hl
  rw [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl] at this
  omega

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end RenameBaseExponent

section BlockTriangularDeterminant

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_det_le_one_of_norm_le_one {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ Q)
    (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one Q _) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

variable {n j : ℕ} (hj : j ≤ n)

def baseEquiv : Fin j ≃ {b : Fin n // (b : ℕ) < j} where
  toFun l := ⟨baseEmbedding hj l, l.2⟩
  invFun b := ⟨b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem det_mul_det_submatrix_eq_of_block_triangular (A B : Matrix (Fin j) (Fin j) Q) (T : Matrix (Fin n) (Fin n) Q)
    (hT : ∀ a b, ‖T a b‖ ≤ 1) (hdT : ‖T.det‖ = 1) (hB : B.det ≠ 0)
    (H : ∀ m (b : Fin n), ∑ l, A m l * T (baseEmbedding hj l) b = if h : (b : ℕ) < j then B m ⟨b, h⟩ else 0) :
    ‖(T.submatrix (baseEmbedding hj) (baseEmbedding hj)).det‖ = 1 ∧ A.det * (T.submatrix (baseEmbedding hj) (baseEmbedding hj)).det = B.det := by
  set Tu := T.submatrix (baseEmbedding hj) (baseEmbedding hj) with hTu
  have hAB : A * Tu = B := by
    ext m b
    rw [Matrix.mul_apply]
    have := H m (baseEmbedding hj b)
    rw [dif_pos (show ((baseEmbedding hj b : Fin n) : ℕ) < j from b.2)] at this
    exact this
  have hdet : A.det * Tu.det = B.det := by rw [← Matrix.det_mul, hAB]
  refine ⟨?_, hdet⟩
  have hA : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hB ?_
    rw [← hdet, h0, zero_mul]
  have hoff : ∀ (l : Fin j) (b : Fin n), ¬ (b : ℕ) < j → T (baseEmbedding hj l) b = 0 := by
    intro l b hb
    set v : Matrix (Fin j) Unit Q := fun l _ => T (baseEmbedding hj l) b
    have hv : A * v = 0 := by
      ext m u
      rw [Matrix.mul_apply]
      have := H m b
      rw [dif_neg hb] at this
      exact this
    have : v = 0 := by
      rw [← Matrix.nonsing_inv_mul_cancel_left A v hA, hv, Matrix.mul_zero]
    exact congrFun (congrFun this l) ()
  let e := Equiv.sumCompl (fun b : Fin n => (b : ℕ) < j)
  have hsplit : T.det = Tu.det * (T.submatrix (Subtype.val : {b : Fin n // ¬ (b : ℕ) < j} → Fin n)
      Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self e T]
    rw [← Matrix.fromBlocks_toBlocks (T.submatrix e e)]
    have h12 : (T.submatrix e e).toBlocks₁₂ = 0 := by
      ext a b
      simp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply]
      exact hoff ⟨a.1, a.2⟩ b.1 b.2
    rw [h12, Matrix.det_fromBlocks_zero₁₂]
    congr 1
    rw [hTu, ← Matrix.det_submatrix_equiv_self (baseEquiv hj)]
    rfl
  have h1 := norm_det_le_one_of_norm_le_one Tu (fun a b => hT _ _)
  have h2 := norm_det_le_one_of_norm_le_one (T.submatrix (Subtype.val : {b : Fin n // ¬ (b : ℕ) < j} → Fin n)
      Subtype.val) (fun a b => hT _ _)
  rw [hsplit, norm_mul] at hdT
  by_contra hne
  have hlt : ‖Tu.det‖ < 1 := lt_of_le_of_ne h1 hne
  have : ‖Tu.det‖ * ‖(T.submatrix (Subtype.val : {b : Fin n // ¬ (b : ℕ) < j} → Fin n)
      Subtype.val).det‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
  linarith

end

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_rename {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rename (baseEmbedding hj) f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max C 0, fun K => ?_⟩
  by_cases hK : IsBaseExponent (j := j) K
  · rw [coeff_rename_of_isBaseExponent hj _ hK]
    exact (hC _).trans (le_max_left _ _)
  · rw [coeff_rename_of_not_isBaseExponent hj _ hK, norm_zero]
    exact le_max_right _ _

lemma constantCoeff_comp {m : ℕ} (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (τ l)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

lemma coeff_single_one_eq_constantCoeff_formalPartialDeriv {σ : Type} (b : σ) (g : MvPowerSeries σ P) :
    coeff (Finsupp.single b 1) g = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]
  simp

variable [CompleteSpace P]

theorem coeff_single_one_comp_rename (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hτ0 : ∀ m, ‖constantCoeff (τ m)‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin n) :
    coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) f)) =
      ∑ l : Fin j, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ (baseEmbedding hj m))) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l f) *
        coeff (Finsupp.single b 1) (τ (baseEmbedding hj l)) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hτ0
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨hτ m, hρ m⟩
  rw [coeff_single_one_eq_constantCoeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hA hρ0 hρ1 (hasBoundedCoeffs_rename hj hf), map_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (baseEmbedding hj))) ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, constantCoeff_comp, formalPartialDeriv_rename_baseEmbedding, evalTsum_rename, ← coeff_single_one_eq_constantCoeff_formalPartialDeriv]
  · intro a _ ha
    have hl : j ≤ (a : ℕ) := by
      by_contra h
      exact ha (Finset.mem_map.2 ⟨⟨a, by omega⟩, Finset.mem_univ _, rfl⟩)
    rw [formalPartialDeriv_rename_of_le hj hl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, zero_mul, map_zero]

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end BlockTriangularDeterminant

section JacobianConstantCoeff

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_eq_of_norm_sub_lt {x y : P} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  have a1 : ‖x‖ ≤ ‖y‖ := h1.trans (max_le h.le le_rfl)
  have a2 : ‖y‖ ≤ ‖x‖ := by
    rcases le_max_iff.1 h2 with h5 | h5
    · linarith
    · exact h5
  exact le_antisymm a1 a2

lemma norm_apply_of_trivialOnGraded {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem isLargeValuedField_of_isometry {k Q : Type u} [Field k] [Algebra k P] [NormedField Q]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (hac : IsAlgClosed Q)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) :
    @IsLargeValuedField k Q _ _ (i.comp (algebraMap k P)).toAlgebra := by
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  obtain ⟨S, hS, hG⟩ := hP.unc
  refine ⟨hac, hsph, honto, fun c hc => ?_, ?_⟩
  · show ‖i (algebraMap k P c)‖ = 1
    rw [hi]; exact hP.triv c hc
  · let e := Equiv.Set.image i S i.injective
    refine ⟨i '' S, fun h => hS ?_, fun G hG0 => ?_⟩
    · haveI := h.to_subtype
      exact Set.countable_coe_iff.1 e.injective.countable
    · have hG' : MvPolynomial.rename e.symm G ≠ 0 := by
        intro h0
        apply hG0
        exact MvPolynomial.rename_injective _ e.symm.injective (by rw [h0, map_zero])
      have h1 := hG _ hG'
      have h2 : i (MvPolynomial.aeval (Subtype.val : S → P) (MvPolynomial.rename e.symm G)) =
          MvPolynomial.aeval (Subtype.val : (i '' S : Set Q) → Q) G := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename,
          MvPolynomial.aeval_def]
        congr 1
        funext x
        show i ((e.symm x : S) : P) = x
        have hx := congrArg Subtype.val (e.apply_symm_apply x)
        rw [Equiv.Set.image_apply] at hx
        exact hx
      rw [← h2, hi, h1]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [coeff_single_one_eq_constantCoeff_formalPartialDeriv]

lemma evalTsum_jacobian [CompleteSpace P] (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x))
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = (Matrix.of fun x b => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x))).det := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF x) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha M.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

end

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

lemma coeff_single_killCompl_baseEmbedding (f : MvPowerSeries (Fin n) P) (b : Fin j) :
    coeff (Finsupp.single b 1) (killCompl (baseEmbedding hj) f) = coeff (Finsupp.single (baseEmbedding hj b) 1) f := by
  rw [coeff_killCompl, Finsupp.embDomain_single]

lemma constantCoeff_killCompl (f : MvPowerSeries (Fin n) P) :
    constantCoeff (killCompl (baseEmbedding hj) f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

lemma coeff_single_rename_baseEmbedding (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (b : Fin n) :
    coeff (Finsupp.single b 1) (rename (baseEmbedding hj) f) =
      if h : (b : ℕ) < j then coeff (Finsupp.single ⟨b, h⟩ 1) f else 0 := by
  split_ifs with h
  · have hb : b = baseEmbedding hj ⟨b, h⟩ := rfl
    have hB : IsBaseExponent (j := j) (Finsupp.single b 1) := by
      intro x hx
      rw [Finsupp.single_apply, if_neg]
      rintro rfl; omega
    rw [coeff_rename_of_isBaseExponent hj _ hB]
    have hu : baseExponent hj (Finsupp.single b 1) = Finsupp.single ⟨b, h⟩ 1 := by
      conv_lhs => rw [hb]
      exact baseExponent_single hj _ 1
    rw [hu]
  · apply coeff_rename_of_not_isBaseExponent hj
    intro hB
    have hb := hB b (not_lt.1 h)
    simp at hb

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end JacobianConstantCoeff
