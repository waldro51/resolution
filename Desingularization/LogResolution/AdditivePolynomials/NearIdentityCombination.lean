module

public import Desingularization.LogResolution.AdditivePolynomials.TruncatedApproximation
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

section BaseCombination

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

structure BaseCombination where
  r : ℕ
  c : Fin r → P
  h : Fin r → M
  hc : ∀ s, c s ∈ S.K'

variable {S}

noncomputable def BaseCombination.value (ρ : S.BaseCombination) : P := ∑ s, ρ.c s * η (ρ.h s)

noncomputable def BaseCombination.expansion (ρ : S.BaseCombination) : MvPowerSeries (Fin m) P := ∑ s, ρ.c s • S.ex (ρ.h s)

lemma BaseCombination.value_mem_ambientRing (ρ : S.BaseCombination) : ρ.value ∈ S.AA :=
  S.AA.sum_mem fun s _ => S.AA.mul_mem (S.K'_AA _ (ρ.hc s)) (S.hL _)

lemma BaseCombination.isRestricted_expansion (ρ : S.BaseCombination) : Desingularization.NonarchimedeanAnalysis.IsRestricted ρ.expansion := S.isRestricted_sum_smul_expansion _ _

variable (S) in
def BaseCombination.one : S.BaseCombination := ⟨1, fun _ => 1, fun _ => 1, fun _ => S.K'.one_mem⟩

lemma BaseCombination.one_value : (BaseCombination.one S).value = 1 := by
  show ∑ _s : Fin 1, (1 : P) * η ((1 : M) : K) = 1
  simp

lemma BaseCombination.one_expansion : (BaseCombination.one S).expansion = 1 := by
  show ∑ _s : Fin 1, (1 : P) • S.ex (1 : M) = 1
  simp

noncomputable def BaseCombination.mul (ρ σ : S.BaseCombination) : S.BaseCombination :=
  ⟨ρ.r * σ.r, fun i => ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2,
    fun i => ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2,
    fun i => S.K'.mul_mem (ρ.hc _) (σ.hc _)⟩

lemma BaseCombination.mul_value (ρ σ : S.BaseCombination) : (ρ.mul σ).value = ρ.value * σ.value := by
  show ∑ i : Fin (ρ.r * σ.r), ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2 *
    η ((ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2 : M)) = _
  simp only [BaseCombination.value, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MulMemClass.coe_mul, map_mul]
  ring

lemma BaseCombination.mul_expansion (ρ σ : S.BaseCombination) : (ρ.mul σ).expansion = ρ.expansion * σ.expansion := by
  show ∑ i : Fin (ρ.r * σ.r), (ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2) •
    S.ex (ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2) = _
  simp only [BaseCombination.expansion, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, smul_mul_smul_comm]

def BaseCombination.sub (ρ σ : S.BaseCombination) : S.BaseCombination :=
  ⟨ρ.r + σ.r, Fin.append ρ.c fun s => -σ.c s, Fin.append ρ.h σ.h, fun i => by
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i
    · rw [Fin.append_left]; exact ρ.hc s
    · rw [Fin.append_right]; exact S.K'.neg_mem (σ.hc s)⟩

lemma BaseCombination.sub_value (ρ σ : S.BaseCombination) : (ρ.sub σ).value = ρ.value - σ.value := by
  show ∑ s : Fin (ρ.r + σ.r), Fin.append ρ.c (fun s => -σ.c s) s * η ((Fin.append ρ.h σ.h s : M) : K) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

lemma BaseCombination.sub_expansion (ρ σ : S.BaseCombination) : (ρ.sub σ).expansion = ρ.expansion - σ.expansion := by
  show ∑ s : Fin (ρ.r + σ.r), Fin.append ρ.c (fun s => -σ.c s) s • S.ex (Fin.append ρ.h σ.h s : M) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

noncomputable def BaseCombination.linearCombination {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.BaseCombination) : S.BaseCombination :=
  ⟨∑ i, (ρ i).r, fun j => x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2,
    fun j => (ρ _).h (finSigmaFinEquiv.symm j).2,
    fun j => S.K'.mul_mem (hx _) ((ρ _).hc _)⟩

lemma BaseCombination.linearCombination_value {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.BaseCombination) :
    (BaseCombination.linearCombination x hx ρ).value = ∑ i, x i * (ρ i).value := by
  show ∑ j : Fin (∑ i, (ρ i).r), x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2 *
    η ((ρ _).h (finSigmaFinEquiv.symm j).2) = _
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
    (fun p : (Σ i, Fin (ρ i).r) => x p.1 * (ρ p.1).c p.2 * η ((ρ p.1).h p.2)) (fun j => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (ρ i).value = ∑ s, (ρ i).c s * η ((ρ i).h s) from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma BaseCombination.linearCombination_expansion {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.BaseCombination) :
    (BaseCombination.linearCombination x hx ρ).expansion = ∑ i, x i • (ρ i).expansion := by
  show ∑ j : Fin (∑ i, (ρ i).r), (x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2) •
    S.ex ((ρ _).h (finSigmaFinEquiv.symm j).2) = _
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
    (fun p : (Σ i, Fin (ρ i).r) => (x p.1 * (ρ p.1).c p.2) • S.ex ((ρ p.1).h p.2)) (fun j => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (ρ i).expansion = ∑ s, (ρ i).c s • S.ex ((ρ i).h s) from rfl, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]

noncomputable def applyOrZero (δ : S.AA ≃+* S.AA) (x : P) : P := by
  classical exact if hx : x ∈ S.AA then (δ ⟨x, hx⟩ : P) else 0

lemma applyOrZero_coe {δ : S.AA ≃+* S.AA} (c : S.AA) : applyOrZero δ (c : P) = (δ c : P) := by
  rw [applyOrZero, dif_pos c.2]

noncomputable def BaseCombination.map {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (ρ : S.BaseCombination) : S.BaseCombination :=
  ⟨ρ.r, fun s => applyOrZero δ (ρ.c s), ρ.h, fun s => by
    have := S.base δ hδ ⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩ (ρ.hc s)
    rw [applyOrZero, dif_pos (S.K'_AA _ (ρ.hc s))]; exact this⟩

lemma norm_applyOrZero {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {x : P} (hx : x ∈ S.AA) : ‖applyOrZero δ x‖ = ‖x‖ := by
  rw [applyOrZero, dif_pos hx, S.iso δ hδ]

variable [CompleteSpace P]

lemma BaseCombination.map_value {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (ρ : S.BaseCombination) : (ρ.map hδ).value = applyOrZero δ ρ.value := by
  have hy : (∑ s : Fin ρ.r, ρ.c s * η (ρ.h s)) ∈ S.AA := ρ.value_mem_ambientRing
  show ∑ s : Fin ρ.r, applyOrZero δ (ρ.c s) * η (ρ.h s) = applyOrZero δ (∑ s : Fin ρ.r, ρ.c s * η (ρ.h s))
  conv_rhs => rw [applyOrZero, dif_pos hy]
  have e : (⟨∑ s, ρ.c s * η (ρ.h s), hy⟩ : S.AA) =
      ∑ s, (⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩ : S.AA) * ⟨η (ρ.h s), S.hL _⟩ :=
    Subtype.ext (by push_cast; rfl)
  rw [e, ← S.sum_map_mul_eq_map_sum hδ (fun s => ⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩) ρ.h]
  exact Finset.sum_congr rfl fun s _ => by rw [applyOrZero, dif_pos (S.K'_AA _ (ρ.hc s))]

lemma BaseCombination.supNorm_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) (ρ : S.BaseCombination) : Desingularization.NonarchimedeanAnalysis.supNorm ρ.expansion = ‖ρ.value‖ :=
  S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ ρ.hc _

lemma BaseCombination.hasIntegralCoeffs_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) (ρ : S.BaseCombination) (h1 : ‖ρ.value‖ ≤ 1) : HasIntegralCoeffs ρ.expansion :=
  (hasIntegralCoeffs_iff_supNorm_le_one (hasBoundedCoeffs_of_isRestricted ρ.isRestricted_expansion)).2 (by rw [ρ.supNorm_expansion hA]; exact h1)

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end BaseCombination

section ReducedCombinations

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

lemma reduction_sub {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hf1 : HasIntegralCoeffs f) (hg1 : HasIntegralCoeffs g) :
    reduction (f - g) = reduction f - reduction g := by
  ext I
  rw [MvPolynomial.coeff_sub, coeff_reduction (isRestricted_sub hf hg), coeff_reduction hf, coeff_reduction hg, map_sub,
    residue_sub (hf1 I) (hg1 I)]

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

lemma reduction_mul_expansion (ρ σ : S.BaseCombination) (hρ : ‖ρ.value‖ ≤ 1) (hσ : ‖σ.value‖ ≤ 1) :
    reduction (ρ.mul σ).expansion = reduction ρ.expansion * reduction σ.expansion := by
  have h := (ρ.mul σ).isRestricted_expansion
  rw [BaseCombination.mul_expansion] at h ⊢
  exact reduction_mul ρ.isRestricted_expansion σ.isRestricted_expansion (ρ.hasIntegralCoeffs_expansion hA hρ) (σ.hasIntegralCoeffs_expansion hA hσ) h

lemma reduction_sub_expansion (ρ σ : S.BaseCombination) (hρ : ‖ρ.value‖ ≤ 1) (hσ : ‖σ.value‖ ≤ 1) :
    reduction (ρ.sub σ).expansion = reduction ρ.expansion - reduction σ.expansion := by
  rw [BaseCombination.sub_expansion]
  exact reduction_sub ρ.isRestricted_expansion σ.isRestricted_expansion (ρ.hasIntegralCoeffs_expansion hA hρ) (σ.hasIntegralCoeffs_expansion hA hσ)

lemma reduction_linearCombination_expansion {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (hx1 : ∀ i, ‖x i‖ ≤ 1)
    (ρ : Fin d → S.BaseCombination) (hρ : ∀ i, ‖(ρ i).value‖ ≤ 1) :
    reduction (BaseCombination.linearCombination x hx ρ).expansion = ∑ i, MvPolynomial.C (residue (x i)) * reduction (ρ i).expansion := by
  rw [BaseCombination.linearCombination_expansion, reduction_sum _ _ (fun i _ => isRestricted_smul _ (ρ i).isRestricted_expansion)
    (fun i _ => hasIntegralCoeffs_smul (hx1 i) ((ρ i).hasIntegralCoeffs_expansion hA (hρ i)))]
  exact Finset.sum_congr rfl fun i _ => reduction_smul (hx1 i) (ρ i).isRestricted_expansion ((ρ i).hasIntegralCoeffs_expansion hA (hρ i))

def reducedUnitBallCombinations (S : ExpansionData k P η M m) : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
  {q | ∃ ρ : S.BaseCombination, ‖ρ.value‖ ≤ 1 ∧ reduction ρ.expansion = q}

omit hA in
lemma one_mem_reducedUnitBallCombinations : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ reducedUnitBallCombinations S := by
  refine ⟨BaseCombination.one S, by rw [BaseCombination.one_value, norm_one], ?_⟩
  rw [BaseCombination.one_expansion, show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, reduction_C, residue_one, map_one]

lemma mul_mem_reducedUnitBallCombinations {a b : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reducedUnitBallCombinations S) (hb : b ∈ reducedUnitBallCombinations S) : a * b ∈ reducedUnitBallCombinations S := by
  obtain ⟨ρ, hρ, rfl⟩ := ha
  obtain ⟨σ, hσ, rfl⟩ := hb
  refine ⟨ρ.mul σ, ?_, reduction_mul_expansion hA ρ σ hρ hσ⟩
  rw [BaseCombination.mul_value, norm_mul]
  nlinarith [norm_nonneg ρ.value, norm_nonneg σ.value]

lemma mul_mem_span_reducedUnitBallCombinations {a b : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S))
    (hb : b ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S)) : a * b ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem_reducedUnitBallCombinations hA hx hy

theorem mem_span_reducedUnitBallCombinations (q : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : q ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S) := by
  set B := (Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S)).toSubalgebra (Submodule.subset_span one_mem_reducedUnitBallCombinations)
    fun a b ha hb => mul_mem_span_reducedUnitBallCombinations hA ha hb
  have hX : ∀ l, (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ B := by
    intro l
    obtain ⟨r, h, F, q, hq, hXl⟩ := S.exists_X_eq_sum_smul_frameRow hA l
    show _ ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S)
    have hit : ∀ t, HasIntegralCoeffs (S.frameRow F.h' F.A t) := fun t =>
      (⟨F.D, F.A t, F.h', F.hA t⟩ : S.BaseCombination).hasIntegralCoeffs_expansion hA (F.orth.1 t)
    have hred : (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) =
        ∑ t, MvPolynomial.C (residue (q t)) * reduction (S.frameRow F.h' F.A t) := by
      rw [← reduction_X (P := P), hXl]
      rw [reduction_sum _ _ (fun t _ => isRestricted_smul _ (S.isRestricted_frameRow _ _ t))
        (fun t _ => hasIntegralCoeffs_smul (hq t) (hit t))]
      exact Finset.sum_congr rfl fun t _ => reduction_smul (hq t) (S.isRestricted_frameRow _ _ t) (hit t)
    rw [hred]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨F.D, F.A t, F.h', F.hA t⟩, F.orth.1 t, rfl⟩)
  have hle : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
      (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))) ≤ B :=
    Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hX l)
  rw [MvPolynomial.adjoin_range_X] at hle
  exact hle (Algebra.mem_top)

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ReducedCombinations

section ResidueSubfield

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def residueSubfield (K' : Subfield P) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P) where
  carrier := {z | ∃ x ∈ K', ‖x‖ ≤ 1 ∧ residue x = z}
  zero_mem' := ⟨0, K'.zero_mem, by simp, residue_zero⟩
  one_mem' := ⟨1, K'.one_mem, by simp, residue_one⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, K'.add_mem hx hy, (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx1 hy1),
      residue_add hx1 hy1⟩
  neg_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    exact ⟨-x, K'.neg_mem hx, by rwa [norm_neg], residue_neg hx1⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x * y, K'.mul_mem hx hy, by rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y],
      residue_mul hx1 hy1⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    by_cases h0 : residue x = 0
    · rw [h0, _root_.inv_zero]; exact ⟨0, K'.zero_mem, by simp, residue_zero⟩
    · have hn : ‖x‖ = 1 := (residue_ne_zero_iff hx1).1 h0
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
      have hi1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hn, inv_one]
      refine ⟨x⁻¹, K'.inv_mem hx, hi1, ?_⟩
      have := residue_mul hx1 hi1
      rw [mul_inv_cancel₀ hx0, residue_one] at this
      exact (eq_inv_of_mul_eq_one_right this.symm)

lemma mem_residueSubfield {K' : Subfield P} {z : Desingularization.NonarchimedeanAnalysis.NormResidueField P} : z ∈ residueSubfield K' ↔ ∃ x ∈ K', ‖x‖ ≤ 1 ∧ residue x = z := Iff.rfl

end

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExpansionData k P η M m}

lemma isOrthonormal_of_linearIndependent_residue {d : ℕ} (z : Fin d → S.BaseCombination) (hz1 : ∀ i, ‖(z i).value‖ ≤ 1)
    (hli : LinearIndependent (residueSubfield S.K') (fun i => residue (z i).value)) :
    IsOrthonormal S.K' (fun i => (z i).value) := by
  classical
  refine ⟨hz1, fun c hc i => ?_⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i, Finset.mem_univ _⟩
  by_cases h0 : ‖c i₀‖ = 0
  · exact ((hmax i (Finset.mem_univ _)).trans h0.le).trans (norm_nonneg _)
  have hpos : 0 < ‖c i₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  obtain ⟨lam, hlam, hlamn⟩ := S.hval (1 / ‖c i₀‖) (by positivity)
  set c' := fun i => lam * c i with hc'
  have hc'1 : ∀ i, ‖c' i‖ ≤ 1 := fun i => by
    simp only [c', norm_mul, hlamn]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]; exact hmax i (Finset.mem_univ _)
  have hc'i₀ : ‖c' i₀‖ = 1 := by simp only [c', norm_mul, hlamn]; field_simp
  have hge : 1 ≤ ‖∑ i, c' i * (z i).value‖ := by
    by_contra hlt
    push Not at hlt
    have hr : ∑ i, residue (c' i) * residue (z i).value = 0 := by
      rw [← residue_eq_zero_of_norm_lt_one hlt, residue_sum _ _ fun i _ => by
        rw [norm_mul]; nlinarith [hc'1 i, hz1 i, norm_nonneg (c' i), norm_nonneg (z i).value]]
      exact Finset.sum_congr rfl fun i _ => (residue_mul (hc'1 i) (hz1 i)).symm
    have hκ : ∀ i, residue (c' i) ∈ residueSubfield S.K' := fun i => ⟨c' i, S.K'.mul_mem hlam (hc i), hc'1 i, rfl⟩
    have := Fintype.linearIndependent_iff.1 hli (fun i => ⟨residue (c' i), hκ i⟩) hr i₀
    have h2 : residue (c' i₀) = 0 := congrArg Subtype.val this
    exact (residue_ne_zero_iff (hc'1 i₀)).2 hc'i₀ h2
  have hsum : ∑ i, c' i * (z i).value = lam * ∑ i, c i * (z i).value := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [c']; ring
  rw [hsum, norm_mul, hlamn] at hge
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos, one_mul] at hge
  exact (hmax i (Finset.mem_univ _)).trans hge

variable [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

lemma supNorm_lt_one {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  by_cases hf0 : f = 0
  · rw [hf0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact one_pos
  obtain ⟨I, hI⟩ := exists_norm_coeff_eq_supNorm hf hf0
  rw [← hI]; exact h I

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ResidueSubfield

section ReductionIndependence

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

lemma single_apply_mem_baseField {d : ℕ} (i j : Fin d) : (Pi.single i (1 : P) : Fin d → P) j ∈ S.K' := by
  classical
  by_cases h : j = i
  · subst h; simp [S.K'.one_mem]
  · simp [Pi.single_apply, h, S.K'.zero_mem]

theorem linearIndependent_reduction_expansion {d : ℕ} (z : Fin d → S.BaseCombination) (hz1 : ∀ i, ‖(z i).value‖ ≤ 1)
    (hli : LinearIndependent (residueSubfield S.K') (fun i => residue (z i).value)) :
    LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (z i).expansion) := by
  classical
  have hor := isOrthonormal_of_linearIndependent_residue z hz1 hli
  set ρ : Fin d → S.BaseCombination := fun i => BaseCombination.linearCombination (Pi.single i 1) (single_apply_mem_baseField hA i) z
  have hy : ∀ i, (ρ i).value = (z i).value := fun i => by
    simp only [ρ, BaseCombination.linearCombination_value, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have he : ∀ i, (ρ i).expansion = (z i).expansion := fun i => by
    simp only [ρ, BaseCombination.linearCombination_expansion, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  set hh := (BaseCombination.linearCombination (fun _ => (0 : P)) (fun _ => S.K'.zero_mem) z).h
  have key : ∀ (q : Fin d → P) i, ‖q i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i, q i • (z i).expansion) := by
    intro q i
    have hor' : IsOrthonormal S.K' (fun k => ∑ s, (ρ k).c s * η (hh s)) := by
      have e : (fun k => ∑ s, (ρ k).c s * η (hh s)) = fun k => (z k).value := funext fun k => hy k
      rw [e]; exact hor
    have := S.norm_coeff_le_supNorm_of_isOrthonormal hA hh (fun i => (ρ i).c) (fun i s => (ρ i).hc s) hor' q i
    have e2 : (∑ k, q k • ∑ s, (ρ k).c s • S.ex (hh s)) = ∑ k, q k • (z k).expansion :=
      Finset.sum_congr rfl fun k _ => by rw [← he k]; rfl
    exact this.trans_eq (congrArg Desingularization.NonarchimedeanAnalysis.supNorm e2)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  choose q hq1 hq using fun j => exists_norm_le_one_residue_eq (g j)
  set f := ∑ j, q j • (z j).expansion
  have hfr : Desingularization.NonarchimedeanAnalysis.IsRestricted f := isRestricted_sum _ _ fun j _ => isRestricted_smul _ (z j).isRestricted_expansion
  have hfi : HasIntegralCoeffs f := hasIntegralCoeffs_sum _ _ fun j _ => hasIntegralCoeffs_smul (hq1 j) ((z j).hasIntegralCoeffs_expansion hA (hz1 j))
  have hred : reduction f = 0 := by
    rw [reduction_sum _ _ (fun j _ => isRestricted_smul _ (z j).isRestricted_expansion)
      (fun j _ => hasIntegralCoeffs_smul (hq1 j) ((z j).hasIntegralCoeffs_expansion hA (hz1 j)))]
    rw [← hg]
    exact Finset.sum_congr rfl fun j _ => by
      rw [reduction_smul (hq1 j) (z j).isRestricted_expansion ((z j).hasIntegralCoeffs_expansion hA (hz1 j)), hq, MvPolynomial.C_mul']
  have hlt := supNorm_lt_one hA hfr ((reduction_eq_zero_iff hfr hfi).1 hred)
  have hqi : ‖q i‖ = 1 := (residue_ne_zero_iff (hq1 i)).1 (by rw [hq]; exact hgi)
  have := key q i
  rw [hqi] at this
  linarith

theorem reduction_expansion_eq_sum_of_residue_eq (ρ : S.BaseCombination) (hρ1 : ‖ρ.value‖ ≤ 1) {d : ℕ} (z : Fin d → S.BaseCombination) (hz1 : ∀ i, ‖(z i).value‖ ≤ 1)
    (β : Fin d → residueSubfield S.K') (h : residue ρ.value = ∑ t, (β t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) * residue (z t).value) :
    reduction ρ.expansion = ∑ t, (β t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) • reduction (z t).expansion := by
  choose b hbK hb1 hb using fun t => (mem_residueSubfield.1 (β t).2)
  set σ := BaseCombination.linearCombination b hbK z
  have hσ1 : ‖σ.value‖ ≤ 1 := by
    rw [BaseCombination.linearCombination_value]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => by
      rw [norm_mul]; nlinarith [hb1 t, hz1 t, norm_nonneg (b t), norm_nonneg (z t).value]
  have hd : ‖(ρ.sub σ).value‖ < 1 := by
    rw [BaseCombination.sub_value]
    have := (residue_eq_residue_iff hρ1 hσ1).1 (by
      rw [h, BaseCombination.linearCombination_value, residue_sum _ _ fun t _ => by
        rw [norm_mul]; nlinarith [hb1 t, hz1 t, norm_nonneg (b t), norm_nonneg (z t).value]]
      exact Finset.sum_congr rfl fun t _ => by rw [residue_mul (hb1 t) (hz1 t), hb])
    exact this
  have hsub1 : ‖(ρ.sub σ).value‖ ≤ 1 := hd.le
  have h0 : reduction (ρ.sub σ).expansion = 0 := by
    refine (reduction_eq_zero_iff (ρ.sub σ).isRestricted_expansion ((ρ.sub σ).hasIntegralCoeffs_expansion hA hsub1)).2 fun I => ?_
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (ρ.sub σ).isRestricted_expansion) I) ?_
    rw [(ρ.sub σ).supNorm_expansion hA]; exact hd
  rw [reduction_sub_expansion hA ρ σ hρ1 hσ1, sub_eq_zero, reduction_linearCombination_expansion hA b hbK hb1 z hz1] at h0
  rw [h0]
  exact Finset.sum_congr rfl fun t _ => by rw [hb, MvPolynomial.C_mul']

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ReductionIndependence

section TwistDifference

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
  {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)

noncomputable def twistDifferenceTerm (lm : Desingularization.NonarchimedeanAnalysis.NormResidueField P) (ρ σ : S.BaseCombination) : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  lm • (reduction ρ.expansion * (reduction (σ.map hδ).expansion - reduction σ.expansion))

def twistDifferenceSet : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
  {q | ∃ (d : ℕ) (lm : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField P) (ρ σ : Fin d → S.BaseCombination), (∀ i, ‖(ρ i).value‖ ≤ 1 ∧ ‖(σ i).value‖ ≤ 1) ∧
    q = ∑ i, twistDifferenceTerm hδ (lm i) (ρ i) (σ i)}

lemma zero_mem_twistDifferenceSet : (0 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ twistDifferenceSet hδ :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

lemma add_mem_twistDifferenceSet {a b : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ twistDifferenceSet hδ) (hb : b ∈ twistDifferenceSet hδ) :
    a + b ∈ twistDifferenceSet hδ := by
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  obtain ⟨d', lm', ρ', σ', h1', rfl⟩ := hb
  refine ⟨d + d', Fin.append lm lm', Fin.append ρ ρ', Fin.append σ σ', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact h1 i
    · simp only [Fin.append_right]; exact h1' i
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

lemma smul_mem_twistDifferenceSet (c : Desingularization.NonarchimedeanAnalysis.NormResidueField P) {a : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ twistDifferenceSet hδ) : c • a ∈ twistDifferenceSet hδ := by
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  refine ⟨d, fun i => c * lm i, ρ, σ, h1, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [twistDifferenceTerm, smul_smul]

include hA in
lemma reducedCombination_mul_mem_twistDifferenceSet {E a : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (hE : E ∈ reducedUnitBallCombinations S) (ha : a ∈ twistDifferenceSet hδ) :
    E * a ∈ twistDifferenceSet hδ := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := hE
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  refine ⟨d, lm, fun i => ρ₀.mul (ρ i), σ, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · rw [BaseCombination.mul_value, norm_mul]; nlinarith [norm_nonneg ρ₀.value, norm_nonneg (ρ i).value, (h1 i).1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [twistDifferenceTerm]
    rw [reduction_mul_expansion hA ρ₀ (ρ i) hρ₀ (h1 i).1, mul_smul_comm, mul_assoc]

include hA in
lemma mul_mem_twistDifferenceSet (B : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) {a : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ twistDifferenceSet hδ) :
    B * a ∈ twistDifferenceSet hδ := by
  have hB := mem_span_reducedUnitBallCombinations hA B
  induction hB using Submodule.span_induction with
  | mem E hE => exact reducedCombination_mul_mem_twistDifferenceSet hA hδ hE ha
  | zero => rw [zero_mul]; exact zero_mem_twistDifferenceSet hδ
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem_twistDifferenceSet hδ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact smul_mem_twistDifferenceSet hδ c hx

noncomputable def twistDifferenceIdeal : Ideal (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := twistDifferenceSet hδ
  zero_mem' := zero_mem_twistDifferenceSet hδ
  add_mem' := add_mem_twistDifferenceSet hδ
  smul_mem' := fun B _ ha => mul_mem_twistDifferenceSet hA hδ B ha

include hA in
theorem one_mem_twistDifferenceSet
    (hnf : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ σ : S.BaseCombination, ‖σ.value‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (σ.map hδ).expansion) ≠ MvPolynomial.eval u (reduction σ.expansion)) :
    (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ twistDifferenceSet hδ := by
  haveI : IsAlgClosed P := S.ac
  haveI : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_normResidueField
  set T : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
    {t | ∃ σ : S.BaseCombination, ‖σ.value‖ ≤ 1 ∧ t = reduction (σ.map hδ).expansion - reduction σ.expansion}
  have hTW : Ideal.span T ≤ twistDifferenceIdeal hA hδ := by
    rw [Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨1, fun _ => 1, fun _ => BaseCombination.one S, fun _ => σ, fun _ => ⟨by rw [BaseCombination.one_value, norm_one], hσ⟩, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [twistDifferenceTerm, BaseCombination.one_expansion, one_smul]
    rw [show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, reduction_C, residue_one, map_one, one_mul]
  have hz : MvPolynomial.zeroLocus (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Ideal.span T) = ∅ := by
    ext u
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨σ, hσ, hne⟩ := hnf u
    refine ⟨_, Ideal.subset_span ⟨σ, hσ, rfl⟩, ?_⟩
    change MvPolynomial.eval u (reduction (σ.map hδ).expansion - reduction σ.expansion) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.2 hne
  have h1 : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ (Ideal.span T).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Desingularization.NonarchimedeanAnalysis.NormResidueField P), hz,
      MvPolynomial.vanishingIdeal_empty]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := h1
  rw [one_pow] at hn
  exact hTW hn

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end TwistDifference

section ResidueLift

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

theorem exists_baseField_lift_residue_eq_one {d : ℕ} (w : Fin d → S.BaseCombination) (hw1 : ∀ i, ‖(w i).value‖ ≤ 1) (lm : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (h1 : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = ∑ i, lm i • reduction (w i).expansion) :
    ∃ x : Fin d → P, (∀ i, x i ∈ S.K') ∧ (∀ i, ‖x i‖ ≤ 1) ∧ residue (∑ i, x i * (w i).value) = 1 := by
  classical
  set κ := residueSubfield S.K'
  set W' : Fin (d + 1) → S.BaseCombination := Fin.cons (BaseCombination.one S) w with hW'
  have hW'1 : ∀ j, ‖(W' j).value‖ ≤ 1 := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [W', Fin.cons_zero, BaseCombination.one_value, norm_one, le_refl]
    · simp only [W', Fin.cons_succ]; exact hw1 i
  set g : Fin (d + 1) → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun j => residue (W' j).value with hg
  set V : Submodule κ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Submodule.span κ (Set.range g)
  haveI : FiniteDimensional κ V := FiniteDimensional.span_of_finite κ (Set.finite_range g)
  set b := Module.Basis.ofVectorSpace κ V
  set e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex κ V)
  set N := Fintype.card (Module.Basis.ofVectorSpaceIndex κ V)
  set bt : Fin N → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun t => (b (e.symm t) : Desingularization.NonarchimedeanAnalysis.NormResidueField P) with hbt
  have hγ : ∀ t, ∃ γ : Fin (d + 1) → κ, ∑ j, γ j • g j = bt t := fun t =>
    (Submodule.mem_span_range_iff_exists_fun κ).1 (b (e.symm t)).2
  choose γ hγ using hγ
  have hγl : ∀ t j, ∃ x ∈ S.K', ‖x‖ ≤ 1 ∧ residue x = (γ t j : Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun t j => mem_residueSubfield.1 (γ t j).2
  choose γt hγK hγ1 hγr using hγl
  set z : Fin N → S.BaseCombination := fun t => BaseCombination.linearCombination (γt t) (hγK t) W'
  have hz1 : ∀ t, ‖(z t).value‖ ≤ 1 := fun t => by
    simp only [z, BaseCombination.linearCombination_value]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      rw [norm_mul]; nlinarith [hγ1 t j, hW'1 j, norm_nonneg (γt t j), norm_nonneg (W' j).value]
  have hzr : ∀ t, residue (z t).value = bt t := fun t => by
    simp only [z, BaseCombination.linearCombination_value]
    rw [residue_sum _ _ fun j _ => by
      rw [norm_mul]; nlinarith [hγ1 t j, hW'1 j, norm_nonneg (γt t j), norm_nonneg (W' j).value], ← hγ t]
    exact Finset.sum_congr rfl fun j _ => by rw [residue_mul (hγ1 t j) (hW'1 j), hγr]; rfl
  have hli : LinearIndependent κ (fun t => residue (z t).value) := by
    have h0 : LinearIndependent κ (fun i => (b i : Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have h2 := h0.comp e.symm e.symm.injective
    convert h2 using 1
    funext t; exact hzr t
  have hliE := linearIndependent_reduction_expansion hA z hz1 hli
  have hgV : ∀ j, g j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  set β : Fin (d + 1) → Fin N → κ := fun j t => b.repr ⟨g j, hgV j⟩ (e.symm t) with hβdef
  have hgβ : ∀ j, g j = ∑ t, (β j t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) * bt t := fun j => by
    have := congrArg Subtype.val (b.sum_repr ⟨g j, hgV j⟩)
    rw [Submodule.coe_sum] at this
    change ∑ i, ((b.repr ⟨g j, hgV j⟩ i • b i : V) : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = g j at this
    rw [← this, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun t _ => by rw [Submodule.coe_smul]; rfl
  have hredW : ∀ j, reduction (W' j).expansion = ∑ t, (β j t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) • reduction (z t).expansion := fun j =>
    reduction_expansion_eq_sum_of_residue_eq hA (W' j) (hW'1 j) z hz1 (β j) (by
      rw [show residue (W' j).value = g j from rfl, hgβ j]; simp only [hzr])
  have h0red : reduction (W' 0).expansion = 1 := by
    simp only [W', Fin.cons_zero, BaseCombination.one_expansion]
    rw [show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, reduction_C, residue_one, map_one]
  have hsuc : ∀ i, reduction (W' i.succ).expansion = reduction (w i).expansion := fun i => by simp only [W', Fin.cons_succ]
  have hE : ∑ t, (β 0 t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) • reduction (z t).expansion = ∑ t, (∑ i, lm i * β i.succ t) • reduction (z t).expansion := by
    rw [← hredW 0, h0red, h1]
    simp_rw [← hsuc, hredW, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hcoef : ∀ t, (β 0 t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = ∑ i, lm i * β i.succ t := by
    have := Fintype.linearIndependent_iff.1 hliE (fun t => (β 0 t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) - ∑ i, lm i * β i.succ t)
      (by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hE, sub_self])
    intro t; exact sub_eq_zero.1 (this t)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap κ (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (LinearMap.ker_eq_bot.2 (algebraMap κ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).injective)
  have hπc : ∀ c : κ, π (c : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = c := fun c => by
    have := LinearMap.congr_fun hπ c; exact this
  set xb : Fin d → κ := fun i => π (lm i) with hxb
  have hβ0 : ∀ t, β 0 t = ∑ i, xb i * β i.succ t := fun t => by
    have := congrArg π (hcoef t)
    rw [hπc, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show lm i * (β i.succ t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = β i.succ t • lm i from by rw [mul_comm]; rfl, map_smul,
      smul_eq_mul, mul_comm]
  have hg0 : g 0 = 1 := by simp only [g, W', Fin.cons_zero, BaseCombination.one_value, residue_one]
  have hrel : ∑ i, (xb i : Desingularization.NonarchimedeanAnalysis.NormResidueField P) * g i.succ = 1 := by
    rw [← hg0, hgβ 0]
    simp_rw [hgβ, Finset.mul_sum, hβ0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  choose x hxK hx1 hxr using fun i => mem_residueSubfield.1 (xb i).2
  refine ⟨x, hxK, hx1, ?_⟩
  rw [residue_sum _ _ fun i _ => by rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).value],
    ← hrel]
  exact Finset.sum_congr rfl fun i _ => by rw [residue_mul (hx1 i) (hw1 i), hxr]; rfl

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ResidueLift

section NearIdentityCombination

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m) [CompleteSpace P]

theorem exists_norm_sum_sub_one_lt_one_of_forall_eval_ne {A : Subfield P} (hA : S.IsSmallSubfield A) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hnf : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') ∧
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) ≠
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) :
    ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  have hnf' : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ σ : S.BaseCombination, ‖σ.value‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (σ.map hδ).expansion) ≠ MvPolynomial.eval u (reduction σ.expansion) := by
    intro u
    obtain ⟨r, c, h, hc, h1, hne⟩ := hnf u
    refine ⟨⟨r, fun s => c s, h, hc⟩, h1, ?_⟩
    have e1 : (BaseCombination.map hδ (⟨r, fun s => (c s : P), h, hc⟩ : S.BaseCombination)).expansion = ∑ s, (δ (c s) : P) • S.ex (h s) := by
      show ∑ s, applyOrZero δ (c s : P) • S.ex (h s) = _
      simp only [applyOrZero_coe]
    rw [e1]; exact hne
  obtain ⟨d, lm, ρ, σ, h1, h1eq⟩ := one_mem_twistDifferenceSet hA hδ hnf'
  set w : Fin d → S.BaseCombination := fun i => (ρ i).mul (((σ i).map hδ).sub (σ i)) with hwdef
  have hmapy : ∀ i, ‖((σ i).map hδ).value‖ ≤ 1 := fun i => by
    rw [BaseCombination.map_value, norm_applyOrZero hδ (σ i).value_mem_ambientRing]; exact (h1 i).2
  have hsuby : ∀ i, ‖(((σ i).map hδ).sub (σ i)).value‖ ≤ 1 := fun i => by
    rw [BaseCombination.sub_value, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmapy i) (by rw [norm_neg]; exact (h1 i).2))
  have hw1 : ∀ i, ‖(w i).value‖ ≤ 1 := fun i => by
    simp only [w]; rw [BaseCombination.mul_value, norm_mul]
    nlinarith [norm_nonneg (ρ i).value, norm_nonneg (((σ i).map hδ).sub (σ i)).value, (h1 i).1, hsuby i]
  have hwred : ∀ i, reduction (w i).expansion = reduction (ρ i).expansion * (reduction ((σ i).map hδ).expansion - reduction (σ i).expansion) := fun i => by
    simp only [w]
    rw [reduction_mul_expansion hA _ _ (h1 i).1 (hsuby i), reduction_sub_expansion hA _ _ (hmapy i) (h1 i).2]
  have h1' : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = ∑ i, lm i • reduction (w i).expansion := by
    rw [h1eq]; exact Finset.sum_congr rfl fun i _ => by rw [hwred]; rfl
  obtain ⟨x, hxK, hx1, hxr⟩ := exists_baseField_lift_residue_eq_one hA w hw1 lm h1'
  have hab : ∀ i, x i * (ρ i).value ∈ S.AA := fun i => S.AA.mul_mem (S.K'_AA _ (hxK i)) (ρ i).value_mem_ambientRing
  refine ⟨d, fun i => ⟨x i * (ρ i).value, hab i⟩, fun i => ⟨(σ i).value, (σ i).value_mem_ambientRing⟩, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · show ‖x i * (ρ i).value‖ ≤ 1
    rw [norm_mul]; nlinarith [hx1 i, (h1 i).1, norm_nonneg (x i), norm_nonneg (ρ i).value]
  · have hsum : ∑ i, ((⟨x i * (ρ i).value, hab i⟩ : S.AA) : P) *
        ((δ ⟨(σ i).value, (σ i).value_mem_ambientRing⟩ : P) - (σ i).value) = ∑ i, x i * (w i).value := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w]
      rw [BaseCombination.mul_value, BaseCombination.sub_value, BaseCombination.map_value, applyOrZero, dif_pos (σ i).value_mem_ambientRing]; ring
    rw [hsum]
    have hle : ‖∑ i, x i * (w i).value‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).value]
    exact (residue_eq_residue_iff hle (by rw [norm_one])).1 (by rw [hxr, residue_one])

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end NearIdentityCombination
