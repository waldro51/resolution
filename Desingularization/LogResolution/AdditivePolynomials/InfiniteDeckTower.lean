module

public import Desingularization.LogResolution.AdditivePolynomials.OrbitCharpoly
public import Desingularization.CompleteValuedFields.EvalTsum

@[expose] public section

section ReducedInvariants

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma exists_evalReducedFrame_eq_reduction (y : unitBall U) : ∃ Gb, evalReducedFrame U Gb = reduction U y := by
  classical
  obtain ⟨c, hcr, hcK, hcy⟩ := U.aff.2.2.2 y y.2.1
  have hy1 : ‖(y : P)‖ ≤ 1 := y.2.2
  have hT := hcr (1 / 2) (by norm_num)
  set F := hT.toFinset
  let G' : MvPolynomial (Fin U.M) (subfieldIntegers U) := ∑ I ∈ F, monomial I
    (⟨⟨MvPowerSeries.coeff I c, (hcK I).1⟩, mem_valuationSubring_iff_norm_le_one.2 ((hcK I).2.trans hy1)⟩ : subfieldIntegers U)
  refine ⟨map (IsLocalRing.residue _) G', ?_⟩
  rw [evalReducedFrame_map_residue, reduction_eq_iff]
  have hev : ((evalFrameUnitBall U G' : unitBall U) : P) = ∑ I ∈ F, MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e := by
    simp only [G', map_sum, evalFrameUnitBall, eval₂Hom_monomial, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    simp only [Finsupp.prod, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rfl
  have hmono : ∀ I : Fin U.M →₀ ℕ, ‖I.prod fun m e => U.x m ^ e‖ ≤ 1 := fun I =>
    norm_prod_pow_le_one U.x (norm_frame_le_one U) I
  by_cases hs : Summable fun I : Fin U.M →₀ ℕ => MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e
  · have hsplit := hs.sum_add_tsum_compl (s := F)
    rw [hev, ← norm_neg, neg_sub]
    have e : (y : P) = Desingularization.NonarchimedeanAnalysis.evalTsum U.x c := hcy.symm
    rw [e, Desingularization.NonarchimedeanAnalysis.evalTsum, ← hsplit, add_sub_cancel_left]
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (C := 1 / 2) (by norm_num) fun I => ?_)
      (by norm_num)
    have hI : (I : Fin U.M →₀ ℕ) ∉ F := I.2
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff (I : Fin U.M →₀ ℕ) c‖ * ‖(I : Fin U.M →₀ ℕ).prod fun m e => U.x m ^ e‖
        ≤ ‖MvPowerSeries.coeff (I : Fin U.M →₀ ℕ) c‖ * 1 :=
          mul_le_mul_of_nonneg_left (hmono I) (norm_nonneg _)
      _ ≤ 1 / 2 := by rw [mul_one]; exact hI.le
  · have hy0 : (y : P) = 0 := by rw [← hcy, Desingularization.NonarchimedeanAnalysis.evalTsum, tsum_eq_zero_of_not_summable hs]
    rw [hy0, sub_zero, hev]
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun I hI => ?_
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff I c‖ * ‖I.prod fun m e => U.x m ^ e‖ ≤ ‖MvPowerSeries.coeff I c‖ * 1 :=
          mul_le_mul_of_nonneg_left (hmono I) (norm_nonneg _)
      _ < 1 := by
          rw [mul_one]
          exact lt_of_le_of_lt ((hcK I).2.trans (le_of_eq (by rw [hy0, norm_zero]))) one_pos

variable (E : Subgroup (U.AA ≃+* U.AA))
  (hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U E ∧ reduction U y = residueFieldToResidueRing U r)

def reducedInvariants : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) where
  carrier := {Gb | ∃ y : unitBall U, (y : P) ∈ invariantSubring U E ∧ reduction U y = evalReducedFrame U Gb}
  mul_mem' {a b} ha hb := by
    obtain ⟨y, hy, hya⟩ := ha; obtain ⟨z, hz, hzb⟩ := hb
    exact ⟨y * z, (invariantSubring U E).mul_mem hy hz, by rw [map_mul, map_mul, hya, hzb]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨y, hy, hya⟩ := ha; obtain ⟨z, hz, hzb⟩ := hb
    exact ⟨y + z, (invariantSubring U E).add_mem hy hz, by rw [map_add, map_add, hya, hzb]⟩
  algebraMap_mem' r := by
    obtain ⟨y, hy, hyr⟩ := hι r
    refine ⟨y, hy, ?_⟩
    rw [hyr, MvPolynomial.algebraMap_eq]
    simp [evalReducedFrame]

lemma mem_reducedInvariants_iff_exists_reduction {Gb} : Gb ∈ reducedInvariants U E hι ↔ ∃ y : unitBall U, (y : P) ∈ invariantSubring U E ∧ reduction U y = evalReducedFrame U Gb := Iff.rfl

lemma mem_reducedInvariants_iff_exists_norm_sub_lt_one (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) : Gb ∈ reducedInvariants U E hι ↔
    ∃ G : MvPolynomial (Fin U.M) U.K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
      ∃ y ∈ invariantSubring U E, ‖evalCoeffField U.K' U.x G - y‖ < 1 := by
  rw [mem_reducedInvariants_iff_exists_reduction]
  constructor
  · rintro ⟨y, hy, hya⟩
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
    refine ⟨_, isReduction_map_subtype U G', y, hy, ?_⟩
    rw [evalReducedFrame_map_residue, eq_comm, reduction_eq_iff, coe_evalFrameUnitBall] at hya
    exact hya
  · rintro ⟨G, hG, y, hy, hlt⟩
    obtain ⟨G', rfl, rfl⟩ := exists_integral_lift_of_isReduction U G Gb hG
    rw [← coe_evalFrameUnitBall] at hlt
    have hev1 : ‖((evalFrameUnitBall U G' : unitBall U) : P)‖ ≤ 1 := (evalFrameUnitBall U G').2.2
    have hy1 : ‖y‖ ≤ 1 := by
      have e : y = (evalFrameUnitBall U G' : P) + -((evalFrameUnitBall U G' : P) - y) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hev1 (by rw [norm_neg]; exact hlt.le))
    refine ⟨⟨y, hy.1, hy1⟩, hy, ?_⟩
    rw [evalReducedFrame_map_residue, eq_comm, reduction_eq_iff]
    exact hlt

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end ReducedInvariants

section InvariantApproximation

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, IsIsometry U δ)

include hiso in
lemma norm_automorphismSum_le_one (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) : ‖(automorphismSum U E hE y : P)‖ ≤ 1 := by
  simp only [automorphismSum]
  push_cast
  exact norm_sum_le_of_forall_le_of_nonneg _ _ zero_le_one fun δ hδ => by rw [hiso δ ((mem_automorphismFinset U E hE).1 hδ)]; exact hy

include hiso in
theorem exists_norm_sub_sum_lt_one_of_invariant {χ : U.AA} (hχ1 : ‖(χ : P)‖ ≤ 1) (hχ : automorphismSum U E hE χ = 1) (f : U.OO) (hf : ‖f‖ ≤ 1)
    (hfix : ∀ δ ∈ E, ∃ Δ, U.IsIsometricExtension δ Δ ∧ Δ f = f) :
    ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ (m i : P) ∈ invariantSubring U E ∧ ‖(m i : P)‖ ≤ 1) ∧
      ‖f - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 := by
  classical
  obtain ⟨s, c, m, hc, hm, happ⟩ := exists_orthonormal_approx_lt_one U f hf
  choose! Δ hΔ hΔf using hfix
  refine ⟨s, c, fun i => automorphismSum U E hE (χ * m i), fun i => ⟨hc i, (mem_invariantSubring_iff U E _).2 fun δ hδ =>
    apply_automorphismSum_of_mem U E hE hδ _, norm_automorphismSum_le_one U E hE hiso _ (by
      push_cast; rw [norm_mul, hm.1 i, mul_one]; exact hχ1)⟩, ?_⟩
  set g := ∑ i, U.jO (c i) * U.jA (m i) with hg
  have hf_eq : f = ∑ δ ∈ automorphismFinset U E hE, Δ δ (U.jA χ * f) := by
    have : ∀ δ ∈ automorphismFinset U E hE, Δ δ (U.jA χ * f) = U.jA (δ χ) * f := by
      intro δ hδ
      have hδE := (mem_automorphismFinset U E hE).1 hδ
      rw [map_mul, (hΔ δ hδE).2.1, hΔf δ hδE]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum]
    change f = U.jA (automorphismSum U E hE χ) * f
    rw [hχ, map_one, one_mul]
  have hsum2 : ∑ i, U.jO (c i) * U.jA (automorphismSum U E hE (χ * m i)) =
      ∑ δ ∈ automorphismFinset U E hE, ∑ i, U.jO (c i) * U.jA (δ (χ * m i)) := by
    simp only [automorphismSum, map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum2]
  conv_lhs => rw [hf_eq]
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun δ hδ => ?_
  have hδE := (mem_automorphismFinset U E hE).1 hδ
  obtain ⟨hΔn, hΔA, cΔ, hcΔ, hΔO⟩ := hΔ δ hδE
  choose c' hc'1 hc'2 using fun i => hΔO (c i)
  have e : Δ δ (U.jA χ * f) - ∑ i, U.jO (c i) * U.jA (δ (χ * m i)) =
      Δ δ (U.jA χ * (f - g)) + ∑ i, U.jO (c' i - c i) * U.jA (δ (χ * m i)) := by
    rw [mul_sub, map_sub, hg, Finset.mul_sum, map_sum]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ i, Δ δ (U.jA χ * (U.jO (c i) * U.jA (m i))) = U.jO (c' i) * U.jA (δ (χ * m i)) := by
      intro i
      rw [show U.jA χ * (U.jO (c i) * U.jA (m i)) = U.jO (c i) * U.jA (χ * m i) by rw [map_mul]; ring,
        map_mul, hc'1 i, hΔA]
    simp only [this]
    ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [hΔn]
    calc ‖U.jA χ * (f - g)‖ ≤ ‖U.jA χ‖ * ‖f - g‖ := norm_mul_le _ _
      _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right ((norm_ofAdjoinRange_le U χ).trans hχ1) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact happ
  · refine norm_sum_lt_of_forall_lt _ _ one_pos fun i _ => ?_
    calc ‖U.jO (c' i - c i) * U.jA (δ (χ * m i))‖ ≤ ‖U.jO (c' i - c i)‖ * ‖U.jA (δ (χ * m i))‖ :=
          norm_mul_le _ _
      _ ≤ max cΔ 0 * 1 := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (le_max_right _ _)
          · rw [norm_ofBoundedSeries]
            refine (hc'2 i).trans ?_
            rcases le_or_gt cΔ 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h (supNorm_nonneg _)).trans (le_max_right _ _)
            · rw [max_eq_left h.le]
              exact mul_le_of_le_one_right h.le (supNorm_le (hc i))
          · refine (norm_ofAdjoinRange_le U _).trans ?_
            rw [hiso δ hδE]
            push_cast; rw [norm_mul, hm.1 i, mul_one]; exact hχ1
      _ < 1 := by rw [mul_one]; exact max_lt hcΔ one_pos

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end InvariantApproximation

section ReducedFrameMatrix

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

lemma linearSubst_linearSubst {R : Type u} [CommRing R] {M : ℕ} (g g' : Matrix (Fin M) (Fin M) R) (G : MvPolynomial (Fin M) R) :
    linearSubst g (linearSubst g' G) = linearSubst (g' * g) G := by
  have : (linearSubst g).comp (linearSubst g') = linearSubst (g' * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, linearSubst, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [algebraMap_eq, map_mul]; ring
  exact congrArg (fun f => f G) this

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma eq_of_evalReducedFrame_linearSubst_X_eq (ρ ρ' : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : ∀ a, evalReducedFrame U (linearSubst ρ (X a)) = evalReducedFrame U (linearSubst ρ' (X a))) : ρ = ρ' := by
  refine Matrix.ext fun a b => ?_
  have h1 : ∑ l, C (ρ a l - ρ' a l) * X l ∈ U.I := by
    rw [mem_residueIdeal_iff]
    have e : ∑ l, C (ρ a l - ρ' a l) * (X l : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) =
        linearSubst ρ (X a) - linearSubst ρ' (X a) := by
      simp only [linearSubst, aeval_X, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e, map_sub, h a, sub_self]
  have := congrFun (eq_zero_of_sum_C_mul_X_mem_residueIdeal U _ h1) b
  exact sub_eq_zero.1 this

variable (A : InfiniteDeckTower U)

open Classical in
def reducedFrameMatrix (δ : U.AA ≃+* U.AA) : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
  if h : δ ∈ A.Γ then Classical.choose (exists_isLowerUnitriangular_linearSubst_residueRingMap U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.apply_embedding δ h)) else 1

lemma reducedFrameMatrix_isLowerUnitriangular_and_linearSubst {δ : U.AA ≃+* U.AA} (h : δ ∈ A.Γ) : IsLowerUnitriangular (reducedFrameMatrix U A δ) ∧
    ∀ G, residueRingMap U δ (A.grp.iso δ h) (evalReducedFrame U G) = evalReducedFrame U (linearSubst (reducedFrameMatrix U A δ) G) := by
  rw [reducedFrameMatrix, dif_pos h]
  exact Classical.choose_spec (exists_isLowerUnitriangular_linearSubst_residueRingMap U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.apply_embedding δ h))

lemma reducedFrameMatrix_mul {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) :
    reducedFrameMatrix U A (δ * ε) = reducedFrameMatrix U A ε * reducedFrameMatrix U A δ := by
  have hδε := A.Γ.mul_mem hδ hε
  apply eq_of_evalReducedFrame_linearSubst_X_eq U
  intro a
  rw [← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hδε).2, ← linearSubst_linearSubst, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hδ).2, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hε).2]
  exact residueRingMap_mul U _ _ _ _

lemma reducedFrameMatrix_one : reducedFrameMatrix U A 1 = 1 := by
  apply eq_of_evalReducedFrame_linearSubst_X_eq U
  intro a
  rw [← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A A.Γ.one_mem).2, linearSubst_one]
  exact residueRingMap_one U _

lemma residueRingMap_eq_self_of_reducedFrameMatrix_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : reducedFrameMatrix U A θ = 1) (r : residueRing U) :
    residueRingMap U θ (A.grp.iso θ hθ) r = r := by
  obtain ⟨y, rfl⟩ := reduction_surjective U r
  obtain ⟨Gb, hGb⟩ := exists_evalReducedFrame_eq_reduction U y
  rw [← hGb, (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ).2, h, linearSubst_one]

lemma eq_one_of_reducedFrameMatrix_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : reducedFrameMatrix U A θ = 1) : θ = 1 := by
  by_contra hne
  have h1 := one_mem_span_residueRingMap_sub_of_isResiduallyFree U (A.grp.iso θ hθ) (A.grp.free θ hθ hne)
  have h2 : Set.range (fun r : residueRing U => residueRingMap U θ (A.grp.iso θ hθ) r - r) = {0} := by
    ext r; simp [residueRingMap_eq_self_of_reducedFrameMatrix_eq_one U A hθ h]
  rw [h2, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
  exact one_ne_zero h1

lemma eq_of_reducedFrameMatrix_eq {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) (h : reducedFrameMatrix U A δ = reducedFrameMatrix U A ε) : δ = ε := by
  have hε' := A.Γ.inv_mem hε
  have : reducedFrameMatrix U A (δ * ε⁻¹) = 1 := by
    rw [reducedFrameMatrix_mul U A hδ hε', h, ← reducedFrameMatrix_mul U A hε hε', mul_inv_cancel, reducedFrameMatrix_one]
  have := eq_one_of_reducedFrameMatrix_eq_one U A (A.Γ.mul_mem hδ hε') this
  exact mul_inv_eq_one.1 this

def reducedFrameRepresentation : A.Γ →* GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') where
  toFun δ := ⟨reducedFrameMatrix U A (δ⁻¹ : A.Γ), reducedFrameMatrix U A δ, by
      rw [Subgroup.coe_inv, ← reducedFrameMatrix_mul U A δ.2 (A.Γ.inv_mem δ.2), mul_inv_cancel, reducedFrameMatrix_one],
    by rw [Subgroup.coe_inv, ← reducedFrameMatrix_mul U A (A.Γ.inv_mem δ.2) δ.2, inv_mul_cancel, reducedFrameMatrix_one]⟩
  map_one' := by ext1; simp [reducedFrameMatrix_one]
  map_mul' δ ε := by
    ext1
    simp only [Units.val_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv]
    exact reducedFrameMatrix_mul U A (A.Γ.inv_mem ε.2) (A.Γ.inv_mem δ.2)

lemma val_reducedFrameRepresentation (δ : A.Γ) : Units.val (reducedFrameRepresentation U A δ) = reducedFrameMatrix U A (δ⁻¹ : A.Γ) := rfl

lemma reducedFrameRepresentation_injective : Function.Injective (reducedFrameRepresentation U A) := by
  intro δ ε h
  have h1 := congrArg (fun g : GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') => Units.val g) h
  simp only [val_reducedFrameRepresentation] at h1
  have := eq_of_reducedFrameMatrix_eq U A (A.Γ.inv_mem δ.2) (A.Γ.inv_mem ε.2) h1
  exact Subtype.ext (inv_injective this)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end ReducedFrameMatrix

section ResidueRingExhaustion

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (A : InfiniteDeckTower U) (n : ℕ)

lemma isIsometry_of_mem_exhaustion : ∀ δ ∈ A.E n, IsIsometry U δ := fun δ h => A.grp.iso δ (A.le n h)

lemma exists_residueRingMap_exhaustion_eq {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (hfix : ∀ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) → residueRingMap U θ (A.grp.iso θ hθ) (reduction U y) = reduction U y)
    (y : unitBall U) : ∃ ε : A.E n, residueRingMap U θ (A.grp.iso θ hθ) (reduction U y) =
      residueRingMap U ε (isIsometry_of_mem_exhaustion U A n ε ε.2) (reduction U y) := by
  classical
  letI := (A.fin n).fintype
  set q := orbitCharpoly U (A.E n) (A.fin n) (isIsometry_of_mem_exhaustion U A n) y with hq
  set qb := q.map (reduction U) with hqb
  have h0 : qb.eval (reduction U y) = 0 := by
    rw [hqb, Polynomial.eval_map, Polynomial.eval₂_at_apply, orbitCharpoly_eval_self, map_zero]
  have hmapθ : qb.map (residueRingMap U θ (A.grp.iso θ hθ)) = qb := by
    ext i
    rw [Polynomial.coeff_map, hqb, Polynomial.coeff_map]
    exact hfix _ (orbitCharpoly_coeff_mem_invariantSubring U (A.E n) (A.fin n) (isIsometry_of_mem_exhaustion U A n) y i)
  have h1 : qb.eval (residueRingMap U θ (A.grp.iso θ hθ) (reduction U y)) = 0 := by
    rw [← hmapθ, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  have hprod : qb = ∏ δ : A.E n,
      (Polynomial.X - Polynomial.C (residueRingMap U δ (isIsometry_of_mem_exhaustion U A n δ δ.2) (reduction U y))) := by
    rw [hqb, hq, orbitCharpoly, Polynomial.map_prod]
    congr 1
    funext δ
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, residueRingMap_reduction]
  rw [hprod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨ε, -, hε⟩ := h1
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hε
  exact ⟨ε, hε⟩

theorem mem_exhaustion_of_residueRingMap_reduction_eq [Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (hfix : ∀ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) → residueRingMap U θ (A.grp.iso θ hθ) (reduction U y) = reduction U y) :
    θ ∈ A.E n := by
  classical
  haveI : Finite (A.E n) := (A.fin n).to_subtype
  let r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' → residueRing U := fun t => ∑ a : Fin U.M, residueFieldToResidueRing U t ^ (a : ℕ) * reduction U (frameUnitBall U a)
  choose y hy using fun t => reduction_surjective U (r t)
  choose ε hε using fun t => exists_residueRingMap_exhaustion_eq U A n hθ hfix (y t)
  obtain ⟨ε₀, hinf⟩ := Finite.exists_infinite_fiber ε
  have hmθ : IsCloseToIdentityOnSubfield U θ := A.grp.base θ hθ
  have hmε : IsCloseToIdentityOnSubfield U ε₀ := A.grp.base ε₀ (A.le n ε₀.2)
  let d : Fin U.M → residueRing U := fun a => residueRingMap U θ (A.grp.iso θ hθ) (reduction U (frameUnitBall U a)) -
    residueRingMap U ε₀ (isIsometry_of_mem_exhaustion U A n ε₀ ε₀.2) (reduction U (frameUnitBall U a))
  let Q : Polynomial (residueRing U) := ∑ a : Fin U.M, Polynomial.C (d a) * Polynomial.X ^ (a : ℕ)
  have hQroot : ∀ t ∈ ε ⁻¹' {ε₀}, Q.IsRoot (residueFieldToResidueRing U t) := by
    intro t ht
    have ht' : ε t = ε₀ := ht
    have e := hε t
    rw [hy t, ht'] at e
    simp only [r, map_sum, map_mul, map_pow, residueRingMap_residueFieldToResidueRing U (A.grp.iso θ hθ) hmθ,
      residueRingMap_residueFieldToResidueRing U (isIsometry_of_mem_exhaustion U A n ε₀ ε₀.2) hmε] at e
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, d]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : (ε ⁻¹' {ε₀}).Infinite := Set.infinite_coe_iff.1 hinf
    have himg := hi.image (RingHom.injective (residueFieldToResidueRing U)).injOn
    refine himg.mono ?_
    rintro z ⟨t, ht, rfl⟩
    exact hQroot t ht
  have hd : ∀ a, d a = 0 := by
    intro a
    have := congrArg (fun q => AddMonoidAlgebra.coeff q (a : ℕ)) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · simpa using this
    · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h.symm)
    · simp
  have hρ : reducedFrameMatrix U A θ = reducedFrameMatrix U A ε₀ := by
    apply eq_of_evalReducedFrame_linearSubst_X_eq U
    intro a
    rw [← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ).2, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A (A.le n ε₀.2)).2]
    have e : evalReducedFrame U (X a) = reduction U (frameUnitBall U a) := by simp [evalReducedFrame]
    rw [e]
    exact sub_eq_zero.1 (hd a)
  rw [eq_of_reducedFrameMatrix_eq U A hθ (A.le n ε₀.2) hρ]
  exact ε₀.2

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end ResidueRingExhaustion

section InducedMatrix

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : TriangularSubstActsOnEchelonBasis.{u}) (F : WeightEchelonBasis I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def coordinateFunctionals : Fin F.m → (Fin M →₀ ℕ) →₀ κ := Classical.choose (hR κ M I Cb F hIC)

theorem coordinateFunctionals_spec : ∀ (R : Type u) [CommRing R] (φ₁ φ₂ : κ →+* R) (g : Matrix (Fin M) (Fin M) R), IsLowerTriangular g →
    (∀ G ∈ I, linearSubst g (map φ₂ G) ∈ I.map (map φ₁)) →
    (∀ i, linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set (MvPolynomial (Fin M) κ)))) →
    let Θ : Matrix (Fin F.m) (Fin F.m) R :=
      Matrix.of fun i i' => coeffPairing φ₁ (coordinateFunctionals hR F hIC i') (linearSubst g (map φ₂ (F.y i)))
    IsLowerTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
    (∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ I.map (map φ₁)) ∧
    ∀ Q ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ₂ F.boundedDegreeRelations, linearSubst Θ Q ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ₁ F.boundedDegreeRelations :=
  Classical.choose_spec (hR κ M I Cb F hIC)

def inducedMatrix (g : Matrix (Fin M) (Fin M) κ) : Matrix (Fin F.m) (Fin F.m) κ :=
  Matrix.of fun i i' => coeffPairing (RingHom.id κ) (coordinateFunctionals hR F hIC i') (linearSubst g (F.y i))

def IsTriangularPreserving (g : Matrix (Fin M) (Fin M) κ) : Prop :=
  IsLowerTriangular g ∧ (∀ G ∈ I, linearSubst g G ∈ I) ∧ ∀ G ∈ Cb, linearSubst g G ∈ Cb

lemma map_ringHom_id : (map (RingHom.id κ) : MvPolynomial (Fin M) κ →+* _) = RingHom.id _ :=
  RingHom.ext MvPolynomial.map_id

lemma inducedMatrix_spec {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) :
    IsLowerTriangular (inducedMatrix hR F hIC g) ∧ (∀ i, inducedMatrix hR F hIC g i i = ∏ a, g a a ^ F.α i a) ∧
    (∀ i, linearSubst g (F.y i) - ∑ i', C (inducedMatrix hR F hIC g i i') * F.y i' ∈ I) ∧
    ∀ Q ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (RingHom.id κ) F.boundedDegreeRelations, linearSubst (inducedMatrix hR F hIC g) Q ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (RingHom.id κ) F.boundedDegreeRelations := by
  have h := coordinateFunctionals_spec hR F hIC κ (RingHom.id κ) (RingHom.id κ) g hg.1
    (by intro G hG; rw [map_ringHom_id, Ideal.map_id, RingHom.id_apply]; exact hg.2.1 G hG)
    (by
      intro i
      rw [map_ringHom_id, RingHom.id_apply]
      exact Submodule.subset_span ⟨linearSubst g (F.y i), hg.2.2 _ (F.mem i), rfl⟩)
  dsimp only at h
  simp only [map_ringHom_id, Ideal.map_id, RingHom.id_apply] at h
  exact h

lemma inducedMatrix_eq_of_linearSubst_basis_sub_mem {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) (c : Matrix (Fin F.m) (Fin F.m) κ)
    (hc : ∀ i, linearSubst g (F.y i) - ∑ i', C (c i i') * F.y i' ∈ I) : inducedMatrix hR F hIC g = c := by
  refine Matrix.ext fun i i' => ?_
  have h1 := (inducedMatrix_spec hR F hIC hg).2.2.1 i
  have h2 : ∑ i', C (c i i' - inducedMatrix hR F hIC g i i') * F.y i' ∈ I := by
    have e : ∑ i', C (c i i' - inducedMatrix hR F hIC g i i') * F.y i' =
        (linearSubst g (F.y i) - ∑ i', C (inducedMatrix hR F hIC g i i') * F.y i') - (linearSubst g (F.y i) - ∑ i', C (c i i') * F.y i') := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]; exact I.sub_mem h1 (hc i)
  have := congrFun (eq_zero_of_sum_C_mul_basis_mem F _ h2) i'
  exact (sub_eq_zero.1 this).symm

lemma isTriangularPreserving_mul {g g' : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (hg' : IsTriangularPreserving (I := I) (Cb := Cb) g') : IsTriangularPreserving (I := I) (Cb := Cb) (g * g') := by
  refine ⟨fun a b h => lowerTriangular_mul_apply_eq_zero_of_lt _ _ hg.1 hg'.1 a b h, fun G hG => ?_, fun G hG => ?_⟩
  · rw [← linearSubst_linearSubst]; exact hg'.2.1 _ (hg.2.1 G hG)
  · rw [← linearSubst_linearSubst]; exact hg'.2.2 _ (hg.2.2 G hG)

lemma inducedMatrix_mul {g g' : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (hg' : IsTriangularPreserving (I := I) (Cb := Cb) g') : inducedMatrix hR F hIC (g * g') = inducedMatrix hR F hIC g * inducedMatrix hR F hIC g' := by
  apply inducedMatrix_eq_of_linearSubst_basis_sub_mem hR F hIC (isTriangularPreserving_mul hg hg')
  intro i
  have h1 := (inducedMatrix_spec hR F hIC hg).2.2.1 i
  have h2 := (inducedMatrix_spec hR F hIC hg').2.2.1
  rw [← linearSubst_linearSubst]
  have e : linearSubst g' (linearSubst g (F.y i)) - ∑ i'', C ((inducedMatrix hR F hIC g * inducedMatrix hR F hIC g') i i'') * F.y i'' =
      linearSubst g' (linearSubst g (F.y i) - ∑ i', C (inducedMatrix hR F hIC g i i') * F.y i') +
        ∑ i', C (inducedMatrix hR F hIC g i i') * (linearSubst g' (F.y i') - ∑ i'', C (inducedMatrix hR F hIC g' i' i'') * F.y i'') := by
    simp only [map_sub, map_sum, map_mul, linearSubst_C, Matrix.mul_apply, map_sum, Finset.sum_mul, mul_sub,
      Finset.mul_sum, Finset.sum_sub_distrib]
    have key : ∑ x, ∑ i₁, C (inducedMatrix hR F hIC g i i₁) * C (inducedMatrix hR F hIC g' i₁ x) * F.y x =
        ∑ x, ∑ i₁, C (inducedMatrix hR F hIC g i x) * (C (inducedMatrix hR F hIC g' x i₁) * F.y i₁) := by
      rw [Finset.sum_comm]; simp only [mul_assoc]
    rw [key]; ring
  rw [e]
  exact I.add_mem (hg'.2.1 _ h1) (I.sum_mem fun i' _ => I.mul_mem_left _ (h2 i'))

lemma inducedMatrix_eq_one_iff {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) :
    inducedMatrix hR F hIC g = 1 ↔ ∀ i, linearSubst g (F.y i) - F.y i ∈ I := by
  constructor
  · intro h i
    have := (inducedMatrix_spec hR F hIC hg).2.2.1 i
    rw [h] at this
    simpa [Matrix.one_apply] using this
  · intro h
    apply inducedMatrix_eq_of_linearSubst_basis_sub_mem hR F hIC hg
    intro i
    simpa [Matrix.one_apply] using h i

lemma forall_linearSubst_sub_mem_of_basis {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : ∀ i, linearSubst g (F.y i) - F.y i ∈ I) : ∀ G ∈ Cb, linearSubst g G - G ∈ I := by
  intro G hG
  obtain ⟨Q, hQ⟩ := F.gen G hG
  have hq : ∀ x : Fin F.m → MvPolynomial (Fin M) κ,
      Ideal.Quotient.mk I (aeval x Q) = aeval (fun i => Ideal.Quotient.mk I (x i)) Q := by
    intro x
    rw [← Ideal.Quotient.mkₐ_eq_mk κ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hsub : linearSubst g (aeval F.y Q) = aeval (fun i => linearSubst g (F.y i)) Q := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have key : linearSubst g (aeval F.y Q) - aeval F.y Q ∈ I := by
    rw [← Ideal.Quotient.eq, hsub, hq, hq]
    rw [show (fun i => Ideal.Quotient.mk I (linearSubst g (F.y i))) = (fun i => Ideal.Quotient.mk I (F.y i)) from
      funext fun i => Ideal.Quotient.eq.2 (h i)]
  have e : linearSubst g G - G = (linearSubst g (G - aeval F.y Q) - (G - aeval F.y Q)) +
      (linearSubst g (aeval F.y Q) - aeval F.y Q) := by rw [map_sub]; ring
  rw [e]
  exact I.add_mem (I.sub_mem (hg.2.1 _ hQ) hQ) key

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end InducedMatrix

section GenericInducedMatrix

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : TriangularSubstActsOnEchelonBasis.{u}) (F : WeightEchelonBasis I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def genericMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) := fun a b => X (a, b)

def genericInducedMatrix : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun i i' => coeffPairing C (coordinateFunctionals hR F hIC i') (linearSubst genericMatrix (map C (F.y i)))

lemma map_eval_genericInducedMatrix (g : Matrix (Fin M) (Fin M) κ) :
    (genericInducedMatrix hR F hIC).map (eval fun z => g z.1 z.2) = inducedMatrix hR F hIC g := by
  refine Matrix.ext fun i i' => ?_
  simp only [Matrix.map_apply, genericInducedMatrix, inducedMatrix, Matrix.of_apply]
  set ψ : MvPolynomial (Fin M × Fin M) κ →+* κ := eval fun z => g z.1 z.2
  have hψC : ψ.comp C = RingHom.id κ := by ext c; simp [ψ]
  have hXg : (genericMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ)).map ψ = g := by
    ext a b; simp [ψ, genericMatrix]
  rw [map_coeffPairing, hψC, map_linearSubst, hXg, map_map, hψC, MvPolynomial.map_id]

lemma memUnitriangularStabilizer_inducedMatrix {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) (hu : IsLowerUnitriangular g) :
    MemUnitriangularStabilizer (RingHom.id κ) F.boundedDegreeRelations (inducedMatrix hR F hIC g) := by
  obtain ⟨hTri, hdiag, -, hst⟩ := inducedMatrix_spec hR F hIC hg
  refine ⟨⟨fun i => ?_, hTri⟩, hst⟩
  rw [hdiag i]
  exact Finset.prod_eq_one fun a _ => by rw [hu.1 a, one_pow]

lemma inducedMatrix_eq_one_of_linearSubst_sub_mem {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : ∀ G ∈ Cb, linearSubst g G - G ∈ I) : inducedMatrix hR F hIC g = 1 :=
  (inducedMatrix_eq_one_iff hR F hIC hg).2 fun i => h _ (F.mem i)

lemma forall_linearSubst_sub_mem_of_inducedMatrix_eq_one {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : inducedMatrix hR F hIC g = 1) : ∀ G ∈ Cb, linearSubst g G - G ∈ I :=
  forall_linearSubst_sub_mem_of_basis F hg ((inducedMatrix_eq_one_iff hR F hIC hg).1 h)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (A : InfiniteDeckTower U) (n : ℕ)
  (hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) ∧ reduction U y = residueFieldToResidueRing U r)

lemma mem_reducedInvariants_of_mem_residueIdeal : ∀ G ∈ U.I, G ∈ reducedInvariants U (A.E n) hι := by
  intro G hG
  refine ⟨0, (invariantSubring U (A.E n)).zero_mem, ?_⟩
  rw [map_zero, eq_comm, ← mem_residueIdeal_iff]; exact hG

lemma apply_mem_invariantSubring_of_mem_group {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (y : U.AA) (hy : (y : P) ∈ invariantSubring U (A.E n)) :
    ((θ y : U.AA) : P) ∈ invariantSubring U (A.E n) := by
  rw [mem_invariantSubring_iff] at hy ⊢
  intro ε hε
  have h1 : θ⁻¹ * ε * θ⁻¹⁻¹ ∈ A.E n := A.normal n θ⁻¹ (A.Γ.inv_mem hθ) ε hε
  rw [inv_inv] at h1
  have h2 := hy _ h1
  calc ε (θ y) = (θ * θ⁻¹) (ε (θ y)) := by rw [mul_inv_cancel]; rfl
    _ = θ ((θ⁻¹ * ε * θ) y) := rfl
    _ = θ y := by rw [h2]

lemma isTriangularPreserving_reducedFrameMatrix {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) :
    IsTriangularPreserving (I := U.I) (Cb := reducedInvariants U (A.E n) hι) (reducedFrameMatrix U A θ) ∧ IsLowerUnitriangular (reducedFrameMatrix U A θ) := by
  obtain ⟨hu, hact⟩ := reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ
  refine ⟨⟨hu.2, fun G hG => ?_, fun G hG => ?_⟩, hu⟩
  · rw [mem_residueIdeal_iff] at hG ⊢
    rw [← hact, hG, map_zero]
  · obtain ⟨y, hyC, hy⟩ := hG
    refine ⟨unitBallMap U θ (A.grp.iso θ hθ) y, ?_, ?_⟩
    · exact apply_mem_invariantSubring_of_mem_group U A n hθ ⟨y, y.2.1⟩ hyC
    · rw [← hact, ← hy]; rfl

lemma linearSubst_reducedFrameMatrix_sub_mem_of_mem_exhaustion {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.E n) :
    ∀ G ∈ reducedInvariants U (A.E n) hι, linearSubst (reducedFrameMatrix U A θ) G - G ∈ U.I := by
  intro G hG
  obtain ⟨y, hyC, hy⟩ := hG
  rw [mem_residueIdeal_iff, map_sub, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A (A.le n hθ)).2, ← hy, sub_eq_zero]
  have h := (mem_invariantSubring_iff U (A.E n) ⟨y, y.2.1⟩).1 hyC θ hθ
  have h2 : ((θ ⟨y, y.2.1⟩ : U.AA) : P) = y := congrArg (fun z : U.AA => (z : P)) h
  have h' : unitBallMap U θ (A.grp.iso θ (A.le n hθ)) y = y := Subtype.ext h2
  change reduction U (unitBallMap U θ _ y) = reduction U y
  rw [h']

lemma mem_exhaustion_of_linearSubst_sub_mem [Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (h : ∀ G ∈ reducedInvariants U (A.E n) hι, linearSubst (reducedFrameMatrix U A θ) G - G ∈ U.I) : θ ∈ A.E n := by
  apply mem_exhaustion_of_residueRingMap_reduction_eq U A n hθ
  intro y hy
  obtain ⟨Gb, hGb⟩ := exists_evalReducedFrame_eq_reduction U y
  have hGbC : Gb ∈ reducedInvariants U (A.E n) hι := ⟨y, hy, hGb.symm⟩
  have := h Gb hGbC
  rw [mem_residueIdeal_iff, map_sub, sub_eq_zero, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ).2] at this
  rw [← hGb, this]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end GenericInducedMatrix

section InfiniteResidueField

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma charP_normResidueField : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := by
  have hp := (Fact.out : p.Prime)
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h0 : ((p : subfieldIntegers U) : U.K') = 0 := by
    push_cast
    exact CharP.cast_eq_zero _ p
  have h1 : (p : subfieldIntegers U) = 0 := Subtype.ext h0
  rw [← map_natCast (IsLocalRing.residue (subfieldIntegers U)) p, h1, map_zero]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end InfiniteResidueField

section InfiniteDeckTower

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

theorem existsCurveOfInfiniteDeckTower_of_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hNN : ConstantResidueOfCountable k p) (hRep : TriangularSubstActsOnEchelonBasis.{u}) (hUnw : NotWoundOfUnitriangularGroup.{u} p) (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p)
    (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) : ExistsCurveOfInfiniteDeckTower k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt hA
  classical
  obtain ⟨A⟩ := hA
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := charP_normResidueField U
  let Γ' := (reducedFrameRepresentation U A).range
  have hUT : ∀ g ∈ Γ', IsLowerUnitriangular (g : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) := by
    rintro _ ⟨δ, rfl⟩
    rw [val_reducedFrameRepresentation]
    exact (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A (A.Γ.inv_mem δ.2)).1
  have hinf : (Γ' : Set (GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))).Infinite := by
    haveI : Infinite A.Γ := Set.infinite_coe_iff.2 A.inf
    rw [MonoidHom.coe_range]
    exact Set.infinite_range_of_injective (reducedFrameRepresentation_injective U A)
  haveI : Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hinf (Set.toFinite _)
  obtain ⟨G₀, hG₀Γ, hP⟩ := hUnw (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M Γ' hUT hinf
  have hlev : ∀ g ∈ G₀, ∃ m, ∃ δ : A.Γ, reducedFrameRepresentation U A δ = g ∧ (δ : U.AA ≃+* U.AA) ∈ A.E m := by
    intro g hg
    obtain ⟨δ, hδ⟩ := hG₀Γ g hg
    obtain ⟨m, hm⟩ := A.cover δ δ.2
    exact ⟨m, δ, hδ, hm⟩
  let M₀ : GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') → ℕ := fun g => if h : g ∈ G₀ then Classical.choose (hlev g h) else 0
  let n := G₀.sup M₀
  have hG₀E : ∀ g ∈ G₀, ∃ δ : A.Γ, reducedFrameRepresentation U A δ = g ∧ (δ : U.AA ≃+* U.AA) ∈ A.E n := by
    intro g hg
    obtain ⟨δ, hδg, hδm⟩ := Classical.choose_spec (hlev g hg)
    refine ⟨δ, hδg, A.mono ?_ hδm⟩
    have : M₀ g = Classical.choose (hlev g hg) := dif_pos hg
    rw [← this]; exact Finset.le_sup hg
  have hisoE := isIsometry_of_mem_exhaustion U A n
  have hmE : ∀ δ ∈ A.E n, IsCloseToIdentityOnSubfield U δ := fun δ h => A.grp.base δ (A.le n h)
  obtain ⟨χ, hχ1, hχ⟩ := exists_norm_le_one_automorphismSum_eq_one U (A.E n) (A.fin n) hisoE
    (fun δ hδ hne => A.grp.free δ (A.le n hδ) hne)
  obtain ⟨φ, hφinv, c, hc0, hc1, hφc⟩ := exists_invariant_ringHom_of_automorphismSum_eq_one U (A.E n) (A.fin n) hisoE hmE hUU hTay hχ1 hχ
  have hφle : ∀ g : U.K', ‖(φ g : P)‖ ≤ ‖(g : P)‖ := by
    intro g
    have e : (φ g : P) = (g : P) + ((φ g : P) - g) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    exact (hφc g).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  have hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) ∧ reduction U y = residueFieldToResidueRing U r := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    have ha : ‖((a : U.K') : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2
    refine ⟨⟨φ a, (φ a).2, (hφle a).trans ha⟩, (mem_invariantSubring_iff U (A.E n) (φ a)).2 fun δ hδ => hφinv δ hδ a, ?_⟩
    rw [residueFieldToResidueRing_residue, reduction_eq_iff]
    refine lt_of_le_of_lt (hφc a) ?_
    rcases le_or_gt c 0 with h | h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)) one_pos
    · exact lt_of_le_of_lt (mul_le_of_le_one_right h.le ha) hc1
  have hIC := mem_reducedInvariants_of_mem_residueIdeal U A n hι
  let G0 : CurveSubring U :=
    { subring := invariantSubring U (A.E n)
      le := invariantSubring_le_adjoinRangeClosure U (A.E n)
      closed := isClosed_invariantSubring U (A.E n) hisoE
      hL := fun g => (mem_invariantSubring_iff U (A.E n) ⟨η g, U.hL g⟩).2 fun δ hδ => A.grp.apply_embedding δ (A.le n hδ) g
      ι := U.AA.subtype.comp φ
      ι_mem := fun g => (mem_invariantSubring_iff U (A.E n) (φ g)).2 fun δ hδ => hφinv δ hδ g
      ι_near := ⟨c, hc1, fun g => hφc g⟩
      int := fun a => by
        refine ⟨(orbitCharpoly U (A.E n) (A.fin n) hisoE (frameUnitBall U a)).map (unitBall U).subtype,
          (orbitCharpoly_monic U (A.E n) (A.fin n) hisoE _).map _, fun i => ?_, ?_⟩
        · rw [Polynomial.coeff_map]
          exact ⟨orbitCharpoly_coeff_mem_invariantSubring U (A.E n) (A.fin n) hisoE _ i,
            ((orbitCharpoly U (A.E n) (A.fin n) hisoE (frameUnitBall U a)).coeff i).2.2⟩
        · have : U.x a = (unitBall U).subtype (frameUnitBall U a) := rfl
          rw [this, Polynomial.eval_map, Polynomial.eval₂_at_apply, orbitCharpoly_eval_self, map_zero]
      Cb := reducedInvariants U (A.E n) hι
      Cb_eq := mem_reducedInvariants_iff_exists_norm_sub_lt_one U (A.E n) hι }
  refine ⟨{ toCurveSubring := G0
            nn := hNN K P v η j U hv hCnt G0
            curve := ⟨0, fun F _ => ?_⟩
            act := ?_ }⟩
  · have hP' := hP F.m (genericInducedMatrix hRep F hIC) F.boundedDegreeRelations
    simp only [map_eval_genericInducedMatrix] at hP'
    apply hP'
    · exact ⟨F.N₂, fun Q hQ => hQ.1⟩
    · rintro _ ⟨δ, rfl⟩
      rw [val_reducedFrameRepresentation]
      have hg := isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)
      exact memUnitriangularStabilizer_inducedMatrix hRep F hIC hg.1 hg.2
    · rintro _ ⟨δ, rfl⟩ _ ⟨ε, rfl⟩
      rw [Units.val_mul, val_reducedFrameRepresentation, val_reducedFrameRepresentation]
      exact inducedMatrix_mul hRep F hIC (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)).1 (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem ε.2)).1
    · intro g hg
      obtain ⟨δ, rfl, hδE⟩ := hG₀E g hg
      rw [val_reducedFrameRepresentation]
      have hθ : ((δ⁻¹ : A.Γ) : U.AA ≃+* U.AA) ∈ A.E n := by
        rw [Subgroup.coe_inv]; exact (A.E n).inv_mem hδE
      exact inducedMatrix_eq_one_of_linearSubst_sub_mem hRep F hIC (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)).1 (linearSubst_reducedFrameMatrix_sub_mem_of_mem_exhaustion U A n hι hθ)
    · let f : (U.AA ≃+* U.AA) → GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') := fun δ =>
        if h : δ ∈ A.Γ then reducedFrameRepresentation U A ⟨δ, h⟩ else 1
      refine ((A.fin n).image f).subset ?_
      rintro g ⟨⟨δ, rfl⟩, h1⟩
      rw [val_reducedFrameRepresentation] at h1
      have hgood := (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)).1
      have hfix := forall_linearSubst_sub_mem_of_inducedMatrix_eq_one hRep F hIC hgood h1
      have hθ := mem_exhaustion_of_linearSubst_sub_mem U A n hι (A.Γ.inv_mem δ.2) hfix
      have hδ : (δ : U.AA ≃+* U.AA) ∈ A.E n := by
        simpa using (A.E n).inv_mem hθ
      refine ⟨δ, hδ, ?_⟩
      simp only [f, dif_pos δ.2]
  · intro h hh
    obtain ⟨H, σ, hIs, hY⟩ := A.act h hh
    refine ⟨H, σ, hIs, ?_⟩
    intro y hyC hy1
    have hf : ‖H (U.jA y)‖ ≤ 1 := by rw [hIs.1]; exact (norm_ofAdjoinRange_le U y).trans hy1
    have hfix : ∀ δ ∈ A.E n, ∃ Δ, U.IsIsometricExtension δ Δ ∧ Δ (H (U.jA y)) = H (U.jA y) := by
      intro δ hδ
      obtain ⟨δ', hδ', Δ, Δ', hΔ, hΔ', hcomm⟩ := hY n δ hδ
      refine ⟨Δ, hΔ, ?_⟩
      rw [hcomm, hΔ'.2.1, (mem_invariantSubring_iff U (A.E n) y).1 hyC δ' hδ']
    exact exists_norm_sub_sum_lt_one_of_invariant U (A.E n) (A.fin n) hisoE hχ1 hχ _ hf hfix

end Desingularization.LogResolution.AnalyticFrames

end InfiniteDeckTower
