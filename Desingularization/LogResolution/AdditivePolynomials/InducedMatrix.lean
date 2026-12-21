import Desingularization.LogResolution.AdditivePolynomials.OrbitCharpoly
import Desingularization.CompleteValuedFields.EvalTsum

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
    simp only [G', map_sum, evalFrameUnitBall, eval₂Hom_monomial, AddSubmonoidClass.coe_finset_sum,
      MulMemClass.coe_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    simp only [Finsupp.prod, SubmonoidClass.coe_finset_prod, SubmonoidClass.coe_pow]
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
    rw [Polynomial.IsRoot, Polynomial.eval_finset_sum]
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
    have := congrArg (fun q => Polynomial.coeff q (a : ℕ)) hQ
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
