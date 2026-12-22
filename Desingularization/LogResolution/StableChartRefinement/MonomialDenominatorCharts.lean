module

public import Desingularization.LogResolution.StableChartRefinement.TowerDatumPropositions
public import Desingularization.LogResolution.StableChartRefinement.NearnessInHenselization
public import Desingularization.LogResolution.StableChartRefinement.AtlasRingEvaluation
public import Desingularization.LogResolution.StableChartRefinement.InducedPointMaps
public import Desingularization.LogResolution.StableChartRefinement.LetterExtensionUpTower
public import Desingularization.LogResolution.StableChartRefinement.EventuallyOnCharts
public import Desingularization.LogResolution.ValuationCharts.AdaptedMonomials

@[expose] public section

section WordRelations

section LowerTermsEvaluation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem eval₂_lowerTerms_eq_sum (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) (s c z' : Fin e → Ω) :
    eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (familyLowerTerms TH t l) =
      ∑ j, ∑ i ∈ Finset.range (TH.D + 1), ((TH.ψ t l (Sum.inl j)).coeff i * s j ^ p ^ i +
        if j = l ∧ i = TH.D then 0 else (TH.ψ t l (Sum.inr j)).coeff i * z' j ^ p ^ i) := by
  unfold familyLowerTerms
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_add]
  congr 1
  · simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, coeffInteger]
  · split_ifs <;> simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, coeffInteger]

theorem sum_sum_range_eq_sum_ite_add (D : ℕ) (l : Fin e) (B : Fin e → ℕ → Ω) :
    ∑ j, ∑ i ∈ Finset.range (D + 1), B j i =
      ∑ j, ∑ i ∈ Finset.range (D + 1), (if j = l ∧ i = D then 0 else B j i) + B l D := by
  have h : ∀ j i, B j i = (if j = l ∧ i = D then 0 else B j i) +
      (if j = l ∧ i = D then B j i else 0) := by
    intro j i; split_ifs <;> simp
  conv_lhs => rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h j i]
  simp only [Finset.sum_add_distrib]
  congr 1
  simp [ite_and, Finset.sum_ite_eq', Finset.mem_range]

theorem pow_add_eval₂_lowerTerms_eq_psiVal (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) (s c z' : Fin e → Ω) :
    z' l ^ p ^ TH.D + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (familyLowerTerms TH t l) =
      additiveSystemValue p (TH.ψ t l) id s z' := by
  rw [eval₂_lowerTerms_eq_sum]
  unfold additiveSystemValue
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id]
  have hr : ∀ (q : Polynomial Ω) (x : Ω), q.natDegree ≤ TH.D →
      (q.sum fun i z => z * x ^ p ^ i) = ∑ i ∈ Finset.range (TH.D + 1), q.coeff i * x ^ p ^ i := by
    intro q x hq
    exact Polynomial.sum_over_range' q (fun n => by simp) _ (Nat.lt_succ_of_le hq)
  simp only [hr _ _ (TH.ψ_deg _ _ _)]
  rw [sum_sum_range_eq_sum_ite_add TH.D l (fun j i => (TH.ψ t l (Sum.inr j)).coeff i * z' j ^ p ^ i)]
  rw [(TH.ψ_lead t).1 l l, if_pos rfl, one_mul]
  simp only [Finset.sum_add_distrib]
  ring

theorem norm_le_one_of_familyLowerTerms_eq_zero (hp : 2 ≤ p) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) {s c z' : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1)
    (hz : ∀ l, z' l ^ p ^ TH.D +
      eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (familyLowerTerms TH t l) = 0) :
    ∀ i, ‖z' i‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨i₀, hi₀⟩ := hc
  have : Nonempty (Fin e) := ⟨i₀⟩
  obtain ⟨l, hl⟩ := Finite.exists_max (fun i => ‖z' i‖)
  set M := ‖z' l‖ with hM
  have hM1 : 1 < M := hi₀.trans_le (hl i₀)
  set q := p ^ TH.D
  have hq : 1 ≤ q := Nat.one_le_pow _ _ (by omega)
  set T := M ^ (q - 1)
  have hT1 : 1 ≤ T := one_le_pow₀ hM1.le
  have hterm : ∀ j, ∀ i ∈ Finset.range (TH.D + 1), ‖(TH.ψ t l (Sum.inl j)).coeff i * s j ^ p ^ i +
      (if j = l ∧ i = TH.D then 0 else (TH.ψ t l (Sum.inr j)).coeff i * z' j ^ p ^ i)‖ ≤ T := by
    intro j i hi
    have hi' : i ≤ TH.D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      refine le_trans ?_ hT1
      exact mul_le_one₀ (TH.ψ_mem t l _ i).2 (by positivity) (pow_le_one₀ (norm_nonneg _) (hs j))
    · split_ifs with h
      · simp; exact le_trans zero_le_one hT1
      · rcases lt_or_eq_of_le hi' with hlt | heq
        · rw [norm_mul, norm_pow]
          calc ‖(TH.ψ t l (Sum.inr j)).coeff i‖ * ‖z' j‖ ^ p ^ i ≤ 1 * M ^ p ^ i :=
                mul_le_mul (TH.ψ_mem t l _ i).2 (pow_le_pow_left₀ (norm_nonneg _) (hl j) _)
                  (by positivity) zero_le_one
            _ ≤ T := by
                rw [one_mul]
                refine pow_le_pow_right₀ hM1.le ?_
                have := Nat.pow_lt_pow_right (show 1 < p by omega) hlt
                omega
        · subst heq
          have hjl : j ≠ l := fun hj => h ⟨hj, rfl⟩
          rw [(TH.ψ_lead t).1 l j, if_neg (Ne.symm hjl)]
          simp; exact le_trans zero_le_one hT1
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_trans zero_le_one hT1)
    fun j (_ : j ∈ Finset.univ) => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (le_trans zero_le_one hT1) (hterm j)
  have hz' := hz l
  rw [eval₂_lowerTerms_eq_sum, add_eq_zero_iff_eq_neg] at hz'
  have h1 : ‖z' l ^ q‖ = M ^ q := by rw [norm_pow]
  rw [hz', norm_neg] at h1
  have h2 : M ^ q ≤ T := h1 ▸ hsum
  have h3 : T < M ^ q := by
    have : M ^ q = M ^ (q - 1) * M := by rw [← pow_succ]; congr 1; omega
    rw [this]
    exact lt_mul_of_one_lt_right (by positivity) hM1
  linarith

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end LowerTermsEvaluation

section ThetaLetterEstimates

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem preservesValuation_val : PreservesValuation (normValuation Ω) K.val := preservesValuation_of_norm_apply_eq fun _ => rfl

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem thetaLetter_act_comp_baseInclusion (b : Bool) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ((Lt.Θ' b).act (adjoinTuple K a).val s).comp (baseInclusion K a) = (if b then Θ else Θi).act K.val s := by
  ext f
  rw [AlgHom.comp_apply, thetaLetter_act_baseInclusion Lt b isIsometric_val hs, val_comp_baseInclusion]

theorem thetaLetter_act_comp_baseInclusion_of_isIsometric (b : Bool) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ((Lt.Θ' b).act P s).comp (baseInclusion K a) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s := by
  ext f
  rw [AlgHom.comp_apply, thetaLetter_act_baseInclusion Lt b hP hs]

theorem exists_norm_thetaLetter_act_act_sub_add_le (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) {s c : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.Θ' true).act (adjoinTuple K a).val s) c x -
      (Lt.Θ' true).act (adjoinTuple K a).val (s + c) x‖ ≤ θ * ‖(x : Ω)‖ := by
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hs i) (hc i))
  have h1 := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hsc
  have hX := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs
  refine exists_lt_one_norm_sub_le_of_nearK hG h1 (fun i => ?_) ?_
  · rw [thetaLetter_act_tuple Lt true isIsometric_val hsc, thetaLetter_act_tuple Lt true hX hc, thetaLetter_act_tuple Lt true isIsometric_val hs]
  · rw [thetaLetter_act_comp_baseInclusion Lt true hsc, thetaLetter_act_comp_baseInclusion_of_isIsometric Lt true hX hc, thetaLetter_act_comp_baseInclusion Lt true hs]
    simp only [if_true]
    exact nearK_symm (TH.add K.val s c preservesValuation_val hs hc)

theorem familyLetter_act_comp_baseInclusion (t : Fin n) (u : Fin e → Ω) :
    ((Lt.φ' true t).act (adjoinTuple K a).val u).comp (baseInclusion K a) = ((FF t).g : Ω →ₐ[k] Ω).comp K.val := by
  ext f
  rw [AlgHom.comp_apply, familyLetter_act_apply Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]
  rfl

theorem exists_norm_thetaLetter_familyLetter_comm_sub_le (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) {s s' : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1)
    (hs' : ∀ i, ‖s' i‖ ≤ 1) (hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s s' = 0) (u u' : Fin e → Ω) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s x -
      (Lt.φ' true t).act ((Lt.Θ' true).act (adjoinTuple K a).val s') u' x‖ ≤ θ * ‖(x : Ω)‖ := by
  have hΦ0 : IsIsometric ((Lt.φ' true t).act (adjoinTuple K a).val u) :=
    isIsometric_familyLetter_act Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)
  have hX := isIsometric_thetaLetter_act Lt hG TH true hΦ0 hs
  have hR := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs'
  obtain ⟨J, hJ, hJR⟩ := exists_isometric_algEquiv_extending hB hK hR
  have hY := isIsometric_familyLetter_act Lt true t u' J hJ hJR
  have hMv1 : (FF t).MovesTo true a K.val (((FF t).g : Ω →ₐ[k] Ω).comp K.val) :=
    ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => by simp⟩
  have hMv2 : (FF t).MovesTo true a (Θ.act K.val s') (((J : Ω →ₐ[k] Ω).comp ((FF t).g : Ω →ₐ[k] Ω)).comp K.val) := by
    refine ⟨J, hJ, fun f => ?_, fun i => ?_, fun f => by simp⟩
    · have := hJR (baseInclusion K a f)
      rw [thetaLetter_act_baseInclusion Lt true isIsometric_val hs', val_comp_baseInclusion] at this
      simpa using this
    · have := hJR ⟨a i, mem_adjoinTuple K a i⟩
      rw [thetaLetter_act_tuple Lt true isIsometric_val hs'] at this
      exact this
  have hN := TH.ψ_near t (Sum.elim s s') (fun i => by cases i <;> simp [hs, hs'])
    (fun l => by
      have : additiveSystemValue p (TH.ψ t l) id (Sum.elim s s' ∘ Sum.inl) (Sum.elim s s' ∘ Sum.inr) = 0 := hpsi l
      rw [this, norm_zero]; exact zero_lt_one) _ _ hMv1 hMv2
  refine exists_lt_one_norm_sub_le_of_nearK hG hY (fun i => ?_) ?_
  · rw [familyLetter_act_tuple Lt true t u' J hJ hJR, thetaLetter_act_tuple Lt true isIsometric_val hs', thetaLetter_act_tuple Lt true hΦ0 hs,
      familyLetter_act_tuple Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]
  · have e1 : ((Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s).comp (baseInclusion K a) =
        Θ.act (((FF t).g : Ω →ₐ[k] Ω).comp K.val) s := by
      rw [thetaLetter_act_comp_baseInclusion_of_isIsometric Lt true hΦ0 hs, familyLetter_act_comp_baseInclusion Lt t u]; rfl
    have e2 : ((Lt.φ' true t).act ((Lt.Θ' true).act (adjoinTuple K a).val s') u').comp (baseInclusion K a) =
        ((J : Ω →ₐ[k] Ω).comp ((FF t).g : Ω →ₐ[k] Ω)).comp K.val := by
      ext f
      rw [AlgHom.comp_apply, familyLetter_act_apply Lt true t u' J hJ hJR]
      rfl
    rw [e1, e2]
    exact nearK_symm hN

end

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end ThetaLetterEstimates

section ThetaFamilyCommutator

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem exists_norm_thetaLetter_familyLetter_commutator_sub_le [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) {s s' : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1) (hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s s' = 0)
    (u u₂ : Fin e → Ω) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' false).act ((Lt.φ' false t).act
      ((Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s) u₂) s' x - x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨θ, hθ, hXY⟩ := exists_norm_thetaLetter_familyLetter_comm_sub_le Lt hB hK hG TH t hs hs' hpsi u u₂
  set X := (Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s with hXdef
  set R := (Lt.Θ' true).act (adjoinTuple K a).val s' with hRdef
  set Y := (Lt.φ' true t).act R u₂ with hYdef
  have hΦ0 : IsIsometric ((Lt.φ' true t).act (adjoinTuple K a).val u) :=
    isIsometric_familyLetter_act Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)
  have hX : IsIsometric X := isIsometric_thetaLetter_act Lt hG TH true hΦ0 hs
  have hR : IsIsometric R := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs'
  obtain ⟨JR, hJR, hJRR⟩ := exists_isometric_algEquiv_extending hB hK hR
  have hY : IsIsometric Y := isIsometric_familyLetter_act Lt true t u₂ JR hJR hJRR
  obtain ⟨JX, hJX, hJXX⟩ := exists_isometric_algEquiv_extending hB hK hX
  obtain ⟨JY, hJY, hJYY⟩ := exists_isometric_algEquiv_extending hB hK hY
  set θ' := max θ (1 / 2)
  have hθ'0 : 0 < θ' := lt_max_of_lt_right (by norm_num)
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  set U := (Lt.φ' false t).act X u₂ with hUdef
  have hU : IsIsometric U := isIsometric_familyLetter_act Lt false t u₂ JX hJX hJXX
  have hU' : (Lt.φ' false t).act Y u₂ = R := by simpa using familyLetter_act_not_act Lt hB hK true t hR u₂ u₂
  have hw := isTrivialOn_of_isLargeHahnField hB
  have hUU : ∀ x : adjoinTuple K a, ‖U x - R x‖ ≤ θ' * ‖(x : Ω)‖ := by
    intro x
    rw [← hU', hUdef, familyLetter_act_apply Lt false t u₂ JX hJX hJXX, familyLetter_act_apply Lt false t u₂ JY hJY hJYY]
    simp only [Bool.false_eq_true, if_false]
    have hmem := toAlgEquiv_symm_mem_henselizationOver (FF t) (RelativeHenselization.mem_henselizationOver_of_mem x.2)
    have := norm_sub_le_of_mem_henselizationOver (adjoinTuple K a) (JY : Ω →ₐ[k] Ω) (JX : Ω →ₐ[k] Ω) hJY hJX hθ'0 hθ'1 (fun f hf => by
      change ‖JX f - JY f‖ ≤ θ' * ‖f‖
      rw [hJXX ⟨f, hf⟩, hJYY ⟨f, hf⟩]
      exact (hXY ⟨f, hf⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) _ hmem
    have hg := norm_toAlgEquiv_ite_symm_apply (FF t) false (x : Ω)
    simp only [Bool.false_eq_true, if_false] at hg
    rw [hg] at this
    exact this
  have hNK : IsNear (R.comp (baseInclusion K a)) (U.comp (baseInclusion K a)) :=
    ⟨θ', hθ'1, fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hR]
      exact hUU _⟩
  rw [hRdef, thetaLetter_act_comp_baseInclusion Lt true hs'] at hNK
  simp only [if_true] at hNK
  have hΘK : Θ.act K.val s' = R.comp (baseInclusion K a) := by
    rw [hRdef, thetaLetter_act_comp_baseInclusion Lt true hs']; simp
  have hc := (TH.cont _ _ s' s' (preservesValuation_of_norm_apply_eq fun f => by rw [hΘK]; exact hR _) hNK hs'
    (fun i => by simp)).2
  rw [(TH.inv K.val s' preservesValuation_val hs').1] at hc
  have hW := isIsometric_thetaLetter_act Lt hG TH false hU hs'
  obtain ⟨θ₂, hθ₂, h2⟩ := exists_lt_one_norm_sub_le_of_nearK hG isIsometric_val (χ₂ := (Lt.Θ' false).act U s') (fun i => by
      rw [thetaLetter_act_tuple Lt false hU hs', hUdef, familyLetter_act_tuple Lt false t u₂ JX hJX hJXX, thetaLetter_act_tuple Lt true hΦ0 hs,
        familyLetter_act_tuple Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]) (by
      rw [val_comp_baseInclusion, thetaLetter_act_comp_baseInclusion_of_isIsometric Lt false hU hs']
      simpa using hc)
  exact ⟨θ₂, hθ₂, fun x => h2 x⟩

end

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end ThetaFamilyCommutator

section ThetaExtraLetterCommutation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem movesTo_update_of_isLetterOfFamily (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    {Φ : AutomorphismFamily κg K a} {j : Fin N} {ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} (hℓ : IsLetterOfFamily Φ j ℓ)
    (χ : adjoinTuple K a →ₐ[k] Ω) (hχ : IsIsometric χ) (hχa : ∀ i, χ ⟨a i, mem_adjoinTuple K a i⟩ = a i)
    {L₂ : IntermediateField k Ω} (hL : χ.fieldRange ≤ L₂) {c₀ : Ω} (hc : IsGaussTuple (normValuation Ω) L₂.val ![c₀] 1) :
    Φ.MovesTo true (Function.update a j c₀) (χ.comp (baseInclusion K a)) (ℓ.act (χ.comp (baseInclusion K a)) ![c₀]) := by
  set a' := Function.update a j c₀
  have hG' := isGaussTuple_update hG χ hχ hχa hL hc j
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl
    (fun _ => by simp) hG hχ.norm_comp_baseInclusion_apply hG'
  obtain ⟨J, hJ, hJψ⟩ := exists_isometric_algEquiv_extending hB hK h3
  have hMv : Φ.MovesTo true a' (χ.comp (baseInclusion K a)) (((J : Ω →ₐ[k] Ω).comp (Φ.g : Ω →ₐ[k] Ω)).comp K.val) := by
    refine ⟨J, hJ, fun f => ?_, fun i => ?_, fun f => by simp⟩
    · have := hJψ (baseInclusion K a f); rw [h1] at this; exact this
    · have := hJψ ⟨a i, mem_adjoinTuple K a i⟩; rw [h2] at this; exact this
  have e := hℓ.2.2.1 a' _ _ hχ.preservesValuation_comp_baseInclusion hMv
  have ea : a' j = c₀ := Function.update_self j c₀ a
  rw [ea] at e
  rw [← e]
  exact hMv

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem exists_norm_thetaLetter_extraLetter_comm_sub_le (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ShiftLetterData k Ω p K a FF Θ Θi) (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) (l : Fin nA)
    {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) {L₂ : IntermediateField k Ω}
    (hL1 : (adjoinTuple K a).val.fieldRange ≤ L₂) (hL2 : ((Lt.Θ' true).act (adjoinTuple K a).val s).fieldRange ≤ L₂)
    (hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.A' l).act (adjoinTuple K a).val c) s x -
      (Lt.A' l).act ((Lt.Θ' true).act (adjoinTuple K a).val s) c x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨t, j, hlet⟩ := hℓ l
  have hQs := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs
  have hAc := isIsometric_extraLetter_act Lt hG hℓ l isIsometric_val hc
  have hX := isIsometric_thetaLetter_act Lt hG TH true hAc hs
  have hY := isIsometric_extraLetter_act Lt hG hℓ l hQs hc
  have hM1 := movesTo_update_of_isLetterOfFamily hB hK hG hlet (adjoinTuple K a).val isIsometric_val (fun _ => rfl) hL1 hc0
  have hM2 := movesTo_update_of_isLetterOfFamily hB hK hG hlet _ hQs (fun i => thetaLetter_act_tuple Lt true isIsometric_val hs i) hL2 hc0
  rw [val_comp_baseInclusion] at hM1
  rw [thetaLetter_act_comp_baseInclusion Lt true hs] at hM2
  simp only [if_true] at hM2
  have hN := TH.comm t hlet.1 K.val _ s _ _ preservesValuation_val hs hM1 hM2
  refine exists_lt_one_norm_sub_le_of_nearK hG hY (fun i => ?_) ?_
  · rw [extraLetter_act_tuple Lt l hQs hc, thetaLetter_act_tuple Lt true isIsometric_val hs, thetaLetter_act_tuple Lt true hAc hs, extraLetter_act_tuple Lt l isIsometric_val hc]
  · have e1 : ((Lt.Θ' true).act ((Lt.A' l).act (adjoinTuple K a).val c) s).comp (baseInclusion K a) =
        Θ.act ((ℓA l).act K.val ![c ⟨0, Lt.he⟩]) s := by
      rw [thetaLetter_act_comp_baseInclusion_of_isIsometric Lt true hAc hs]
      simp only [if_true]
      congr 1
      ext f
      rw [AlgHom.comp_apply, extraLetter_act_baseInclusion Lt l isIsometric_val hc, val_comp_baseInclusion]
    have e2 : ((Lt.A' l).act ((Lt.Θ' true).act (adjoinTuple K a).val s) c).comp (baseInclusion K a) =
        (ℓA l).act (Θ.act K.val s) ![c ⟨0, Lt.he⟩] := by
      ext f
      rw [AlgHom.comp_apply, extraLetter_act_baseInclusion Lt l hQs hc, thetaLetter_act_comp_baseInclusion Lt true hs]
      simp
    rw [e1, e2]
    exact nearK_symm hN

end

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end ThetaExtraLetterCommutation

section NearWordEstimates

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem exists_norm_evalWord_nearWords_sub_le [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hp : 2 ≤ p) (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi)
    (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) {L₂ : IntermediateField k Ω}
    (hL1 : (adjoinTuple K a).val.fieldRange ≤ L₂) (hL2 : ((Lt.Θ' true).act (adjoinTuple K a).val s).fieldRange ≤ L₂)
    (hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1) :
    ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)) z' (nearLowerTerms (nA := nA) TH r l) = 0) →
      ∃ θ : ℝ, θ < 1 ∧ ∀ f,
        ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e r) (Fin.append (Fin.append s c) z') (adjoinTuple K a).val f -
          evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e r) (Fin.append (Fin.append s c) z') (adjoinTuple K a).val f‖
          ≤ θ * ‖(f : Ω)‖ := by
  intro r
  refine Fin.addCases (fun r' => ?_) (fun l => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · refine Fin.addCases (fun r₃ => ?_) (fun t => ?_) r''
      · intro z' hz
        simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Matrix.cons_val_fin_one]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_nil]
        simp only [letters_thetaIndex, nearPairForm, secondParamForm, sum_coeff_mul_eq_comp, sum_coeff_add_mul_eq_add, Fin.append_left, Fin.append_right]
        exact exists_norm_thetaLetter_act_act_sub_add_le Lt hG TH hs hc
      · intro z' hz
        simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
        have hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s z' = 0 := fun l => by
          rw [← pow_add_eval₂_lowerTerms_eq_psiVal TH t l s c z']; exact hz l
        have hz1 := norm_le_one_of_familyLowerTerms_eq_zero hp TH t hs hz
        simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Fin.append_right]
        rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
        simp only [letters_thetaIndex, letters_familyIndex, nearPairForm, paramFormLastBlock, sum_coeff_mul_eq_comp, Fin.append_left, Fin.append_right]
        exact exists_norm_thetaLetter_familyLetter_comm_sub_le Lt hB hK hG TH t hs hz1 hpsi _ _
    · intro z' hz
      simp only [nearLowerTerms, Fin.append_left, Fin.append_right] at hz
      have hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s z' = 0 := fun l => by
        rw [← pow_add_eval₂_lowerTerms_eq_psiVal TH t l s c z']; exact hz l
      have hz1 := norm_le_one_of_familyLowerTerms_eq_zero hp TH t hs hz
      simp only [nearWordsLeft, nearWordsRight, Fin.append_left, Fin.append_right]
      rw [evalWord_cons, evalWord_cons, evalWord_cons, evalWord_cons, evalWord_nil, evalWord_nil]
      simp only [letters_thetaIndex, letters_familyIndex, nearPairForm, paramFormLastBlock, sum_coeff_mul_eq_comp, Fin.append_left, Fin.append_right]
      obtain ⟨θ, hθ, h⟩ := exists_norm_thetaLetter_familyLetter_commutator_sub_le Lt hB hK hG TH t hs hz1 hpsi _ _
      exact ⟨θ, hθ, fun f => h f⟩
  · intro z' hz
    simp only [nearWordsLeft, nearWordsRight, Fin.append_right]
    rw [evalWord_cons, evalWord_cons, evalWord_nil, evalWord_cons, evalWord_cons, evalWord_nil]
    simp only [letters_thetaIndex, letters_letterIndex, nearPairForm, secondParamForm, sum_coeff_mul_eq_comp, Fin.append_left, Fin.append_right]
    exact exists_norm_thetaLetter_extraLetter_comm_sub_le Lt hB hK hG TH hℓ l hs hc hL1 hL2 hc0

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end NearWordEstimates

section WordRelations

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

theorem wordsHoldForAll (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    WordsHoldForAll k Ω := by
  intro κg p _ _ _ _ _ hB K hFunctionFieldVal N a hG n FF nA ℓA hℓ e Θ Θi TH Lt
  have hK : IsSmallFiniteTypeOverGround κg K := hFunctionFieldVal.1
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨evalWord_exactWordsLeft_eq_exactWordsRight hB hK hG TH Lt, nearLowerTerms_degree_lt_and_totalDegree_le hp TH, ?_⟩
  obtain ⟨s, hsG⟩ := hB.gauss (adjoinTuple K a) (hK.2.adjoinTuple a) e (fun _ => 1) (fun _ => one_pos)
  set Qs := (Lt.Θ' true).act (adjoinTuple K a).val s
  set L₂ := (adjoinTuple K a ⊔ adjoin k (Set.range s)) ⊔ Qs.fieldRange
  obtain ⟨c, hcG⟩ := hB.gauss L₂ (isSmall_adjoin_sup_fieldRange hK s Qs) e (fun _ => 1) (fun _ => one_pos)
  have hs : ∀ i, ‖s i‖ ≤ 1 := fun i => ((norm_eq_and_le_of_isGaussTuple hsG).1 i).le
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => ((norm_eq_and_le_of_isGaussTuple hcG).1 i).le
  have hz₀ : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append s c) 1 := by
    have := PushedFamilies.isGaussTuple_append hsG (isGaussTuple_mono (le_sup_left : adjoinTuple K a ⊔ adjoin k (Set.range s) ≤ L₂) hcG)
    have e1 : Fin.append (fun _ : Fin e => (1 : ℝ≥0)) (fun _ : Fin e => (1 : ℝ≥0)) = 1 := by
      funext i
      exact Fin.addCases (fun i => by rw [Fin.append_left]; rfl) (fun i => by rw [Fin.append_right]; rfl) i
    rwa [e1] at this
  have hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1 := by
    have := isGaussTuple_comp_of_injective hcG (e := fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e))
      (fun x y _ => Subsingleton.elim x y)
    convert this using 1 <;> funext i <;> fin_cases i <;> rfl
  have hL1 : (adjoinTuple K a).val.fieldRange ≤ L₂ := by
    rw [IntermediateField.fieldRange_val]; exact le_sup_left.trans le_sup_left
  have hL2 : Qs.fieldRange ≤ L₂ := le_sup_right
  have hall := exists_norm_evalWord_nearWords_sub_le hp hB hK hG TH Lt hℓ hs hc hL1 hL2 hc0
  set π := Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  set S : Fin (1 + n + n + nA) → Set (Fin e → Ω) := fun r =>
    {z' | ∀ l, z' l ^ (p ^ TH.D) + eval₂ π z' (nearLowerTerms (nA := nA) TH r l) = 0}
  have hfin : ∀ r, (S r).Finite := fun r => finite_setOf_pow_add_eval₂_eq_zero hq (nearLowerTerms (nA := nA) TH r) (fun l => nearLowerTerms_degree_lt_and_totalDegree_le hp TH r l) π
  set T : Set (Fin (1 + n + n + nA) × (Fin e → Ω)) := {x | x.2 ∈ S x.1}
  have hT : T.Finite := (Set.finite_univ.prod (Set.finite_iUnion hfin)).subset fun x hx =>
    ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, hx⟩⟩
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_common_lt_one T hT (fun x θ => ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e x.1) (Fin.append (Fin.append s c) x.2) (adjoinTuple K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e x.1) (Fin.append (Fin.append s c) x.2) (adjoinTuple K a).val f‖
        ≤ θ * ‖(f : Ω)‖)
    (fun x θ θ' h hx f => (hx f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (fun x hx => hall x.1 x.2 hx)
  refine ⟨⟨θ, hθ0⟩, by exact_mod_cast hθ1, Fin.append s c, gaussAt_of_isGaussTuple (adjoinTuple K a) hz₀, fun r z' hz' f => ?_⟩
  have h := hθ (r, z') hz' f
  change _ ≤ _ * ‖(f : Ω)‖₊
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h

end Desingularization.LogResolution.PushedBall.ChartPointTower

end WordRelations

end WordRelations

section WordRelationsLift

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

theorem wordRelations_liftToTower : WordRelationsLiftToTower.{u} := by
  intro k K _ _ _ v F _ _ _ _ _ 𝒜 n e M M' D W hℓ hL hden i tt θ' hθ' L Ψ hDL hΨ0
  classical
  have hE : LetterExtendsUpTower.{u} := letterExtendsUpTower
  have hr0 := exists_ne_zero_valuation_lt_one_of_dense hden
  obtain ⟨s₀, hs₀⟩ := hL.2 W.P₀ W.P₀_iso e
  obtain ⟨S₀, hS₀⟩ := hL.2 W.P₀ W.P₀_iso (M + M')
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := hden W.θ (min θ' 1) (lt_min hθ' W.θ_lt) (min_le_right _ _)
  have hϖθ' : v ϖ ≤ θ' := hϖ2.le.trans (min_le_left _ _)
  have hϖle : v ϖ ≤ 1 := hϖ2.le.trans (min_le_right _ _)
  set LoC : Finset K := Finset.univ.biUnion fun r : Fin W.nr => Finset.univ.biUnion fun l : Fin M' =>
    (W.Lo r l).support.biUnion fun d => ((W.Lo r l).coeff d).support.image fun a =>
      ((((W.Lo r l).coeff d).coeff a : v.integer) : K)
  set Ψg : Finset K := insert ϖ ((𝒜.X i).image (fun x => ϖ * x) ∪ LoC)
  have hΨg : ∀ ψ ∈ Ψg, v ψ ≤ 1 := by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact hϖle
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      rw [map_mul]; exact mul_le_one' hϖle (𝒜.R_le i (𝒜.X_mem i x hx).1)
    · simp only [LoC, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h
      obtain ⟨r, l, d, -, a, -, rfl⟩ := h
      exact (((W.Lo r l).coeff d).coeff a).2
  have hLog : ∀ r l, ∀ d ∈ (W.Lo r l).support, ∀ a ∈ ((W.Lo r l).coeff d).support,
      ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ Ψg := by
    intro r l d hd a ha
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    simp only [LoC, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨r, l, d, hd, a, ha, rfl⟩
  have hϖg : ϖ ∈ Ψg := Finset.mem_insert_self _ _
  have hϖxg : ∀ x ∈ 𝒜.X i, ϖ * x ∈ Ψg := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨jA, νA, hA, -, -⟩ := exists_isTower_add hE hL hden W.ℓ hℓ W.P₀ W.P₀_iso s₀ hs₀ Ψg hΨg Ψ hΨ0
    (isTower_zero W.ℓ Ψg Ψ i) D
  rw [Nat.zero_add] at hA
  have hLoD : 1 ≤ D → ∀ r l d a, ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ 𝒜.R (jA D) :=
    fun hD r l => coeff_coeff_mem_of_forall_mem_support _ fun d hd a ha => by
      have := ((hA.2 (D - 1) (by omega)).2 _ (hLog r l d hd a ha)).1
      rwa [show D - 1 + 1 = D by omega] at this
  have P1 : ∀ (r : Fin W.nr) (t : K), (1 ≤ D ∧ t ∈ tt ∧ t ∈ 𝒜.R i) → ∃ ρb Sf,
      HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P t -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P t) W.q (W.Lo r) ϖ ρb Sf := fun r t ht =>
    exists_hasDescendingIntegralEquation_near 𝒜 W ht.1 hr0 hA s₀ hs₀ S₀ hS₀ (hLoD ht.1) r t ht.2.2 W.θ ϖ
      (mul_le_of_le_one_right zero_le (𝒜.R_le i ht.2.2)) hϖ1 hϖle
  choose! ρ1 S1 hP1 using P1
  have P2 : ∀ (r : Fin W.nr) (x : K), (1 ≤ D ∧ x ∈ 𝒜.X i) → ∃ ρb Sf,
      HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) (ϖ * x) ρb Sf := fun r x hx => by
    have hx0 : 0 < v x := by
      have := (𝒜.X_mem i x hx.2).2
      exact lt_of_le_of_ne zero_le (fun h => this ((map_eq_zero v).1 h.symm))
    exact exists_hasDescendingIntegralEquation_near 𝒜 W hx.1 hr0 hA s₀ hs₀ S₀ hS₀ (hLoD hx.1) r x (𝒜.X_mem i x hx.2).1 (W.θ * v x) (ϖ * x) le_rfl
      (by rw [map_mul]; exact mul_lt_mul_of_pos_right hϖ1 hx0)
      (by rw [map_mul]; exact mul_le_one' hϖle (𝒜.R_le i (𝒜.X_mem i x hx.2).1))
  choose! ρ2 S2 hP2 using P2
  set I1 := (Finset.univ ×ˢ tt).filter fun p : Fin W.nr × K => 1 ≤ D ∧ p.2 ∈ tt ∧ p.2 ∈ 𝒜.R i
  set I2 := (Finset.univ ×ˢ 𝒜.X i).filter fun p : Fin W.nr × K => 1 ≤ D ∧ p.2 ∈ 𝒜.X i
  set ρs := max (I1.sup fun p => ρ1 p.1 p.2) (I2.sup fun p => ρ2 p.1 p.2)
  have hρs : ρs < 1 := max_lt
    ((Finset.sup_lt_iff (by simp)).2 fun p hp => (hP1 p.1 p.2 (Finset.mem_filter.1 hp).2).1)
    ((Finset.sup_lt_iff (by simp)).2 fun p hp => (hP2 p.1 p.2 (Finset.mem_filter.1 hp).2).1)
  set r' := max (maxValueBelow v νA D) ρs
  have hr'1 : r' < 1 := max_lt (isTower_maxValueBelow_lt_one hA) hρs
  set Ψ' : K → Finset K := fun τ => ((I1.biUnion fun p => S1 p.1 p.2 τ) ∪ (I2.biUnion fun p => S2 p.1 p.2 τ)).filter
    fun ψ => v ψ ≤ 1
  obtain ⟨jB, νB, hB, -, -, hτ, hSf⟩ := exists_isTower_succ hE hL hden W.ℓ hℓ W.P₀ W.P₀_iso s₀ hs₀ Ψg hΨg Ψ hΨ0 hA r' hr'1
    (le_max_left _ _) Ψ' (fun τ ψ hψ => (Finset.mem_filter.1 hψ).2)
  obtain ⟨jT, νT, hT, hjT, hνT⟩ := exists_isTower_add hE hL hden W.ℓ hℓ W.P₀ W.P₀_iso s₀ hs₀ Ψg hΨg Ψ hΨ0 hB (L - (D + 1))
  rw [show D + 1 + (L - (D + 1)) = L by omega] at hT
  have hτT : r' < v (νT D none) := by rw [hνT D (by omega)]; exact hτ
  have hSfT : ∀ ψ ∈ Ψ' (νT D none), IsSeenByPoints F 𝒜 (jT (D+1)) ψ := by
    rw [hνT D (by omega), hjT (D+1) le_rfl]; exact hSf
  set j : ℕ → 𝒜.ι := fun l => jT (min l L)
  have hjl : ∀ l ≤ L, j l = jT l := fun l hl => by simp only [j, min_eq_left hl]
  have hj0 : j 0 = i := by rw [hjl 0 (Nat.zero_le _)]; exact hT.1
  have hle : ∀ l, 𝒜.le (j l) (j (l+1)) := by
    intro l
    by_cases hl : l < L
    · rw [hjl l hl.le, hjl (l+1) hl]; exact (hT.2 l hl).1.1
    · have e1 : j l = j (l+1) := by
        simp only [j, min_eq_right (not_lt.1 hl), min_eq_right (by omega : L ≤ l + 1)]
      rw [e1]; exact 𝒜.le_refl _
  have hlev : ∀ l < L, IsTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (νT l) (chosenBelow νT l) (maxValueBelow v νT l) (Ψ l (j l)) := by
    intro l hl; rw [hjl l hl.le, hjl (l+1) hl]; exact (hT.2 l hl).1
  have hg : ∀ l < L, ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j (l+1)) ψ := by
    intro l hl; rw [hjl (l+1) hl]; exact (hT.2 l hl).2
  have hjD1 : j (D+1) = jT (D+1) := hjl (D+1) hDL
  have hτ1 : v (νT D none) ≤ 1 := (hT.2 D (by omega)).1.2.2.1.le
  have hpk1 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ t ∈ tt, t ∈ 𝒜.R i → ∃ ρb Sf,
      HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P t -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P t) W.q (W.Lo r) ϖ ρb Sf ∧
      ρb < v (νT D none) ∧ ∀ ψ ∈ Sf (νT D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ := by
    intro hD r t ht htR
    have hmem : (r, t) ∈ I1 := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, hD, ht, htR⟩
    have hpk := hP1 r t ⟨hD, ht, htR⟩
    have hlt : ρ1 r t < v (νT D none) := lt_of_le_of_lt ((Finset.le_sup (f := fun p => ρ1 p.1 p.2) hmem).trans
      ((le_max_left _ _).trans (le_max_right _ _))) hτT
    refine ⟨ρ1 r t, S1 r t, hpk, hlt, fun ψ hψ => ?_⟩
    obtain ⟨-, N, c, -, hdesc⟩ := hpk
    rw [hjD1]
    exact hSfT ψ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(r, t), hmem, hψ⟩),
      (hdesc (νT D none) hlt hτ1).1 ψ hψ⟩)
  have hpk2 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ x ∈ 𝒜.X i, ∃ ρb Sf,
      HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) (ϖ * x) ρb Sf ∧
      ρb < v (νT D none) ∧ ∀ ψ ∈ Sf (νT D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ := by
    intro hD r x hx
    have hmem : (r, x) ∈ I2 := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hx⟩, hD, hx⟩
    have hpk := hP2 r x ⟨hD, hx⟩
    have hlt : ρ2 r x < v (νT D none) := lt_of_le_of_lt ((Finset.le_sup (f := fun p => ρ2 p.1 p.2) hmem).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hτT
    refine ⟨ρ2 r x, S2 r x, hpk, hlt, fun ψ hψ => ?_⟩
    obtain ⟨-, N, c, -, hdesc⟩ := hpk
    rw [hjD1]
    exact hSfT ψ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(r, x), hmem, hψ⟩),
      (hdesc (νT D none) hlt hτ1).1 ψ hψ⟩)
  obtain ⟨ρ, m, hρ, hInd, hΨc, hEc, hNc⟩ := exists_induced_pointMaps_of_isTowerLevel 𝒜 W i tt θ' L Ψ hDL s₀ hs₀ S₀ hS₀ ϖ hϖθ' j νT Ψg hj0 hle
    hlev hg hLog hϖg hϖxg hpk1 hpk2
  exact ⟨j, ρ, m, hj0, hρ, hle, hInd, hΨc, hEc, hNc⟩

end Desingularization.LogResolution.PushedBall

end WordRelationsLift

section WordSystem

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace AdaptedTowerDatum
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem exactWordsLeft_length_le (r : Fin (2 + n + n)) : (exactWordsLeft n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r => simp only [exactWordsLeft, Fin.append_left]; fin_cases r <;> simp
    | right t => simp [exactWordsLeft]
  | right t => simp [exactWordsLeft]

theorem exactWordsRight_length_le (r : Fin (2 + n + n)) : (exactWordsRight n nA e r).length ≤ 4 := by simp [exactWordsRight]

theorem nearWordsLeft_length_le (r : Fin (1 + n + n + nA)) : (nearWordsLeft n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r =>
      induction r using Fin.addCases with
      | left r => simp only [nearWordsLeft, Fin.append_left]; fin_cases r; simp
      | right t => simp [nearWordsLeft]
    | right t => simp [nearWordsLeft]
  | right t => simp [nearWordsLeft]

theorem nearWordsRight_length_le (r : Fin (1 + n + n + nA)) : (nearWordsRight n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r =>
      induction r using Fin.addCases with
      | left r => simp only [nearWordsRight, Fin.append_left]; fin_cases r; simp
      | right t => simp [nearWordsRight]
    | right t => simp [nearWordsRight]
  | right t => simp [nearWordsRight]

noncomputable def wordSystem (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) (hq : 0 < p ^ TH.D)
    (hE : ∀ r (P : adjoinTuple K a →ₐ[k] Ω) z, IsIsometricPoint (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
      evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsLeft n nA e r) z P =
        evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsRight n nA e r) z P)
    (hLo : ∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
      ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D)
    (θ : ℝ≥0) (hθ : θ < 1) (z₀ : Fin (e + e) → Ω) (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) z₀)
    (hN : ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) z₀) z' (nearLowerTerms (nA := nA) TH r l) = 0) → ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e r) (Fin.append z₀ z') (adjoinTuple K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e r) (Fin.append z₀ z') (adjoinTuple K a).val f‖₊ ≤ θ * adjoinValuation K a f) :
    WordRelations k (adjoinValuation K a) Ω (numLetters n nA) e (e + e) e 4 where
  ℓ := letters Lt
  ne := 2 + n + n
  E₁ := exactWordsLeft n nA e
  E₂ := exactWordsRight n nA e
  E_len r := ⟨exactWordsLeft_length_le r, exactWordsRight_length_le r⟩
  E_eq := hE
  nr := 1 + n + n + nA
  N₁ := nearWordsLeft n nA e
  N₂ := nearWordsRight n nA e
  N_len r := ⟨nearWordsLeft_length_le r, nearWordsRight_length_le r⟩
  q := p ^ TH.D
  q_pos := hq
  Lo := nearLowerTerms TH
  Lo_deg := hLo
  θ := θ
  θ_lt := hθ
  P₀ := (adjoinTuple K a).val
  P₀_iso := fun _ => rfl
  z₀ := z₀
  gauss := hz₀
  near := hN

end AdaptedTowerDatum
end Desingularization.LogResolution.PushedBall.ChartPointTower

end WordSystem

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace AdaptedTowerDatum
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.DominatingCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem exists_valuationChart_hasMonomialDenominators [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (hF : IsFull (normValuation Ω) K) {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) {m : ℝ≥0} (hm : m < 1) :
    ∃ C₁ : ValuationChart (normValuation Ω) K, C₁.HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ m < C₁.infLogJacobianNorm ^ 4 := by
  obtain ⟨C₀, hG₀, hD, hS⟩ := hE A hA S₁ hS₁
  obtain ⟨m', hm1, hm2⟩ := exists_between hm
  set θ := NNReal.sqrt (NNReal.sqrt m') with hθ
  have hθ1 : θ < 1 := by
    rw [hθ, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact hm2
  have hθ4 : θ ^ 4 = m' := by
    have : θ ^ 4 = (θ ^ 2) ^ 2 := by ring
    rw [this, hθ, NNReal.sq_sqrt, NNReal.sq_sqrt]
  obtain ⟨C₁, hle, hlt⟩ := ((Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE C₀ hG₀).2.2.2 hF θ hθ1
  refine ⟨C₁, hD.of_isDominatedBy hle,
    fun ψ hψ => Desingularization.LogResolution.LocalUniformizationCharts.MonomialDivisibility.isAdaptedMonomial_of_isDominatedBy (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.coordIdealsPrime_of_isTrivialOn hw) hle (hS ψ hψ), ?_⟩
  calc m < m' := hm1
    _ = θ ^ 4 := hθ4.symm
    _ < C₁.infLogJacobianNorm ^ 4 := pow_lt_pow_left₀ hlt zero_le (by norm_num)

theorem norm_toAlgEquiv_symm_apply (Φ : AutomorphismFamily κg K a) (z : Ω) : ‖Φ.g.symm z‖ = ‖z‖ := by
  have := Φ.iso (Φ.g.symm z)
  rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

theorem toAlgEquiv_and_symm_mem_henselizationOver [CompleteSpace Ω] (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ adjoinTuple K a) :
    Φ.g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧ Φ.g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
  have h0 : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := mem_henselizationOver_of_mem hf
  refine ⟨?_, ?_⟩
  · rw [← Φ.hens_eq]; exact ⟨f, h0, rfl⟩
  · rw [← Φ.hens_eq] at h0
    obtain ⟨y, hy, hyf⟩ := h0
    rw [← hyf, AlgEquiv.symm_apply_apply]; exact hy

theorem exists_isDominatedBy_mem_localHenselization [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω))
    (hHenselProductCharts : HenselizationInProductCharts k Ω) (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ShiftLetterData k Ω p K a FF Θ Θi) (C₀ C' : ValuationChart (normValuation Ω) K) (hC₀ : C₀.IsCenterOfFiniteType κg) (hC' : C'.IsCenterOfFiniteType κg) :
    ∃ Ctop : ValuationChart (normValuation Ω) K, C'.IsDominatedBy Ctop ∧
      (∀ t, ∀ f ∈ C₀.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) ∧ (FF t).g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)) ∧
      ∀ t l jj i, (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) := by
  classical
  have hO := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.localMonomializationOneModelDirected_of_isTrivialOn hw
  have hKa : ∀ f ∈ K, f ∈ adjoinTuple K a := fun f hf => (le_sup_left : K ≤ adjoinTuple K a) hf
  have hz : ∀ t l jj (i : Fin (TH.D + 1)), (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧
      ‖(FF t).g.symm ((TH.ψ t l jj).coeff i)‖ ≤ 1 := fun t l jj i =>
    ⟨(toAlgEquiv_and_symm_mem_henselizationOver (FF t) (TH.ψ_mem t l jj i).1).2, by rw [norm_toAlgEquiv_symm_apply]; exact (TH.ψ_mem t l jj i).2⟩
  obtain ⟨C₂, hG₂, hC₂⟩ := eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C' hC') (eventuallyOnCharts_and hO hE
    (eventuallyOnCharts_forall hO hE C' hC' fun t => eventuallyOnCharts_and hO hE
      (eventuallyOnCharts_apply_mem_localHenselization hHenselProductCharts hO hV hE hG (FF t).g (FF t).iso (FF t).isUniformlyNearId_toAlgEquiv (fun f hf => (toAlgEquiv_and_symm_mem_henselizationOver (FF t) (hKa f hf)).1) C₀ hC₀)
      (eventuallyOnCharts_apply_mem_localHenselization hHenselProductCharts hO hV hE hG (FF t).g.symm (norm_toAlgEquiv_symm_apply (FF t)) (FF t).isUniformlyNearId_toAlgEquiv_symm
        (fun f hf => (toAlgEquiv_and_symm_mem_henselizationOver (FF t) (hKa f hf)).2) C₀ hC₀))
    (eventuallyOnCharts_forall hO hE C' hC' fun t => eventuallyOnCharts_forall hO hE C' hC' fun l => eventuallyOnCharts_forall hO hE C' hC' fun jj =>
      eventuallyOnCharts_forall hO hE C' hC' fun i : Fin (TH.D + 1) => eventuallyOnCharts_mem_localHenselization hHenselProductCharts hV hE C' hC' hG (hz t l jj i).1 (hz t l jj i).2))
  obtain ⟨h1, h2, h3⟩ := hC₂ C₂ (ValuationChart.IsDominatedBy.refl C₂)
  refine ⟨C₂, h1, fun t f hf => ⟨(h2 t).1 f hf, (h2 t).2 f hf⟩, fun t l jj i => ?_⟩
  by_cases hi : i ≤ TH.D
  · exact h3 t l jj ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((TH.ψ_deg t l jj).trans_lt (not_le.1 hi)), map_zero]
    exact LocalHenselization.mem_localHenselization (fun c hc => centerRing_le_centerSubalgebraAdjoin C₂ (mem_centerRing_of_isCenterOfFiniteType hG₂ c hc)) (Subalgebra.zero_mem _)

end AdaptedTowerDatum
end Desingularization.LogResolution.PushedBall.ChartPointTower
