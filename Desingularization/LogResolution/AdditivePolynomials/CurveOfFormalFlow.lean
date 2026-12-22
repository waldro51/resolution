module

public import Desingularization.LogResolution.AdditivePolynomials.ReducedDerivativeMatrix

@[expose] public section

section FrameEvaluationNorm

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

variable (U) in
noncomputable def integersToAffinoid : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' →+* U.AA :=
  (integersToField U.K').codRestrict U.AA fun a => mem_adjoinRangeClosure_of_mem_coeffField (a : U.K').2

variable (U) in
noncomputable def evalFrame : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K') →+* U.AA := eval₂Hom (integersToAffinoid U) (frameAffinoid U)

lemma coe_evalFrame (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) : (evalFrame U G : P) = eval₂ (integersToField U.K') U.x G := by
  induction G using MvPolynomial.induction_on with
  | C o => rw [evalFrame, coe_eval₂Hom, eval₂_C, eval₂_C]; rfl
  | add G G' h h' => rw [map_add, AddMemClass.coe_add, h, h', eval₂_add]
  | mul_X G a h =>
    rw [map_mul, MulMemClass.coe_mul, h, eval₂_mul, eval₂_X, evalFrame, coe_eval₂Hom, eval₂_X]; rfl

lemma norm_evalFrame_le (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ β, ‖integersToField U.K' (G.coeff β)‖ ≤ c) : ‖(evalFrame U G : P)‖ ≤ c := by
  rw [coe_evalFrame, eval₂_eq]
  refine norm_sum_le_of_forall_le _ _ hc fun β _ => ?_
  rw [norm_mul]
  calc _ ≤ c * 1 := by
        refine mul_le_mul (h β) ?_ (norm_nonneg _) hc
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_frame_le_one a)
    _ = c := mul_one c

lemma norm_evalFrame_lt_one (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))
    (h : ∀ β, ‖integersToField U.K' (G.coeff β)‖ < 1) : ‖(evalFrame U G : P)‖ < 1 := by
  rw [coe_evalFrame, eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun β _ => ?_
  rw [norm_mul]
  calc _ ≤ ‖integersToField U.K' (G.coeff β)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_frame_le_one a)
    _ < 1 := by rw [mul_one]; exact h β

lemma norm_evalFrame_le_one (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) : ‖(evalFrame U G : P)‖ ≤ 1 :=
  norm_evalFrame_le G zero_le_one fun β => norm_integersToField_le_one _

lemma norm_evalFrame_lt_one_of_map_residue_eq_zero (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))
    (h : map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G = 0) : ‖(evalFrame U G : P)‖ < 1 := by
  refine norm_evalFrame_lt_one G fun β => ?_
  have := congrArg (AddMonoidAlgebra.coeff · β) h
  rw [coeff_map, MvPolynomial.coeff_zero, Finsupp.zero_apply, residue_eq_zero_iff_norm_lt_one] at this
  exact this

variable (U) in
noncomputable def evalFramePowerSeries : MvPolynomial (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) →+* PowerSeries P :=
  eval₂Hom (PowerSeries.map (integersToField U.K')) fun a => PowerSeries.C (U.x a)

lemma evalFramePowerSeries_sum_eq_flow_frameAffinoid (a : Fin U.M) : evalFramePowerSeries U (∑ l, C (derivativeMatrixSeries B a l) * X l) = B.ψ (frameAffinoid U a) := by
  ext n
  rw [coeff_flow_frameAffinoid, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [evalFramePowerSeries, derivativeMatrixSeries, PowerSeries.coeff_mul_C]

lemma coeff_evalFramePowerSeries (n : ℕ) (Q : MvPolynomial (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))) :
    PowerSeries.coeff n (evalFramePowerSeries U Q) = eval₂ (integersToField U.K') U.x (coeffwiseCoeff n Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β f =>
    have hcn : coeffwiseCoeff n (monomial β f) = monomial β (PowerSeries.coeff n f) := by
      ext γ; rw [coeff_coeffwiseCoeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    have hpr : (β.prod fun a e => (PowerSeries.C (U.x a)) ^ e) =
        PowerSeries.C (β.prod fun a e => U.x a ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [hcn, eval₂_monomial, evalFramePowerSeries, coe_eval₂Hom, eval₂_monomial, hpr, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_map]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, eval₂_add]

lemma coeffsNormLtOne_flow_evalFrame_sub (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    CoeffsNormLtOne (B.ψ (evalFrame U G) - evalFramePowerSeries U (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) := by
  induction G using MvPolynomial.induction_on with
  | C o =>
    intro n
    rw [evalFrame, coe_eval₂Hom, eval₂_C, map_C, WoundFrames.linearSubst, aeval_C, evalFramePowerSeries, coe_eval₂Hom,
      algebraMap_eq, eval₂_C, PowerSeries.map_C, map_sub, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [B.zero, if_pos rfl]
      show ‖(integersToField U.K' o) - integersToField U.K' o‖ < 1
      rw [sub_self, norm_zero]; exact one_pos
    · rw [if_neg hn.ne', sub_zero]
      exact norm_coeff_flow_ofSubfield_lt_one B (o : U.K') (norm_integersToField_le_one o) n hn
  | add G G' hG hG' =>
    rw [map_add, map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact coeffsNormLtOne_add hG hG'
  | mul_X G a hG =>
    rw [map_mul, map_mul, map_mul, map_mul, map_X, WoundFrames.linearSubst, aeval_X, ← WoundFrames.linearSubst, map_mul, evalFramePowerSeries_sum_eq_flow_frameAffinoid]
    have : B.ψ (evalFrame U G) * B.ψ (evalFrame U (X a)) - evalFramePowerSeries U (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G)) * B.ψ (frameAffinoid U a) =
        (B.ψ (evalFrame U G) - evalFramePowerSeries U (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) * B.ψ (frameAffinoid U a) := by
      rw [evalFrame, coe_eval₂Hom, eval₂_X]; ring
    rw [this]
    exact coeffsNormLtOne_mul_of_coeffsNormLeOne hG fun n => (norm_coeff_flow_le B n _).trans (norm_frame_le_one a)

lemma norm_coeff_flow_evalFrame_sub_lt_one (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (n : ℕ) :
    ‖PowerSeries.coeff n (B.ψ (evalFrame U G)) - (evalFrame U (coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) : P)‖ < 1 := by
  have := coeffsNormLtOne_flow_evalFrame_sub B G n
  rwa [map_sub, coeff_evalFramePowerSeries, ← coe_evalFrame] at this

lemma map_residue_coeffwiseCoeff_linearSubst (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (n : ℕ) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) =
      coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G))) := by
  rw [← coeffwiseCoeff_map, map_linearSubst, map_map, map_map]
  have : (PowerSeries.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))).comp (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) =
      (PowerSeries.C).comp (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) := RingHom.ext fun o => by simp
  rw [this]; rfl

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end FrameEvaluationNorm

section ReducedConstants

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

omit [Algebra k P] [CharP P p] in
lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_evalFrame_sub_lt_one_of_map_residue_eq {G G' : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')}
    (h : map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G = map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G') :
    ‖(evalFrame U G : P) - evalFrame U G'‖ < 1 := by
  have := norm_evalFrame_lt_one_of_map_residue_eq_zero (U := U) (G - G') (by rw [map_sub, h, sub_self])
  rwa [map_sub, AddSubgroupClass.coe_sub] at this

lemma isReduction_map_subtype (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K').subtype G : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G) :=
  fun I => ⟨G.coeff I, by rw [MvPolynomial.coeff_coe, coeff_map]; rfl, by rw [coeff_map]⟩

lemma evalCoeffField_map_subtype (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    evalCoeffField U.K' U.x (map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K').subtype G) = evalFrame U G := by
  rw [evalCoeffField, eval₂_map, coe_evalFrame]; rfl

lemma exists_integral_lift_of_isReduction {G : MvPolynomial (Fin U.M) U.K'} {Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb) :
    ∃ G₀ : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K').subtype G₀ = G ∧
      map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G₀ = Gb := by
  classical
  choose a ha1 ha2 using h
  refine ⟨∑ β ∈ G.support, monomial β (a β), ?_, ?_⟩
  all_goals
    ext γ
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    have h1 := ha1 γ
    have h2 := ha2 γ
    rw [MvPolynomial.coeff_coe] at h1
  · split_ifs with hγ
    · exact congrArg Subtype.val h1
    · push Not at hγ; rw [hγ]; rfl
  · split_ifs with hγ
    · exact h2
    · push Not at hγ
      have : a γ = 0 := Subtype.ext (by rw [h1, hγ]; rfl)
      rw [← h2, this, map_zero]

lemma map_residue_mem_residueIdeal_iff (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G ∈ U.I ↔ ‖(evalFrame U G : P)‖ < 1 := by
  rw [U.I_eq]
  constructor
  · rintro ⟨G', hred, hG'⟩
    obtain ⟨G₁, rfl, h₁⟩ := exists_integral_lift_of_isReduction hred
    rw [evalCoeffField_map_subtype] at hG'
    have := norm_evalFrame_sub_lt_one_of_map_residue_eq (U := U) (G := G) (G' := G₁) h₁.symm
    calc ‖(evalFrame U G : P)‖ = ‖((evalFrame U G : P) - evalFrame U G₁) + evalFrame U G₁‖ := by rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt this hG'
  · intro h
    exact ⟨_, isReduction_map_subtype G, by rwa [evalCoeffField_map_subtype]⟩

section
variable (N : ℕ)

def reducedConstantsSet : Set (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
  {Gb | ∃ G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G = Gb ∧
    ∃ y ∈ constantsSubring B N, ‖(evalFrame U G : P) - y‖ < 1}

lemma algebraMap_mem_reducedConstantsSet (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
    (r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') _ r ∈ reducedConstantsSet B N := by
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨y, hy, hoy⟩ := hι o
  refine ⟨C o, by rw [map_C]; rfl, y, hy, ?_⟩
  rw [coe_evalFrame, eval₂_C]; exact hoy

lemma mul_mem_reducedConstantsSet {a b : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')} (ha : a ∈ reducedConstantsSet B N)
    (hb : b ∈ reducedConstantsSet B N) :
    a * b ∈ reducedConstantsSet B N := by
  obtain ⟨G, rfl, y, hy, hGy⟩ := ha
  obtain ⟨G', rfl, y', hy', hGy'⟩ := hb
  refine ⟨G * G', by rw [map_mul], y * y', mul_mem hy hy', ?_⟩
  have hy'1 : ‖y'‖ ≤ 1 := by
    calc ‖y'‖ = ‖(evalFrame U G' : P) - ((evalFrame U G' : P) - y')‖ := by rw [sub_sub_cancel]
      _ ≤ max _ _ := norm_sub_le_max _ _
      _ ≤ 1 := max_le (norm_evalFrame_le_one G') hGy'.le
  have e : (evalFrame U (G * G') : P) - y * y' =
      (evalFrame U G : P) * ((evalFrame U G' : P) - y') + ((evalFrame U G : P) - y) * y' := by
    rw [map_mul, MulMemClass.coe_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc _ ≤ 1 * ‖(evalFrame U G' : P) - y'‖ :=
          mul_le_mul_of_nonneg_right (norm_evalFrame_le_one G) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hGy'
  · rw [norm_mul]
    calc _ ≤ ‖(evalFrame U G : P) - y‖ * 1 := mul_le_mul_of_nonneg_left hy'1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hGy

lemma add_mem_reducedConstantsSet {a b : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')} (ha : a ∈ reducedConstantsSet B N)
    (hb : b ∈ reducedConstantsSet B N) :
    a + b ∈ reducedConstantsSet B N := by
  obtain ⟨G, rfl, y, hy, hGy⟩ := ha
  obtain ⟨G', rfl, y', hy', hGy'⟩ := hb
  refine ⟨G + G', by rw [map_add], y + y', add_mem hy hy', ?_⟩
  rw [map_add, AddMemClass.coe_add, add_sub_add_comm]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hGy hGy')

def reducedConstants (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1) :
    Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) where
  carrier := reducedConstantsSet B N
  mul_mem' := mul_mem_reducedConstantsSet B N
  add_mem' := add_mem_reducedConstantsSet B N
  algebraMap_mem' := algebraMap_mem_reducedConstantsSet B N hι

lemma map_residue_mem_reducedConstants_iff (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
    (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G ∈ reducedConstants B N hι ↔
      ∃ y ∈ constantsSubring B N, ‖(evalFrame U G : P) - y‖ < 1 := by
  constructor
  · rintro ⟨G₁, h₁, y, hy, hG₁⟩
    refine ⟨y, hy, ?_⟩
    have := norm_evalFrame_sub_lt_one_of_map_residue_eq (U := U) (G := G) (G' := G₁) h₁.symm
    calc ‖(evalFrame U G : P) - y‖ = ‖((evalFrame U G : P) - evalFrame U G₁) + ((evalFrame U G₁ : P) - y)‖ := by ring_nf
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt this hG₁
  · rintro ⟨y, hy, h⟩; exact ⟨G, rfl, y, hy, h⟩

lemma mem_reducedConstants_of_mem_residueIdeal (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
    (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hG : G ∈ U.I) : G ∈ reducedConstants B N hι := by
  obtain ⟨G₀, rfl⟩ := map_surjective _ (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G
  rw [map_residue_mem_residueIdeal_iff] at hG
  exact (map_residue_mem_reducedConstants_iff B N hι G₀).2 ⟨0, zero_mem _, by rwa [sub_zero]⟩

lemma mem_reducedConstants_iff_exists_isReduction (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
    (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) : Gb ∈ reducedConstants B N hι ↔
    ∃ G : MvPolynomial (Fin U.M) U.K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
      ∃ y ∈ constantsSubring B N, ‖evalCoeffField U.K' U.x G - y‖ < 1 := by
  constructor
  · rintro ⟨G₀, rfl, y, hy, h⟩
    exact ⟨_, isReduction_map_subtype G₀, y, hy, by rwa [evalCoeffField_map_subtype]⟩
  · rintro ⟨G, hred, y, hy, h⟩
    obtain ⟨G₀, rfl, rfl⟩ := exists_integral_lift_of_isReduction hred
    exact ⟨G₀, rfl, y, hy, by rwa [← evalCoeffField_map_subtype]⟩

end

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end ReducedConstants

section LinearSubstitutionResidue

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma norm_sub_le_max_norm (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_sub_lt_one_trans {x y z : P} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

lemma exists_map_residue_eq (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :
    ∃ G₀ : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G₀ = Gb :=
  map_surjective _ (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) Gb

variable (N : ℕ) (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)

lemma coeffwiseCoeff_linearSubst_mem_reducedConstants (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ reducedConstants B N hι) (n : ℕ) :
    coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb)) ∈ reducedConstants B N hι ∧
      (¬ p ^ N ∣ n → coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb)) ∈ U.I) := by
  have hGb' : Gb ∈ reducedConstantsSet B N := hGb
  obtain ⟨G₀, rfl, y, hy, h⟩ := hGb'
  rw [← map_residue_coeffwiseCoeff_linearSubst]
  set H := coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G₀))
  set yA : U.AA := ⟨y, constantsSubring_le_adjoinRangeClosure B N hy⟩
  have hyA : IsConstantUpTo B N yA := (coe_mem_constantsSubring_iff B).1 hy
  have h1 := norm_coeff_flow_evalFrame_sub_lt_one B G₀ n
  have h2 : ‖PowerSeries.coeff n (B.ψ (evalFrame U G₀)) - PowerSeries.coeff n (B.ψ yA)‖ < 1 :=
    lt_of_le_of_lt (norm_coeff_flow_sub_le B n _ _) h
  have h3 : ‖(evalFrame U H : P) - PowerSeries.coeff n (B.ψ yA)‖ < 1 := by
    rw [← norm_neg, neg_sub] at h1
    exact norm_sub_lt_one_trans h1 h2
  refine ⟨(map_residue_mem_reducedConstants_iff B N hι H).2 ⟨_, (coe_mem_constantsSubring_iff B).2 (isConstantUpTo_hasseDerivative B hyA n), h3⟩, fun hn => ?_⟩
  rw [coeff_flow_eq_zero_of_not_dvd B hyA hn, sub_zero] at h3
  exact (map_residue_mem_residueIdeal_iff H).2 h3

lemma coeffwiseCoeff_linearSubst_mem_residueIdeal (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ U.I) (n : ℕ) :
    coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb)) ∈ U.I := by
  obtain ⟨G₀, rfl⟩ := exists_map_residue_eq Gb
  rw [map_residue_mem_residueIdeal_iff] at hGb
  rw [← map_residue_coeffwiseCoeff_linearSubst, map_residue_mem_residueIdeal_iff]
  have h1 := norm_coeff_flow_evalFrame_sub_lt_one B G₀ n
  have h2 : ‖PowerSeries.coeff n (B.ψ (evalFrame U G₀))‖ < 1 := lt_of_le_of_lt (norm_coeff_flow_le B n _) hGb
  calc _ = ‖PowerSeries.coeff n (B.ψ (evalFrame U G₀)) -
        (PowerSeries.coeff n (B.ψ (evalFrame U G₀)) -
          (evalFrame U (coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G₀))) : P))‖ := by
        rw [sub_sub_cancel]
    _ ≤ max _ _ := norm_sub_le_max_norm _ _
    _ < 1 := max_lt h2 h1

omit hι in
lemma linearSubst_mem_map_residueIdeal (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ U.I) :
    WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb) ∈ U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))) := by
  have := mem_span_of_coeffwiseCoeff_mem (U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) _ (fun n => coeffwiseCoeff_linearSubst_mem_residueIdeal B Gb hGb n)
  exact Submodule.span_le_restrictScalars (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (MvPolynomial (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))) _ this

lemma linearSubst_mem_span_reducedConstants (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ reducedConstants B N hι) :
    WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb) ∈ Submodule.span (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
      (map PowerSeries.C '' ((reducedConstants B N hι : Subalgebra _ _) : Set (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))) :=
  mem_span_of_coeffwiseCoeff_mem (Subalgebra.toSubmodule (reducedConstants B N hι)) _ fun n => (coeffwiseCoeff_linearSubst_mem_reducedConstants B N hι Gb hGb n).1

end

section
variable {κ : Type u} [Field κ] {M : ℕ}

lemma linearSubst_one (G : MvPolynomial (Fin M) κ) : WoundFrames.linearSubst (1 : Matrix (Fin M) (Fin M) κ) G = G := by
  have e : (fun a : Fin M => ∑ l, C ((1 : Matrix (Fin M) (Fin M) κ) a l) * X l) = X := by
    funext a
    simp [Matrix.one_apply]
  rw [WoundFrames.linearSubst, e, aeval_X_left_apply]

lemma coeffwiseCoeff_zero_eq_map_constantCoeff (Q : MvPolynomial (Fin M) (PowerSeries κ)) :
    coeffwiseCoeff 0 Q = map PowerSeries.constantCoeff Q := by
  ext β
  rw [coeff_coeffwiseCoeff, coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeffwiseCoeff_zero_linearSubst_eq_self (g : Matrix (Fin M) (Fin M) (PowerSeries κ)) (hg : g.map (PowerSeries.coeff 0) = 1)
    (G : MvPolynomial (Fin M) κ) : coeffwiseCoeff 0 (WoundFrames.linearSubst g (map PowerSeries.C G)) = G := by
  rw [coeffwiseCoeff_zero_eq_map_constantCoeff, map_linearSubst, map_map]
  have h1 : g.map PowerSeries.constantCoeff = 1 := by
    rw [← hg]
    ext a l
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h2 : (PowerSeries.constantCoeff).comp (PowerSeries.C (R := κ)) = RingHom.id κ :=
    RingHom.ext fun c => by simp
  rw [h1, h2, map_id, linearSubst_one]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end LinearSubstitutionResidue

section TransitionMatrixCoefficients

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {P : Type u} [CommRing P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma coeff_pow_prime_pow_eq_coeff_one_pow (f : PowerSeries P) (N : ℕ) :
    PowerSeries.coeff (p ^ N) (f ^ p ^ N) = (PowerSeries.coeff 1 f) ^ p ^ N := by
  have hq : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
  rw [add_pow_char_pow, mul_pow, map_add, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    ← map_pow PowerSeries.C, PowerSeries.coeff_C, if_neg hq, add_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

variable (N : ℕ) (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
  (F : WeightEchelonBasis U.I (reducedConstants B N hι)) (Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
  (hΘ : ∀ i, WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (F.y i)) -
    ∑ i', C (Θ i i') * map PowerSeries.C (F.y i') ∈ U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))))

include hΘ in
lemma coeffwiseCoeff_linearSubst_basis_sub_transitionMatrix_mem (i : Fin F.m) (n : ℕ) :
    coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (F.y i))) -
      ∑ i', C (PowerSeries.coeff n (Θ i i')) * F.y i' ∈ U.I := by
  have := coeffwiseCoeff_mem_of_mem_map U.I n (hΘ i)
  rwa [map_sub, map_sum, Finset.sum_congr rfl fun i' _ => coeffwiseCoeff_C_mul_map_C n (Θ i i') (F.y i')] at this

include hΘ in
lemma transitionMatrix_coeff_zero : Θ.map (PowerSeries.coeff 0) = 1 := by
  ext i i'
  have h := coeffwiseCoeff_linearSubst_basis_sub_transitionMatrix_mem B N hι F Θ hΘ i 0
  rw [coeffwiseCoeff_zero_linearSubst_eq_self _ (reducedDerivativeMatrix_coeff_zero B)] at h
  have hyi : F.y i = ∑ i'', C (if i = i'' then (1 : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') else 0) * F.y i'' := by
    simp [apply_ite C]
  rw [hyi, ← Finset.sum_sub_distrib] at h
  simp_rw [← sub_mul, ← map_sub] at h
  have := congrFun (eq_zero_of_sum_C_mul_basis_mem F _ h) i'
  rw [Matrix.map_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, sub_eq_zero] at this
  rw [← this]

include hΘ in
lemma prime_pow_dvd_of_coeff_transitionMatrix_ne_zero (i i' : Fin F.m) (n : ℕ) (hn : PowerSeries.coeff n (Θ i i') ≠ 0) : p ^ N ∣ n := by
  by_contra hdvd
  have h1 := (coeffwiseCoeff_linearSubst_mem_reducedConstants B N hι (F.y i) (F.mem i) n).2 hdvd
  have h := coeffwiseCoeff_linearSubst_basis_sub_transitionMatrix_mem B N hι F Θ hΘ i n
  have h2 : ∑ i'', C (PowerSeries.coeff n (Θ i i'')) * F.y i'' ∈ U.I := by
    have := U.I.sub_mem h1 h
    rwa [sub_sub_cancel] at this
  exact hn (congrFun (eq_zero_of_sum_C_mul_basis_mem F _ h2) i')

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end TransitionMatrixCoefficients

section NontrivialTransitionMatrix

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma exists_norm_evalFrame_sub_axisCoordinate_lt_one : ∃ G₀ : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), ‖(evalFrame U G₀ : P) - B.b‖ < 1 := by
  classical
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete U.big.sph
  obtain ⟨F, c, hc, hb⟩ := ResidueActionPolynomial.exists_norm_sub_sum_monomialEval_le U.K' U.AA U.x U.aff B.b B.b.2 (1 / 2) (by norm_num)
  have hc1 : ∀ K, ‖c K‖ ≤ 1 := fun K => (hc K).2.trans B.b_le
  let o : (Fin U.M →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' := fun K => ⟨⟨c K, (hc K).1⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hc1 K)⟩
  refine ⟨∑ K ∈ F, monomial K (o K), ?_⟩
  have e : (evalFrame U (∑ K ∈ F, monomial K (o K)) : P) = ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval U.x K := by
    rw [coe_evalFrame, eval₂_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [eval₂_monomial]; rfl
  rw [e, ← norm_neg, neg_sub]
  exact lt_of_le_of_lt hb (by norm_num)

variable (N : ℕ) (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
  (F : WeightEchelonBasis U.I (reducedConstants B N hι)) (Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
  (hΘ : ∀ i, WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (F.y i)) -
    ∑ i', C (Θ i i') * map PowerSeries.C (F.y i') ∈ U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))))

include hΘ in
lemma transitionMatrix_ne_one : Θ ≠ 1 := by
  intro h1
  set J := U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
  have hy : ∀ i, WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (F.y i)) - map PowerSeries.C (F.y i) ∈ J := by
    intro i
    have := hΘ i
    rw [h1] at this
    simpa [Matrix.one_apply, apply_ite] using this
  have hsC : ∀ t, WoundFrames.linearSubst (reducedDerivativeMatrix B) (C t) = C t := fun t => by simp [WoundFrames.linearSubst, algebraMap_eq]
  let φ1 : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') →+* _ :=
    (Ideal.Quotient.mk J).comp ((WoundFrames.linearSubst (reducedDerivativeMatrix B)).toRingHom.comp (map PowerSeries.C))
  let φ2 : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') →+* _ := (Ideal.Quotient.mk J).comp (map PowerSeries.C)
  have hagree : φ1.comp (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y).toRingHom = φ2.comp (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [φ1, φ2, hsC, algebraMap_eq]
    · simp only [φ1, φ2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        AlgHom.coe_toRingHom]
      exact Ideal.Quotient.eq.2 (hy i)
  have hI1 : ∀ g ∈ U.I, φ1 g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 (linearSubst_mem_map_residueIdeal B g hg)
  have hI2 : ∀ g ∈ U.I, φ2 g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hg)
  have hCb : ∀ G ∈ reducedConstants B N hι, WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C G) - map PowerSeries.C G ∈ J := by
    intro G hG
    obtain ⟨Q, hQ⟩ := F.gen G hG
    have e1 : φ1 G = φ1 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) := by rw [← sub_eq_zero, ← map_sub]; exact hI1 _ hQ
    have e2 : φ2 G = φ2 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) := by rw [← sub_eq_zero, ← map_sub]; exact hI2 _ hQ
    have e3 : φ1 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) = φ2 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) := congrArg (fun f => f Q) hagree
    exact Ideal.Quotient.eq.1 (e1.trans (e3.trans e2.symm))
  obtain ⟨G₀, hG₀⟩ := exists_norm_evalFrame_sub_axisCoordinate_lt_one B
  have hq0 : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hmem : map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (G₀ ^ p ^ N) ∈ reducedConstants B N hι := by
    refine (map_residue_mem_reducedConstants_iff B N hι _).2 ⟨(B.b : P) ^ p ^ N, pow_mem_constantsSubring B N B.b, ?_⟩
    rw [map_pow, SubmonoidClass.coe_pow, ← sub_pow_char_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hG₀ hq0.ne'
  have h2 := coeffwiseCoeff_mem_of_mem_map U.I (p ^ N) (hCb _ hmem)
  rw [map_sub, coeffwiseCoeff_map_C, if_neg hq0.ne', sub_zero, ← map_residue_coeffwiseCoeff_linearSubst, map_residue_mem_residueIdeal_iff] at h2
  have h3 := norm_coeff_flow_evalFrame_sub_lt_one B (G₀ ^ p ^ N) (p ^ N)
  have h4 : PowerSeries.coeff (p ^ N) (B.ψ (evalFrame U (G₀ ^ p ^ N))) =
      (PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N := by
    rw [map_pow, map_pow, coeff_pow_prime_pow_eq_coeff_one_pow]
  have h5 : ‖PowerSeries.coeff 1 (B.ψ (evalFrame U G₀)) - 1‖ < 1 := by
    have hb1 : PowerSeries.coeff 1 (B.ψ B.b) = 1 := by rw [B.b_mov]; simp
    rw [← hb1]; exact lt_of_le_of_lt (norm_coeff_flow_sub_le B 1 _ B.b) hG₀
  have h6 : ‖(PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N - 1‖ < 1 := by
    rw [show (1 : P) = 1 ^ p ^ N from (one_pow _).symm, ← sub_pow_char_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h5 hq0.ne'
  rw [h4] at h3
  have h7 : ‖(PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N‖ < 1 := by
    have e : (PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N =
        ((PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N -
          (evalFrame U (coeffwiseCoeff (p ^ N) (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C (G₀ ^ p ^ N)))) : P)) +
        (evalFrame U (coeffwiseCoeff (p ^ N) (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C (G₀ ^ p ^ N)))) : P) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 h2)
  have h8 : ‖(1 : P)‖ < 1 := by
    have e : (1 : P) = (PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N -
        ((PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N - 1) := by ring
    rw [e]; exact lt_of_le_of_lt (norm_sub_le_max_norm _ _) (max_lt h7 h6)
  rw [norm_one] at h8
  exact lt_irrefl _ h8

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end NontrivialTransitionMatrix

section GenericMatrix

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

lemma charP_normResidueField {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    (K' : Subfield P) : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField K') p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have h : (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') = 0 := by
    apply Subtype.ext; apply Subtype.ext
    simp
  rw [← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K')) p, h, map_zero]

section
variable {κ : Type u} [Field κ] {M m : ℕ}

noncomputable def genericMatrix (M : ℕ) (κ : Type u) [Field κ] : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun a b => X (a, b)

lemma aeval_coeffPairing_genericMatrix (ψ : Matrix (Fin M) (Fin M) (PowerSeries κ)) (l : (Fin M →₀ ℕ) →₀ κ)
    (G : MvPolynomial (Fin M) κ) :
    aeval (R := κ) (fun z : Fin M × Fin M => ψ z.1 z.2)
      (coeffPairing (C (σ := Fin M × Fin M)) l (WoundFrames.linearSubst (genericMatrix M κ) (map (C (σ := Fin M × Fin M)) G))) =
      coeffPairing PowerSeries.C l (WoundFrames.linearSubst ψ (map PowerSeries.C G)) := by
  set f : MvPolynomial (Fin M × Fin M) κ →+* PowerSeries κ :=
    (aeval (R := κ) (fun z : Fin M × Fin M => ψ z.1 z.2)).toRingHom
  have hfC : f.comp (C (σ := Fin M × Fin M)) = PowerSeries.C := RingHom.ext fun c => by
    simp [f, PowerSeries.algebraMap_eq]
  have hXg : (genericMatrix M κ).map f = ψ := by ext a b; simp [f, genericMatrix]
  have hG : map f (WoundFrames.linearSubst (genericMatrix M κ) (map (C (σ := Fin M × Fin M)) G)) = WoundFrames.linearSubst ψ (map PowerSeries.C G) := by
    rw [map_linearSubst, map_map, hfC, hXg]
  show f (coeffPairing C l _) = _
  rw [coeffPairing, coeffPairing, map_finsuppSum, ← hG]
  refine Finsupp.sum_congr fun β _ => ?_
  rw [map_mul, coeff_map, ← hfC, RingHom.comp_apply]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma not_isWound_boundedDegreeRelations (hR : TriangularSubstActsOnEchelonBasis.{u}) (N : ℕ)
    (hN : ∀ (m : ℕ) (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin U.M × Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
      (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))),
      let s : Matrix (Fin m) (Fin m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
        σ.map (aeval fun z => reducedDerivativeMatrix B z.1 z.2)
      WoundFrames.TotalDegreeBounded J → WoundFrames.MemUnitriangularStabilizer (PowerSeries.C : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) J s →
        s.map (PowerSeries.coeff 0) = 1 → s ≠ 1 →
        (∀ a l n, PowerSeries.coeff n (s a l) ≠ 0 → p ^ N ∣ n) → ¬ WoundFrames.IsWound J)
    (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)
    (F : WeightEchelonBasis U.I (reducedConstants B N hι)) : ¬ WoundFrames.IsWound F.boundedDegreeRelations := by
  obtain ⟨l, hl⟩ := hR (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M U.I (reducedConstants B N hι) F (mem_reducedConstants_of_mem_residueIdeal B N hι)
  obtain ⟨hTri, hdiag, hmem, hstab⟩ := hl (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) PowerSeries.C PowerSeries.C (reducedDerivativeMatrix B)
    (fun a b h => (reducedDerivativeMatrix_isLowerUnitriangular B).2 a b h) (fun G hG => linearSubst_mem_map_residueIdeal B G hG)
    (fun i => linearSubst_mem_span_reducedConstants B N hι (F.y i) (F.mem i))
  set Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
    Matrix.of fun i i' => coeffPairing PowerSeries.C (l i') (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (F.y i)))
  let σ : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin U.M × Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
    Matrix.of fun i i' => coeffPairing C (l i') (WoundFrames.linearSubst (genericMatrix U.M (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (map C (F.y i)))
  have hs : σ.map (aeval fun z => reducedDerivativeMatrix B z.1 z.2) = Θ := by
    refine Matrix.ext fun i i' => ?_
    simp only [σ, Θ, Matrix.map_apply, Matrix.of_apply]
    exact aeval_coeffPairing_genericMatrix (reducedDerivativeMatrix B) (l i') (F.y i)
  have h := hN F.m σ F.boundedDegreeRelations
  simp only at h
  rw [hs] at h
  have hUT : WoundFrames.IsLowerUnitriangular Θ := by
    refine ⟨fun i => ?_, fun a b hab => hTri a b hab⟩
    rw [hdiag i]
    exact Finset.prod_eq_one fun a _ => by rw [(reducedDerivativeMatrix_isLowerUnitriangular B).1 a, one_pow]
  exact h ⟨F.N₂, fun Q hQ => hQ.1⟩ ⟨hUT, hstab⟩ (transitionMatrix_coeff_zero B N hι F Θ hmem)
    (transitionMatrix_ne_one B N hι F Θ hmem) (fun a b n hn => prime_pow_dvd_of_coeff_transitionMatrix_ne_zero B N hι F Θ hmem a b n hn)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end GenericMatrix

section ConstantResidueOnNullArcs

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_mul_le {f g : PowerSeries P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ a) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ b) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ a * b := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

lemma norm_coeff_pow_le {f : PowerSeries P} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ a)
    (e : ℕ) (n : ℕ) : ‖PowerSeries.coeff n (f ^ e)‖ ≤ a ^ e := by
  induction e generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le (pow_nonneg ha e) ha ih hf n

variable {p : ℕ} [Fact p.Prime] [CharP P p]

lemma norm_coeff_pow_prime_pow_le (f : PowerSeries P) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ m, 0 < m → ‖PowerSeries.coeff m f‖ ≤ r) (N m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (f ^ p ^ N)‖ ≤ r ^ p ^ N := by
  rw [PowerSeries.eq_X_mul_shift_add_const f, add_pow_char_pow, mul_pow, map_add,
    PowerSeries.coeff_X_pow_mul', ← map_pow PowerSeries.C, PowerSeries.coeff_C, if_neg hm.ne',
    add_zero]
  split_ifs
  · exact norm_coeff_pow_le hr (fun n => by rw [PowerSeries.coeff_mk]; exact hf _ n.succ_pos) _ _
  · rw [norm_zero]
    exact pow_nonneg hr _

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma hasConstantResidueOnNullArcs_constantsSubring (N : ℕ) (ι : U.K' →+* P) (hιm : ∀ g, ι g ∈ constantsSubring B N) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
    (hc1 : c₀ < 1)
    (hnear : ∀ g : U.K', ‖ι g - g‖ ≤ c₀ * ‖(g : P)‖) :
    HasConstantResidueOnNullArcs η (ι.fieldRange : Set P) (constantsSubring B N) := by
  intro φ hφ ⟨c₁, hc₁, h₁⟩ hη
  have hq0 : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  set r := max (max c₁ c₀) 0
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt (max_lt hc₁ hc1) one_pos
  refine B.nn N (constantsSubring B N) (constantsSubring_le_adjoinRangeClosure B N) (map_mem_constantsSubring B N) (pow_mem_constantsSubring B N) φ hφ
    ⟨r ^ p ^ N, pow_lt_one₀ hr0 hr1 hq0, fun y hy m hm => ?_⟩ hη
  obtain ⟨c, hc, hyc⟩ := hy
  set g : U.K' := ⟨c, hc⟩
  have hιA : ι g ∈ U.AA := constantsSubring_le_adjoinRangeClosure B N (hιm g)
  set w : U.AA := ⟨ι g, hιA⟩ - ofSubfield g
  have hw : ‖(w : P)‖ ≤ c₀ * ‖c‖ := hnear g
  have hιn : ‖ι g‖ ≤ ‖c‖ := by
    calc ‖ι g‖ = ‖(ι g - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖c‖ := max_le (hw.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)) le_rfl
  set yι : constantsSubring B N := ⟨ι g, hιm g⟩
  set yw : constantsSubring B N := ⟨(w : P) ^ p ^ N, pow_mem_constantsSubring B N w⟩
  have hy' : y = yι ^ p ^ N - yw := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, yι, yw, w,
      AddSubgroupClass.coe_sub]
    rw [← sub_pow_char_pow, hyc]
    simp [ofSubfield, g]
  have hφy : φ y = φ yι ^ p ^ N - φ yw := by rw [hy', map_sub, map_pow]
  have b1 : ‖PowerSeries.coeff m (φ yι ^ p ^ N)‖ ≤ (r * ‖c‖) ^ p ^ N := by
    refine norm_coeff_pow_prime_pow_le (φ yι) (mul_nonneg hr0 (norm_nonneg _)) (fun m' hm' => ?_) N m hm
    calc ‖PowerSeries.coeff m' (φ yι)‖ ≤ c₁ * ‖ι g‖ := h₁ yι ⟨g, rfl⟩ m' hm'
      _ ≤ r * ‖c‖ := by
        rcases le_or_gt c₁ 0 with h | h
        · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans
            (mul_nonneg hr0 (norm_nonneg _))
        · exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hιn (norm_nonneg _) hr0
  have b2 : ‖PowerSeries.coeff m (φ yw)‖ ≤ (r * ‖c‖) ^ p ^ N := by
    refine ((hφ yw).1.1 m).2.trans ?_
    show ‖(w : P) ^ p ^ N‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))) _
  have hyn : ‖(y : P)‖ = ‖c‖ ^ p ^ N := by rw [hyc, norm_pow]
  rw [hyn, hφy, map_sub, ← mul_pow]
  exact (norm_sub_le_max_norm _ _).trans (max_le b1 b2)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end ConstantResidueOnNullArcs

section CurveOfFormalFlow

universe u
namespace Desingularization.LogResolution.AnalyticFrames

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ReducedConstants

theorem existsCurveOfFormalFlow_of_stabilizesDerivationKernel {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBS : StabilizesDerivationKernel k p) (hR : TriangularSubstActsOnEchelonBasis.{u}) (hU : NotWoundOfFormalOneParameterGroup.{u} p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) :
    ExistsCurveOfFormalFlow k p := by
  intro K P _ _ _ _ _ _ v η j U hv ⟨B⟩
  have := charP_normResidueField (p := p) U.K'
  obtain ⟨N, hN⟩ := hU (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M (reducedDerivativeMatrix B) (reducedDerivativeMatrix_isLowerUnitriangular B) (reducedDerivativeMatrix_coeff_zero B) (reducedDerivativeMatrix_coeff_mul_coeff B)
  obtain ⟨ιm, hιm, c₀, hc0, hc1, hnear⟩ := exists_ringHom_mem_constantsSubring_norm_sub_le B hUU hT N
  have hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1 := fun o => by
    refine ⟨ιm o, hιm o, ?_⟩
    rw [← norm_neg, neg_sub]
    exact lt_of_le_of_lt (hnear o) (lt_of_le_of_lt
      (mul_le_of_le_one_right hc0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 o.2)) hc1)
  have hq0 : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  have hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ constantsSubring B N ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (U.x a) = 0 := by
    intro a
    refine ⟨Polynomial.X ^ p ^ N - Polynomial.C (U.x a ^ p ^ N), Polynomial.monic_X_pow_sub_C _ hq0,
      fun i => ?_, by simp⟩
    have hx : U.x a ^ p ^ N ∈ constantsSubring B N := pow_mem_constantsSubring B N (frameAffinoid U a)
    have hx1 : ‖U.x a ^ p ^ N‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_frame_le_one a)
    have ha : (if i = p ^ N then (1 : P) else 0) ∈ constantsSubring B N ∧
        ‖(if i = p ^ N then (1 : P) else 0)‖ ≤ 1 := by
      split_ifs
      · exact ⟨one_mem _, by rw [norm_one]⟩
      · exact ⟨zero_mem _, by rw [norm_zero]; exact zero_le_one⟩
    have hb : (if i = 0 then U.x a ^ p ^ N else 0) ∈ constantsSubring B N ∧
        ‖(if i = 0 then U.x a ^ p ^ N else 0)‖ ≤ 1 := by
      split_ifs
      · exact ⟨hx, hx1⟩
      · exact ⟨zero_mem _, by rw [norm_zero]; exact zero_le_one⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    exact ⟨sub_mem ha.1 hb.1, (norm_sub_le_max_norm _ _).trans (max_le ha.2 hb.2)⟩
  have hact : U.ActsWith fun _ H => U.StabilizesSubringUnitBall (constantsSubring B N) H := by
    intro h hh
    obtain ⟨H, σ, hact, hfix⟩ := B.act h hh
    exact ⟨H, σ, hact, hBS K P v η j U hv B N (constantsSubring B N) h H σ (coe_constantsSubring B N) hh hact hfix⟩
  let G0 : CurveSubring U := CurveSubring.mk (constantsSubring B N) (constantsSubring_le_adjoinRangeClosure B N) (isClosed_constantsSubring B N) (map_mem_constantsSubring B N) ιm hιm
    ⟨c₀, hc1, hnear⟩ hint (reducedConstants B N hι) (mem_reducedConstants_iff_exists_isReduction B N hι)
  exact ⟨CurveData.mk G0 (hasConstantResidueOnNullArcs_constantsSubring B N ιm hιm hc0 hc1 hnear)
    ⟨0, fun F _ => not_isWound_boundedDegreeRelations B hR N (hN N le_rfl) hι F⟩ hact⟩

end Desingularization.LogResolution.AnalyticFrames

end CurveOfFormalFlow
