module

public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesEvaluation
public import Mathlib.Algebra.AlgebraicCard

@[expose] public section

section IntegralCoefficientSeriesReduction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def HasIntegralCoeffs (f : MvPowerSeries (Fin m) P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma exists_mvPolynomial_coeff_eq_residue {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P), ∀ I, q.coeff I = residue (coeff I f) := by
  classical
  refine ⟨∑ I ∈ (hf 1 one_pos).toFinset, MvPolynomial.monomial I (residue (coeff I f)), fun I => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · refine (residue_eq_zero_of_norm_lt_one (not_le.1 fun h' => h ?_)).symm
    exact (Set.Finite.mem_toFinset _).2 h'

noncomputable def reduction (f : MvPowerSeries (Fin m) P) : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  by classical exact if h : Desingularization.NonarchimedeanAnalysis.IsRestricted f then (exists_mvPolynomial_coeff_eq_residue h).choose else 0

lemma coeff_reduction {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (I : Fin m →₀ ℕ) :
    (reduction f).coeff I = residue (coeff I f) := by
  rw [reduction, dif_pos hf]; exact (exists_mvPolynomial_coeff_eq_residue hf).choose_spec I

lemma hasIntegralCoeffs_smul {c : P} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : HasIntegralCoeffs f) : HasIntegralCoeffs (c • f) := fun I => by
  rw [map_smul, smul_eq_mul, norm_mul]; nlinarith [norm_nonneg c, norm_nonneg (coeff I f), hf I]

lemma hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (h : ∀ i ∈ s, HasIntegralCoeffs (f i)) :
    HasIntegralCoeffs (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi I

lemma hasIntegralCoeffs_iff_supNorm_le_one {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : HasIntegralCoeffs f ↔ Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 :=
  ⟨fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h, fun h I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h⟩

lemma reduction_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hf1 : HasIntegralCoeffs f)
    (hg1 : HasIntegralCoeffs g) : reduction (f + g) = reduction f + reduction g := by
  ext I
  rw [MvPolynomial.coeff_add, coeff_reduction (isRestricted_add hf hg), coeff_reduction hf, coeff_reduction hg, map_add,
    residue_add (hf1 I) (hg1 I)]

lemma reduction_smul {c : P} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hf1 : HasIntegralCoeffs f) :
    reduction (c • f) = MvPolynomial.C (residue c) * reduction f := by
  ext I
  rw [MvPolynomial.coeff_C_mul, coeff_reduction (isRestricted_smul c hf), coeff_reduction hf, map_smul, smul_eq_mul,
    residue_mul hc (hf1 I)]

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) (h1 : ∀ i ∈ s, HasIntegralCoeffs (f i)) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext I; rw [Finset.sum_empty, coeff_reduction isRestricted_zero]; simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add (h a (Finset.mem_insert_self _ _))
      (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)) (h1 a (Finset.mem_insert_self _ _))
      (hasIntegralCoeffs_sum s f fun i hi => h1 i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))]

lemma reduction_mul {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hf1 : HasIntegralCoeffs f)
    (hg1 : HasIntegralCoeffs g) (hfg : Desingularization.NonarchimedeanAnalysis.IsRestricted (f * g)) : reduction (f * g) = reduction f * reduction g := by
  classical
  ext I
  have hq : ∀ q : (Fin m →₀ ℕ) × (Fin m →₀ ℕ), ‖coeff q.1 f * coeff q.2 g‖ ≤ 1 := fun q => by
    rw [norm_mul]
    nlinarith [norm_nonneg (coeff q.1 f), norm_nonneg (coeff q.2 g), hf1 q.1, hg1 q.2]
  rw [coeff_reduction hfg, MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul, residue_sum _ _ fun q _ => hq q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [residue_mul (hf1 q.1) (hg1 q.2), coeff_reduction hf, coeff_reduction hg]

lemma reduction_X (l : Fin m) : reduction (X l : MvPowerSeries (Fin m) P) = MvPolynomial.X l := by
  classical
  have hr : Desingularization.NonarchimedeanAnalysis.IsRestricted (X l : MvPowerSeries (Fin m) P) := by
    have := isRestricted_coe_mvPolynomial (P := P) (MvPolynomial.X l); simpa using this
  ext I
  rw [coeff_reduction hr, MvPolynomial.coeff_X', coeff_X]
  by_cases h : I = Finsupp.single l 1
  · subst h; simp [residue_one]
  · rw [if_neg h, if_neg (Ne.symm h), residue_zero]

lemma reduction_C (c : P) : reduction (C c : MvPowerSeries (Fin m) P) = MvPolynomial.C (residue c) := by
  classical
  have hr : Desingularization.NonarchimedeanAnalysis.IsRestricted (C c : MvPowerSeries (Fin m) P) := by
    have := isRestricted_coe_mvPolynomial (P := P) (MvPolynomial.C (σ := Fin m) c); simpa using this
  ext I
  rw [coeff_reduction hr, MvPolynomial.coeff_C, coeff_C]
  by_cases h : I = 0
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), residue_zero]

lemma reduction_eq_zero_iff {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hf1 : HasIntegralCoeffs f) :
    reduction f = 0 ↔ ∀ I, ‖coeff I f‖ < 1 := by
  constructor
  · intro h I
    have := coeff_reduction hf I
    rw [h, MvPolynomial.coeff_zero, eq_comm, residue_eq_zero_iff (hf1 I)] at this
    exact this
  · intro h; ext I; rw [coeff_reduction hf, MvPolynomial.coeff_zero]; exact residue_eq_zero_of_norm_lt_one (h I)

lemma residue_monomialEval {a : Fin m → P} (ha : ∀ l, ‖a l‖ ≤ 1) (I : Fin m →₀ ℕ) :
    residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) = ∏ l, residue (a l) ^ I l := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    residue_prod _ _ fun l _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha l)]
  exact Finset.prod_congr rfl fun l _ => residue_pow (ha l) _

lemma exists_lt_one_forall_norm_coeff_le {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ I, ‖coeff I f‖ < 1 → ‖coeff I f‖ ≤ ρ := by
  classical
  set T := ((hf (1 / 2) (by norm_num)).toFinset).filter fun I => ‖coeff I f‖ < 1
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨1 / 2, by norm_num, by norm_num, fun I hI => ?_⟩
    by_contra h
    have : I ∈ T := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (not_le.1 h).le, hI⟩
    rw [hT] at this; exact absurd this (Finset.notMem_empty _)
  · obtain ⟨J, hJ, hmax⟩ := T.exists_max_image (fun I => ‖coeff I f‖) hT
    refine ⟨max (1 / 2) ‖coeff J f‖, le_max_of_le_left (by norm_num),
      max_lt (by norm_num) (Finset.mem_filter.1 hJ).2, fun I hI => ?_⟩
    by_cases h : 1 / 2 ≤ ‖coeff I f‖
    · exact (hmax I (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h, hI⟩)).trans (le_max_right _ _)
    · exact (not_le.1 h).le.trans (le_max_left _ _)

variable [CompleteSpace P]

theorem residue_evalTsum {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hf1 : HasIntegralCoeffs f) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : residue (Desingularization.NonarchimedeanAnalysis.evalTsum a f) = MvPolynomial.eval (fun l => residue (a l)) (reduction f) := by
  classical
  set S := (hf 1 one_pos).toFinset with hS
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_forall_norm_coeff_le hf
  set t : (Fin m →₀ ℕ) → P := fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I with ht
  have hmono : ∀ I, ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ 1 := fun I => by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I; rwa [one_pow] at this
  have htle : ∀ I, ‖t I‖ ≤ 1 := fun I => by
    simp only [t, norm_mul]; nlinarith [norm_nonneg (coeff I f), norm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I), hf1 I, hmono I]
  set u : (Fin m →₀ ℕ) → P := fun I => if I ∈ S then t I else 0 with hu
  set w : (Fin m →₀ ℕ) → P := fun I => if I ∈ S then 0 else t I with hw
  have htuw : t = u + w := by ext I; simp only [u, w, Pi.add_apply]; split_ifs <;> simp
  have hsu : Summable u := summable_of_ne_finset_zero (s := S) fun I hI => by simp [u, hI]
  have hst : Summable t := summable_coeff_mul_monomialEval hf ha
  have hsw : Summable w := by
    have : w = t - u := by rw [htuw]; ext I; simp
    rw [this]; exact hst.sub hsu
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum a f = ∑ I ∈ S, t I + ∑' I, w I := by
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum a f = ∑' I, (u I + w I) := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]; exact tsum_congr fun I => by simp only [u, w, t]; split_ifs <;> simp
    rw [e1, hsu.tsum_add hsw, tsum_eq_sum (s := S) (fun I hI => by simp [u, hI])]
    congr 1; exact Finset.sum_congr rfl fun I hI => by simp [u, hI]
  have hwle : ‖∑' I, w I‖ ≤ ρ := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hρ0 fun I => ?_
    simp only [w]
    split_ifs with hI
    · rw [norm_zero]; exact hρ0
    · have hlt : ‖coeff I f‖ < 1 := by
        by_contra h; exact hI (by simp [S, not_lt.1 h])
      simp only [t, norm_mul]
      nlinarith [hρ I hlt, norm_nonneg (coeff I f), norm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I), hmono I]
  have hsumle : ‖∑ I ∈ S, t I‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => htle I
  have hevle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm ha f (hasBoundedCoeffs_of_isRestricted hf)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf1)
  have h1 : residue (Desingularization.NonarchimedeanAnalysis.evalTsum a f) = residue (∑ I ∈ S, t I) := by
    rw [residue_eq_residue_iff hevle hsumle, hev, add_sub_cancel_left]; exact hwle.trans_lt hρ1
  have hterm : ∀ I, residue (t I) = (reduction f).coeff I * ∏ l, residue (a l) ^ I l := fun I => by
    simp only [t]; rw [residue_mul (hf1 I) (hmono I), coeff_reduction hf, residue_monomialEval ha]
  rw [h1, residue_sum _ _ fun I _ => htle I, MvPolynomial.eval_eq', Finset.sum_congr rfl fun I _ => hterm I]
  symm
  apply Finset.sum_subset
  · intro I hI
    rw [MvPolynomial.mem_support_iff, coeff_reduction hf, Ne, residue_eq_zero_iff (hf1 I), not_lt] at hI
    simpa [S] using hI
  · intro I _ hI
    rw [MvPolynomial.notMem_support_iff] at hI
    rw [hI, zero_mul]

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end IntegralCoefficientSeriesReduction

open Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {κ : Type u} [Field κ]

def IsGeneric (F : Subfield κ) {m : ℕ} (u : Fin m → κ) : Prop :=
  ∀ q : MvPolynomial (Fin m) κ, (∀ I, q.coeff I ∈ F) → MvPolynomial.eval u q = 0 → q = 0

lemma IsGeneric.eq_of_eval_eq {F : Subfield κ} {m : ℕ} {u : Fin m → κ} (hu : IsGeneric F u) {q₁ q₂ : MvPolynomial (Fin m) κ}
    (h₁ : ∀ I, q₁.coeff I ∈ F) (h₂ : ∀ I, q₂.coeff I ∈ F)
    (h : MvPolynomial.eval u q₁ = MvPolynomial.eval u q₂) : q₁ = q₂ := by
  rw [← sub_eq_zero]
  exact hu _ (fun I => by rw [MvPolynomial.coeff_sub]; exact F.sub_mem (h₁ I) (h₂ I))
    (by rw [map_sub, h, sub_self])

lemma isGeneric_of_algebraicIndependent (F : Subfield κ) {m : ℕ} (u : Fin m → κ) (h : AlgebraicIndependent F u) : IsGeneric F u := by
  intro q hq h0
  have hmem : q ∈ Set.range (MvPolynomial.map F.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hq I⟩, rfl⟩
  obtain ⟨q', rfl⟩ := hmem
  have hz : MvPolynomial.aeval u q' = 0 := by
    rw [MvPolynomial.aeval_def]
    rw [MvPolynomial.eval_map] at h0
    exact h0
  have hq' : q' = 0 := h (by rw [hz, map_zero])
  rw [hq', map_zero]

lemma mk_adjoin_range_le (F : Subfield κ) {m : ℕ} (u : Fin m → κ) :
    #(Algebra.adjoin F (Set.range u)) ≤ max #F ℵ₀ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have h1 : #((MvPolynomial.aeval (R := F) u).range) ≤ #(MvPolynomial (Fin m) F) :=
    Cardinal.mk_le_of_surjective (f := (MvPolynomial.aeval (R := F) u).rangeRestrict)
      (AlgHom.rangeRestrict_surjective _)
  refine h1.trans ((MvPolynomial.cardinalMk_le_max_lift).trans ?_)
  rw [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
  exact max_le (max_le (le_max_left _ _) ((Cardinal.nat_lt_aleph0 m).le.trans (le_max_right _ _)))
    (le_max_right _ _)

lemma exists_transcendental_adjoin (F : Subfield κ) {m : ℕ} (u : Fin m → κ) (hF : max #F ℵ₀ < #κ) :
    ∃ x : κ, Transcendental (Algebra.adjoin F (Set.range u)) x := by
  set R := Algebra.adjoin F (Set.range u)
  have hcard : #{ x : κ // IsAlgebraic R x } < #κ := by
    refine (Algebraic.cardinalMk_le_max R κ).trans_lt
      (lt_of_le_of_lt (max_le ?_ (le_max_right _ _)) hF)
    exact mk_adjoin_range_le F u
  by_contra h
  push Not at h
  have heq : #{ x : κ // IsAlgebraic R x } = #κ := by
    refine Cardinal.mk_congr ⟨fun x => x.1, fun x => ⟨x, ?_⟩, fun x => rfl, fun x => rfl⟩
    have hx := h x
    rwa [Transcendental, not_not] at hx
  exact absurd heq hcard.ne

lemma exists_algebraicIndependent (F : Subfield κ) (hF : max #F ℵ₀ < #κ) :
    ∀ m : ℕ, ∃ u : Fin m → κ, AlgebraicIndependent F u := by
  intro m
  induction m with
  | zero => exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨x, hx⟩ := exists_transcendental_adjoin F u hF
    have h1 : AlgebraicIndependent F (fun o : Option (Fin m) => o.elim x u) :=
      (hu.option_iff_transcendental x).2 hx
    refine ⟨(fun o : Option (Fin m) => o.elim x u) ∘ (finSuccEquiv m), ?_⟩
    exact (algebraicIndependent_equiv (finSuccEquiv m)).2 h1

lemma exists_isGeneric (F : Subfield κ) (hF : max #F ℵ₀ < #κ) (m : ℕ) : ∃ u : Fin m → κ, IsGeneric F u := by
  obtain ⟨u, hu⟩ := exists_algebraicIndependent F hF m
  exact ⟨u, isGeneric_of_algebraicIndependent F u hu⟩

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
