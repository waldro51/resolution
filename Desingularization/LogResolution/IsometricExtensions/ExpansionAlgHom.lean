module

public import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section GaussAlgHom

section IntegralVanishingSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  obtain hfin := hf 1 one_pos
  refine ⟨1 + ∑ J ∈ hfin.toFinset, ‖coeff J f‖, fun I => ?_⟩
  by_cases hI : I ∈ hfin.toFinset
  · have := Finset.single_le_sum (f := fun J => ‖coeff J f‖) (fun _ _ => norm_nonneg _) hI
    linarith
  · have h1 : ‖coeff I f‖ < 1 := by
      by_contra h; exact hI (hfin.mem_toFinset.2 (not_lt.1 h))
    have := Finset.sum_nonneg (s := hfin.toFinset) (fun J _ => norm_nonneg (coeff J f))
    linarith

lemma isRestricted_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := fun ε hε => by
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  exact absurd ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)) (not_lt.2 hI)

lemma isRestricted_neg {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := fun ε hε => by
  simpa using hf ε hε

lemma isRestricted_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f - g) := by rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_C (a : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (C a : MvPowerSeries (Fin m) P) := fun ε hε => by
  classical
  refine (Set.finite_singleton (0 : Fin m →₀ ℕ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI; linarith

lemma isRestricted_coe (G : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (G : MvPowerSeries (Fin m) P) := fun ε hε => by
  refine G.support.finite_toSet.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h; rw [h, norm_zero] at hI; linarith

lemma exists_le_norm_of_le_norm_sum {ι : Type*} (s : Finset ι) (t : ι → P) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ ‖∑ i ∈ s, t i‖) : ∃ i ∈ s, ε ≤ ‖t i‖ := by
  by_contra hc
  push Not at hc
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp at h; linarith
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs t
  exact absurd (hle.trans_lt (hc i hi)) (not_lt.2 h)

lemma isRestricted_mul {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f * g) := fun ε hε => by
  classical
  have bf := hasBoundedCoeffs_of_isRestricted hf
  have bg := hasBoundedCoeffs_of_isRestricted hg
  set A := Desingularization.NonarchimedeanAnalysis.supNorm f
  set B := Desingularization.NonarchimedeanAnalysis.supNorm g
  have hA : 0 ≤ A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hB : 0 ≤ B := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g
  refine ((hf (ε / (B + 1)) (by positivity)).image2 (· + ·) (hg (ε / (A + 1)) (by positivity))).subset
    fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_mul] at hI
  obtain ⟨⟨a, b⟩, hab, hle⟩ := exists_le_norm_of_le_norm_sum _ _ hε hI
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [norm_mul] at hle
  have h1 : ‖coeff a f‖ ≤ A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm bf a
  have h2 : ‖coeff b g‖ ≤ B := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm bg b
  refine ⟨a, ?_, b, ?_, hab⟩
  · show ε / (B + 1) ≤ ‖coeff a f‖
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff a f), norm_nonneg (coeff b g)]
  · show ε / (A + 1) ≤ ‖coeff b g‖
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff a f), norm_nonneg (coeff b g)]

structure IsIntegralVanishingAtZero (hv : Fin m → MvPowerSeries (Fin m) P) : Prop where
  int : ∀ l, CoeffNormLeOne (hv l)
  zero : ∀ l, constantCoeff (hv l) = 0

section
variable {hv : Fin m → MvPowerSeries (Fin m) P}

lemma IsIntegralVanishingAtZero.hasSubst (h : IsIntegralVanishingAtZero hv) : HasSubst hv := hasSubst_of_constantCoeff_zero h.zero

lemma IsIntegralVanishingAtZero.isAdmissibleSubst (h : IsIntegralVanishingAtZero hv) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 hv := fun l => ⟨fun I => h.int l I, by rw [h.zero l, norm_zero]⟩

lemma IsIntegralVanishingAtZero.subst_eq_comp (h : IsIntegralVanishingAtZero hv) (f : MvPowerSeries (Fin m) P) : subst hv f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp hv f :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h.zero f).symm

lemma IsIntegralVanishingAtZero.hasBoundedCoeffs_subst (h : IsIntegralVanishingAtZero hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst hv f) := by
  rw [h.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp h.isAdmissibleSubst le_rfl zero_le_one hf

lemma IsIntegralVanishingAtZero.supNorm_subst_le (h : IsIntegralVanishingAtZero hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst hv f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [h.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le h.isAdmissibleSubst le_rfl zero_le_one hf

lemma norm_coeff_le_supNorm_subst (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) (G : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst hv (G : MvPowerSeries (Fin m) P)) := by
  obtain ⟨J, hJ⟩ := hc.2 G I
  have hb := h.hasBoundedCoeffs_subst (hasBoundedCoeffs_of_isRestricted (isRestricted_coe G))
  rw [subst_coe] at hb ⊢
  exact hJ.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J)

noncomputable def truncFinset (T : Finset (Fin m →₀ ℕ)) (f : MvPowerSeries (Fin m) P) :
    MvPolynomial (Fin m) P :=
  ∑ J ∈ T, MvPolynomial.monomial J (coeff J f)

lemma coeff_truncFinset (T : Finset (Fin m →₀ ℕ)) (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    (truncFinset T f).coeff I = if I ∈ T then coeff I f else 0 := by
  classical
  simp only [truncFinset, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma norm_coeff_le_supNorm_subst_of_isRestricted (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (I : Fin m →₀ ℕ) : ‖coeff I f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst hv f) := by
  classical
  set ε := ‖coeff I f‖ with hε
  rcases (norm_nonneg (coeff I f)).eq_or_lt with h0 | hpos
  · rw [hε, ← h0]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hfin := hf (ε / 2) (by positivity)
  set T := hfin.toFinset
  have hIT : I ∈ T := hfin.mem_toFinset.2 (by show ε / 2 ≤ ‖coeff I f‖; linarith)
  set G := truncFinset T f
  have hGI : G.coeff I = coeff I f := by rw [coeff_truncFinset, if_pos hIT]
  have hrest : ∀ J, ‖coeff J (f - (G : MvPowerSeries (Fin m) P))‖ ≤ ε / 2 := by
    intro J
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncFinset]
    split_ifs with hJ
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_zero]
      have : ¬ (ε / 2 ≤ ‖coeff J f‖) := fun h' => hJ (hfin.mem_toFinset.2 h')
      linarith [not_le.1 this]
  have bR : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f - (G : MvPowerSeries (Fin m) P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le hrest
  have h1 : ε ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst hv (G : MvPowerSeries (Fin m) P)) := by
    have := norm_coeff_le_supNorm_subst h hc G I; rwa [hGI] at this
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (subst hv (f - (G : MvPowerSeries (Fin m) P))) ≤ ε / 2 :=
    (h.supNorm_subst_le bR).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) hrest)
  have h3 : subst hv (G : MvPowerSeries (Fin m) P) = subst hv f - subst hv (f - (G : MvPowerSeries (Fin m) P)) := by
    rw [subst_sub h.hasSubst]; ring
  have h4 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (h.hasBoundedCoeffs_subst (hasBoundedCoeffs_of_isRestricted hf)) (h.hasBoundedCoeffs_subst bR)
  rw [← h3] at h4
  by_contra hlt
  rcases le_max_iff.1 (h1.trans h4) with h5 | h5 <;> linarith

lemma supNorm_subst (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst hv f) = Desingularization.NonarchimedeanAnalysis.supNorm f :=
  le_antisymm (h.supNorm_subst_le (hasBoundedCoeffs_of_isRestricted hf)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_coeff_le_supNorm_subst_of_isRestricted h hc hf))

lemma eq_of_subst_eq (h : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv) {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (e : subst hv f = subst hv g) : f = g := by
  have hr := isRestricted_sub hf hg
  have : Desingularization.NonarchimedeanAnalysis.supNorm (f - g) = 0 := by
    rw [← supNorm_subst h hc hr, subst_sub h.hasSubst, e, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_of_isRestricted hr) this)

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

end IntegralVanishingSubstitution

section RestrictedSubstitutionApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter Topology

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_isRestricted_subst_eq_of_approx [CompleteSpace P] {hv : Fin m → MvPowerSeries (Fin m) P} (h : IsIntegralVanishingAtZero hv)
    (hc : ReductionsAlgIndependent hv) {x : MvPowerSeries (Fin m) P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, Desingularization.NonarchimedeanAnalysis.supNorm (x - MvPolynomial.aeval hv G) < ε) :
    ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = x := by
  classical
  choose G hG using fun n : ℕ => ha (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have bA : ∀ n, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval hv (G n)) := fun n => by
    rw [← subst_coe]; exact h.hasBoundedCoeffs_subst (hasBoundedCoeffs_of_isRestricted (isRestricted_coe _))
  have hcd : ∀ n k I, n ≤ k → ‖(G k).coeff I - (G n).coeff I‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n k I hnk
    have e1 := norm_coeff_le_supNorm_subst h hc (G k - G n) I
    rw [MvPolynomial.coeff_sub] at e1
    refine e1.trans ?_
    rw [subst_coe, map_sub]
    have : MvPolynomial.aeval hv (G k) - MvPolynomial.aeval hv (G n) =
        (x - MvPolynomial.aeval hv (G n)) - (x - MvPolynomial.aeval hv (G k)) := by ring
    rw [this]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA n)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA k))).trans
      (max_le (hG n).le ((hG k).le.trans (Nat.one_div_le_one_div hnk)))
  have hcs : ∀ I, CauchySeq fun n => (G n).coeff I := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (hcd N n I hn).trans_lt hN⟩
  choose c hc' using fun I => cauchySeq_tendsto_of_complete (hcs I)
  let f : MvPowerSeries (Fin m) P := fun I => c I
  have hfc : ∀ I, coeff I f = c I := fun I => rfl
  have hfn : ∀ n I, ‖c I - (G n).coeff I‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n I
    have ht : Tendsto (fun k => ‖(G k).coeff I - (G n).coeff I‖) atTop (𝓝 ‖c I - (G n).coeff I‖) :=
      ((hc' I).sub_const _).norm
    exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, fun k hk => hcd n k I hk⟩)
  have hfr : Desingularization.NonarchimedeanAnalysis.IsRestricted f := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine (G N).support.finite_toSet.subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, hfc] at hI
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    have := hfn N I
    rw [h0, sub_zero] at this
    linarith
  refine ⟨f, hfr, ?_⟩
  ext J
  have key : ∀ n : ℕ, ‖coeff J (subst hv f - x)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hd : ∀ I, ‖coeff I (f - (G n : MvPowerSeries (Fin m) P))‖ ≤ 1 / ((n : ℝ) + 1) := fun I => by
      rw [map_sub, MvPolynomial.coeff_coe, hfc]; exact hfn n I
    have bd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f - (G n : MvPowerSeries (Fin m) P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le hd
    have e : subst hv f - x = subst hv (f - (G n : MvPowerSeries (Fin m) P)) -
        (x - MvPolynomial.aeval hv (G n)) := by
      rw [subst_sub h.hasSubst, subst_coe]; ring
    rw [e]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (h.hasBoundedCoeffs_subst bd) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA n))) J).trans ?_
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (h.hasBoundedCoeffs_subst bd) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA n))).trans (max_le ?_ (hG n).le)
    exact (h.supNorm_subst_le bd).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) hd)
  have h0 : coeff J (subst hv f - x) = 0 := by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
    linarith [key N]
  rwa [map_sub, sub_eq_zero] at h0

section
variable {τ : Fin m → MvPowerSeries (Fin m) P}

lemma constantCoeff_subst_of_constantCoeff_eq_zero (h0 : ∀ l, constantCoeff (τ l) = 0) (f : MvPowerSeries (Fin m) P) :
    constantCoeff (subst τ f) = constantCoeff f := by
  classical
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, ← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    tsum_eq_single 0 (fun I hI => ?_)]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_pos rfl, mul_one, coeff_zero_eq_constantCoeff_apply]
  · have hd : (0 : Fin m →₀ ℕ).degree < I.degree := by
      rw [map_zero]; exact Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I 0 hd, mul_zero]

lemma exists_eq_single_of_degree_eq_one {I : Fin m →₀ ℕ} (hI : I.degree = 1) : ∃ c, I = Finsupp.single c 1 := by
  classical
  have hne : I ≠ 0 := by rintro rfl; simp at hI
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
  have h1 : I c ≤ 1 := hI ▸ Finsupp.le_degree c I
  have h2 : I c = 1 := by have := Finsupp.mem_support_iff.1 hc; omega
  refine ⟨c, ?_⟩
  have hle : Finsupp.single c 1 ≤ I := by
    rw [Finsupp.single_le_iff]; omega
  have hdeg : (I - Finsupp.single c 1).degree = 0 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, hI, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at hdeg
  exact le_antisymm hdeg hle

lemma monomialSubst_single_one (c : Fin m) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single c 1) = τ c := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma coeff_single_one_subst (h0 : ∀ l, constantCoeff (τ l) = 0) (f : MvPowerSeries (Fin m) P)
    (b : Fin m) : coeff (Finsupp.single b 1) (subst τ f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (τ c) := by
  classical
  have hinj : Function.Injective fun c : Fin m => Finsupp.single c (1 : ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, tsum_eq_sum (s := Finset.univ.image fun c => Finsupp.single c 1)]
  · rw [Finset.sum_image (fun c _ d _ hcd => hinj hcd)]
    exact Finset.sum_congr rfl fun c _ => by rw [monomialSubst_single_one]
  · intro I hI
    rcases eq_or_ne I 0 with rfl | hI0
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_neg (by simp), mul_zero]
    · have hdeg : 1 < I.degree := by
        rcases Nat.lt_or_ge 1 I.degree with h | h
        · exact h
        · exfalso
          have : I.degree ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
          obtain ⟨c, rfl⟩ := exists_eq_single_of_degree_eq_one (by omega : I.degree = 1)
          exact hI (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I _ (by rw [Finsupp.degree_single]; exact hdeg), mul_zero]

lemma jacobianAtOrigin_subst (h0 : ∀ l, constantCoeff (τ l) = 0) (F : Fin m → MvPowerSeries (Fin m) P) :
    jacobianAtOrigin (fun a => subst τ (F a)) = jacobianAtOrigin F * jacobianAtOrigin τ := by
  unfold jacobianAtOrigin
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, coeff_single_one_subst h0]

lemma norm_jacobianAtOrigin_le_one (hτ : ∀ l, CoeffNormLeOne (τ l)) : ‖jacobianAtOrigin τ‖ ≤ 1 := by
  unfold jacobianAtOrigin
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ‖((Equiv.Perm.sign σ : ℤ) : P)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h2 : ∏ i, ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)) (σ i) i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by simpa using hτ (σ i) _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

end RestrictedSubstitutionApproximation

section AlgebraicAdjoinApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

section
variable {P E : Type u} [Field P] [Field E] [Algebra P E] {m : ℕ}

lemma isAlgebraic_algebraAdjoin_of_isAlgebraic_adjoin {S : Set E} (h : ∀ x : E, IsAlgebraic (IntermediateField.adjoin P S) x) :
    Algebra.IsAlgebraic (Algebra.adjoin P S) E := by
  let adjoinAlg := Algebra.adjoin P S
  let K0 := IntermediateField.adjoin P S
  let _ : Algebra adjoinAlg K0 :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin P S)).toRingHom.toAlgebra
  have _ : IsScalarTower adjoinAlg K0 E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic adjoinAlg K0 := ⟨fun x => by
    obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
    rcases eq_or_ne s 0 with h0 | h0
    · have : x = 0 := Subtype.ext (by rw [hx, h0, div_zero]; rfl)
      rw [this]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨s, hs⟩ : adjoinAlg) * Polynomial.X - Polynomial.C (⟨r, hr⟩ : adjoinAlg), ?_, ?_⟩
      · intro hp
        have := congrArg (fun q => AddMonoidAlgebra.coeff q 1) hp
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          if_pos, Polynomial.coeff_zero] at this
        simp at this
        exact h0 (congrArg Subtype.val this)
      · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
          sub_eq_zero]
        apply Subtype.ext
        show s * (x : E) = r
        rw [hx, mul_div_cancel₀ _ h0]⟩
  have _ : Algebra.IsAlgebraic K0 E := ⟨h⟩
  exact Algebra.IsAlgebraic.trans adjoinAlg K0 E

lemma isAlgebraic_adjoin_of_algebraicIndependent {w z : Fin m → E}
    (hw : ∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range w)) x)
    (hz : AlgebraicIndependent P z) (x : E) :
    IsAlgebraic (IntermediateField.adjoin P (Set.range z)) x := by
  have _ := isAlgebraic_algebraAdjoin_of_isAlgebraic_adjoin hw
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk P (Set.range w)
  have h2 := (Cardinal.lift_le.{0}.2 h1).trans (Cardinal.mk_range_le_lift (f := w))
  have hb := hz.isTranscendenceBasis_of_lift_trdeg_le_of_finite h2
  have _ := hb.isAlgebraic_field
  exact Algebra.IsAlgebraic.isAlgebraic x

end

section
variable {P E : Type u} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedAlgebra P E] {m : ℕ}

lemma norm_eq_of_norm_sub_lt {b b' : E} (h : ‖b - b'‖ < ‖b‖) : ‖b'‖ = ‖b‖ := by
  have e1 : ‖b'‖ ≤ max ‖b‖ ‖b - b'‖ := by
    have := IsUltrametricDist.norm_add_le_max b (b' - b)
    rwa [add_sub_cancel, norm_sub_rev] at this
  have e2 : ‖b‖ ≤ max ‖b'‖ ‖b - b'‖ := by
    have := IsUltrametricDist.norm_add_le_max b' (b - b')
    rwa [add_sub_cancel] at this
  rcases le_max_iff.1 e2 with h2 | h2
  · exact le_antisymm (e1.trans (max_le le_rfl h.le)) h2
  · linarith

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

end AlgebraicAdjoinApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

section
variable (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

lemma mul_mem_spanRange {x y : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ) (hy : y ∈ spanRange Ψ) : x * y ∈ spanRange Ψ := by
  have := Submodule.mul_mem_mul hx hy
  rw [spanRange, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, map_mul Ψ a b⟩

lemma one_mem_spanRange : (1 : MvPowerSeries (Fin m) P) ∈ spanRange Ψ := Submodule.subset_span ⟨1, map_one Ψ⟩

lemma mem_spanRange (h : L) : Ψ h ∈ spanRange Ψ := Submodule.subset_span ⟨h, rfl⟩

noncomputable def tensorSubalgebra : Subalgebra P (MvPowerSeries (Fin m) P) :=
  (spanRange Ψ).toSubalgebra (one_mem_spanRange Ψ) fun _ _ => mul_mem_spanRange Ψ

lemma hasBoundedCoeffs_of_mem_spanRange {η : L →ₐ[k] P} (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {x : MvPowerSeries (Fin m) P}
    (hx : x ∈ spanRange Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy
  | smul a x _ hx => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul a hx

end

section
variable {p : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) (hle : tensorSubalgebra Ψ ≤ G.O)

noncomputable def gaussRingHom : tensorSubalgebra Ψ →+* G.E := G.ψ.comp (Subalgebra.inclusion hle).toRingHom

lemma norm_gaussRingHom (t : tensorSubalgebra Ψ) : ‖gaussRingHom Ψ G hle t‖ = Desingularization.NonarchimedeanAnalysis.supNorm (t : MvPowerSeries (Fin m) P) := G.iso _

noncomputable def imageSubfield : Subfield G.E := Subfield.closure ((gaussRingHom Ψ G hle).range : Set G.E)

noncomputable def gaussRingHomToImage : tensorSubalgebra Ψ →+* imageSubfield Ψ G hle :=
  (gaussRingHom Ψ G hle).codRestrict (imageSubfield Ψ G hle) fun t => Subfield.subset_closure ⟨t, rfl⟩

lemma norm_gaussRingHomToImage (t : tensorSubalgebra Ψ) : ‖gaussRingHomToImage Ψ G hle t‖ = Desingularization.NonarchimedeanAnalysis.supNorm (t : MvPowerSeries (Fin m) P) := norm_gaussRingHom Ψ G hle t

noncomputable instance instAlgebraImageSubfield : Algebra P (imageSubfield Ψ G hle) :=
  ((gaussRingHomToImage Ψ G hle).comp (algebraMap P (tensorSubalgebra Ψ))).toAlgebra

lemma algebraMap_imageSubfield (c : P) : algebraMap P (imageSubfield Ψ G hle) c = gaussRingHomToImage Ψ G hle (algebraMap P (tensorSubalgebra Ψ) c) := rfl

lemma norm_algebraMap_imageSubfield (c : P) : ‖algebraMap P (imageSubfield Ψ G hle) c‖ = ‖c‖ := by
  rw [algebraMap_imageSubfield, norm_gaussRingHomToImage]
  show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (MvPowerSeries (Fin m) P) c) = ‖c‖
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

noncomputable instance instNormedAlgebraImageSubfield : NormedAlgebra P (imageSubfield Ψ G hle) :=
  { instAlgebraImageSubfield Ψ G hle with
    norm_smul_le := fun c x => by
      rw [Algebra.smul_def, norm_mul, norm_algebraMap_imageSubfield] }

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

end GaussAlgHom

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Set Filter Topology

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  obtain ⟨x, hx⟩ := h (range fun n => (u n, (1 / 2 : ℝ) ^ n)) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max n m), (hu n _ _ (le_max_left _ _) le_rfl).le,
      (hu m _ _ (le_max_right _ _) le_rfl).le⟩)
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)))⟩
  exact Metric.mem_closedBall'.1 (mem_iInter₂.1 hx _ ⟨n, rfl⟩)

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

section
variable (hv : Fin m → MvPowerSeries (Fin m) P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

open Classical in
noncomputable def expansion (h : L) : MvPowerSeries (Fin m) P :=
  if hh : ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h then hh.choose else 0

variable {hv Ψ}

lemma isRestricted_expansion_and_subst_eq (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) (h : L) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (expansion hv Ψ h) ∧ subst hv (expansion hv Ψ h) = Ψ h := by
  rw [expansion, dif_pos (hex h)]
  exact (hex h).choose_spec

lemma expansion_eq (hs : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) {h : L}
    {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (e : subst hv f = Ψ h) : expansion hv Ψ h = f :=
  eq_of_subst_eq hs hc (isRestricted_expansion_and_subst_eq hex h).1 hf (by rw [(isRestricted_expansion_and_subst_eq hex h).2, e])

lemma subst_C (hs : IsIntegralVanishingAtZero hv) (a : P) : subst hv (C a : MvPowerSeries (Fin m) P) = C a := by
  rw [hs.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

noncomputable def expansionAlgHom (hs : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) :
    L →ₐ[k] MvPowerSeries (Fin m) P where
  toFun := expansion hv Ψ
  map_one' := expansion_eq hs hc hex (by simpa using isRestricted_C (m := m) (1 : P)) (by
    rw [← coe_substAlgHom hs.hasSubst, map_one, map_one])
  map_mul' a b := expansion_eq hs hc hex (isRestricted_mul (isRestricted_expansion_and_subst_eq hex a).1 (isRestricted_expansion_and_subst_eq hex b).1) (by
    rw [subst_mul hs.hasSubst, (isRestricted_expansion_and_subst_eq hex a).2, (isRestricted_expansion_and_subst_eq hex b).2, map_mul])
  map_zero' := expansion_eq hs hc hex (by simpa using isRestricted_C (m := m) (0 : P)) (by
    rw [← coe_substAlgHom hs.hasSubst, map_zero, map_zero])
  map_add' a b := expansion_eq hs hc hex (isRestricted_add (isRestricted_expansion_and_subst_eq hex a).1 (isRestricted_expansion_and_subst_eq hex b).1) (by
    rw [subst_add hs.hasSubst, (isRestricted_expansion_and_subst_eq hex a).2, (isRestricted_expansion_and_subst_eq hex b).2, map_add])
  commutes' c := expansion_eq hs hc hex (by rw [MvPowerSeries.algebraMap_apply]; exact isRestricted_C _) (by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, subst_C hs])

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion
