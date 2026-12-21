module

public import Desingularization.LogResolution.ContractionFlows.PolynomialSubstitutionRadius

@[expose] public section

section SeriesRescaling

open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma subst_rescale {u : σ → PowerSeries P} (hu : ConstantCoeffsZero u) (c : P) (G : MvPowerSeries σ P) :
    subst (fun m => PowerSeries.rescale c (u m)) G = PowerSeries.rescale c (subst u G) := by
  have hz : ConstantCoeffsZero (fun m => PowerSeries.rescale c (u m)) := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hu m
  ext d
  rw [PowerSeries.coeff_rescale, coeff_subst_eq_sum_of_subset hz G d (multiIndicesDegreeLe σ d) subset_rfl,
    coeff_subst_eq_sum_of_subset hu G d (multiIndicesDegreeLe σ d) subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hmn : monomialOfFamily (fun m => PowerSeries.rescale c (u m)) I = PowerSeries.rescale c (monomialOfFamily u I) := by
    rw [monomialOfFamily_eq_prod_pow, monomialOfFamily_eq_prod_pow, map_prod]
    simp [map_pow]
  rw [hmn, PowerSeries.coeff_rescale]
  ring

lemma exists_scale_sup_norm_coeff_mul_pow_eq_one {f : PowerSeries P} (hf0 : PowerSeries.constantCoeff f = 0) (hf : CoeffTendstoZero f)
    (h1 : ∃ n, 1 ≤ ‖PowerSeries.coeff n f‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (∀ n, ‖PowerSeries.coeff n f‖ * s ^ n ≤ 1) ∧
      ∃ n, ‖PowerSeries.coeff n f‖ * s ^ n = 1 := by
  classical
  set A := (finite_setOf_le_norm_coeff_of_coeffTendstoZero hf one_pos).toFinset with hA
  obtain ⟨n1, hn1⟩ := h1
  have hn1A : n1 ∈ A := by simp [hA, hn1]
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, norm_zero] at hn
      linarith
    · exact h
  set y : ℕ → ℝ := fun n => (‖PowerSeries.coeff n f‖⁻¹) ^ ((n : ℝ)⁻¹) with hy
  obtain ⟨n0, hn0A, hmin⟩ := A.exists_min_image y ⟨n1, hn1A⟩
  have hge : ∀ n ∈ A, 1 ≤ ‖PowerSeries.coeff n f‖ := fun n hn => by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    exact hn
  have hyn : ∀ n ∈ A, y n ^ n = ‖PowerSeries.coeff n f‖⁻¹ := fun n hn =>
    Real.rpow_inv_natCast_pow (by positivity) (hpos n hn).ne'
  have hy0 : ∀ n ∈ A, 0 < y n := fun n hn =>
    Real.rpow_pos_of_pos (inv_pos.2 (by linarith [hge n hn])) _
  have hy1 : ∀ n ∈ A, y n ≤ 1 := fun n hn =>
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (hge n hn)) (by positivity)
  refine ⟨y n0, hy0 n0 hn0A, hy1 n0 hn0A, fun n => ?_, n0, ?_⟩
  · by_cases hn : n ∈ A
    · have h1 : y n0 ^ n ≤ y n ^ n := pow_le_pow_left₀ (hy0 n0 hn0A).le (hmin n hn) n
      rw [hyn n hn] at h1
      calc ‖PowerSeries.coeff n f‖ * y n0 ^ n
          ≤ ‖PowerSeries.coeff n f‖ * ‖PowerSeries.coeff n f‖⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ 1 := by rw [mul_inv_cancel₀ (by linarith [hge n hn])]
    · have hlt : ‖PowerSeries.coeff n f‖ < 1 := by
        by_contra h
        exact hn (by simp [hA]; linarith)
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (hy0 n0 hn0A).le (hy1 n0 hn0A))).trans hlt.le
  · rw [hyn n0 hn0A, mul_inv_cancel₀ (by linarith [hge n0 hn0A])]

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end SeriesRescaling

section PolynomialApproximation

open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_polynomial_close_of_norm_coeff_le_one {g : PowerSeries P} (hg0 : PowerSeries.constantCoeff g = 0) (hg : CoeffTendstoZero g)
    (hg1 : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1) (hge : ∃ n, ‖PowerSeries.coeff n g‖ = 1)
    {π0 : P} (hπ0 : ‖π0‖ = 1 / 2) :
    ∃ (F : Polynomial P) (e' : ℕ), F.natDegree = e' + 1 ∧ ‖F.leadingCoeff‖ = 1 ∧
      (∀ j, ‖F.coeff j‖ ≤ 1) ∧ F.coeff 0 = 0 ∧ derivative F ≠ 0 ∧
      ∃ ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ n, ‖PowerSeries.coeff n ((F : PowerSeries P) - g)‖ ≤ ϑ := by
  classical
  set A := (finite_setOf_le_norm_coeff_of_coeffTendstoZero hg one_pos).toFinset with hA
  obtain ⟨n1, hn1⟩ := hge
  have hn1A : n1 ∈ A := by simp [hA, hn1]
  set e := A.max' ⟨n1, hn1A⟩ with hedef
  have heA : e ∈ A := A.max'_mem _
  have hge1 : ‖PowerSeries.coeff e g‖ = 1 := le_antisymm (hg1 e) (by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heA; exact heA)
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, norm_zero] at hge1; norm_num at hge1
    · exact h
  have hgt : ∀ n, e < n → ‖PowerSeries.coeff n g‖ < 1 := fun n hn => by
    by_contra h
    have : n ∈ A := by simp [hA]; linarith
    exact absurd (A.le_max' n this) (not_le.2 hn)
  set T := ((finite_setOf_le_norm_coeff_of_coeffTendstoZero hg (show (0 : ℝ) < 1 / 2 by norm_num)).toFinset).filter (e < ·) with hT
  obtain ⟨M1, hM1, hM1T⟩ := exists_lt_forall_le_of_forall_lt T (fun n => ‖PowerSeries.coeff n g‖) 1 fun n hn =>
    hgt n (Finset.mem_filter.1 hn).2
  set ϑ := max M1 (1 / 2) with hϑ
  have hϑ1 : ϑ < 1 := max_lt hM1 (by norm_num)
  have htail : ∀ n, e < n → ‖PowerSeries.coeff n g‖ ≤ ϑ := fun n hn => by
    by_cases h : 1 / 2 ≤ ‖PowerSeries.coeff n g‖
    · exact (hM1T n (Finset.mem_filter.2 ⟨by simpa using h, hn⟩)).trans (le_max_left _ _)
    · exact (not_le.1 h).le.trans (le_max_right _ _)
  set π' : P := if PowerSeries.coeff 1 g + π0 = 0 then π0 ^ 2 else π0 with hπ'
  have hπ'n : ‖π'‖ ≤ 1 / 2 := by
    rw [hπ']; split_ifs
    · rw [norm_pow, hπ0]; norm_num
    · rw [hπ0]
  have hπ'ne : PowerSeries.coeff 1 g + π' ≠ 0 := by
    rw [hπ']; split_ifs with h
    · intro h2
      have : π0 ^ 2 - π0 = 0 := by linear_combination h2 - h
      have hπ0ne : π0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hπ0; norm_num at hπ0
      have hπ01 : π0 ≠ 1 := by intro h1; rw [h1, norm_one] at hπ0; norm_num at hπ0
      have : π0 * (π0 - 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hπ0ne h3
      · exact hπ01 (sub_eq_zero.1 h3)
    · exact h
  set F : Polynomial P := PowerSeries.trunc (e + 1) g + Polynomial.C π' * Polynomial.X with hF
  have hFc : ∀ j, F.coeff j = (if j < e + 1 then PowerSeries.coeff j g else 0) + if j = 1 then π' else 0 :=
    fun j => by rw [hF, coeff_add, PowerSeries.coeff_trunc, coeff_C_mul_X]
  have hnorm_add : ∀ j, ‖(if j < e + 1 then PowerSeries.coeff j g else 0) + if j = 1 then π' else 0‖ ≤ 1 :=
    fun j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by
      split_ifs
      · exact hg1 j
      · simp) (by
      split_ifs
      · linarith
      · simp))
  have hFe : ‖F.coeff e‖ = 1 := by
    rw [hFc, if_pos (Nat.lt_succ_self e)]
    have hlt : ‖(if e = 1 then π' else 0)‖ < ‖PowerSeries.coeff e g‖ := by
      rw [hge1]; split_ifs
      · linarith
      · simp
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le, hge1]
  have hdeg : F.natDegree = e := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
      have hn' : e < n := by exact_mod_cast hn
      rw [hFc, if_neg (by omega), if_neg (by omega), add_zero]
    · intro h; rw [h, norm_zero] at hFe; norm_num at hFe
  refine ⟨F, e - 1, by omega, by rw [leadingCoeff, hdeg, hFe], fun j => by rw [hFc]; exact hnorm_add j,
    by rw [hFc, if_pos (by omega), if_neg (by omega), add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0],
    fun h => ?_, ϑ, by positivity, hϑ1, fun n => ?_⟩
  · have h0 : (derivative F).coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
    simp only [coeff_derivative, Nat.cast_zero, zero_add, mul_one] at h0
    rw [hFc, if_pos (by omega), if_pos rfl] at h0
    exact hπ'ne h0
  · rw [map_sub, Polynomial.coeff_coe, hFc]
    split_ifs with h1 h2
    · rw [add_sub_cancel_left]; exact hπ'n.trans (le_max_right _ _)
    · rw [add_zero, sub_self, norm_zero]; positivity
    · omega
    · rw [zero_add, zero_sub, norm_neg]; exact htail n (by omega)

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end PolynomialApproximation

section SubstitutionRadius

open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_one_lt_radius_of_subst_eq {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ → MvPowerSeries σ P)
    (i : σ) (lam : P) (φ : σ → MvPowerSeries (Option σ) P) (hbdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))))
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a') (hF : IsFlow β i lam φ)
    (u : σ → PowerSeries P) (f : PowerSeries P) (ρ : ℝ) (hρ : ρ < 1)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ (∀ n, ‖PowerSeries.coeff n (u m)‖ ≤ ρ) ∧
      Tendsto (fun n => ‖PowerSeries.coeff n (u m)‖) atTop (𝓝 0))
    (hf0 : PowerSeries.constantCoeff f = 0) (hf : Tendsto (fun n => ‖PowerSeries.coeff n f‖) atTop (𝓝 0))
    (hsol : ∀ m, (subst u (β m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β m)) + if m = i then PowerSeries.C lam * f else 0)
    (h1 : ∃ n, 1 ≤ ‖PowerSeries.coeff n f‖) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ' := by
  classical
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  have : IsAlgClosed P := hBig.ac
  choose Cf hCf using hbdd
  set C : ℝ := 1 + ∑ m, |Cf m| with hCdef
  have hC : 1 ≤ C := by rw [hCdef]; have := Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) => abs_nonneg (Cf m)); linarith
  have hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C := fun m I =>
    (hCf m I).trans ((le_abs_self _).trans (by
      rw [hCdef]; linarith [Finset.single_le_sum (fun m (_ : m ∈ Finset.univ) => abs_nonneg (Cf m))
        (Finset.mem_univ m)]))
  set S : Set P := Classical.choose hBig.unc with hSdef
  have hSu : ¬ S.Countable := (Classical.choose_spec hBig.unc).1
  have hSG : ∀ G : MvPolynomial S k, G ≠ 0 → ‖MvPolynomial.aeval (Subtype.val : S → P) G‖ = 1 :=
    (Classical.choose_spec hBig.unc).2
  have hS : S.Infinite := fun h => hSu h.countable
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    have := hSG (MvPolynomial.X ⟨s, hs⟩) (MvPolynomial.X_ne_zero _)
    rw [MvPolynomial.aeval_X] at this
    exact this.le
  have hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖ := by
    intro s hs s' hs' hne
    have hne' : (⟨s, hs⟩ : S) ≠ ⟨s', hs'⟩ := fun h => hne (congrArg Subtype.val h)
    have hG : (MvPolynomial.X ⟨s, hs⟩ - MvPolynomial.X ⟨s', hs'⟩ : MvPolynomial S k) ≠ 0 := by
      rw [sub_ne_zero]; exact fun h => hne' (MvPolynomial.X_injective h)
    have := hSG _ hG
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
    exact this.ge
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans ((hu i).2.1 0)
  have hu0 : ConstantCoeffsZero u := fun m => (hu m).1
  obtain ⟨s, hs0, hs1, hsb, n1, hn1⟩ := exists_scale_sup_norm_coeff_mul_pow_eq_one hf0 hf h1
  obtain ⟨c, hc⟩ := hBig.onto s hs0.le
  set g := PowerSeries.rescale c f with hgdef
  have hcg : ∀ n, ‖PowerSeries.coeff n g‖ = ‖PowerSeries.coeff n f‖ * s ^ n := fun n => by
    rw [hgdef, PowerSeries.coeff_rescale, norm_mul, norm_pow, hc, mul_comm]
  have hsn : ∀ n, s ^ n ≤ 1 := fun n => pow_le_one₀ hs0.le hs1
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgdef, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]
  have hgr : CoeffTendstoZero g := squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [hcg]; exact mul_le_of_le_one_right (norm_nonneg _) (hsn n)) hf
  set uc : σ → PowerSeries P := fun m => PowerSeries.rescale c (u m) with hucdef
  have hcuc : ∀ m n, ‖PowerSeries.coeff n (uc m)‖ = ‖PowerSeries.coeff n (u m)‖ * s ^ n := fun m n => by
    rw [hucdef]; simp only; rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, hc, mul_comm]
  have huc0 : ConstantCoeffsZero uc := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hucdef]; simp only
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply, (hu m).1, mul_zero]
  have hucb : ∀ m n, ‖PowerSeries.coeff n (uc m)‖ ≤ ρ := fun m n => by
    rw [hcuc]; exact (mul_le_of_le_one_right (norm_nonneg _) (hsn n)).trans ((hu m).2.1 n)
  have hucr : ∀ m, CoeffTendstoZero (uc m) := fun m => squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [hcuc]; exact mul_le_of_le_one_right (norm_nonneg _) (hsn n)) (hu m).2.2
  have hresC : ∀ a : P, PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := fun a => by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  have hsolc : ∀ m, subst uc (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * g else 0 := fun m => by
    rw [hucdef, subst_rescale hu0, hsol m, map_add, hresC]
    split_ifs
    · rw [map_mul, hresC]
    · rw [map_zero]
  obtain ⟨π0, hπ0⟩ := hBig.onto (1 / 2) (by norm_num)
  have hg1 : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1 := fun n => by rw [hcg]; exact hsb n
  obtain ⟨F, e', he, hlead, hcF, hF0, hF', ϑ, hϑ0, hϑ1, hFg⟩ :=
    exists_polynomial_close_of_norm_coeff_le_one hg0 hgr hg1 ⟨n1, by rw [hcg]; exact hn1⟩ hπ0
  set a : Option σ → PowerSeries P := fun o => o.elim ((F : PowerSeries P) - g) uc with hadef
  have ha0 : ConstantCoeffsZero a := fun o => by
    cases o with
    | none =>
      show PowerSeries.constantCoeff ((F : PowerSeries P) - g) = 0
      rw [map_sub, hg0, sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hF0]
    | some m => exact huc0 m
  set θ := max ρ ϑ with hθdef
  have hθ0 : 0 ≤ θ := le_trans hϑ0 (le_max_right _ _)
  have hθ1 : θ < 1 := max_lt hρ hϑ1
  have haθ : ∀ o, WeightedCoeffBounded 1 (a o) θ := fun o n => by
    rw [one_pow, mul_one]
    cases o with
    | none => exact (hFg n).trans (le_max_right _ _)
    | some m => exact (hucb m n).trans (le_max_left _ _)
  have har : ∀ o, CoeffTendstoZero (a o) := fun o => by
    cases o with
    | none => exact coeffTendstoZero_sub (coeffTendstoZero_coe F) hgr
    | some m => exact hucr m
  set u' : σ → PowerSeries P := fun m => subst a (φ m) with hu'def
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hF.1 m).2
  have hu'0 : ConstantCoeffsZero u' := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu'def]; simp only
    rw [coeff_zero_subst ha0, coeff_zero_eq_constantCoeff_apply]; exact (hF.1 m).2
  have hφθ : ∀ m I, ‖coeff I (φ m)‖ * θ ^ I.degree ≤ θ := fun m I => by
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, (hF.1 m).2, norm_zero, zero_mul]; exact hθ0
    · have hd : 1 ≤ I.degree := by
        rcases Nat.eq_zero_or_pos I.degree with h | h
        · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
        · exact h
      calc ‖coeff I (φ m)‖ * θ ^ I.degree ≤ 1 * θ ^ 1 :=
            mul_le_mul ((hF.1 m).1 I) (pow_le_pow_of_le_one hθ0 hθ1.le hd) (by positivity) zero_le_one
        _ = θ := by ring
  have hu'b : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ := fun m n => by
    have := weightedCoeffBounded_subst one_pos hθ0 hθ0 ha0 haθ (hφθ m) n
    rwa [one_pow, mul_one] at this
  have hu'r : ∀ m, CoeffTendstoZero (u' m) := fun m => coeffTendstoZero_subst hθ0 hθ1 zero_le_one ha0 har haθ fun I => (hF.1 m).1 I
  have hsome : HasSubst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun m' => by simp
  have hsol' : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0 := by
    intro m
    have e1 : subst u' (β m) = subst a (subst φ (β m)) := by
      rw [subst_comp_subst_apply hφ ha0.hasSubst]
    have e2 : subst a (subst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) (β m)) =
        subst uc (β m) := by
      rw [subst_comp_subst_apply hsome ha0.hasSubst]
      congr 1; funext m'; rw [subst_X ha0.hasSubst]; rfl
    rw [e1, hF.2.2 m, subst_add ha0.hasSubst, e2, hsolc m]
    split_ifs
    · rw [subst_mul ha0.hasSubst, subst_X ha0.hasSubst, subst_C]
      change _ = _ + PowerSeries.C lam * (F : PowerSeries P)
      have : a none = (F : PowerSeries P) - g := rfl
      rw [this]
      change PowerSeries.C (constantCoeff (β m)) + PowerSeries.C lam * g +
        PowerSeries.C lam * ((F : PowerSeries P) - g) = _
      ring
    · rw [← coe_substAlgHom ha0.hasSubst, map_zero, add_zero]
  exact exists_one_lt_radius_of_subst_eq_polynomial hS hS1 hSd hC hβ hD hinj hF hu'0 hu'r hθ0 hθ1 hu'b he hlead hcF hF0 hF' hsol'

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end SubstitutionRadius

section OverconvergentFlow

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem overconvergentFlowOfUnitArc_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    OverconvergentFlowOfUnitArc k p := by
  intro P _ _ _ hBig _ σ _ _ β i lam φ _ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1
  exact LineSubstitution.exists_one_lt_radius_of_subst_eq hBig β i lam φ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1

end Desingularization.LogResolution.ArtinSchreierFlows

end OverconvergentFlow
