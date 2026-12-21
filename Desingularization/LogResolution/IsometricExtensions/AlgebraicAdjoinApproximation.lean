import Desingularization.LogResolution.IsometricExtensions.IntegralVanishingSubstitution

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
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by simpa using hτ (σ i) _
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
        have := congrArg (fun q => Polynomial.coeff q 1) hp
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

lemma exists_mem_adjoin_norm_sub_lt_of_eq_div (R : Subalgebra P E) (z : Fin m → E)
    (hR : ∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z G‖ < ‖x‖)
    (hq : ∀ x : E, ∃ a ∈ R, ∃ b ∈ R, x = a / b) (x : E) (hx : x ≠ 0) :
    ∃ c ∈ IntermediateField.adjoin P (Set.range z), ‖x - c‖ < ‖x‖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hq x
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨A, hA⟩ := hR a ha ha0
  obtain ⟨Bp, hB⟩ := hR b hb hb0
  set a' := MvPolynomial.aeval z A
  set b' := MvPolynomial.aeval z Bp
  have hb'n : ‖b'‖ = ‖b‖ := norm_eq_of_norm_sub_lt hB
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hb'0 : b' ≠ 0 := by
    intro h; rw [h, norm_zero] at hb'n; linarith
  have mem : ∀ G : MvPolynomial (Fin m) P,
      MvPolynomial.aeval z G ∈ IntermediateField.adjoin P (Set.range z) := fun G =>
    IntermediateField.algebra_adjoin_le_adjoin P _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩)
  refine ⟨a' / b', div_mem (mem A) (mem Bp), ?_⟩
  have e : a / b - a' / b' = (a * (b' - b) + (a - a') * b) / (b * b') := by
    field_simp; ring
  rw [e, norm_div, norm_mul, hb'n, norm_div]
  have hN : ‖a * (b' - b) + (a - a') * b‖ < ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_sub_rev]; exact mul_lt_mul_of_pos_left hB (norm_pos_iff.2 ha0)
    · rw [norm_mul]; exact mul_lt_mul_of_pos_right hA hbpos
  rw [div_lt_div_iff₀ (mul_pos hbpos hbpos) hbpos]
  nlinarith

lemma exists_norm_sub_aeval_lt_of_mem {p : ℕ} (hS : ImmediateAlgebraicMemClosure.{u} p) (hP3 : ApproxByPolynomialsOfLeadingForms.{u}) [CharP P p] (hM : IsMaximalValuedField P)
    (R : Subalgebra P E) (z : Fin m → E) (hzR : ∀ a, z a ∈ R) (hz1 : ∀ a, ‖z a‖ ≤ 1)
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval z G‖)
    (hR : ∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z G‖ < ‖x‖)
    (hq : ∀ x : E, ∃ a ∈ R, ∃ b ∈ R, x = a / b)
    (halg : ∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range z)) x) :
    ∀ x ∈ R, ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z G‖ < ε :=
  fun x hx => hP3 P E m z R (fun a => ⟨hz1 a, hzR a⟩) hM.onto hg hR x hx
    (hS P E m z hM hz1 hg halg (exists_mem_adjoin_norm_sub_lt_of_eq_div R z hR hq) x)

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

end AlgebraicAdjoinApproximation
