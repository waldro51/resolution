import Desingularization.LogResolution.AdditivePolynomials.NontrivialTransitionMatrix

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
