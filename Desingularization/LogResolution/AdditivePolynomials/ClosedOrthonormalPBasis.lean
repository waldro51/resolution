module

public import Desingularization.LogResolution.AdditivePolynomials.BlockNormMap
public import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness

@[expose] public section

section SeparabilityOfEvaluation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

theorem isSeparable_of_evalTsum_eq_evalTsum_zero (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
    (hontoP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (E : Subfield P) (hE : IsClosed (E : Set P)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r)
    {j : ℕ} (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hmem : ∀ m I, coeff I (β m) ∈ E)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {a' : Fin j → P} (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (hβa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β m)) : ∀ m, IsSeparable E (a' m) := by
  intro m0
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha'
  set r := max ρ (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hρ1 (by norm_num)
  obtain ⟨lam, hlamE, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlam
    linarith
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.rescale lam (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) with hf
  have hbd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) :=
    fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hfE : ∀ i I, coeff I (f i) ∈ E := by
    intro i I
    rw [hf]
    simp only
    rw [Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.coeff_rescale, map_sub, coeff_C]
    refine E.mul_mem (E.sub_mem (hmem i I) ?_) (E.pow_mem hlamE _)
    split_ifs with h
    · rw [PointwiseOrthonormalFrame.evalTsum_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
      exact hmem i 0
    · exact E.zero_mem
  have hrestrP : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i) := by
    intro i ε hε
    set M := Desingularization.NonarchimedeanAnalysis.supNorm (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    have hM := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    by_contra hdeg
    push Not at hdeg
    have h1 : ‖coeff I (f i)‖ ≤ M * r ^ I.degree := by
      rw [hf, Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.coeff_rescale, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbd i) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le)
        (pow_nonneg hr0.le _) (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have : CompleteSpace E := @IsClosed.completeSpace_coe P _ _ (E : Set P) hE
  let inst : NormedAlgebra E P :=
    { (inferInstance : Algebra E P) with
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def]
        exact (norm_mul _ _).le }
  let fE : Fin j → MvPowerSeries (Fin j) E := fun i I => ⟨coeff I (f i), hfE i I⟩
  have hmap : ∀ i, MvPowerSeries.map (algebraMap E P) (fE i) = f i := by
    intro i
    ext I
    rw [coeff_map]
    rfl
  have hmapd : ∀ i m, MvPowerSeries.map (algebraMap E P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (fE i)) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i) := by
    intro i m
    ext K
    rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]
    rfl
  have hrestr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fE i) := fun i ε hε => hrestrP i ε hε
  have hc : 0 < r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ :=
    mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hjac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun i m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap E P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (fE i))))‖ := by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => lam * a m := fun m => by
      rw [norm_mul, hlam]
      exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun i m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap E P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (fE i)))) =
        lam • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => lam * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hmapd, hf, formalPartialDeriv_rescale,
        evalTsum_C_mul, evalTsum_rescale, formalPartialDeriv_sub_C]
    rw [e, Matrix.det_smul, det_formalPartialDeriv_eq_evalTsum_jacobian hβb hy, norm_mul, norm_pow, hlam, Fintype.card_fin,
      norm_evalTsum_of_hasConstantNorm hJ hy]
  set a : Fin j → P := fun m => a' m / lam with hadef
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    rw [hadef]
    simp only
    rw [norm_div, hlam, div_le_one hr0]
    exact (hρ m).trans (le_max_left _ _)
  have hlama : (fun m => lam * a m) = a' := funext fun m => by
    rw [hadef]
    simp only
    field_simp
  have hzero : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap E P) (fE i)) = 0 := by
    intro i
    rw [hmap, hf]
    simp only
    rw [evalTsum_rescale, hlama, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha' (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      hβa i, sub_self]
  have hsep : IsSeparable E (a m0) := (hFZ E P j fE _ hc hrestr hjac).2 a ha1 hzero m0
  have e0 : a' m0 = a m0 * algebraMap E P ⟨lam, hlamE⟩ := by
    rw [hadef]
    show a' m0 = a' m0 / lam * lam
    rw [div_mul_cancel₀ _ hlam0]
  rw [e0]
  exact Field.isSeparable_mul hsep (isSeparable_algebraMap _)

end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SeparabilityOfEvaluation

section NormedSubfield

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev nontriviallyNormedFieldSubfield (E : Subfield P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r) :
    NontriviallyNormedField E :=
  { (inferInstance : NormedField E) with
    non_trivial := by
      obtain ⟨x, hx, hx2⟩ := honto 2 (by norm_num)
      exact ⟨⟨x, hx⟩, by show 1 < ‖x‖; rw [hx2]; norm_num⟩ }

noncomputable abbrev normedAlgebraSubfield (E : Subfield P) : NormedAlgebra E P :=
  { (inferInstance : Algebra E P) with
    norm_smul_le := fun c x => by
      show ‖(c : P) * x‖ ≤ ‖(c : P)‖ * ‖x‖
      rw [norm_mul] }

open Cardinal in
lemma card_lt_normResidueField_of_finiteDimensional (E : Subfield P) (hE : #E < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (L : IntermediateField E P) [FiniteDimensional E L] : #L < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  set b := Module.finBasis E L
  have hinj : Function.Injective fun x : L => List.ofFn (b.equivFun x) := by
    intro x y hxy
    exact b.equivFun.injective (List.ofFn_injective hxy)
  calc #L ≤ #(List E) := Cardinal.mk_le_of_injective hinj
    _ ≤ max ℵ₀ #E := Cardinal.mk_list_le_max _
    _ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := max_lt h0 hE

open Cardinal in
theorem exists_isometric_ringEquiv_eq_on_finiteDimensional [CompleteSpace P] (hUE : FiberSystems.IsometryExtends.{u}) (hmax : FiberSystems.IsMaximalValuedField P) (E : Subfield P)
    (hEc : IsClosed (E : Set P)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r)
    (hsmall : #E < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (L : IntermediateField E P)
    [FiniteDimensional E L] (g : P ≃ₐ[E] P) :
    ∃ g' : P ≃+* P, (∀ x, ‖g' x‖ = ‖x‖) ∧ ∀ x ∈ L, g' x = g x := by
  have : CompleteSpace E := hEc.completeSpace_coe
  let _ := nontriviallyNormedFieldSubfield E honto
  let _ := normedAlgebraSubfield E
  have hint : ∀ x ∈ L, IsIntegral E x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := E) (⟨x, hx⟩ : L)).map L.val
  let σ : L.toSubfield →+* P := (g : P →+* P).comp L.toSubfield.subtype
  have hσ : ∀ x : L.toSubfield, ‖σ x‖ = ‖(x : P)‖ := fun x => norm_algEquiv_apply_of_isIntegral g (hint x x.2)
  obtain ⟨g', hg', hext⟩ := hUE P hmax L.toSubfield σ hσ (Or.inl ⟨h0, card_lt_normResidueField_of_finiteDimensional E hsmall h0 L⟩)
  exact ⟨g', hg', fun x hx => hext ⟨x, hx⟩⟩

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end NormedSubfield

section ClosedOrthonormalPBasis

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] [CharP P p]
  {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hT1 hT2 hT3

lemma map_extendBaseByZero (g : P ≃+* P) (a : Fin j → P) :
    (fun i => g (extendBaseByZero hj a i)) = extendBaseByZero hj fun m => g (a m) := by
  funext i; unfold extendBaseByZero; split_ifs <;> simp

theorem exists_closed_intermediateField_isOrthonormalPBasis (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hFiberPreserving : IsometriesPermuteFibers Y.S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)))
    (hontoKj : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r)
    {a' : Fin j → P} (hsb : SameBlock Y.S hj 0 a') :
    ∃ H : IntermediateField Y.KKj P, IsClosed (H : Set P) ∧ (∀ m, a' m ∈ H) ∧
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m => algebraMap Y.KKj H (Y.εj m) := by
  classical
  have hbig := Y.T.big
  have : IsAlgClosed P := hbig.ac
  set E := Y.KKj with hEdef
  have hEc : IsClosed (E : Set P) := Y.KKj_closed
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hx'⟩ := hontoKj r hr; exact ⟨x, Y.Kj_le hx, hx'⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hcoef : ∀ h I, coeff I (Y.S.Φ h) ∈ E := coeff_seriesMap_mem_completedField Y
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m) := fun m => hasBoundedCoeffs_fiberCoeff_seriesMap Y.S hj _ 0
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  have hsep : ∀ m, IsSeparable E (a' m) := isSeparable_of_evalTsum_eq_evalTsum_zero hFZ hbig.onto E hEc honto (baseMap Y.S hj) hβb
    (fun m I => hcoef _ _) hJ ha' (fun m => (hsb.1.2.2 m).symm)
  set L := IntermediateField.adjoin E (Set.range a') with hLdef
  have hLfd : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨m, rfl⟩; exact (hsep m).isIntegral)
  have hLc : IsClosed (L : Set P) := by
    have : CompleteSpace E := hEc.completeSpace_coe
    let _ := nontriviallyNormedFieldSubfield E honto
    let _ := normedAlgebraSubfield E
    exact isClosed_of_finiteDimensional L
  have hLsep : ∀ x ∈ L, IsSeparable E x := by
    have : Algebra.IsSeparable E L :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable E P).2 (by rintro _ ⟨m, rfl⟩; exact hsep m)
    exact fun x hx => mem_separableClosure_iff.1 (le_separableClosure E P L hx)
  have haL : ∀ m, a' m ∈ L := fun m => IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩
  have hEL : ∀ x ∈ E, x ∈ L := fun x hx => L.algebraMap_mem ⟨x, hx⟩
  obtain ⟨d, h', A, γ, hγ1, hX, hY1⟩ := exists_frame_of_coeffField_norm_surjective Y hT1 hT2 hT3 hontoKj
  set zz : (Fin j → P) → Fin d → P :=
    fun a b => ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a) (Y.S.Φ (h' l)) with hzzdef
  have hcoordL : ∀ i, extendBaseByZero hj a' i ∈ L := fun i => by
    unfold extendBaseByZero; split_ifs
    · exact haL _
    · exact zero_mem L
  have hzzL : ∀ b, zz a' b ∈ L := fun b =>
    sum_mem fun l _ => mul_mem (hEL _ (Y.Kj_le (A b l).2))
      (evalTsum_mem_of_isClosed L hLc hcoordL fun I => hEL _ (hcoef _ I))
  have hzz1 : ∀ b, ‖zz a' b‖ ≤ 1 := fun b => by
    obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
    refine (norm_sum_evalTsum_le_supNorm_of_sameBlock Y.S hj hsb (fun l => (A b l : P)) h').trans ?_
    rw [supNorm_sum_smul_restrictToFiber_eq_expansion Y.S Y.Hj e Ψ hO hΨ]
    exact hY1 b
  obtain ⟨lam, hlamE, hlam⟩ := honto (max ‖a'‖ (1 / 2)) (le_max_of_le_right (by norm_num))
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam
    have : (1 / 2 : ℝ) ≤ max ‖a'‖ (1 / 2) := le_max_right _ _
    linarith
  have hlamL : lam ∈ L := hEL _ hlamE
  set z : Fin (d + j) → P := Fin.append (zz a') (fun m => a' m / lam) with hzdef
  have hzsep : ∀ i, IsSeparable E (z i) ∧ ‖z i‖ ≤ 1 := by
    intro i
    refine Fin.addCases (fun b => ?_) (fun m => ?_) i
    · rw [hzdef, Fin.append_left]; exact ⟨hLsep _ (hzzL b), hzz1 b⟩
    · rw [hzdef, Fin.append_right]
      refine ⟨hLsep _ (div_mem (haL m) hlamL), ?_⟩
      rw [norm_div, hlam, div_le_one (lt_of_lt_of_le (by norm_num) (le_max_right _ _))]
      exact (norm_le_pi_norm a' m).trans (le_max_left _ _)
  have hsmall : Cardinal.mk E < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have hle : (E : Set P) ⊆ (Y.T.KK : Set P) := by
      intro x hx; rw [Y.KK_eq]; exact (le_sup_left : E ≤ E ⊔ η.fieldRange.toSubfield) hx
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hle) Y.T.small.1
  have hg : ∀ g : P ≃ₐ[E] P, (∀ i, ‖g (z i) - z i‖ < 1) → ∀ i, g (z i) = z i := by
    intro g hgz
    obtain ⟨g', hg'iso, hg'L⟩ := exists_isometric_ringEquiv_eq_on_finiteDimensional hUE ⟨hbig.ac, hbig.sph, hbig.onto⟩ E hEc honto hsmall
      Y.T.small.2 L g
    have hfixE : ∀ x ∈ E, g' x = x := fun x hx => by
      rw [hg'L x (hEL x hx)]; exact g.commutes ⟨x, hx⟩
    have hfix : ∀ h I, g' (coeff I (Y.S.Φ h)) = coeff I (Y.S.Φ h) := fun h I => hfixE _ (hcoef h I)
    set a'' : Fin j → P := fun i => g' (a' i) with ha''
    have hsb'' := sameBlock_zero_map Y.S hj g' hg'iso hfix hsb
    have hmapΦ : ∀ h, map (g' : P →+* P) (Y.S.Φ h) = Y.S.Φ h := fun h => by
      ext I; rw [coeff_map]; exact hfix h I
    have hzz'' : ∀ b, g (zz a' b) = zz a'' b := fun b => by
      rw [← hg'L _ (hzzL b), hzzdef]
      simp only [map_sum, map_mul, hfixE _ (Y.Kj_le (A _ _).2)]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      have := PointwiseOrthonormalFrame.evalTsum_map (g' : P →+* P) hg'iso (norm_extendBaseByZero_lt_one hj ha') (hasBoundedCoeffs_seriesMap Y.S (h' l))
      rw [hmapΦ] at this
      refine this.symm.trans ?_
      congr 1
      exact map_extendBaseByZero Y hT1 hT2 hT3 g' a'
    have hclose : ∀ b, ‖zz a'' b - zz a' b‖ < 1 := fun b => by
      rw [← hzz'' b]
      have := hgz (Fin.castAdd j b)
      rwa [hzdef, Fin.append_left] at this
    have heq : a' = a'' := sameBlock_partner_eq_of_frame_values_close Y hbig hFiberPreserving h' A γ hγ1 hX hsb hsb'' hclose
    intro i
    refine Fin.addCases (fun b => ?_) (fun m => ?_) i
    · rw [hzdef, Fin.append_left, hzz'' b, ← heq]
    · rw [hzdef, Fin.append_right, ← hg'L _ (div_mem (haL m) hlamL), map_div₀, hfixE lam hlamE]
      congr 1
      exact (congrFun heq m).symm
  have : CompleteSpace E := hEc.completeSpace_coe
  let _ := normedAlgebraSubfield E
  have hOrthonormalPBasis := hFB E P n (d + j) Y.εj z Y.opbKj hzsep hg
  have hHfd : FiniteDimensional E (IntermediateField.adjoin E (Set.range z)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hzsep i).1.isIntegral)
  have hHc : IsClosed ((IntermediateField.adjoin E (Set.range z) : IntermediateField E P) : Set P) := by
    let _ := nontriviallyNormedFieldSubfield E honto
    exact isClosed_of_finiteDimensional _
  refine ⟨IntermediateField.adjoin E (Set.range z), hHc, fun m => ?_, hOrthonormalPBasis⟩
  have h1 : a' m / lam ∈ IntermediateField.adjoin E (Set.range z) :=
    IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd d m, by rw [hzdef, Fin.append_right]⟩
  have h2 : lam ∈ IntermediateField.adjoin E (Set.range z) :=
    (IntermediateField.adjoin E (Set.range z)).algebraMap_mem ⟨lam, hlamE⟩
  have := mul_mem h2 h1
  rwa [mul_div_cancel₀ _ hlam0] at this

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end ClosedOrthonormalPBasis
