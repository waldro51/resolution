module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GroupLawOfTranslates
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInSubring

@[expose] public section

section SeriesExtensionHom

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type}
  (i : K →ₐ[k] K') (v : ι → K') (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K')

noncomputable def fieldRangeCoeffHom : i.fieldRange →+* MvPowerSeries σ K' := ψ.toRingHom.comp i.equivFieldRange.symm.toRingHom

noncomputable def polynomialEvalHom : MvPolynomial ι i.fieldRange →+* MvPowerSeries σ K' := MvPolynomial.eval₂Hom (fieldRangeCoeffHom i ψ) w

variable {i v ψ w}

theorem constantCoeff_polynomialEvalHom (hψ : ∀ f, constantCoeff (ψ f) = i f) (hw : ∀ a, constantCoeff (w a) = v a)
    (p : MvPolynomial ι i.fieldRange) : constantCoeff (polynomialEvalHom i ψ w p) = MvPolynomial.aeval v p := by
  rw [polynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
  congr 1
  · refine RingHom.ext fun a => ?_
    simp only [fieldRangeCoeffHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hψ]
    have := i.equivFieldRange_apply_coe (i.equivFieldRange.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · funext a; simp [hw]

theorem isUnit_polynomialEvalHom (hv : AlgebraicIndependent i.fieldRange v) (hψ : ∀ f, constantCoeff (ψ f) = i f)
    (hw : ∀ a, constantCoeff (w a) = v a) (y : nonZeroDivisors (MvPolynomial ι i.fieldRange)) :
    IsUnit (polynomialEvalHom i ψ w y) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polynomialEvalHom hψ hw, isUnit_iff_ne_zero]
  intro h0
  have hinj := algebraicIndependent_iff_injective_aeval.1 hv
  have : (y : MvPolynomial ι i.fieldRange) = 0 := hinj (by rw [h0, map_zero])
  exact nonZeroDivisors.coe_ne_zero y this

end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type}
  {i : K →ₐ[k] K'} {v : ι → K'} {ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K'} {w : ι → MvPowerSeries σ K'}

theorem mem_adjoin_fieldRange_of_adjoin_eq_top (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (y : K') :
    y ∈ IntermediateField.adjoin i.fieldRange (Set.range v) := by
  have h : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
      (IntermediateField.adjoin i.fieldRange (Set.range v)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      have hf : i f ∈ i.fieldRange := ⟨f, rfl⟩
      have := (IntermediateField.adjoin i.fieldRange (Set.range v)).algebraMap_mem (⟨i f, hf⟩ : i.fieldRange)
      exact this
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  exact h (htop ▸ IntermediateField.mem_top)

variable (hv : AlgebraicIndependent i.fieldRange v)
  (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
  (hψ : ∀ f, constantCoeff (ψ f) = i f) (hw : ∀ a, constantCoeff (w a) = v a)

noncomputable def toRationalFunctions : K' →+* FractionRing (MvPolynomial ι i.fieldRange) where
  toFun y := hv.reprField ⟨y, mem_adjoin_fieldRange_of_adjoin_eq_top htop y⟩
  map_one' := by rw [← map_one hv.reprField]; rfl
  map_mul' x y := by rw [← map_mul]; rfl
  map_zero' := by rw [← map_zero hv.reprField]; rfl
  map_add' x y := by rw [← map_add]; rfl

noncomputable def seriesExtensionHom : K' →+* MvPowerSeries σ K' :=
  (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι i.fieldRange))
    (S := FractionRing (MvPolynomial ι i.fieldRange)) (isUnit_polynomialEvalHom hv hψ hw)).comp (toRationalFunctions hv htop)

theorem toRationalFunctions_eq_algebraMap_of_eq_aeval (p : MvPolynomial ι i.fieldRange) (y : K') (hy : y = MvPolynomial.aeval v p) :
    toRationalFunctions hv htop y = algebraMap _ _ p := by
  have : (⟨y, mem_adjoin_fieldRange_of_adjoin_eq_top htop y⟩ : IntermediateField.adjoin i.fieldRange (Set.range v)) =
      hv.aevalEquivField (algebraMap _ _ p) :=
    Subtype.ext (by rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, hy])
  change hv.reprField _ = _
  rw [this]
  exact hv.aevalEquivField.symm_apply_apply _

theorem seriesExtensionHom_eq_polynomialEvalHom_of_eq_aeval (p : MvPolynomial ι i.fieldRange) (y : K') (hy : y = MvPolynomial.aeval v p) :
    seriesExtensionHom hv htop hψ hw y = polynomialEvalHom i ψ w p := by
  rw [seriesExtensionHom, RingHom.comp_apply, toRationalFunctions_eq_algebraMap_of_eq_aeval hv htop p y hy, IsLocalization.lift_eq]

theorem seriesExtensionHom_apply_fieldHom (f : K) : seriesExtensionHom hv htop hψ hw (i f) = ψ f := by
  rw [seriesExtensionHom_eq_polynomialEvalHom_of_eq_aeval hv htop hψ hw (MvPolynomial.C (i.equivFieldRange f)) (i f) (by simp), polynomialEvalHom,
    MvPolynomial.eval₂Hom_C, fieldRangeCoeffHom]
  simp

theorem seriesExtensionHom_apply_generator (a : ι) : seriesExtensionHom hv htop hψ hw (v a) = w a := by
  rw [seriesExtensionHom_eq_polynomialEvalHom_of_eq_aeval hv htop hψ hw (MvPolynomial.X a) (v a) (by simp), polynomialEvalHom, MvPolynomial.eval₂Hom_X']

theorem constantCoeff_seriesExtensionHom (y : K') : constantCoeff (seriesExtensionHom hv htop hψ hw y) = y := by
  have hcomp : (constantCoeff : MvPowerSeries σ K' →+* K').comp
      (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι i.fieldRange))
        (S := FractionRing (MvPolynomial ι i.fieldRange)) (isUnit_polynomialEvalHom hv hψ hw)) =
      IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.1 hv) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι i.fieldRange)) (RingHom.ext fun p => ?_)
    simp only [RingHom.comp_apply, IsLocalization.lift_eq]
    rw [constantCoeff_polynomialEvalHom hψ hw, IsFractionRing.lift_algebraMap]; rfl
  have := congrArg (fun g : FractionRing (MvPolynomial ι i.fieldRange) →+* K' => g (toRationalFunctions hv htop y)) hcomp
  simp only [RingHom.comp_apply] at this
  rw [seriesExtensionHom, RingHom.comp_apply, this]
  exact hv.lift_reprField ⟨y, mem_adjoin_fieldRange_of_adjoin_eq_top htop y⟩

end

theorem exists_isConstantCoeffSection_extending {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K')
    (v : ι → K') (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K') :
    AlgebraicIndependent i.fieldRange v → IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ →
    (∀ f, constantCoeff (ψ f) = i f) → (∀ a, constantCoeff (w a) = v a) →
    ∃ τ : PowerSeriesHom k K' σ, IsConstantCoeffSection τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a := by
  intro hv htop hψ hw
  exact ⟨{ seriesExtensionHom hv htop hψ hw with commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot _ }, fun y => constantCoeff_seriesExtensionHom hv htop hψ hw y,
    fun f => seriesExtensionHom_apply_fieldHom hv htop hψ hw f, fun a => seriesExtensionHom_apply_generator hv htop hψ hw a⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension

end SeriesExtensionHom

section PowerSeriesHomExtensionExistence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem PowerSeriesHomExtension.eq_of_generatesOverPthPowers : ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K) (φ ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ L),
    GeneratesOverPthPowers k x → (∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) → (∀ i, φ (x i) = ψ (x i)) → φ = ψ :=
  fun x φ ψ h1 h2 h3 => PowerSeriesHomExtension.ext_of_generatesOverPthPowers x φ ψ h1 h2 h3

theorem PowerSeriesHomExtension.exists_powerSeriesHom_extending : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K'), AlgebraicIndependent i.fieldRange v →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → (∀ f, constantCoeff (ψ f) = i f) →
    (∀ a, constantCoeff (w a) = v a) → ∃ τ : PowerSeriesHom k K' σ, IsConstantCoeffSection τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a :=
  fun i v ψ w h1 h2 h3 h4 => PowerSeriesHomExtension.exists_isConstantCoeffSection_extending i v ψ w h1 h2 h3 h4

theorem PowerSeriesHomExtension.algHom_ext_of_adjoin_eq_top : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra k L] (S : Set K) (φ ψ : K →ₐ[k] L),
    IntermediateField.adjoin k S = ⊤ → (∀ f ∈ S, φ f = ψ f) → φ = ψ :=
  fun S φ ψ h1 h2 => PowerSeriesHomExtension.eq_of_adjoin_eq_top_of_eqOn S φ ψ h1 h2

theorem PowerSeriesHomExtension.eq_subst_of_translates : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : PowerSeriesHom k K σ) (τ : PowerSeriesHom k K σ') (x : σ → K) (ε : σ → Bool)
    (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K), IsConstantCoeffSection q → IsConstantCoeffSection τ → GeneratesOverPthPowers k (Sum.elim x v) →
    Translates q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f) :=
  fun q τ x ε v T g => PowerSeriesHomExtension.apply_eq_subst_apply_of_translates q τ x ε v T g

theorem PowerSeriesHomExtension.isGroupLaw_of_translates (hA : PowerSeriesMapProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation k K) (x : Fin p.N → K) (v : ι → K),
    GeneratesOverPthPowers k (Sum.elim x v) → Translates p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.IsGroupLaw :=
  fun p x v => PowerSeriesHomExtension.isGroupLaw_of_generatesOverPthPowers_of_translates hA p x v

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end PowerSeriesHomExtensionExistence

section AlgebraicIndependenceOfJacobian

section LinearSubstitution

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K]

theorem coeff_single_subst {σ τ : Type*} [Fintype σ] (a : σ → MvPowerSeries τ K)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ K) (j : τ) :
    coeff (Finsupp.single j 1) (subst a F) =
      ∑ s, coeff (Finsupp.single s 1) F * coeff (Finsupp.single j 1) (a s) := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [coeff_subst hs]
  have hterm : ∀ e : σ →₀ ℕ, coeff e F • coeff (Finsupp.single j 1) (e.prod fun s n => a s ^ n) ≠ 0 →
      ∃ s, e = Finsupp.single s 1 := by
    intro e he
    have hlow := coeffsVanishBelow_degree_prod_pow a ha e
    by_cases h0 : e = 0
    · subst h0
      exfalso; apply he
      simp [coeff_one]
    have hdeg : e.degree ≤ 1 := by
      by_contra hc
      apply he
      rw [hlow _ (by rw [Finsupp.degree_single]; omega), smul_zero]
    exact exists_eq_single_of_degree_eq_one (by have := (Finsupp.degree_eq_zero_iff e).not.2 h0; omega)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun s => Finsupp.single s 1) ?_]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro e he
    obtain ⟨s, rfl⟩ := hterm e (Function.mem_support.1 he)
    simp

theorem subst_sum_smul {σ τ ι : Type*} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (s : Finset ι)
    (r : ι → K) (G : ι → MvPowerSeries σ K) :
    subst a (∑ i ∈ s, r i • G i) = ∑ i ∈ s, r i • subst a (G i) := by
  rw [← coe_substAlgHom (R := K) ha, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem sum_smul_sum_smul_eq_mul {σ τ : Type*} [Fintype σ] (A B : Matrix σ σ K) (V : σ → MvPowerSeries τ K) (i : σ) :
    ∑ l, A i l • ∑ n, B l n • V n = ∑ n, (A * B) i n • V n := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem sum_one_smul_eq {σ τ : Type*} [Fintype σ] [DecidableEq σ] (V : σ → MvPowerSeries τ K) (i : σ) :
    ∑ n, (1 : Matrix σ σ K) i n • V n = V i := by
  simp [Matrix.one_apply, ite_smul]

theorem smul_mem_coeffsInSubring (R : Subring K) {σ : Type*} {r : K} (hr : r ∈ R) {F : MvPowerSeries σ K}
    (hF : F ∈ coeffsInSubring R σ) : r • F ∈ coeffsInSubring R σ := by
  intro d
  rw [coeff_smul]
  exact R.mul_mem hr (hF d)

theorem sum_smul_mem_coeffsInSubring (R : Subring K) {σ ι : Type*} (s : Finset ι) (r : ι → K) (G : ι → MvPowerSeries σ K)
    (hr : ∀ i, r i ∈ R) (hG : ∀ i, G i ∈ coeffsInSubring R σ) : ∑ i ∈ s, r i • G i ∈ coeffsInSubring R σ :=
  Subring.sum_mem _ fun i _ => smul_mem_coeffsInSubring R (hr i) (hG i)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end LinearSubstitution

section SubstitutionInverse

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K]

theorem exists_matrix_inverse_mem_of_det_inv_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Subring K) (M : Matrix σ σ K)
    (hM : ∀ i j, M i j ∈ R) (hdet : M.det ∈ R ∧ M.det ≠ 0 ∧ M.det⁻¹ ∈ R) :
    ∃ P : Matrix σ σ K, (∀ i j, P i j ∈ R) ∧ P * M = 1 ∧ M * P = 1 := by
  let MR : Matrix σ σ R := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hmap : MR.map R.subtype = M := by ext i j; rfl
  have hdetR : R.subtype MR.det = M.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det hmap
  have hunit : IsUnit MR.det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨M.det⁻¹, hdet.2.2⟩, ?_⟩
    apply Subtype.ext
    show R.subtype MR.det * M.det⁻¹ = 1
    rw [hdetR, mul_inv_cancel₀ hdet.2.1]
  refine ⟨MR⁻¹.map R.subtype, fun i j => (MR⁻¹ i j).2, ?_, ?_⟩
  · rw [← hmap, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hunit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hunit,
      Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_leftInverse_subst_of_det_inv_mem {σ σ' : Type*} [Fintype σ] [DecidableEq σ] [Finite σ'] (R : Subring K)
    (c : σ → MvPowerSeries σ' K) (a : σ → σ') (hc : ∀ i, c i ∈ coeffsInSubring R σ')
    (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hdet : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det ∈ R ∧
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det ≠ 0 ∧
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det⁻¹ ∈ R) :
    ∃ c' : σ' → MvPowerSeries σ K, (∀ j, c' j ∈ coeffsInSubring R σ) ∧ (∀ j, constantCoeff (c' j) = 0) ∧
      ∀ F, subst c' (subst c F) = F := by
  classical
  have : Fintype σ' := Fintype.ofFinite σ'
  set M : Matrix σ σ K := Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i) with hMdef
  have ha : Function.Injective a := by
    intro l l' hll'
    by_contra hne
    apply hdet.2.1
    exact Matrix.det_zero_of_column_eq hne fun i => by simp [M, hll']
  obtain ⟨P, hPR, hPM, hMP⟩ := exists_matrix_inverse_mem_of_det_inv_mem R M (fun i l => (hc i) _) hdet
  let ρ : σ' → MvPowerSeries σ K := fun j => ∑ l, if a l = j then X l else 0
  have hρ0 : ∀ j, constantCoeff (ρ j) = 0 := fun j => by simp [ρ, apply_ite]
  have hρR : ∀ j, ρ j ∈ coeffsInSubring R σ := fun j =>
    Subring.sum_mem _ fun l _ => by split_ifs; exacts [X_mem_coeffsInSubring R l, Subring.zero_mem _]
  have hρ1 : ∀ j m, coeff (Finsupp.single m 1) (ρ j) = if a m = j then 1 else 0 := by
    intro j m
    simp only [ρ, map_sum]
    rw [Finset.sum_eq_single m]
    · split_ifs <;> simp [coeff_X]
    · intro l _ hlm
      split_ifs
      · rw [coeff_X, if_neg]; intro h; exact hlm (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
    · simp
  have hρs : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  let g : σ → MvPowerSeries σ K := fun i => subst ρ (c i)
  have hgR : ∀ i, g i ∈ coeffsInSubring R σ := fun i => subst_mem_coeffsInSubring R hρs hρR (hc i)
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i => constantCoeff_subst_eq_zero hρs hρ0 (hc0 i)
  have hg1 : ∀ i m, coeff (Finsupp.single m 1) (g i) = M i m := by
    intro i m
    simp only [g]
    rw [coeff_single_subst ρ hρ0]
    simp only [hρ1, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [M]
  let h : σ → MvPowerSeries σ K := fun i => ∑ l, P i l • g l
  have hhR : ∀ i, h i ∈ coeffsInSubring R σ := fun i => sum_smul_mem_coeffsInSubring R _ _ _ (hPR i) hgR
  have hh : ∀ i, CoeffsVanishBelow 2 (h i - X i) := by
    intro i d hd
    rcases Nat.lt_or_ge d.degree 1 with h0 | h1
    · have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst this
      rw [map_sub, show coeff 0 (X i : MvPowerSeries σ K) = 0 by simp, sub_zero]
      simp only [h, map_sum, coeff_smul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [coeff_zero_eq_constantCoeff_apply, hg0, mul_zero]
    · obtain ⟨m, rfl⟩ := exists_eq_single_of_degree_eq_one (show d.degree = 1 by omega)
      simp only [h, map_sub, map_sum, coeff_smul, hg1, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
      rw [← Matrix.mul_apply, hPM, Matrix.one_apply]
      rcases eq_or_ne i m with rfl | hne
      · simp
      · simp [hne, hne.symm]
  obtain ⟨e, heR, he0, he⟩ := exists_subst_eq_X_of_coeffsVanishBelow_two_sub_X R h hh hhR
  have hes : HasSubst e := hasSubst_of_constantCoeff_zero he0
  let lin : σ → MvPowerSeries σ K := fun l => ∑ n, P l n • X n
  have hlin0 : ∀ l, constantCoeff (lin l) = 0 := fun l => by simp [lin]
  have hlinR : ∀ l, lin l ∈ coeffsInSubring R σ := fun l => sum_smul_mem_coeffsInSubring R _ _ _ (hPR l) (X_mem_coeffsInSubring R)
  have hlins : HasSubst lin := hasSubst_of_constantCoeff_zero hlin0
  let d : σ → MvPowerSeries σ K := fun m => subst lin (e m)
  have hdR : ∀ m, d m ∈ coeffsInSubring R σ := fun m => subst_mem_coeffsInSubring R hlins hlinR (heR m)
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m =>
    constantCoeff_subst_eq_zero hlins hlin0 (he0 m)
  have hds : HasSubst d := hasSubst_of_constantCoeff_zero hd0
  have hgh : ∀ i, g i = ∑ l, M i l • h l := fun i => by
    simp only [h]; rw [sum_smul_sum_smul_eq_mul, hMP, sum_one_smul_eq]
  have hdg : ∀ i, subst d (g i) = X i := by
    intro i
    have : subst d (g i) = subst lin (subst e (g i)) := by
      rw [subst_comp_subst_apply hes hlins]
    rw [this, hgh, subst_sum_smul hes]
    simp only [he]
    rw [subst_sum_smul hlins]
    simp only [subst_X hlins, lin]
    rw [sum_smul_sum_smul_eq_mul, hMP, sum_one_smul_eq]
  let c' : σ' → MvPowerSeries σ K := fun j => subst d (ρ j)
  refine ⟨c', fun j => subst_mem_coeffsInSubring R hds hdR (hρR j),
    fun j => constantCoeff_subst_eq_zero hds hd0 (hρ0 j), ?_⟩
  intro F
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc's : HasSubst c' :=
    hasSubst_of_constantCoeff_zero fun j => constantCoeff_subst_eq_zero hds hd0 (hρ0 j)
  rw [subst_comp_subst_apply hcs hc's]
  have : (fun i => subst c' (c i)) = X := by
    funext i
    show subst (fun j => subst d (ρ j)) (c i) = X i
    rw [← subst_comp_subst_apply hρs hds]
    exact hdg i
  rw [this, subst_self]; rfl
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end SubstitutionInverse

section AlgebraicIndependenceOfJacobian

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

theorem algebraicIndependent_of_det_coeff_single_ne_zero {L : Type*} [Field L] {σ σ' : Type*} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ')
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0) :
    AlgebraicIndependent L F := by
  classical
  let c : σ → L := fun i => constantCoeff (F i)
  let F' : σ → MvPowerSeries σ' L := fun i => F i - C (c i)
  have hF'0 : ∀ i, constantCoeff (F' i) = 0 := fun i => by simp [F', c]
  have hlin : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F' i)) =
      Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i) := by
    ext i l; simp [F', coeff_C]
  obtain ⟨c', -, -, hc'⟩ := exists_leftInverse_subst_of_det_inv_mem (⊤ : Subring L) F' a (fun i d => Subring.mem_top _) hF'0
    (by rw [hlin]; exact ⟨Subring.mem_top _, hdet, Subring.mem_top _⟩)
  have hinj' : Function.Injective
      (MvPolynomial.aeval F' : MvPolynomial σ L →ₐ[L] MvPowerSeries σ' L) := by
    intro p q hpq
    have h1 : ∀ p : MvPolynomial σ L,
        subst c' (MvPolynomial.aeval F' p) = (p : MvPowerSeries σ L) :=
      fun p => by rw [← subst_coe, hc']
    have := congrArg (subst c') hpq
    rw [h1, h1] at this
    exact MvPolynomial.coe_injective _ _ this
  let T : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)
  let T' : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c i)
  have hTT : T'.comp T = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [T, T']
  have hcomp : (MvPolynomial.aeval F').comp T = MvPolynomial.aeval F := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [T, F', c, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C]
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_add_cancel]
  unfold AlgebraicIndependent
  intro p q hpq
  have h2 : MvPolynomial.aeval F' (T p) = MvPolynomial.aeval F' (T q) := by
    rw [← AlgHom.comp_apply, hcomp, hpq, ← hcomp, AlgHom.comp_apply]
  have h3 := congrArg T' (hinj' h2)
  rwa [← AlgHom.comp_apply, hTT, ← AlgHom.comp_apply, hTT, AlgHom.id_apply,
    AlgHom.id_apply] at h3
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end AlgebraicIndependenceOfJacobian

end AlgebraicIndependenceOfJacobian

section LinearCoeffDeterminant

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem InverseSubstitution.exists_leftInverse_subst_of_isUnitIn_det : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K) (a : σ → σ'), HasZeroConstantCoeffIn R c →
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i))) →
    ∃ c' : σ' → MvPowerSeries σ K, HasZeroConstantCoeffIn R c' ∧ ∀ F : MvPowerSeries σ K, subst c' (subst c F) = F := by
  intro K _ _ σ σ' _ _ _ R c a hc hU
  obtain ⟨c', h1, h2, h3⟩ := InverseSubstitution.exists_leftInverse_subst_of_det_inv_mem R.toSubring c a (fun i => (hc i).1) (fun i => (hc i).2) hU
  exact ⟨c', fun j => ⟨h1 j, h2 j⟩, h3⟩

theorem InverseSubstitution.algebraicIndependent_of_linearCoeffDet_ne_zero : ∀ {L : Type u} [Field L] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ'),
    Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0 → AlgebraicIndependent L F :=
  fun F a h => InverseSubstitution.algebraicIndependent_of_det_coeff_single_ne_zero F a h

theorem InverseSubstitution.exists_algEquiv_eq_coeffLinearExtension : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ →
    ∃ θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K, (∀ F, θ F = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffLinearExtension τ F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, Preserves τ S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F :=
  fun τ hτ => InverseSubstitution.exists_algEquiv_eq_coeffLinearExtension_of_isConstantCoeffSection τ hτ

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end LinearCoeffDeterminant

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem powerSeriesHomExtensionLaws_of_powerSeriesMapProperties (hA : PowerSeriesMapProperties k) : PowerSeriesHomExtensionLaws k :=
  ⟨PowerSeriesHomExtension.eq_of_generatesOverPthPowers k, PowerSeriesHomExtension.exists_powerSeriesHom_extending k, PowerSeriesHomExtension.algHom_ext_of_adjoin_eq_top k, InverseSubstitution.exists_leftInverse_subst_of_isUnitIn_det k, InverseSubstitution.algebraicIndependent_of_linearCoeffDet_ne_zero, InverseSubstitution.exists_algEquiv_eq_coeffLinearExtension k,
    PowerSeriesHomExtension.eq_subst_of_translates k, PowerSeriesHomExtension.isGroupLaw_of_translates k hA,
    fun S φ ψ h1 h2 h3 => PowerSeriesHomExtension.primeSubfieldAlgHom_ext_of_adjoin_eq_top S φ ψ h1 h2 h3⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
