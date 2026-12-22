module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCube
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LaurentMonomialUnitMultiples
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets

@[expose] public section

section SubstitutionCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeff_subst_mem_spanIn_coeff_degree_le {σ σ' : Type} [Finite σ] {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K) (hc : HasZeroConstantCoeffIn (R : Set K) c) (e : σ' →₀ ℕ) :
    coeff e (subst c F) ∈
      spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree e ∧ g = coeff d F} := by
  classical
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero (fun i => (hc i).2)
  have hord : ∀ d : σ →₀ ℕ,
      ((Finsupp.degree d : ℕ) : ℕ∞) ≤ (d.prod fun s n => c s ^ n).order := by
    intro d
    unfold Finsupp.prod
    refine le_trans ?_ (le_order_prod _ _)
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact Finset.sum_le_sum (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hc s).2)
  rw [coeff_subst ha]
  refine finsum_induction (fun x => x ∈ spanIn R _) (Submodule.zero_mem _)
    (fun x y hx hy => Submodule.add_mem _ hx hy) (fun d => ?_)
  show _ ∈ Submodule.span R _
  rw [smul_eq_mul, mul_comm]
  by_cases hd : Finsupp.degree d ≤ Finsupp.degree e
  · have h1 := FlattenedPowerSeries.hasCoeffsIn_finsuppProd_pow (fun i => (hc i).1) d e
    exact (Submodule.span R _).smul_mem (⟨_, h1⟩ : R) (Submodule.subset_span ⟨d, hd, rfl⟩)
  · have h0 : coeff e (d.prod fun s n => c s ^ n) = 0 := by
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (hord d)
      exact_mod_cast (lt_of_not_ge hd)
    rw [h0, zero_mul]
    exact Submodule.zero_mem _

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems

end SubstitutionCoeffs

section NormalizationCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mul_pow_mem_of_isIntegral {A : Subalgebra k K} (hA : IsFractionSubalgebra A) {x : K} (hx : IsIntegral A x) :
    ∃ d ∈ A, d ≠ 0 ∧ ∀ n : ℕ, d * x ^ n ∈ A := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  set m := p.natDegree
  have hf := fun i : ℕ => hA (x ^ i)
  choose a ha b hb hb0 hxab using hf
  refine ⟨∏ i ∈ Finset.range (m + 1), b i, Subalgebra.prod_mem _ (fun i _ => hb i),
    Finset.prod_ne_zero_iff.2 (fun i _ => hb0 i), ?_⟩
  have hlow : ∀ i ∈ Finset.range (m + 1), (∏ j ∈ Finset.range (m + 1), b j) * x ^ i ∈ A := by
    intro i hi
    rw [← Finset.mul_prod_erase _ _ hi, mul_comm (b i), mul_assoc, hxab i, mul_div_cancel₀ _ (hb0 i)]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun j _ => hb j)) (ha i)
  intro n
  set q := (Polynomial.X ^ n : Polynomial A) %ₘ p
  have hq : Polynomial.aeval x q = x ^ n := by
    have h := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial A) p
    have h2 := congrArg (Polynomial.aeval x) h
    have hp' : Polynomial.aeval x p = 0 := by rw [Polynomial.aeval_def]; exact hp
    rw [map_add, map_mul, hp', zero_mul, add_zero] at h2
    simpa using h2
  have hdeg : q.natDegree < m + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hpm)
  rw [← hq, Polynomial.aeval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun i hi => ?_)
  rw [Algebra.smul_def, mul_left_comm]
  exact Subalgebra.mul_mem _ (by simp) (hlow i hi)

theorem hasCoeffsIn_of_mem_spec_normalization (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ)
    (A R z : Subalgebra k K) (hτ : IsConstantCoeffSection τ) (hz : IsPoint z) (hA : IsFractionSubalgebra A)
    (hAz : ∀ f ∈ A, HasCoeffsIn (z : Set K) (τ f)) (hR : R ∈ spec (GlobalPresentations.normalization A)) (hRz : R ≤ z) :
    ∀ f ∈ R, HasCoeffsIn (z : Set K) (τ f) := by
  obtain ⟨-, hzn, -, hzN, -⟩ := hB.pt hz
  have hint : ∀ x ∈ {x : K | IsIntegral A x}, HasCoeffsIn (z : Set K) (τ x) := by
    intro x hx
    obtain ⟨d, hd, hd0, hdn⟩ := exists_mul_pow_mem_of_isIntegral hA hx
    have hD : τ d ≠ 0 := by
      intro h
      apply hd0
      rw [← hτ d, h, map_zero]
    refine hK.cic hzN hzn hD (fun n => ?_)
    rw [← map_pow, ← map_mul]
    exact hAz _ (hdn n)
  have hnorm : ∀ x ∈ GlobalPresentations.normalization A, HasCoeffsIn (z : Set K) (τ x) := hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ hint
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro f hf
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc f hf
  have hbz : IsUnitIn z b := ⟨hRz hbU.1, hbU.2.1, hRz hbU.2.2⟩
  have hτb := hnorm b hb
  have hc : constantCoeff (τ b) = b := hτ b
  obtain ⟨hinv, hmul⟩ := FlattenedPowerSeries.hasCoeffsIn_inv_of_isUnitIn_constantCoeff (R := z) hτb (by rw [hc]; exact hbz)
  have hbinv : τ b⁻¹ = (τ b)⁻¹ := by
    have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hbU.2.1, map_one]
    calc τ b⁻¹ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [← mul_assoc, mul_comm (τ b)⁻¹, hmul, one_mul]
      _ = (τ b)⁻¹ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, hbinv, FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries]
  exact Subring.mul_mem _ ((FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries z _).1 (hnorm a ha)) ((FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries z _).1 hinv)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems

end NormalizationCoeffs

section LogCoordinateTranslation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem translates_logCoords_iff {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (τ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d)) :
    Translates τ (logCoords e y W) (logCoordFlags r c d) X 1 ↔
      (∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (Sum.inl i))) ∧
      (∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i))) ∧
      (∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i))) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa [logCoords, logCoordFlags] using h (Sum.inl i)
    · simpa [logCoords, logCoordFlags] using h (Sum.inr (Sum.inl i))
    · simpa [logCoords, logCoordFlags] using h (Sum.inr (Sum.inr i))
  · rintro ⟨h1, h2, h3⟩ (i | i | i)
    · simpa [logCoords, logCoordFlags] using h1 i
    · simpa [logCoords, logCoordFlags] using h2 i
    · simpa [logCoords, logCoordFlags] using h3 i

theorem isLogCoordinateSystem_of_isLogTaylorTranslation (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (π : IdealSheaf k K) (R : Subalgebra k K)
    (c : LogCoordinates R (π R)) (hR : IsPoint R) (hπ : π R ⊆ R) (τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hmove : IsConstantCoeffSection τ) (hT : IsLogTaylorTranslation c 1 τ) (hk : Preserves τ (R : Set K)) :
    IsLogCoordinateSystem π R (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ := by
  have htr : Translates τ (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) X 1 := (translates_logCoords_iff _ _ _ τ).2 hT
  have hQR : ∀ a ∈ c.Q, LogCharts.laurentMonomial c.e a ∈ R := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; simp [LogCharts.laurentMonomial, one_mem]
    · have : LogCharts.laurentMonomial c.e a ∈ nonUnitsIn R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
      exact this.1
  obtain ⟨a₀, -, hb, hrad⟩ := c.bdry
  have hMono := laurentMonomial_mem_monomials π R c.e c.Q a₀ hQR hπ hb hrad
  refine ⟨hmove, htr, Desingularization.LogResolution.FFiniteRings.PDegree.isPGenerating_top_of_pBasis c.dim.1 _ (hLogCoordIsPBasis K π R hR c).2, ?_, hk, ?_, ?_,
    RationalScaling.isRationalAt_of_isTaylorMap τ ⟨hmove, hT⟩ (hLogCoordIsPBasis K π R hR c).1 fun m hm => (hMonomialDivisorEqUnitMulMonomial K π R hR c m hm).imp fun _ h => h.2⟩
  · simpa [Fintype.card_sum, add_assoc] using c.dim
  · intro m hm
    obtain ⟨a, -, hu⟩ := hMonomialDivisorEqUnitMulMonomial K π R hR c m hm
    have h := isUnitMultiple_mul (isUnitMultiple_of_isUnitIn hmove hk hu) (isUnitMultiple_laurentMonomial c.e (fun i => isUnitMultiple_of_eq_C_mul_one_add_X (Sum.inl i) (hT.1 i)) a)
    rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a)] at h
  · rintro (i | i | i)
    · simp only [logCoordFlags, logCoords, Sum.elim_inl, if_true]
      obtain ⟨a, ha, b, hb', hab⟩ := exists_sub_eq_of_closure_eq_top c.gen (Pi.single i 1)
      refine ⟨_, hMono a ha, _, hMono b hb', ?_⟩
      rw [← laurentMonomial_sub, ← hab, laurentMonomial_single]
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      have : c.y i ∈ nonUnitsIn R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
      exact this.1
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      have := Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift c.dim.1 c.res i
      rw [MvPolynomial.aeval_X] at this
      exact this.1

theorem exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (π : IdealSheaf k K)
    (y : Subalgebra k K) (c : LogCoordinates y (π y)) (hy : IsPoint y) (hπ : π y ⊆ y) :
    (∃ τ₀, IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ₀ →
      (IsLogTaylorTranslation c 1 τ₀ ↔ IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) := by
  obtain ⟨τ, hτ0, hT, hkeep⟩ := (hTP K π y hy c).1 1
  have hk : Preserves τ (y : Set K) := hkeep (one_mem y)
  refine ⟨⟨τ, isLogCoordinateSystem_of_isLogTaylorTranslation hLogCoordIsPBasis hMonomialDivisorEqUnitMulMonomial π y c hy hπ τ hτ0 hT hk⟩, fun τ₀ hmove => ⟨fun h => ?_, fun L => ?_⟩⟩
  · have heq : τ₀ = τ := (hTP K π y hy c).2 τ₀ τ hmove hτ0 (fun i => by rw [h.1 i, hT.1 i])
      (fun i => by rw [h.2.1 i, hT.2.1 i]) (fun i => by rw [h.2.2 i, hT.2.2 i])
    subst heq
    exact isLogCoordinateSystem_of_isLogTaylorTranslation hLogCoordIsPBasis hMonomialDivisorEqUnitMulMonomial π y c hy hπ τ₀ hmove h hk
  · exact (translates_logCoords_iff _ _ _ τ₀).1 L.tr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems

end LogCoordinateTranslation

section LogCoordinatesPthPowers

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem generatesOverPthPowers_logCoords_of_isAffineChart {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (A : Subalgebra k K) (hA : GlobalPresentations.IsAffineChart A)
    (hG : IsPGenerating A ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W)) : GeneratesOverPthPowers k (logCoords e y W) :=
  isPGenerating_top_of_laurentMonomial_union hG hA.2.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems

end LogCoordinatesPthPowers

section LogChartCoordinates

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_div {R : Subalgebra k K} {u v : K} (hu : IsUnitIn R u) (hv : IsUnitIn R v) : IsUnitIn R (u / v) := by
  refine ⟨?_, div_ne_zero hu.2.1 hv.2.1, ?_⟩
  · rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hu.1 hv.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hv.1 hu.2.2

theorem exists_preserves_isLogCoordinateSystem_logCoords_of_isLogChart (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialDivUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
    (hL : LogCharts.IsLogChart π A e Q y W a₀) :
    ∃ τ₀ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d), Preserves τ₀ (A : Set K) ∧
      ∀ R ∈ spec A, π R ⊆ R → IsLogCoordinateSystem π R (logCoords e y W) (logCoordFlags r c d) τ₀ := by
  obtain ⟨hA, -, -, hgen, hPG, hdeg, -, hb, hrad⟩ := id hL
  obtain ⟨τ, ⟨hτ0, he, hy, hW⟩, hkeep⟩ := (hLogChartTaylorMapExistsUnique K π A r c d e Q y W a₀ hL).1 1
  have hkA : Preserves τ (A : Set K) := hkeep (one_mem A)
  refine ⟨τ, hkA, fun R hR hπ => ?_⟩
  have hRpt : IsPoint R := ⟨A, hA, hR⟩
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hkR : Preserves τ (R : Set K) := hK.kloc τ hτ0 hkA hloc
  have hPR : ∀ f ∈ ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W), f ∈ R :=
    fun f hf => hloc.1 (hPG.2.1 hf)
  obtain ⟨C, φ, hφs, -, -, hφu, hrep⟩ := hCG K π A r c d e Q y W a₀ hL R hR
  obtain ⟨τ', hτ'0, hT', -⟩ := (hTP K π R hRpt C).1 1
  obtain ⟨cc, hcc, -⟩ := hrep τ τ' ⟨hτ0, he, hy, hW⟩ ⟨hτ'0, hT'.1, hT'.2.1, hT'.2.2⟩
  have hQR : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ R := fun a ha =>
    hPR _ (Or.inl (Or.inl ⟨a, ha, rfl⟩))
  have hMono := laurentMonomial_mem_monomials π R e Q a₀ hQR hπ hb (hrad R hR)
  refine ⟨hτ0, (translates_logCoords_iff e y W τ).2 ⟨he, hy, hW⟩, generatesOverPthPowers_logCoords_of_isAffineChart e Q y W A hA hPG, ?_, hkR, ?_, ?_,
    RationalScaling.isRationalAt_of_isTaylorMap τ ⟨hτ0, he, hy, hW⟩ (Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.of_le_of_forall_eq_div hPG hloc.1 fun f hf => by
      obtain ⟨a, ha, b, hb, hu, e⟩ := hloc.2 f hf
      exact ⟨a, ha, b, hb, hu.2.2, e⟩) fun m hm => by
      obtain ⟨a', -, hu⟩ := hMonomialDivUnitMulMonomial K π R hRpt C m hm
      obtain ⟨a, rfl⟩ := hφs a'
      refine ⟨a, ?_⟩
      have h1 := isUnitIn_div hu (hφu a)
      have hc0 := laurentMonomial_ne_zero C.e (φ a)
      have he0 := laurentMonomial_ne_zero e a
      rwa [show m / LogCharts.laurentMonomial C.e (φ a) / (LogCharts.laurentMonomial e a / LogCharts.laurentMonomial C.e (φ a)) = m / LogCharts.laurentMonomial e a by field_simp] at h1⟩
  · simpa [Fintype.card_sum, add_assoc] using hdeg
  · intro m hm
    obtain ⟨a', -, hu⟩ := hMonomialDivUnitMulMonomial K π R hRpt C m hm
    obtain ⟨a, rfl⟩ := hφs a'
    have h1 := isUnitMultiple_mul (isUnitMultiple_of_isUnitIn hτ0 hkR (isUnitIn_div hu (hφu a)))
      (isUnitMultiple_laurentMonomial e (fun i => isUnitMultiple_of_eq_C_mul_one_add_X (Sum.inl i) (he i)) a)
    have hc0 := laurentMonomial_ne_zero C.e (φ a)
    have he0 := laurentMonomial_ne_zero e a
    have hm0 : m / LogCharts.laurentMonomial C.e (φ a) / (LogCharts.laurentMonomial e a / LogCharts.laurentMonomial C.e (φ a)) * LogCharts.laurentMonomial e a = m := by
      field_simp
    rwa [hm0] at h1
  · rintro (i | i | i)
    · simp only [logCoordFlags, logCoords, Sum.elim_inl, if_true]
      obtain ⟨a, ha, b, hb', hab⟩ := exists_sub_eq_of_closure_eq_top hgen (Pi.single i 1)
      refine ⟨_, hMono a ha, _, hMono b hb', ?_⟩
      rw [← laurentMonomial_sub, ← hab, laurentMonomial_single]
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hPR _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      exact hPR _ (Or.inr ⟨i, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems

end LogChartCoordinates

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem forall_exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (y : Subalgebra k K) (c : LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ₀ → (IsLogTaylorTranslation c 1 τ₀ ↔ IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) := by
  intro K _ _ π y c hy hπ _
  exact exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff hTP hLogCoordIsPBasis hMonomialDivisor π y c hy hπ

theorem exists_preserves_isLogCoordinateSystem_of_isLogChart (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsLogChart π A e Q y W a₀ →
    ∃ τ₀ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d), Preserves τ₀ A ∧ ∀ R ∈ spec A, π R ⊆ R → IsLogCoordinateSystem π R (logCoords e y W) (logCoordFlags r c d) τ₀ := by
  intro K _ _ π A r c d e Q y W a₀ hL
  exact exists_preserves_isLogCoordinateSystem_logCoords_of_isLogChart hLogChartTaylorMapExistsUnique hCG hTP hMonomialDivisor hB hK π A e Q y W a₀ hL

theorem forall_hasCoeffsIn_of_mem_spec_normalization (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (A R z : Subalgebra k K), IsConstantCoeffSection τ →
    IsPoint z → IsFractionSubalgebra A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ spec (GlobalPresentations.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f) := by
  intro K _ _ σ _ τ A R z hτ hz hA hAz hR hRz
  exact hasCoeffsIn_of_mem_spec_normalization hK hB τ A R z hτ hz hA hAz hR hRz

theorem forall_coeff_subst_mem_spanIn_coeff_degree_le :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasZeroConstantCoeffIn R c → ∀ d', coeff d' (subst c F) ∈
      spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F} := by
  intro K _ _ σ σ' _ R c F hc d'
  exact coeff_subst_mem_spanIn_coeff_degree_le c F hc d'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
