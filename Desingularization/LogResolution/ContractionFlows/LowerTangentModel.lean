module

public import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
public import Desingularization.LogResolution.ContractionFlows.FinitePBasisDimension
public import Desingularization.LogResolution.ContractionFlows.BaseVariableInclusion
public import Desingularization.LogResolution.ContractionFlows.RemainderMonomialDecomposition
public import Desingularization.LogResolution.IsometricExtensions.FormalInverseSubst
public import Desingularization.LogResolution.IsometricExtensions.SeparableLinearDerivation
public import Desingularization.LogResolution.PolydiscSubstitutions.RelativePBasis
public import Desingularization.LogResolution.ContractionFlows.IteratedFrobeniusInverse
public import Desingularization.LogResolution.UniformizationStates.FinitePBasis
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ValuationTrivialOnConstants
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis

@[expose] public section

section DescentAlongSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem norm_coeff_inv_le [Finite σ] (g : MvPowerSeries σ P) (h0 : constantCoeff g ≠ 0)
    (hg : ∀ I, ‖coeff I g‖ ≤ ‖constantCoeff g‖) : ∀ I, ‖coeff I g⁻¹‖ ≤ ‖constantCoeff g‖⁻¹ := by
  classical
  intro I
  induction I using WellFoundedLT.induction with
  | _ I ih =>
  rw [coeff_inv]
  split_ifs with hI
  · rw [norm_inv]
  · rw [norm_mul, norm_neg, norm_inv]
    have hsum : ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal I,
        if x.2 < I then coeff x.1 g * coeff x.2 g⁻¹ else 0‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
      split_ifs with hx
      · rw [norm_mul]
        calc _ ≤ ‖constantCoeff g‖ * ‖constantCoeff g‖⁻¹ :=
              mul_le_mul (hg _) (ih _ hx) (norm_nonneg _) (norm_nonneg _)
          _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)
      · simp
    calc _ ≤ ‖constantCoeff g‖⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (norm_nonneg _))
      _ = _ := mul_one _
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n : ℕ}

def LiftsToBddSubst (M : IntermediateField k K) (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (C : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (x : K) : Prop :=
  ∃ hx : x ∈ M, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Φ ⟨x, hx⟩ = subst C g

variable {M : IntermediateField k K} {Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {C : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

theorem hasSubst_of_isCoeffwiseInjectiveSubst (hC : IsCoeffwiseInjectiveSubst C) : HasSubst C :=
  hasSubst_of_constantCoeff_zero fun m => (hC.1 m).2

theorem eq_of_subst_eq_of_isCoeffwiseInjectiveSubst (hC : IsCoeffwiseInjectiveSubst C) {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g')
    (h : subst C g = subst C g') : g = g' := by
  have hs := hasSubst_of_isCoeffwiseInjectiveSubst hC
  rw [← sub_eq_zero]
  ext I
  obtain ⟨I', hI'⟩ := hC.2 (g - g') (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hg') I
  rw [subst_sub hs, h, sub_self, map_zero, norm_zero] at hI'
  simpa using norm_le_zero_iff.1 hI'

theorem liftsToBddSubst_add (hC : IsCoeffwiseInjectiveSubst C) {x y : K} (hx : LiftsToBddSubst M Φ C x) (hy : LiftsToBddSubst M Φ C y) :
    LiftsToBddSubst M Φ C (x + y) := by
  obtain ⟨hx, g, hg, e⟩ := hx
  obtain ⟨hy, g', hg', e'⟩ := hy
  refine ⟨M.add_mem hx hy, g + g', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hg hg', ?_⟩
  rw [subst_add (hasSubst_of_isCoeffwiseInjectiveSubst hC), ← e, ← e', ← map_add]
  rfl

theorem liftsToBddSubst_mul (hC : IsCoeffwiseInjectiveSubst C) {x y : K} (hx : LiftsToBddSubst M Φ C x) (hy : LiftsToBddSubst M Φ C y) :
    LiftsToBddSubst M Φ C (x * y) := by
  obtain ⟨hx, g, hg, e⟩ := hx
  obtain ⟨hy, g', hg', e'⟩ := hy
  refine ⟨M.mul_mem hx hy, g * g', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg', ?_⟩
  rw [subst_mul (hasSubst_of_isCoeffwiseInjectiveSubst hC), ← e, ← e', ← map_mul]
  rfl

theorem liftsToBddSubst_algebraMap (hC : IsCoeffwiseInjectiveSubst C) (c : k) : LiftsToBddSubst M Φ C (algebraMap k K c) := by
  refine ⟨M.algebraMap_mem c, MvPowerSeries.C (algebraMap k P c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _, ?_⟩
  rw [subst_C]
  have : (⟨algebraMap k K c, M.algebraMap_mem c⟩ : M) = algebraMap k M c := rfl
  rw [this, Φ.commutes, MvPowerSeries.algebraMap_apply]

theorem liftsToBddSubst_inv (hC : IsCoeffwiseInjectiveSubst C) (η : K →ₐ[k] P)
    (hconst : ∀ h : M, constantCoeff (Φ h) = η h) (hcontr : ∀ (h : M) I, ‖coeff I (Φ h)‖ ≤ ‖η h‖)
    {x : K} (hx : LiftsToBddSubst M Φ C x) : LiftsToBddSubst M Φ C x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [_root_.inv_zero]
    simpa using liftsToBddSubst_algebraMap (M := M) (Φ := Φ) hC 0
  obtain ⟨hxM, g, hg, e⟩ := hx
  have hs := hasSubst_of_isCoeffwiseInjectiveSubst hC
  have hg0 : constantCoeff g = η x := by
    rw [← constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hC.1 m).2) g, ← e, hconst]
  have hηx : η x ≠ 0 := by
    intro h
    apply hx0
    exact (injective_iff_map_eq_zero η).1 η.toRingHom.injective x h
  have hb : ∀ I, ‖coeff I g‖ ≤ ‖constantCoeff g‖ := by
    intro I
    obtain ⟨I', hI'⟩ := hC.2 g hg I
    rw [← e] at hI'
    rw [hg0]
    exact hI'.trans (hcontr _ I')
  have hinvB := norm_coeff_inv_le g (hg0 ▸ hηx) hb
  refine ⟨M.inv_mem hxM, g⁻¹, ⟨_, hinvB⟩, ?_⟩
  have h1 : subst C g * subst C g⁻¹ = 1 := by
    rw [← subst_mul hs, MvPowerSeries.mul_inv_cancel g (hg0 ▸ hηx)]
    rw [show (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = MvPowerSeries.C 1 from (map_one _).symm, subst_C, map_one]
  have h2 : Φ ⟨x⁻¹, M.inv_mem hxM⟩ * Φ ⟨x, hxM⟩ = 1 := by
    rw [← map_mul]
    have : (⟨x⁻¹, M.inv_mem hxM⟩ * ⟨x, hxM⟩ : M) = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [this, map_one]
  calc Φ ⟨x⁻¹, M.inv_mem hxM⟩ = Φ ⟨x⁻¹, M.inv_mem hxM⟩ * (subst C g * subst C g⁻¹) := by
        rw [h1, mul_one]
    _ = subst C g⁻¹ := by rw [← mul_assoc, ← e, h2, one_mul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n : ℕ} {M : IntermediateField k K} {Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {C : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

def liftingField (hC : IsCoeffwiseInjectiveSubst C) (η : K →ₐ[k] P) (hconst : ∀ h : M, constantCoeff (Φ h) = η h)
    (hcontr : ∀ (h : M) I, ‖coeff I (Φ h)‖ ≤ ‖η h‖) : IntermediateField k K where
  carrier := {x | LiftsToBddSubst M Φ C x}
  mul_mem' := fun hx hy => liftsToBddSubst_mul hC hx hy
  one_mem' := by simpa using liftsToBddSubst_algebraMap (M := M) (Φ := Φ) hC 1
  add_mem' := fun hx hy => liftsToBddSubst_add hC hx hy
  zero_mem' := by simpa using liftsToBddSubst_algebraMap (M := M) (Φ := Φ) hC 0
  algebraMap_mem' := fun c => liftsToBddSubst_algebraMap hC c
  inv_mem' := fun _ hx => liftsToBddSubst_inv hC η hconst hcontr hx

variable (M' : IntermediateField k K) (hlift : ∀ x : M', LiftsToBddSubst M Φ C x)

noncomputable def descendedSeries (x : M') : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := Classical.choose (hlift x).2

theorem hasBoundedCoeffs_descendedSeries (x : M') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (descendedSeries M' hlift x) := (Classical.choose_spec (hlift x).2).1

theorem subst_descendedSeries (x : M') (hx : (x : K) ∈ M) : Φ ⟨x, hx⟩ = subst C (descendedSeries M' hlift x) :=
  (Classical.choose_spec (hlift x).2).2

theorem descendedSeries_eq_of_subst_eq (hC : IsCoeffwiseInjectiveSubst C) (x : M') {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hx : (x : K) ∈ M)
    (h : Φ ⟨x, hx⟩ = subst C g) : descendedSeries M' hlift x = g :=
  eq_of_subst_eq_of_isCoeffwiseInjectiveSubst hC (hasBoundedCoeffs_descendedSeries M' hlift x) hg (by rw [← subst_descendedSeries M' hlift x hx, h])

noncomputable def descendedAlgHom (hC : IsCoeffwiseInjectiveSubst C) : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P where
  toFun := descendedSeries M' hlift
  map_one' := by
    refine descendedSeries_eq_of_subst_eq M' hlift hC 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (hlift 1).1 ?_
    rw [show (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = MvPowerSeries.C 1 from (map_one _).symm, subst_C, map_one]
    exact map_one Φ
  map_mul' := fun x y => by
    refine descendedSeries_eq_of_subst_eq M' hlift hC (x * y) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_descendedSeries M' hlift x) (hasBoundedCoeffs_descendedSeries M' hlift y))
      (hlift (x * y)).1 ?_
    rw [subst_mul (hasSubst_of_isCoeffwiseInjectiveSubst hC), ← subst_descendedSeries M' hlift x (hlift x).1,
      ← subst_descendedSeries M' hlift y (hlift y).1, ← map_mul]; rfl
  map_zero' := by
    refine descendedSeries_eq_of_subst_eq M' hlift hC 0 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero (hlift 0).1 ?_
    rw [show (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = MvPowerSeries.C 0 from (map_zero _).symm, subst_C, map_zero]
    exact map_zero Φ
  map_add' := fun x y => by
    refine descendedSeries_eq_of_subst_eq M' hlift hC (x + y) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hasBoundedCoeffs_descendedSeries M' hlift x) (hasBoundedCoeffs_descendedSeries M' hlift y))
      (hlift (x + y)).1 ?_
    rw [subst_add (hasSubst_of_isCoeffwiseInjectiveSubst hC), ← subst_descendedSeries M' hlift x (hlift x).1,
      ← subst_descendedSeries M' hlift y (hlift y).1, ← map_add]; rfl
  commutes' := fun c => by
    show descendedSeries M' hlift (algebraMap k M' c) = algebraMap k (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c
    rw [MvPowerSeries.algebraMap_apply]
    refine descendedSeries_eq_of_subst_eq M' hlift hC _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hlift _).1 ?_
    rw [subst_C]
    have : (⟨((algebraMap k M' c : M') : K), (hlift (algebraMap k M' c)).1⟩ : M) =
        algebraMap k M c := rfl
    rw [this, Φ.commutes, MvPowerSeries.algebraMap_apply]

theorem subst_descendedAlgHom (hC : IsCoeffwiseInjectiveSubst C) (x : M') (hx : (x : K) ∈ M) :
    Φ ⟨x, hx⟩ = subst C (descendedAlgHom M' hlift hC x) := subst_descendedSeries M' hlift x hx

theorem descendedAlgHom_eq_of_subst_eq (hC : IsCoeffwiseInjectiveSubst C) (x : M') {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hx : (x : K) ∈ M)
    (h : Φ ⟨x, hx⟩ = subst C g) : descendedAlgHom M' hlift hC x = g := descendedSeries_eq_of_subst_eq M' hlift hC x hg hx h

theorem hasBoundedCoeffs_descendedAlgHom (hC : IsCoeffwiseInjectiveSubst C) (x : M') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (descendedAlgHom M' hlift hC x) := hasBoundedCoeffs_descendedSeries M' hlift x

theorem descendedAlgHom_constantCoeff_and_norm_coeff_le (hC : IsCoeffwiseInjectiveSubst C) (η : K →ₐ[k] P) (hconst : ∀ h : M, constantCoeff (Φ h) = η h)
    (hcontr : ∀ (h : M) I, ‖coeff I (Φ h)‖ ≤ ‖η h‖) (x : M') :
    constantCoeff (descendedAlgHom M' hlift hC x) = η x ∧ ∀ I, ‖coeff I (descendedAlgHom M' hlift hC x)‖ ≤ ‖η x‖ := by
  have hs := subst_descendedAlgHom M' hlift hC x (hlift x).1
  refine ⟨?_, fun I => ?_⟩
  · rw [← constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hC.1 m).2), ← hs, hconst]
  · obtain ⟨I', hI'⟩ := hC.2 _ (hasBoundedCoeffs_descendedAlgHom M' hlift hC x) I
    rw [← hs] at hI'
    exact hI'.trans (hcontr _ I')
end
end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

end DescentAlongSubstitution

section TangentModelInduction

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

theorem nonempty_tangentModelData_of_succ {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] (hFV : FiberSystemBaseChangeAndVolume k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] [PerfectRing P p]
    (η : K →ₐ[k] P) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K) {j : ℕ}
    (hj : j + 1 ≤ n) (S : TangentModelData p η t (j + 1)) {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P →ₐ[P] MvPowerSeries (Fin (j + 1)) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)}
    {N : ℕ} {c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P} (hTay : IsTaylorExpansionInCoords (DeckTransformations.baseMap S hj) T)
    (hVC : IsKernelCoordinates p (DeckTransformations.baseMap S hj) T (Fin.last j) N c)
    (hroot : ∀ (M' : IntermediateField k K), (∀ h ∈ S.M, h ^ p ^ N ∈ M') →
      ∀ Φ0 : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ h : M', constantCoeff (Φ0 h) = η h) →
        (∀ (h : M') I, ‖coeff I (Φ0 h)‖ ≤ ‖η h‖) →
        ∃ R : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, IsContractingPolydisc (⊥ : IntermediateField k S.M) (η.comp S.M.val) R ∧
          ∀ (h : S.M) (h' : M'), (h' : K) = (h : K) →
            R h = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (Φ0 h'))
    (hsub : ∀ (M' : IntermediateField k K) (a' : ℕ), (∀ g : K, g ^ p ^ a' ∈ M') →
      ∃ (y : Fin n → M') (Φ0 : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M'.val) Φ0 ∧
        IsRelativePBasis (⊥ : IntermediateField k M') y ∧ IsFiberSystem ⊥ y (η.comp M'.val) Φ0)
    (hzS : ∃ z : Fin n → S.M, IsFiberSystem ⊥ z (η.comp S.M.val) S.Φ) :
    Nonempty (TangentModelData p η t j) := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  have hq0 : 0 < p ^ N := Nat.pos_of_ne_zero hq
  obtain ⟨hcw, hkil, hbase⟩ := hVC
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hcw.1 m).2
  have hsc := hasSubst_of_constantCoeff_zero hc0
  set Sg : Set K := {x | (∃ m : Fin n, (m : ℕ) < j ∧ x = t m) ∨ ∃ h ∈ S.M, x = h ^ p ^ N} with hSg
  set M' : IntermediateField k K := IntermediateField.adjoin k Sg with hM'
  have hqM' : ∀ h ∈ S.M, h ^ p ^ N ∈ M' := fun h hh =>
    IntermediateField.subset_adjoin k Sg (Or.inr ⟨h, hh, rfl⟩)
  have htM' : ∀ m : Fin n, (m : ℕ) < j → t m ∈ M' := fun m hm =>
    IntermediateField.subset_adjoin k Sg (Or.inl ⟨m, hm, rfl⟩)
  have htS : ∀ m : Fin n, (m : ℕ) < j + 1 → t m ∈ S.M := fun m hm => S.base_mem ⟨m, hm⟩
  have hM'S : M' ≤ S.M := by
    rw [hM', IntermediateField.adjoin_le_iff]
    rintro x (⟨m, hm, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact htS m (by omega)
    · exact pow_mem hh _
  have hpow' : ∀ g : K, g ^ p ^ (S.a + N) ∈ M' := by
    intro g
    rw [pow_add, pow_mul]
    exact hqM' _ (S.pow_mem g)
  have hbase' : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M' := fun m => htM' m.1 m.2
  have hΦt : ∀ (m : Fin (j + 1)) (hx : t (Fin.castLE hj m) ∈ S.M),
      S.Φ ⟨t (Fin.castLE hj m), hx⟩ = DeckTransformations.baseToAll hj (DeckTransformations.baseMap S hj m) := by
    intro m hx
    exact eq_baseToAll_fiberCoeff_zero hj _ (S.base ⟨Fin.castLE hj m, m.2⟩)
  set CCq := baseFiberPowSubst hj c (p ^ N) with hCCq
  have hCw : IsCoeffwiseInjectiveSubst CCq := isCoeffwiseInjectiveSubst_baseFiberPowSubst hj c (p ^ N) hq0 hcw
  have hconstS : ∀ h : S.M, constantCoeff (S.Φ h) = η h := S.vc.const
  have hcontrS : ∀ (h : S.M) I, ‖coeff I (S.Φ h)‖ ≤ ‖η h‖ := S.vc.contr
  have H : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧ g ^ p ^ N = subst c g' :=
    fun g hg => (hkil _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hg _)).1 (isKilledByHasseDerivatives_pow T (Fin.last j) N g)
  have hlift0 : ∀ x ∈ Sg, LiftsToBddSubst S.M S.Φ CCq x := by
    rintro x (⟨m, hm, rfl⟩ | ⟨h, hh, rfl⟩)
    · have hm' : (⟨m, by omega⟩ : Fin (j + 1)) ≠ Fin.last j := by
        intro h'
        have := congrArg Fin.val h'
        simp at this
        omega
      obtain ⟨g, hg, -, hgβ⟩ := hbase ⟨m, by omega⟩ hm'
      refine ⟨htS m (by omega), DeckTransformations.baseToAll hj g, hasBoundedCoeffs_baseToAll hj hg, ?_⟩
      rw [subst_baseFiberPowSubst_baseToAll hj c _ hq0 hc0, ← hgβ]
      exact hΦt ⟨m, by omega⟩ (htS m (by omega))
    · refine ⟨pow_mem hh _, ?_⟩
      obtain ⟨G, hG, hGe⟩ := exists_pow_eq_subst_baseFiberPowSubst hj c N hcw H (S.Φ ⟨h, hh⟩) ⟨‖η h‖, hcontrS _⟩
      refine ⟨G, hG, ?_⟩
      have : (⟨h ^ p ^ N, pow_mem hh _⟩ : S.M) = ⟨h, hh⟩ ^ p ^ N := rfl
      rw [this, map_pow, hGe]
  have hM'LF : M' ≤ liftingField hCw η hconstS hcontrS := by
    rw [hM', IntermediateField.adjoin_le_iff]
    exact hlift0
  have hlift : ∀ x : M', LiftsToBddSubst S.M S.Φ CCq x := fun x => hM'LF x.2
  set Φ' := descendedAlgHom M' hlift hCw with hΦ'
  have hbaseΦ' : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ' ⟨t m.1, hbase' m⟩) := by
    intro m
    have hm' : (⟨m.1, by have := m.2; omega⟩ : Fin (j + 1)) ≠ Fin.last j := by
      intro h'
      have := congrArg Fin.val h'
      have := m.2
      simp at *
      omega
    obtain ⟨g, hg, hgO, hgβ⟩ := hbase ⟨m.1, by have := m.2; omega⟩ hm'
    have e : Φ' ⟨t m.1, hbase' m⟩ = DeckTransformations.baseToAll hj g := by
      refine descendedAlgHom_eq_of_subst_eq M' hlift hCw _ (hasBoundedCoeffs_baseToAll hj hg) (htS m.1 (by have := m.2; omega)) ?_
      rw [subst_baseFiberPowSubst_baseToAll hj c _ hq0 hc0, ← hgβ]
      exact hΦt ⟨m.1, by have := m.2; omega⟩ _
    rw [e]
    exact varsSubset_baseToAll_of_varsSubset_ne_last hj g hgO
  obtain ⟨y', Φ0, hΦ0, hy'rel, hy'fib⟩ := hsub M' (S.a + N) hpow'
  obtain ⟨z, hzfib⟩ := hzS
  obtain ⟨R, hRctr, hRid⟩ := hroot M' hqM' Φ0 hΦ0.const hΦ0.contr
  obtain ⟨τ, hτ, hτR⟩ := hzfib.univ P (AlgHom.id k P) (fun x => rfl) (Fin n) R
    (by rw [AlgHom.id_comp]; exact hRctr)
  have hτR' : ∀ h, R h = subst τ (S.Φ h) := fun h => by rw [hτR h]; congr 1
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hsτ := hasSubst_of_constantCoeff_zero hτ0
  have hw : ∀ m : Fin n, ∃ ρm : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, subst τ (CCq m) = expand (p ^ N) hq ρm := by
    intro m
    by_cases hm : (m : ℕ) < j + 1
    · have e1 : CCq m = DeckTransformations.baseToAll hj (c ⟨m, hm⟩) := by simp only [CCq, baseFiberPowSubst, dif_pos hm]
      rw [e1, subst_baseToAll hj τ hτ0]
      refine exists_subst_eq_expand_of_isKilledByHasseDerivatives hTay (Fin.last j) N (c ⟨m, hm⟩) ?_ (fun l => τ (Fin.castLE hj l))
        (fun l => hτ0 _) ?_
      · exact (hkil _ ⟨1, (hcw.1 _).1⟩).2 ⟨X ⟨m, hm⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _, (subst_X hsc _).symm⟩
      · intro l hl
        have hlj : ((Fin.castLE hj l : Fin n) : ℕ) < j := by
          have h1 : (l : ℕ) ≠ j := fun h => hl (Fin.ext (by simp [h]))
          have := l.2
          simp only [Fin.val_castLE]
          omega
        refine ⟨Φ0 ⟨t (Fin.castLE hj l), htM' _ hlj⟩, ?_⟩
        rw [← subst_baseToAll hj τ hτ0, ← hΦt l (htS _ (by omega)), ← hτR',
          hRid _ ⟨t (Fin.castLE hj l), htM' _ hlj⟩ rfl]
    · have e1 : CCq m = X m ^ p ^ N := by simp only [CCq, baseFiberPowSubst, dif_neg hm]
      refine ⟨map (iterateFrobenius P p N) (τ m), ?_⟩
      rw [e1, subst_pow hsτ, subst_X hsτ, pow_pow_eq_expand_map_iterateFrobenius (p := p) N]
  choose ρ hρ using hw
  have hρ0 : ∀ m, constantCoeff (ρ m) = 0 := by
    intro m
    have h1 := congrArg constantCoeff (hρ m)
    rw [constantCoeff_expand, constantCoeff_subst_of_constantCoeff_eq_zero hτ0] at h1
    rw [← h1]
    exact (hCw.1 m).2
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hρint : ∀ a b, ‖coeff (Finsupp.single b 1) (ρ a)‖ ≤ 1 := by
    intro a b
    rw [← coeff_expand_smul (p ^ N) hq (ρ a), ← hρ a]
    exact coeffNormLeOne_subst hτ0 (fun m => (hτ m).1) (hCw.1 a).1 _
  have hfac : ∀ h : M', Φ0 h = subst ρ (Φ' h) := by
    intro h
    apply expand_injective (p ^ N) hq
    rw [← hRid ⟨h, hM'S h.2⟩ h rfl, hτR', subst_descendedAlgHom M' hlift hCw h (hM'S h.2)]
    rw [subst_comp_subst_apply (hasSubst_of_isCoeffwiseInjectiveSubst hCw) hsτ, expand_subst (p ^ N) hq hsρ]
    congr 1
    funext m
    exact hρ m
  have hlin : ‖jacobianAtOrigin (fun a => Φ0 (y' a))‖ ≤ ‖jacobianAtOrigin (fun a => Φ' (y' a))‖ := by
    have e : (fun a => Φ0 (y' a)) = fun a => subst ρ (Φ' (y' a)) := funext fun a => hfac _
    rw [e, VirtualCoordinateFiberSystem.jacobianAtOrigin_subst _ _ (fun i => VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hρ0 i)), norm_mul]
    have : ‖jacobianAtOrigin ρ‖ ≤ 1 := norm_det_le_one _ (fun a b => by simpa using hρint a b)
    calc _ ≤ ‖jacobianAtOrigin (fun a => Φ' (y' a))‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _
  have hctr' : IsContractingPolydisc (⊥ : IntermediateField k M') (η.comp M'.val) Φ' := by
    refine ⟨fun h => (descendedAlgHom_constantCoeff_and_norm_coeff_le M' hlift hCw η hconstS hcontrS h).1,
      fun h I => (descendedAlgHom_constantCoeff_and_norm_coeff_le M' hlift hCw η hconstS hcontrS h).2 I, fun b hb => ?_⟩
    obtain ⟨c0, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, AlgHom.commutes]
  have hSm' := FinitePBasisDimension.cardLtResidueField_range_comp η M'.val hSm
  have hFV1 := hFV (↥M') P n ⊥ y' (η.comp M'.val) Φ0 hBig hy'rel hy'fib hSm'
  have hfib' : IsFiberSystem ⊥ y' (η.comp M'.val) Φ' := (hFV1.2.2.1 Φ' hctr').2 hlin
  have hFV2 := hFV (↥M') P n ⊥ y' (η.comp M'.val) Φ' hBig hy'rel hfib' hSm'
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M'.val) Φ' := hFV2.2.2.2 rfl Φ0 hΦ0
  exact ⟨⟨M', S.a + N, hpow', hbase', Φ', hvc', hbaseΦ'⟩⟩
end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

end TangentModelInduction

section VirtualCoordinates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

section
variable {k : Type u} [Field k] {p : ℕ}

lemma isSeparatingBasis_of_isRelativePBasis_bot [PerfectField k] {L : Type u} [Field L] [Algebra k L] {n : ℕ} {y : Fin n → L}
    (h : IsRelativePBasis (⊥ : IntermediateField k L) y) : IsSeparatingBasis k y :=
  Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isPBasis_of_isRelativePBasis_bot h

lemma exists_fin_isRelativePBasis_of_isRelativePBasis_sum [PerfectField k] {L : Type u} [Field L] [Algebra k L] {n : ℕ} (F : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 → L)
    (hF : IsRelativePBasis (⊥ : IntermediateField k L) F) :
    ∃ y : Fin n → L, IsSeparatingBasis k y ∧ IsRelativePBasis (⊥ : IntermediateField k L) y := by
  let f : Fin n → Desingularization.NonarchimedeanAnalysis.FinBelow n 0 ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 := fun i => Sum.inr ⟨i, Nat.zero_le _⟩
  have hf : Function.Injective f := fun i j hij => by
    simp only [f, Sum.inr.injEq, Subtype.mk.injEq] at hij
    exact hij
  have hfs : Function.Surjective f := by
    rintro (m | m)
    · exact absurd m.2 (Nat.not_lt_zero _)
    · exact ⟨m.1, rfl⟩
  have hR : IsRelativePBasis (⊥ : IntermediateField k L) (F ∘ f) :=
    Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isRelativePBasis_comp_equiv ⊥ (Equiv.ofBijective f ⟨hf, hfs⟩) hF
  exact ⟨F ∘ f, isSeparatingBasis_of_isRelativePBasis_bot hR, hR⟩

theorem hasFinitePBasis_and_exists_isRelativePBasis_of_pow_mem [PerfectField k] (hSep : IntermediateFieldHasRelativePBasis k p) {K : Type u} [Field K] [Algebra k K] {n : ℕ}
    (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    HasFinitePBasis M ∧
      ∃ y : Fin n → M, IsSeparatingBasis k y ∧ IsRelativePBasis (⊥ : IntermediateField k M) y := by
  obtain ⟨hM, y0, hR, -⟩ :=
    hSep K n 0 a t M (fun m => absurd m.2 (Nat.not_lt_zero _)) ht hpow
  exact ⟨hM, exists_fin_isRelativePBasis_of_isRelativePBasis_sum _ hR⟩

noncomputable def constAlgHom {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) : F →ₐ[k] MvPowerSeries σ P :=
  { (C : P →+* MvPowerSeries σ P).comp η.toRingHom with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

lemma constAlgHom_apply {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) (h : F) : constAlgHom η σ h = C (η h) := rfl

lemma constAlgHom_isVirtualCoordinates_zero {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates 0 η (constAlgHom η (Fin n)) where
  const h := by simp [constAlgHom_apply]
  contr h I := by
    classical
    rw [constAlgHom_apply, coeff_C]
    split_ifs <;> simp
  gen N m c _ := by
    refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun I hI => ?_⟩
    rcases N with _ | N
    · have hI0 : I = 0 := by
        ext m'
        have := hI m'
        simp only [pow_zero, Nat.lt_one_iff] at this
        simp [this]
      subst hI0
      simp [coeff_zero_X]
    · exact absurd (hI m) (by simp)

end

theorem exists_isFiberSystem_of_isVirtualCoordinates {k : Type u} [Field k] [PerfectField k] {p : ℕ} (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : Desingularization.LogResolution.FiberSystems.VirtualCoordinatesIsFiberSystem k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ) :
    ∃ y : Fin n → M, IsSeparatingBasis k y ∧ Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k M) y ∧
      Desingularization.LogResolution.FiberSystems.IsFiberSystem ⊥ y (η.comp M.val) Φ := by
  obtain ⟨-, y, hy, hR⟩ := hasFinitePBasis_and_exists_isRelativePBasis_of_pow_mem hSep t ht M a hpow
  exact ⟨y, hy, hR, (hVC M P n (η.comp M.val) Φ hΦ (FinitePBasisDimension.cardLtResidueField_range_comp η M.val hSm)).1 y hy⟩

theorem exists_isVirtualCoordinates_of_pow_mem {k : Type u} [Field k] [PerfectField k] {p : ℕ} (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hTh : ThickOfPowMem k p)
    (hD0 : ExistsVirtualCoordinatesPolydisc k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hRankOneValuation : IsPFiniteValued k v) (hThick : HasBoundedDerivations k v)
    (hη : ∀ g, ‖η g‖ = v g) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    ∃ Φ0 : M →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨_, constAlgHom_isVirtualCoordinates_zero (η.comp M.val) n⟩
  obtain ⟨hM, y, hy, -⟩ := hasFinitePBasis_and_exists_isRelativePBasis_of_pow_mem hSep t ht M a hpow
  set w : Valuation M ℝ≥0 := v.comap (algebraMap M K) with hwdef
  have hw : ∀ g : M, w g = v (g : K) := fun g => rfl
  have hRankOneValuationComap : IsPFiniteValued k w := by
    refine ⟨fun c hc => ?_, hM, ?_⟩
    · rw [hw, IntermediateField.coe_algebraMap_apply]
      exact hRankOneValuation.1 c hc
    · obtain ⟨x, hx0, hx1⟩ := hRankOneValuation.2.2
      refine ⟨⟨x ^ p ^ a, hpow x⟩, ?_, ?_⟩
      · show v (x ^ p ^ a) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ hx0
      · show v (x ^ p ^ a) ≠ 1
        rw [map_pow]
        intro h
        exact hx1 ((pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero a hp)).1 h)
  have hThick' : HasBoundedDerivations k w := hTh K v hRankOneValuation.2.1 hThick M a hpow
  have hη' : ∀ g : M, ‖(η.comp M.val) g‖ = w g := fun g => hη g
  exact (hD0 M w hRankOneValuationComap hThick' n y hy P hBig (η.comp M.val) hη').1

end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

end VirtualCoordinates

section FrobeniusPowerExpansion

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

noncomputable def frobeniusPowHom (M M' : IntermediateField k K) (N : ℕ) (hq : ∀ h ∈ M, h ^ p ^ N ∈ M') : M →+* M' where
  toFun h := ⟨(h : K) ^ p ^ N, hq _ h.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_pow]
  map_zero' := by ext; simp [zero_pow (pow_ne_zero N hp.out.ne_zero)]
  map_add' a b := by ext; simp [add_pow_char_pow]

theorem coe_frobeniusPowHom_apply (M M' : IntermediateField k K) (N : ℕ) (hq : ∀ h ∈ M, h ^ p ^ N ∈ M') (h : M) :
    ((frobeniusPowHom M M' N hq h : M') : K) = (h : K) ^ p ^ N := rfl

end

theorem exists_isContractingPolydisc_eq_expand {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p] {n : ℕ}
    (η : K →ₐ[k] P) (M M' : IntermediateField k K) (N : ℕ) (hq : ∀ h ∈ M, h ^ p ^ N ∈ M')
    (Φ0 : M' →ₐ[k] MvPowerSeries (Fin n) P) (hconst : ∀ h : M', constantCoeff (Φ0 h) = η h)
    (hcontr : ∀ (h : M') I, ‖coeff I (Φ0 h)‖ ≤ ‖η h‖) :
    ∃ R : M →ₐ[k] MvPowerSeries (Fin n) P, IsContractingPolydisc (⊥ : IntermediateField k M) (η.comp M.val) R ∧
      ∀ (h : M) (h' : M'), (h' : K) = (h : K) →
        R h = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (Φ0 h') := by
  set f : M →+* MvPowerSeries (Fin n) P :=
    (MvPowerSeries.map (iterateFrobeniusInv (p := p) (R := P) N)).comp (Φ0.toRingHom.comp (frobeniusPowHom M M' N hq)) with hf
  have hfrob : ∀ x : P, iterateFrobeniusInv (p := p) N (x ^ p ^ N) = x := fun x => by
    rw [← iterateFrobenius_def]; exact iterateFrobeniusInv_iterateFrobenius N x
  have hfrob2 : ∀ x : P, (iterateFrobeniusInv (p := p) N x) ^ p ^ N = x := fun x => by
    rw [← iterateFrobenius_def]; exact iterateFrobenius_iterateFrobeniusInv N x
  have hcomm : ∀ c : k, f (algebraMap k M c) = algebraMap k (MvPowerSeries (Fin n) P) c := by
    intro c
    have e1 : frobeniusPowHom M M' N hq (algebraMap k M c) = algebraMap k M' (c ^ p ^ N) := by
      ext; simp [coe_frobeniusPowHom_apply, map_pow]
    simp only [hf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e1, AlgHom.commutes,
      MvPowerSeries.algebraMap_apply, map_pow]
    rw [MvPowerSeries.map_C, ← map_pow, hfrob2]
  let R : M →ₐ[k] MvPowerSeries (Fin n) P := { f with commutes' := hcomm }
  have hR : ∀ h : M, R h = MvPowerSeries.map (iterateFrobeniusInv (p := p) (R := P) N) (Φ0 (frobeniusPowHom M M' N hq h)) :=
    fun h => rfl
  refine ⟨R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    rw [hR, MvPowerSeries.constantCoeff_map, hconst, coe_frobeniusPowHom_apply, map_pow, hfrob]
    rfl
  · intro h I
    rw [hR, coeff_map]
    have h1 := hcontr (frobeniusPowHom M M' N hq h) I
    rw [coe_frobeniusPowHom_apply, map_pow, norm_pow] at h1
    set x := coeff I (Φ0 (frobeniusPowHom M M' N hq h))
    rw [← hfrob2 x, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero N hp.out.ne_zero)).1 h1
  · intro b hb
    rw [IntermediateField.mem_bot] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  · intro h h' hh
    have e : frobeniusPowHom M M' N hq h = h' ^ p ^ N := Subtype.ext (by simp [coe_frobeniusPowHom_apply, hh])
    rw [hR, e, map_pow, map_pow, expand_eq_pow_map_iterateFrobeniusInv (p := p) N]

end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

end FrobeniusPowerExpansion

open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

theorem existsLowerTangentModel_of_valuationTrivialOnConstants {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k)
    (hSep : IntermediateFieldHasRelativePBasis k p) (hTh : ThickOfPowMem k p) (hD0 : ExistsVirtualCoordinatesPolydisc k p) (hVCF : VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystemBaseChangeAndVolume k p) :
    ExistsLowerTangentModel k p := by
  intro K P _ _ _ _ _ v G η hv hThick hη hSm n t j hj S T N c hBig ht hTay hVC
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : IsAlgClosed P := hBig.ac
  have : ExpChar P p := ExpChar.prime (Fact.out)
  have hfin : HasFinitePBasis K := ⟨n, t, ht⟩
  have hPF : IsPFiniteValued k v := ⟨hk K v, hfin, hv⟩
  have hThick' : HasBoundedDerivations k v := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.thickOfFinitePBasis k K p v hfin hThick
  refine nonempty_tangentModelData_of_succ hFV η hBig hSm t hj S hTay hVC
    (fun M' hq Φ0 hc hcon => exists_isContractingPolydisc_eq_expand η S.M M' N hq Φ0 hc hcon) ?_ ?_
  · intro M' a' hpow
    obtain ⟨Φ0, hΦ0⟩ := exists_isVirtualCoordinates_of_pow_mem hSep hTh hD0 v η hPF hThick' hη hBig t ht M' a' hpow
    obtain ⟨y, -, hy, hfib⟩ := exists_isFiberSystem_of_isVirtualCoordinates hSep hVCF η hSm t ht M' a' hpow Φ0 hΦ0
    exact ⟨y, Φ0, hΦ0, hy, hfib⟩
  · obtain ⟨z, -, -, hz⟩ := exists_isFiberSystem_of_isVirtualCoordinates hSep hVCF η hSm t ht S.M S.a S.pow_mem S.Φ S.vc
    exact ⟨z, hz⟩

end Desingularization.LogResolution.ArtinSchreierFlows
