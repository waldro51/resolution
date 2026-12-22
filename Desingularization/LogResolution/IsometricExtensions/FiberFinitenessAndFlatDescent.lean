module

public import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
public import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
public import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
public import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesFiberSystem
public import Desingularization.LogResolution.IsometricExtensions.FiberSystemHomogeneity
public import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
public import Desingularization.Ultralimits.CoeffVanishingIdeal
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Desingularization.LogResolution.IsometricExtensions.SeparatingBasisOfPowMem
public import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentCardinality
public import Desingularization.LogResolution.IsometricExtensions.HullFiberProperties
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerStructure
public import Desingularization.LogResolution.IsometricExtensions.ConstantDisplacement
public import Desingularization.LogResolution.IsometricExtensions.UltrametricInverseFunction
public import Desingularization.LogResolution.IsometricExtensions.LimitLattice
public import Desingularization.LogResolution.IsometricExtensions.GraphPointsFiniteSeparated
public import Desingularization.LogResolution.IsometricExtensions.GraphPointExistence
public import Desingularization.LogResolution.IsometricExtensions.GraphPointFamily
public import Desingularization.LogResolution.IsometricExtensions.ApproxByLeadingForms
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
public import Desingularization.LogResolution.IsometricExtensions.HasseDerivativeNorm
public import Desingularization.LogResolution.IsometricExtensions.InvariantsBaseChange
public import Desingularization.LogResolution.IsometricExtensions.TowerFieldMap
public import Desingularization.LogResolution.IsometricExtensions.QuotientHomogeneous
public import Desingularization.LogResolution.IsometricExtensions.QuotientIsTower
public import Desingularization.LogResolution.IsometricExtensions.FreeAutGroupOfFinite
public import Desingularization.LogResolution.IsometricExtensions.DescentLevels
public import Desingularization.LogResolution.IsometricExtensions.FiberFiniteOrTowerLevels
public import Desingularization.LogResolution.IsometricExtensions.DistanceGap
public import Desingularization.LogResolution.IsometricExtensions.FiberFiniteOfSeparated
public import Desingularization.LogResolution.IsometricExtensions.UnipotentDenseOrbit
public import Desingularization.LogResolution.IsometricExtensions.ImmediateAlgebraicClosure
public import Desingularization.LogResolution.UniformizationStates.GaussFieldExistence
public import Desingularization.LogResolution.IsometricExtensions.FibersUnderBaseChange
public import Desingularization.LogResolution.IsometricExtensions.ConjugateTaylorPair
public import Desingularization.LogResolution.IsometricExtensions.PolydiscSeriesTranslation
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound
public import Desingularization.LogResolution.ContractionFlows.PthRootChart
public import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
public import Desingularization.LogResolution.UniformizationStates.OrderPAutomorphismTranslation
public import Desingularization.LogResolution.UniformizationStates.FiniteDeckGroup
public import Desingularization.LogResolution.UniformizationStates.DenseOrthonormalFamily
public import Desingularization.LogResolution.UniformizationStates.CoordinateDegreeBound
public import Desingularization.LogResolution.UniformizationStates.UniquePointOverMaximal
public import Desingularization.LogResolution.UniformizationStates.OpenRestrictionFiniteSeparable
public import Desingularization.LogResolution.UniformizationStates.UniquePointConnectedness
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnectedOfBase
public import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
public import Desingularization.LogResolution.UniformizationStates.DiagonalClopenNeighborhood
public import Desingularization.LogResolution.IsometricExtensions.PerfectGaussPointPBasis
public import Desingularization.LogResolution.UniformizationStates.UnitriangularOneParameterSubgroup
public import Desingularization.LogResolution.UniformizationStates.AdditiveCurve

@[expose] public section

section FrobeniusRootComponent

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusRootComponent

section
variable {A M : Type u} [CommRing A] [CommRing M] (φ : A →+* M) (δ : A → M)

structure IsDerivationOver : Prop where
  add : ∀ x y, δ (x + y) = δ x + δ y
  mul : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x

variable {φ δ}

lemma IsDerivationOver.map_zero (h : IsDerivationOver φ δ) : δ 0 = 0 := by
  have := h.add 0 0; simp at this; exact this

lemma IsDerivationOver.map_one (h : IsDerivationOver φ δ) : δ 1 = 0 := by
  have := h.mul 1 1; simp at this; exact this

lemma IsDerivationOver.map_pow (h : IsDerivationOver φ δ) (y : A) (n : ℕ) : δ (y ^ n) = (n : M) * φ y ^ (n - 1) * δ y := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h.mul, ih]
    rcases n with _ | n
    · simp
    · simp only [_root_.map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

lemma IsDerivationOver.map_sum (h : IsDerivationOver φ δ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

end

section
variable {P : Type u} [Field P] {j p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

noncomputable def exponentOfFin (K : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (K m : ℕ)

noncomputable def frobeniusRootComponent (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) : MvPowerSeries (Fin j) P :=
  fun J => (frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f)

lemma coeff_frobeniusRootComponent (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) (J : Fin j →₀ ℕ) :
    coeff J (frobeniusRootComponent f K) = (frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f) := rfl

lemma coeff_pow_char_eq_frobenius_coeff_expand (g : MvPowerSeries (Fin j) P) (L : Fin j →₀ ℕ) :
    coeff L (g ^ p) = frobenius P p (coeff L (expand p (Fact.out : p.Prime).ne_zero g)) := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map]

lemma eq_sum_monomial_mul_frobeniusRootComponent_pow (f : MvPowerSeries (Fin j) P) :
    f = ∑ K : Fin j → Fin p, monomial (exponentOfFin K) (1 : P) * frobeniusRootComponent f K ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  ext I
  rw [map_sum]
  let K0 : Fin j → Fin p := fun m => ⟨I m % p, Nat.mod_lt _ hp.pos⟩
  let Jq : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / p
  have hK0 : exponentOfFin K0 ≤ I := fun m => by simp [exponentOfFin, K0, Nat.mod_le]
  have hIq : I - exponentOfFin K0 = p • Jq := by
    ext m
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, exponentOfFin, K0, Jq,
      Finsupp.coe_equivFunOnFinite_symm]
    have := Nat.div_add_mod (I m) p
    omega
  have hI : exponentOfFin K0 + p • Jq = I := by rw [← hIq]; exact add_tsub_cancel_of_le hK0
  rw [Finset.sum_eq_single K0]
  · rw [coeff_monomial_mul, if_pos hK0, one_mul, coeff_pow_char_eq_frobenius_coeff_expand, hIq, coeff_expand_smul, coeff_frobeniusRootComponent, hI]
    simp
  · intro K _ hK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char_eq_frobenius_coeff_expand]
      obtain ⟨m, hm⟩ : ∃ m, K m ≠ K0 m := by
        by_contra h; push Not at h; exact hK (funext h)
      have hnd : ¬ p ∣ (I - exponentOfFin K) m := by
        intro hd
        apply hm; ext
        have hle' := hle m
        simp only [exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hle'
        simp only [Finsupp.coe_tsub, Pi.sub_apply, exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hd
        simp only [K0]
        have h1 := (K m).2
        obtain ⟨c, hc⟩ := hd
        have : I m = K m + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [coeff_expand_of_not_dvd p hp.ne_zero _ hnd, map_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ K0) h

lemma prod_X_pow_eq_monomial (e : Fin j → ℕ) :
    ∏ m, (X m : MvPowerSeries (Fin j) P) ^ e m = monomial (∑ m, Finsupp.single m (e m)) 1 := by
  classical
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

lemma exponentOfFin_eq_sum_single (K : Fin j → Fin p) : exponentOfFin K = ∑ m, Finsupp.single m (K m : ℕ) := by
  classical
  ext m'; simp [exponentOfFin, Finsupp.finsetSum_apply, Finsupp.single_apply]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n m' : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin n) P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
  (hX : ∀ l, X l ∈ O) {E : Type u} [NormedField E] (ψ : O →+* E)

lemma hasBoundedCoeffs_pderiv {f : MvPowerSeries (Fin n) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin n) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pderiv (R := P) m f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun n => ?_⟩
  rw [coeff_pderiv, norm_mul]
  have h1 : ‖((n m : P) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one P (n m + 1); push_cast at this; exact this
  calc _ ≤ C0 * 1 := mul_le_mul (hC _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = C0 := mul_one _

lemma hasBoundedCoeffs_frobeniusRootComponent {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] {f : MvPowerSeries (Fin n) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin n → Fin p) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frobeniusRootComponent f K) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_frobeniusRootComponent]
  set t := ‖(frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f)‖
  have ht : t ^ p ≤ C0 := by
    rw [← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f)) ^ p = coeff (exponentOfFin K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (exponentOfFin K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]; exact hC _
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact ((le_self_pow₀ h1.le (Fact.out : p.Prime).ne_zero).trans ht).trans (le_max_right _ _)

include hO in
noncomputable def pderivBounded (m : Fin n) (f : O) : O :=
  ⟨pderiv (R := P) m (f : MvPowerSeries (Fin n) P), (hO _).mpr (hasBoundedCoeffs_pderiv ((hO _).mp f.2) m)⟩

include hO hX in
lemma eq_sum_prod_X_pow_mul_frobeniusRootComponent_pow {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] (f : O) : f = ∑ K : Fin n → Fin p, (∏ m, (⟨X m, hX m⟩ : O) ^ (K m : ℕ)) *
    (⟨frobeniusRootComponent (f : MvPowerSeries (Fin n) P) K, (hO _).mpr (hasBoundedCoeffs_frobeniusRootComponent ((hO _).mp f.2) K)⟩ : O) ^ p := by
  apply Subtype.ext
  conv_lhs => rw [eq_sum_monomial_mul_frobeniusRootComponent_pow (f : MvPowerSeries (Fin n) P)]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finsetProd]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [prod_X_pow_eq_monomial, exponentOfFin_eq_sum_single]

variable {ψ} {z' : Fin m' → E} {T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E}

end

end Desingularization.LogResolution.FiberSystems.FrobeniusRootComponent

end FrobeniusRootComponent

section FlatteningTower

section ArtinSchreierTowerFiberCard

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma exists_isArtinSchreierTower_ncard_fiber_lt [CharP k p] [Fact p.Prime] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (hfin : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite) {a : Fin j → P}
    (haF : a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ha0 : a ≠ 0) :
    ∃ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β₁ : Fin j → G.O), IsArtinSchreierTower p r w ∧
      (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β₁ ∧
      (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite ∧
      (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).ncard < (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).ncard := by
  have hP := hH.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := DeckSetTranslation.charP_of_algebra k P p
  have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β m).2
  obtain ⟨Δ, ρ, hρa, hΔfin, hone, hne, hiff, hfree, hhom⟩ := hBD j P G β hH a haF ha0
  have hρ1 : ρ < 1 := hρa.trans_lt (norm_lt_one_of_inOpenUnitPolydisc haF.1)
  have hFG : IsFreeAutGroup Δ ρ := isFreeAutGroup_of_finite hβb hΔfin hone hiff hfree
  obtain ⟨r, w, hwT, hcard, hinv, -⟩ := hQuotientIsTower j P hP (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) Δ ρ hρ1 hFG hhom
  obtain ⟨hwQ, -, -, hwpts⟩ := hTL j P hMx r w hwT
  have hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hwQ.1
  have hwb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := fun m => ⟨1, (hw m).1⟩
  have hfac : ∀ m, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w g := fun m =>
    (hinv _ (hβb m)).1 (fun δ hδ => ((hiff δ).1 hδ).2.2 m)
  choose g hgb hgβ using hfac
  let β₁ : Fin j → G.O := fun m => ⟨g m, (G.O_eq _).2 (hgb m)⟩
  have hwinv : ∀ δ ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := fun δ hδ m =>
    (hinv _ (hwb m)).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m,
      (subst_X (hasSubst_of_constantCoeff_zero fun m => (hw m).2) m).symm⟩ δ hδ
  let ΔO : Set (Fin j → G.O) := {d | (fun m => (d m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ}
  have himg : (fun (d : Fin j → G.O) m => (d m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' ΔO = Δ := by
    ext δ; constructor
    · rintro ⟨d, hd, rfl⟩; exact hd
    · intro hδ
      exact ⟨fun m => ⟨δ m, (G.O_eq _).2 ⟨1, (((hiff δ).1 hδ).1.1 m).1⟩⟩, hδ, rfl⟩
  let wO : Fin j → G.O := fun m => ⟨w m, (G.O_eq _).2 (hwb m)⟩
  have hGD : GenericConjugateToOrigin k p G β ΔO := (hFE j P G β hH).2.2.2 ρ ΔO hρ1 (fun d => hiff _)
  have hH1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β₁ := by
    refine hQuotientHomogeneous j P G β hH ΔO ρ r wO β₁ hρ1 ?_ ?_ hGD hwT ?_ ?_ hgβ
    · rw [himg]; exact hFG
    · rw [himg]; exact hhom
    · rw [himg]; exact hcard
    · rw [himg]; exact hinv
  refine ⟨r, w, β₁, hwT, hgβ, hH1, ?_⟩
  set S := Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hS
  have hmapid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (RingHom.id P) f = f := fun f => by ext I; simp [MvPowerSeries.coeff_map]
  have hsub : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ mapPoint w '' S := by
    intro b hb
    have hcnt := (hwpts P (RingHom.id P) (fun x => rfl)).2.2 hP.ac b hb.1
    have hne0 : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (RingHom.id P) (w m)) = b m}.Nonempty := by
      refine Set.encard_pos.1 ?_
      rw [hcnt]
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    obtain ⟨a', ha'D, ha'w⟩ := hne0
    have hpt : mapPoint w a' = b := funext fun m => by rw [← ha'w m, hmapid]; rfl
    refine ⟨a', ⟨ha'D, fun m => ?_⟩, hpt⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = constantCoeff (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [hgβ m, evalTsum_subst hw ha'D (hgb m), hpt, constantCoeff_subst hw (hgb m)]
    exact hb.2 m
  have hex : ∃ δ ∈ Δ, δ ≠ fun m => X m := by
    by_contra hc; push_neg at hc
    exact hne (Set.eq_singleton_iff_unique_mem.2 ⟨hone, hc⟩)
  obtain ⟨δ, hδ, hδne⟩ := hex
  obtain ⟨hδA, -, hδβ⟩ := (hiff δ).1 hδ
  set d0 := mapPoint δ 0 with hd0
  have hd0ne : d0 ≠ 0 := by
    intro h; apply hδne; apply hfree δ hδ; intro m
    have := congrFun h m; rw [hd0, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.mapPoint_zero] at this; exact this
  have hd0S : d0 ∈ S := by
    refine ⟨inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδA) (inOpenUnitPolydisc_zero (P := P)), fun m => ?_⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum d0 (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = constantCoeff (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [hd0, ← Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδA) (inOpenUnitPolydisc_zero (P := P)) (hβb m), hδβ m, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]
  have himw : mapPoint w d0 = mapPoint w 0 := by
    rw [hd0, ← mapPoint_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδA) (isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs hw) (inOpenUnitPolydisc_zero (P := P))]
    congr 1; funext m; exact hwinv δ hδ m
  have hninj : ¬ Set.InjOn (mapPoint w) S := fun hi => hd0ne (hi hd0S (zero_mem_fiberThroughOrigin _) himw)
  have himgf : (mapPoint w '' S).Finite := hfin.image _
  have hlt : (mapPoint w '' S).ncard < S.ncard := lt_of_le_of_ne (Set.ncard_image_le hfin)
    (fun h => hninj (Set.injOn_of_ncard_image_eq h hfin))
  exact ⟨himgf.subset hsub, lt_of_le_of_lt (Set.ncard_le_ncard hsub himgf) hlt⟩

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

end ArtinSchreierTowerFiberCard

section FlatteningTower

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem flatteningTower_of_quotientIsTower {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (hBE : ExistsBigIsometricExtension k) : FlatteningTower k p := by
  intro j P _ _ _ G β hH hfin
  suffices H : ∀ (n : ℕ) (β : Fin j → G.O), Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β → (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite →
      (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).ncard = n →
      ∃ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β' : Fin j → G.O), IsArtinSchreierTower p r w ∧
        (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β' ∧
        ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), IsIsometric i →
          ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
          (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) → a = a' from
    H _ β hH hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hH hfin hn
    have hP := hH.big
    have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
    have : CharP P p := DeckSetTranslation.charP_of_algebra k P p
    have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
    by_cases h0 : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ {0}
    · refine ⟨0, fun m => X m, β, isArtinSchreierTower_zero_X p, fun m => by rw [subst_self]; rfl, hH, ?_⟩
      intro Q _ _ _ i hi a a' ha ha' h
      exact eq_of_evalTsum_map_eq_of_isIsometric G β hH hFE hBE h0 Q i hi a a' ha ha' h
    · obtain ⟨a, haF, ha0⟩ := Set.not_subset.1 h0
      obtain ⟨r, w, β₁, hwT, hfac, hH1, hfin1, hlt⟩ :=
        exists_isArtinSchreierTower_ncard_fiber_lt G β hH hBD hQuotientIsTower hQuotientHomogeneous hFE hTL hfin haF (fun h => ha0 (Set.mem_singleton_iff.2 h))
      obtain ⟨r', w', β', hw'T, hfac', hH', hinj⟩ := ih _ (hn ▸ hlt) β₁ hH1 hfin1 rfl
      have hTw := hTL j P hMx r w hwT
      have hTw' := hTL j P hMx r' w' hw'T
      refine ⟨r + r', fun m => subst w (w' m), β', hTw.2.2.1 r' w' hw'T, fun m => ?_, hH', hinj⟩
      rw [hfac m, hfac' m, subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun m => (hTw'.1.1 m).2)
        (hasSubst_of_constantCoeff_zero fun m => (hTw.1.1 m).2)]

end Desingularization.LogResolution.FiberSystems

end FlatteningTower

end FlatteningTower

section TangentHomogeneousPolydisc

open MvPowerSeries
universe u

namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma hasBoundedCoeffs_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF x) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  exact M.det.2

end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

namespace Desingularization.LogResolution.FiberSystems
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.GenericTaylorMap

theorem tangentIsHomogeneousPolydisc_of_thickOfPowMem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : VirtualCoordinatesIsFiberSystem k p) (hV : FiberSystemBaseChangeAndVolume k p) (hH : FiberSystemHomogeneous k) (hU : IsometryExtends.{u}) (hBE : ExistsBigIsometricExtension k)
    (hTS : ThickOfPowMem k p) : TangentIsHomogeneousPolydisc k p := by
  intro K P _ _ _ _ _ v Gd η hv hth hη hSmK n t j hj S G hP ht
  classical
  set L := S.M
  set ηM : L →ₐ[k] P := η.comp S.M.val with hηM
  set Φ := S.Φ with hΦ
  have hKp : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨t0, ht0⟩ := Desingularization.LogResolution.FiberSystems.PBasisOfSubfield.subfield_exists_isPBasis_of_pow_mem p K t ht S.M.toSubfield S.a S.pow_mem
  let t' : Fin n → L := fun i => ⟨(t0 i : K), (t0 i).2⟩
  have ht' : IsSeparatingBasis k t' := ht0
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ηM) :=
    Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hSmK
  have hfib : IsFiberSystem ⊥ t' ηM Φ := (hVC L P n ηM Φ S.vc hSm).1 t' ht'
  have hsep := isRelativePBasis_bot_of_isSeparatingBasis t' ht'
  set b : Fin j → L := fun m => ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hbdef
  have hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (DeckTransformations.baseMap S hj m) := by
    intro m
    rw [DeckTransformations.baseMap, fiberCoeff_zero_eq_killCompl]
    exact eq_rename_killCompl_of_varsSubset hj (S.base ⟨Fin.castLE hj m, m.2⟩)
  have hbdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) := by
    intro m
    rw [DeckTransformations.baseMap]
    exact hasBoundedCoeffs_fiberCoeff hj (S.vc.contr _) 0
  have hoff : ∀ (m : Fin j) (c : Fin n), j ≤ (c : ℕ) →
      coeff (Finsupp.single c 1) (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) = 0 := by
    intro m c hc
    have := hβ m
    change coeff _ (Φ (b m)) = 0
    rw [this, coeff_single_rename_baseEmbedding, dif_neg (by omega)]
  have hdet := det_linear_base_block_ne_zero (Desingularization.LogResolution.AlgClosedValuedFields.AlgClosedValuedFields.taylorMapBound p) hj t ht S.M
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩) η Φ (fun h => S.vc.const h) t' ht' hfib.et hoff
  have hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (DeckTransformations.baseMap S hj m)).det ≠ 0 := by
    have heq : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (DeckTransformations.baseMap S hj m)) =
        Matrix.of fun m c : Fin j => coeff (Finsupp.single (Fin.castLE hj c) 1)
          (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) := by
      ext m l
      rw [Matrix.of_apply, Matrix.of_apply, DeckTransformations.baseMap, fiberCoeff_zero_eq_killCompl, coeff_single_killCompl_baseEmbedding]
      rfl
    rw [heq]; exact hdet
  set βO : Fin j → G.O := fun m => ⟨DeckTransformations.baseMap S hj m, (G.O_eq _).2 (hbdd m)⟩ with hβO
  refine ⟨βO, fun m => rfl, ⟨hP, ?_, ?_, ?_⟩⟩
  · have hc : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (βO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≠ 0 := by
      rw [constantCoeff_jacobian]; exact hlin
    refine ⟨hc, fun I => ?_⟩
    refine GenericTaylorFiberSystem.norm_coeff_le_of_norm_evalTsum_le hP (hasBoundedCoeffs_jacobian hbdd) (fun a ha => ?_) I
    obtain ⟨-, -, -, -, -, -, hnorm⟩ := exists_polydiscAutomorphism_comp_eq_map_of_isFiberSystem hV hH hP hj t' hsep ηM Φ hfib hSm b (fun m => DeckTransformations.baseMap S hj m)
      hβ hbdd hlin P hP.ac hP.sph hP.onto (RingHom.id P) (fun x => rfl) a ha
    have hid : (fun m => map (RingHom.id P) (DeckTransformations.baseMap S hj m)) = fun m => (βO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m; rw [MvPowerSeries.map_id]; rfl
    rw [hid] at hnorm
    rw [hnorm, constantCoeff_jacobian]
  · intro Q _ _ _ i hQ hi a ha
    obtain ⟨g, τ, hg, hτ, hτc, hcmp, -⟩ := exists_polydiscAutomorphism_comp_eq_map_of_isFiberSystem hV hH hP hj t' hsep ηM Φ hfib hSm b
      (fun m => DeckTransformations.baseMap S hj m) hβ hbdd hlin Q hQ.ac hQ.sph hQ.onto i hi a ha
    refine ⟨g, τ, hτc, hg, hτ, fun m => hcmp m, ?_, ?_⟩
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
  · exact exists_isConjugatePair_taylor_of_isFiberSystem hV hU hBE hP hj t' hsep ηM Φ hfib hSm b G βO hβ hlin

end Desingularization.LogResolution.FiberSystems

end TangentHomogeneousPolydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems Desingularization.Ultralimits

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isometryExtends : IsometryExtends.{u} := Desingularization.LogResolution.FiberSystems.isometryExtends
theorem smallExtensionEmbeds : SmallExtensionEmbeds.{u} := smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed existsIsometricCompleteAlgClosed
theorem tensorNormMultiplicative : TensorNormMultiplicative.{u} := Desingularization.LogResolution.FiberSystems.tensorNormMultiplicative
theorem existsBigIsometricExtension : ExistsBigIsometricExtension k := existsBigIsometricExtension_of_smallExtensionEmbeds smallExtensionEmbeds
theorem existsUniqueTaylorMap : ExistsUniqueTaylorMap.{u} p := Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap
theorem tangentSystemIsFiberSystem : VirtualCoordinatesIsFiberSystem k p := virtualCoordinatesIsFiberSystem
theorem fiberSystemBaseChangeAndVolume : FiberSystemBaseChangeAndVolume k p := Desingularization.LogResolution.FiberSystems.fiberSystemBaseChangeAndVolume
include p in
theorem fiberSystemHomogeneous : FiberSystemHomogeneous k := fiberSystemHomogeneous_of_baseChangeAndVolume (fiberSystemBaseChangeAndVolume k p) Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv
include p in
theorem hullFiberProperties : HullFiberProperties k := hullFiberProperties_of_smallEmbeddingExtendsToRingEquiv (p := p) Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (fiberSystemBaseChangeAndVolume k p)
theorem towerProperties : TowerProperties.{u} p := Desingularization.LogResolution.FiberSystems.towerProperties
theorem constantDisplacementOnQuotient : ConstantDisplacementOnQuotient k p := constantDisplacementOnQuotient_of_towerProperties (towerProperties p)

include p in
theorem hasseDerivNormAtOriginEqSupNorm : HasseDerivNormAtOriginEqSupNorm k := hasseDerivNormAtOriginEqSupNorm_of_charP (p := p)
theorem invariantsBaseChange : InvariantsBaseChange.{u} p := invariantsBaseChange_of_towerProperties (towerProperties p)
theorem existsTowerFieldMap : ExistsTowerFieldMap k p := existsTowerFieldMap_of_towerProperties (towerProperties p)
theorem quotientHomogeneous : QuotientHomogeneous k p := quotientHomogeneous_of_towerProperties (towerProperties p) (invariantsBaseChange p) (existsTowerFieldMap k p)
theorem quotientIsTower_of_orderPAutIsTranslation (hC : OrderPAutIsTranslation.{u} p) : QuotientIsTower k p := quotientIsTower_of_towerProperties (towerProperties p) hC (constantDisplacementOnQuotient k p)
theorem existsInvariantDescentLevel_of_orderPAutIsTranslation (hC : OrderPAutIsTranslation.{u} p) : DeckTransformations.ExistsInvariantDescentLevel k p :=
  Desingularization.LogResolution.FiberSystems.existsInvariantDescentLevel (quotientIsTower_of_orderPAutIsTranslation k p hC) (invariantsBaseChange p) (towerProperties p)
theorem flatteningTower_of_orderPAutIsTranslation (hC : OrderPAutIsTranslation.{u} p) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hF : FibersUnderBaseChange k p) : FlatteningTower k p :=
  flatteningTower_of_quotientIsTower hB (quotientIsTower_of_orderPAutIsTranslation k p hC) (quotientHomogeneous k p) hF (towerProperties p) (existsBigIsometricExtension k)
theorem existsFlatDescentLevel_of_tangentIsHomogeneousPolydisc (hC : OrderPAutIsTranslation.{u} p) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hF : FibersUnderBaseChange k p) (hS : TangentIsHomogeneousPolydisc k p) :
    DeckTransformations.ExistsFlatDescentLevel k p := Desingularization.LogResolution.FiberSystems.existsFlatDescentLevel (flatteningTower_of_orderPAutIsTranslation k p hC hB hF) hS LinearCompactness.gaussFieldExists_of_perfectBaseField (towerProperties p)
theorem unipotentDenseOrbitIsPolynomial_of_existsOneParameterSubgroup (hU : WoundFrames.ExistsOneParameterSubgroupOfInfiniteUnitriangular.{u} p) : UnipotentDenseOrbitIsPolynomial.{u} p := unipotentDenseOrbitIsPolynomial_of_existsCentralAdditiveGroup (existsCentralAdditiveGroup_of_existsOneParameterSubgroup hU)

theorem fibersUnderBaseChange : FibersUnderBaseChange k p := fibersUnderBaseChange_of_finiteSeparableCommonZeros (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p))
theorem tangentIsHomogeneousPolydisc : TangentIsHomogeneousPolydisc k p :=
  tangentIsHomogeneousPolydisc_of_thickOfPowMem (tangentSystemIsFiberSystem k p) (fiberSystemBaseChangeAndVolume k p) (fiberSystemHomogeneous k p) isometryExtends (existsBigIsometricExtension k)
    (ArtinSchreierFlows.thickOfPowMem_of_existsOrthoPBasisOfThick (AlgClosedValuedFields.AlgClosedValuedFields.existsOrthoPBasisOfThick p))
theorem quotientIsTower : QuotientIsTower k p := quotientIsTower_of_orderPAutIsTranslation k p orderPAutIsTranslation
theorem existsInvariantDescentLevel_via_quotientIsTower : DeckTransformations.ExistsInvariantDescentLevel k p := existsInvariantDescentLevel_of_orderPAutIsTranslation k p orderPAutIsTranslation
theorem existsFlatDescentLevel_of_firstBreakFiniteDeckGroup (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) : DeckTransformations.ExistsFlatDescentLevel k p :=
  existsFlatDescentLevel_of_tangentIsHomogeneousPolydisc k p orderPAutIsTranslation hB (fibersUnderBaseChange k p) (tangentIsHomogeneousPolydisc k p)

theorem firstBreakFiniteDeckGroup : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p :=
  firstBreakFiniteDeckGroup_of_finiteSeparableCommonZeros (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p)) Desingularization.NonarchimedeanAnalysis.orthoPBasisPreservedBySeparableAdjoin_of_prime (existsUniqueTaylorMap p) ultrametricInverseFunction (fibersUnderBaseChange k p)
theorem existsFlatDescentLevel_via_flatteningTower : DeckTransformations.ExistsFlatDescentLevel k p := existsFlatDescentLevel_of_firstBreakFiniteDeckGroup k p (firstBreakFiniteDeckGroup k p)

theorem existsDenseOrthonormalFamily : ExistsDenseOrthonormalFamily.{u} p := existsDenseOrthonormalFamily_of_existsIsometricCompleteAlgClosed existsIsometricCompleteAlgClosed coordinateDegreeBoundOfIntegral

theorem tensorSpectrumConnectedOfBase : TensorSpectrumConnectedOfBase.{u} p :=
  tensorSpectrumConnectedOfBase_of_tensorConnected amalgamationProperty isAlgClosedClosure existsIsometricCompleteAlgClosed
    (tensorConnectedOfSimpleAdjoin_of_uniquePointOverMaximal openRestrictionOfFiniteSeparable (uniquePointOverMaximal_of_tensorNormMultiplicative tensorNormMultiplicative)) existsMaximalImmediate
include k in
theorem clopenNbhdDiagonalFinite : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p :=
  LinearCompactness.clopenNbhdDiagonalFinite_of_tensorSpectrumConnected (k := k) (tensorSpectrumConnectedOfBase p) existsIsometricCompleteAlgClosed amalgamationProperty

theorem existsOneParameterSubgroupOfInfiniteUnitriangular : WoundFrames.ExistsOneParameterSubgroupOfInfiniteUnitriangular.{u} p := Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.existsOneParameterSubgroupOfInfiniteUnitriangular zariskiClosureContainsAdditiveCurve

end Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls
