module

public import Desingularization.LogResolution.IsometricExtensions.DerivativeDefect

@[expose] public section

section TowerFactorization

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

lemma isPolydiscAutomorphism_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

lemma hasIntegralCoeffs_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := fun I => by
  rw [map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) ?_)
  rw [norm_neg]
  exact hg I

lemma hasBoundedCoeffs_sub_X {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

lemma isAdmissibleSubst_of_isPolydiscAutomorphism {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := fun m =>
  ⟨(hδ.1 m).1, by
    have hle := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sub_X hδ m) 0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at hle
    exact hle.trans (h m)⟩

lemma isCoeffBoundedPow_of_constantCoeff_eq_zero {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) (h0 : constantCoeff h = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 h := fun J => by
  by_cases hJ : J = 0
  · subst hJ
    rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]
    positivity
  · have h1 : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    have h2 : 1 - J.degree = 0 := by omega
    rw [h2, pow_zero, mul_one]
    exact hh J

variable [CompleteSpace P]

lemma norm_constantCoeff_comp_eq_one {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) (h1 : ‖constantCoeff g‖ = 1) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g)‖ = 1 := by
  set g0 := constantCoeff g with hg0
  have hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g - C g0) := hasIntegralCoeffs_sub hg (hasIntegralCoeffs_C h1.le)
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g = C g0 + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (g - C g0) := by
    conv_lhs => rw [show g = C g0 + (g - C g0) by ring]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) ⟨1, hh⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
  have hsmall : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (g - C g0))‖ ≤ ρ := by
    have hf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ hρ0 hρ1.le zero_le_one
      (isCoeffBoundedPow_of_constantCoeff_eq_zero hh (by rw [map_sub, constantCoeff_C, hg0, sub_self]) hρ0) 0
    simpa [coeff_zero_eq_constantCoeff_apply] using hf
  rw [e, map_add, constantCoeff_C, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, h1]
  · exact max_eq_left (hsmall.trans hρ1.le)
  · rw [h1]
    exact (hsmall.trans_lt hρ1).ne'

lemma isPolydiscAutomorphism_comp_and_supNorm_sub_X_le {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hd' : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m)) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m) - X m) ≤ ρ := by
  have hA := isAdmissibleSubst_of_isPolydiscAutomorphism hδ hd
  have hA' := isAdmissibleSubst_of_isPolydiscAutomorphism hδ' hd'
  refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hA hA' hρ0 hρ1.le) ?_, fun m => ?_⟩
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hA' hρ0 hρ1, map_mul, norm_mul,
      norm_constantCoeff_comp_eq_one hA hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hδ'.1 m).1) hδ'.2, hδ.2, one_mul]
  · have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m) - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m - X m) + (δ m - X m) := by
      conv_lhs => rw [show δ' m = (δ' m - X m) + X m by ring]
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hρ0 hρ1 (hasBoundedCoeffs_sub_X hδ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      ring
    rw [e]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le (hasBoundedCoeffs_sub_X hδ' m)) (hasBoundedCoeffs_sub_X hδ m)).trans
      (max_le ?_ (hd m))
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA hρ0 hρ1.le (hasBoundedCoeffs_sub_X hδ' m)).trans (hd' m)

lemma comp_comp_eq_self_of_comp_eq_self {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ)
    (hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ') {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) (h2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' f = f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m)) f = f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA hA' hρ0 hρ1 hf, h2, h1]

end

lemma norm_lt_one_of_inOpenUnitPolydisc {j : ℕ} {P : Type u} [NormedField P] {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖a‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 ha

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma charP_of_algebra (K : Type u) [Field K] [Algebra K P] [CharP K p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap K P).injective p

lemma coe_coordinate_eq_X : (fun m => (G.u m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => X m := funext G.u_eq

theorem exists_tower_factorization_jacobianAtOrigin_le (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (b : Fin j → G.O) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G b) :
    ∃ (r' : ℕ) (w' b' : Fin j → G.O), IsArtinSchreierTower p r' (fun m => (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G b' ∧
      (∀ m, (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (w' a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 →
        ‖jacobianAtOrigin fun m => (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖a‖ ^ (p - 1) := by
  classical
  have hbig := hb.big
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  haveI : CharP P p := charP_of_algebra k
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  by_cases hex : ∃ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0
  swap
  · push Not at hex
    refine ⟨0, G.u, b, ?_, hb, fun m => ?_, fun a ha hne => absurd (hex a ha) hne⟩
    · rw [coe_coordinate_eq_X]
      exact IsArtinSchreierTower.base _ ⟨isPolydiscAutomorphism_X, fun m => by simp⟩
    · rw [coe_coordinate_eq_X, subst_X]
  obtain ⟨a₀, ha₀, hne₀⟩ := hex
  have hfin := (hFE j P G b hb).2.1 ‖a₀‖ (norm_lt_one_of_inOpenUnitPolydisc ha₀.1)
  set S := {a | a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ ‖a‖ ≤ ‖a₀‖ ∧ a ≠ 0} with hS
  have hSfin : S.Finite := hfin.subset fun a ha => ⟨ha.1, ha.2.1⟩
  obtain ⟨amin, ⟨hamF, hamle, hamne⟩, hmin⟩ :=
    Set.exists_min_image S (fun a => ‖a‖) hSfin ⟨a₀, ha₀, le_rfl, hne₀⟩
  have hminall : ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 → ‖amin‖ ≤ ‖a‖ := fun a ha hne => by
    by_cases h : ‖a‖ ≤ ‖a₀‖
    · exact hmin a ⟨ha, h, hne⟩
    · exact hamle.trans (le_of_not_ge h)
  obtain ⟨Δ, ρ, hρa, hfinΔ, hone, hneΔ, hchar, hfree, hhom⟩ := hBD j P G b hb amin hamF hamne
  have hρ1 : ρ < 1 := hρa.trans_lt (norm_lt_one_of_inOpenUnitPolydisc hamF.1)
  have hρ0 : 0 ≤ ρ := by
    obtain ⟨m, -⟩ := Function.ne_iff.1 hamne
    have hm := ((hchar _).1 hone).2.1 m
    simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] using hm
  have hfg : IsFreeAutGroup Δ ρ :=
    { fin := hfinΔ
      one := hone
      aut := fun δ hδ => ⟨((hchar δ).1 hδ).1, ((hchar δ).1 hδ).2.1⟩
      mul := fun δ hδ δ' hδ' => by
        obtain ⟨a1, d1, f1⟩ := (hchar δ).1 hδ
        obtain ⟨a2, d2, f2⟩ := (hchar δ').1 hδ'
        obtain ⟨ha, hd⟩ := isPolydiscAutomorphism_comp_and_supNorm_sub_X_le hρ0 hρ1 a1 d1 a2 d2
        exact (hchar _).2 ⟨ha, hd, fun m => comp_comp_eq_self_of_comp_eq_self hρ0 hρ1 (isAdmissibleSubst_of_isPolydiscAutomorphism a1 d1) (isAdmissibleSubst_of_isPolydiscAutomorphism a2 d2)
          ((G.O_eq _).1 (b m).2) (f1 m) (f2 m)⟩
      free := hfree }
  obtain ⟨r', w', htw, henc, hinv, hlin⟩ :=
    hQuotientIsTower j P hbig (fun m => (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) Δ ρ hρ1 hfg hhom
  have hr' : r' ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.cast_one] at henc
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 henc
    apply hneΔ
    rw [hx] at hone ⊢
    rw [Set.mem_singleton_iff.1 hone]
  have hwint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w' m) ∧ constantCoeff (w' m) = 0 := (hTL j P hmaxi r' w' htw).1.1
  let w'O : Fin j → G.O := fun m => ⟨w' m, (G.O_eq _).2 ⟨1, (hwint m).1⟩⟩
  have hb' : ∀ m, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w' g := fun m =>
    (hinv _ ((G.O_eq _).1 (b m).2)).1 fun δ hδ => ((hchar δ).1 hδ).2.2 m
  choose g hg hgeq using hb'
  let b'O : Fin j → G.O := fun m => ⟨g m, (G.O_eq _).2 (hg m)⟩
  let ΔO : Set (Fin j → G.O) := {δ | (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ}
  have hΔ : (fun (δ : Fin j → G.O) m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' ΔO = Δ := by
    ext δ
    constructor
    · rintro ⟨δO, hδO, rfl⟩
      exact hδO
    · intro hδ
      exact ⟨fun m => ⟨δ m, (G.O_eq _).2 ⟨1, (((hchar δ).1 hδ).1.1 m).1⟩⟩, hδ, rfl⟩
  have hgen : GenericConjugateToOrigin k p G b ΔO := (hFE j P G b hb).2.2.2 ρ ΔO hρ1 fun δ => hchar _
  have hhpd : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G b'O := by
    have h := hQuotientHomogeneous j P G b hb ΔO ρ r' w'O b'O hρ1
    dsimp only at h
    rw [hΔ] at h
    exact h hfg hhom hgen htw henc hinv hgeq
  refine ⟨r', w'O, b'O, htw, hhpd, hgeq, fun a ha hne => ?_⟩
  calc ‖jacobianAtOrigin (fun m => (w'O m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ = ‖jacobianAtOrigin w'‖ := rfl
    _ ≤ ρ ^ (p - 1) := hlin hr'
    _ ≤ ‖amin‖ ^ (p - 1) := pow_le_pow_left₀ hρ0 hρa _
    _ ≤ ‖a‖ ^ (p - 1) := pow_le_pow_left₀ (norm_nonneg _) (hminall a ha hne) _

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end TowerFactorization

section LimitSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_smul {c : P} (hc : ‖c‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c • f) := fun I => by
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) (hf I)

lemma hasIntegralCoeffs_sum {ι : Type} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasIntegralCoeffs_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasIntegralCoeffs_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst w g) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩
  have h0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  exact hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one ⟨1, hg⟩)
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one ⟨1, hg⟩).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg))

lemma coeff_single_one_sum_C_mul_X (v : Fin j → P) (b : Fin j) :
    coeff (Finsupp.single b 1) (∑ c, C (v c) * (X c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = v b := by
  classical
  rw [map_sum]
  simp_rw [coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; rw [if_neg, mul_zero]
    intro h; exact hc (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

variable [CompleteSpace P]

theorem exists_limit_subst_of_jacobianAtOrigin_bounded_below (hLI : ExistsLimitLatticeOfBoundedDet.{u}) (hLC : Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u}) (hN : UltrametricInverseFunction.{u}) (hmaxi : IsMaximalValuedField P)
    (W : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hint : ∀ n m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W n m) ∧ constantCoeff (W n m) = 0)
    (hstep : ∀ n, ∃ W' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W' m) ∧ constantCoeff (W' m) = 0) ∧
      ∀ m, W (n + 1) m = subst (W n) (W' m))
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ n, c ≤ ‖jacobianAtOrigin (W n)‖) :
    ∃ (Uinf : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Un : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Uinf i)) ∧
      (∀ n i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Un n i) ∧ constantCoeff (Un n i) = 0 ∧ Uinf i = subst (W n) (Un n i)) ∧
      (∀ n, jacobianAtOrigin (Un n) ≠ 0) ∧ ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖jacobianAtOrigin (Un n)‖ := by
  classical
  choose W' hW'int hW'eq using hstep
  have h0 : ∀ n m, constantCoeff (W n m) = 0 := fun n m => (hint n m).2
  have hdet : ∀ n, (linearPartMatrix (W n)).det ≠ 0 := fun n h => by
    have := hc n; rw [jacobianAtOrigin_eq_det, h, norm_zero] at this; linarith
  have hunit : ∀ n, IsUnit (linearPartMatrix (W n)).det := fun n => isUnit_iff_ne_zero.2 (hdet n)
  have hent : ∀ (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) →
      ∀ a b, ‖linearPartMatrix w a b‖ ≤ 1 := fun w hw a b => (hw a).1 _
  obtain ⟨Ω, hΩ1, hΩ⟩ := hLI j P hmaxi (fun n => linearPartMatrix (W n)) (fun n => linearPartMatrix (W' n)) c hc0
    (fun n a b => ⟨hent _ (hint n) a b, hent _ (hW'int n) a b⟩)
    (fun n => by
      show linearPartMatrix (W (n + 1)) = linearPartMatrix (W' n) * linearPartMatrix (W n)
      rw [show W (n + 1) = fun m => subst (W n) (W' n m) from funext (hW'eq n), linearPartMatrix_subst (h0 n)])
    (fun n => by rw [← jacobianAtOrigin_eq_det]; exact hc n)
  let S : Fin j → ℕ → Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i n => {f | ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ constantCoeff g = 0 ∧
    f = subst (W n) g ∧ ∀ b, coeff (Finsupp.single b 1) f = Ω i b}
  have hSint : ∀ i n, ∀ f ∈ S i n, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f := by
    rintro i n f ⟨g, hg, -, rfl, -⟩; exact hasIntegralCoeffs_subst (hint n) hg
  have hne : ∀ i n, (S i n).Nonempty := by
    intro i n
    set M := Ω * (linearPartMatrix (W n))⁻¹
    refine ⟨_, ∑ c, C (M i c) * X c, hasIntegralCoeffs_sum _ _ fun c _ => ?_, by simp, rfl, fun b => ?_⟩
    · intro I; rw [coeff_C_mul, norm_mul]
      exact mul_le_one₀ (hΩ1 n i c) (norm_nonneg _) (hasIntegralCoeffs_X c I)
    · rw [coeff_single_one_subst (h0 n), show Ω i b = (M * linearPartMatrix (W n)) i b by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hunit n), Matrix.mul_one]]
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [coeff_single_one_sum_C_mul_X]; rfl
  have hdec : ∀ i n, S i (n + 1) ⊆ S i n := by
    rintro i n f ⟨g, hg, hg0, rfl, hlin⟩
    refine ⟨subst (W' n) g, hasIntegralCoeffs_subst (hW'int n) hg, ?_, ?_, ?_⟩
    · rw [constantCoeff_subst (fun m => (hW'int n m).2), hg0]
    · rw [subst_subst (fun m => (hW'int n m).2) (h0 n), show W (n + 1) = fun m => subst (W n) (W' n m)
        from funext (hW'eq n)]
    · exact hlin
  have hcos : ∀ i n, ∀ f ∈ S i n, ∀ g ∈ S i n, ∀ h ∈ S i n, ∀ c : P, ‖c‖ ≤ 1 →
      f + c • (g - h) ∈ S i n := by
    rintro i n f ⟨a, ha, ha0, rfl, hfl⟩ g ⟨b, hb, hb0, rfl, hgl⟩ h ⟨d, hd, hd0, rfl, hhl⟩ c hcn
    have hs := hasSubst_of_constantCoeff_eq_zero (h0 n)
    refine ⟨a + c • (b - d), hasIntegralCoeffs_add ha (hasIntegralCoeffs_smul hcn (hasIntegralCoeffs_sub hb hd)), ?_, ?_, fun e => ?_⟩
    · simp [ha0, hb0, hd0]
    · rw [subst_add hs, subst_smul hs, subst_sub hs]
    · rw [map_add, map_smul, map_sub, hfl, hgl, hhl]; simp
  have hcl : ∀ i n (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ T : Finset (Fin j →₀ ℕ), ∃ g ∈ S i n, ∀ I ∈ T, coeff I g = coeff I f) →
      f ∈ S i n := by
    intro i n f hT
    obtain ⟨⟨s, hs, -⟩, -⟩ := hN j P (W n) (hint n) (by rw [jacobianAtOrigin_eq_det]; exact hdet n)
    have hs0 : ∀ m, constantCoeff (s m) = 0 := fun m => (hs m).1
    refine ⟨subst s f, fun J => ?_, ?_, ?_, fun b => ?_⟩
    · obtain ⟨g, ⟨gT, hgT, -, rfl, -⟩, hag⟩ := hT (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le J.degree).toFinset
      rw [coeff_subst_eq_of_coeff_eq_of_degree_le hs0 (f' := subst (W n) gT) fun I hI =>
          (hag I ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le J.degree).mem_toFinset.2 hI)).symm,
        subst_subst (h0 n) hs0, show (fun m => subst s (W n m)) = fun m => X m from
          funext fun m => (hs m).2.1, subst_X]
      exact hgT J
    · obtain ⟨g, ⟨gT, -, hgT0, rfl, -⟩, hag⟩ := hT {0}
      rw [constantCoeff_subst hs0, ← coeff_zero_eq_constantCoeff_apply,
        ← hag 0 (Finset.mem_singleton_self 0), coeff_zero_eq_constantCoeff_apply,
        constantCoeff_subst (h0 n), hgT0]
    · rw [subst_subst hs0 (h0 n), show (fun m => subst (W n) (s m)) = fun m => X m from
        funext fun m => (hs m).2.2, subst_X]
    · obtain ⟨g, ⟨gT, -, -, rfl, hl⟩, hag⟩ := hT {Finsupp.single b 1}
      rw [← hag _ (Finset.mem_singleton_self _), hl]
  have hU : ∀ i, (⋂ n, S i n).Nonempty := fun i =>
    hLC j P hmaxi.sph (S i) (fun n => ⟨hne i n, hdec i n⟩) (hSint i) (hcos i) (hcl i)
  choose Uinf hUinf using hU
  have hmem : ∀ i n, Uinf i ∈ S i n := fun i n => Set.mem_iInter.1 (hUinf i) n
  choose Un hUn hUn0 hUneq hUnl using hmem
  let Un' : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n i => Un i n
  have hlinM : ∀ n, linearPartMatrix (Un' n) * linearPartMatrix (W n) = Ω := fun n => by
    ext i b
    rw [Matrix.mul_apply, ← hUnl i n b, hUneq i n, coeff_single_one_subst (h0 n)]
    rfl
  have hlinM' : ∀ n, linearPartMatrix (Un' n) = Ω * (linearPartMatrix (W n))⁻¹ := fun n => by
    rw [← hlinM n, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hunit n), Matrix.mul_one]
  have hbig : ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖jacobianAtOrigin (Un' n)‖ := fun γ hγ => by
    obtain ⟨n, hn⟩ := hΩ γ hγ
    exact ⟨n, by rw [jacobianAtOrigin_eq_det, hlinM']; exact hn⟩
  refine ⟨Uinf, Un', fun i => hSint i 0 _ (Set.mem_iInter.1 (hUinf i) 0), fun n i => ⟨hUn i n, hUn0 i n, hUneq i n⟩,
    fun n hz => ?_, hbig⟩
  obtain ⟨n', hn'⟩ := hbig (1 / 2) (by norm_num)
  have hΩ0 : Ω.det = 0 := by rw [← hlinM n, Matrix.det_mul, ← jacobianAtOrigin_eq_det, hz, zero_mul]
  rw [jacobianAtOrigin_eq_det, hlinM', Matrix.det_mul, hΩ0, zero_mul, norm_zero] at hn'
  norm_num at hn'

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end LimitSubstitution

section TowerDecomposition

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

structure TowerDecomposition (k : Type u) [Field k] (p : ℕ) {j : ℕ} {P : Type u} [NormedField P] [Algebra k P]
    (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) : Type u where
  r : ℕ
  w : Fin j → G.O
  b : Fin j → G.O
  tower : IsArtinSchreierTower p r fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  hpd : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G b
  eq : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

def towerDecompositionBase (β : Fin j → G.O) (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) : TowerDecomposition k p G β where
  r := 0
  w := G.u
  b := β
  tower := by rw [coe_coordinate_eq_X]; exact IsArtinSchreierTower.base _ ⟨isPolydiscAutomorphism_X, fun m => by simp⟩
  hpd := hβ
  eq := fun m => by rw [coe_coordinate_eq_X, subst_X]

lemma jacobianAtOrigin_towerDecompositionBase (β : Fin j → G.O) (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) :
    jacobianAtOrigin (fun m => ((towerDecompositionBase G β hβ).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
  show jacobianAtOrigin (fun m => (G.u m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1
  rw [coe_coordinate_eq_X, jacobianAtOrigin_eq_det]
  have hM : linearPartMatrix (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
    ext a b
    simp only [linearPartMatrix, Matrix.of_apply, coeff_X, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  rw [hM, Matrix.det_one]

theorem exists_towerDecomposition_succ (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) {β : Fin j → G.O} (S : TowerDecomposition k p G β) :
    ∃ (S' : TowerDecomposition k p G β) (w' : Fin j → G.O) (r' : ℕ), IsArtinSchreierTower p r' (fun m => (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      (∀ m, (S'.w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (S.w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (S.b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 →
        ‖jacobianAtOrigin fun m => (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖a‖ ^ (p - 1) := by
  have hbig := S.hpd.big
  haveI : CharP P p := charP_of_algebra k
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  obtain ⟨r', w', b', htw, hhpd, heq, hlin⟩ := exists_tower_factorization_jacobianAtOrigin_le G hBD hQuotientIsTower hQuotientHomogeneous hFE hTL S.b S.hpd
  have hT := hTL j P hmaxi S.r _ S.tower
  have hw0 : ∀ m, constantCoeff (S.w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun m => (hT.1.1 m).2
  have hw'0 : ∀ m, constantCoeff (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun m => ((hTL j P hmaxi r' _ htw).1.1 m).2
  let wN : Fin j → G.O := fun m => ⟨subst (fun a => (S.w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    (G.O_eq _).2 (hT.2.1 _ ((G.O_eq _).1 (w' m).2)).1⟩
  have heqN : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (wN a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro m; rw [S.eq m, heq m, subst_subst hw'0 hw0]
  let S' : TowerDecomposition k p G β :=
    { r := S.r + r'
      w := wN
      b := b'
      tower := hT.2.2.1 r' _ htw
      hpd := hhpd
      eq := heqN }
  exact ⟨S', w', r', htw, fun m => rfl, hlin⟩

theorem exists_jacobianAtOrigin_lower_bound_and_fiber_norm_gt (hTL : TowerProperties.{u} p) {β : Fin j → G.O} (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    (sq : ℕ → TowerDecomposition k p G β) (w' : ℕ → Fin j → G.O)
    (hw : ∀ n m, ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hlin : ∀ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 →
      ‖jacobianAtOrigin fun m => (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖a‖ ^ (p - 1))
    (h0 : jacobianAtOrigin (fun m => ((sq 0).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖) ∧
    ∀ d : ℝ, d < 1 → ∃ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 → d < ‖a‖ := by
  have hbig := hβ.big
  haveI : CharP P p := charP_of_algebra k
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  have hT : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun n m => ((hT n).1.1 m).2
  have hl0 : jacobianAtOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hβ.jc.1
  set C0 : ℝ := ∑ a, Desingularization.NonarchimedeanAnalysis.supNorm (β a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hC0
  have hC0n : 0 ≤ C0 := Finset.sum_nonneg fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  set B : ℝ := (Nat.factorial j : ℝ) * C0 ^ j with hB
  have hbound : ∀ n, ‖jacobianAtOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ B * ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ := by
    intro n
    have e : (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
      funext (sq n).eq
    rw [e, jacobianAtOrigin_subst (hw0 n), norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [jacobianAtOrigin_eq_det]
    refine norm_det_le _ hC0n fun a b => ?_
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((sq n).b a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 ((sq n).b a).2
    calc ‖linearPartMatrix (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a b‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm ((sq n).b a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd _
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (β a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by rw [(sq n).eq a, ((hT n).2.1 _ hbd).2]
      _ ≤ C0 := Finset.single_le_sum (f := fun a => Desingularization.NonarchimedeanAnalysis.supNorm (β a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
          (Finset.mem_univ a)
  have hB0 : 0 < B := by
    by_contra hB0; push Not at hB0
    have h1 := hbound 0
    have h2 : ‖jacobianAtOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 0 :=
      h1.trans (mul_nonpos_of_nonpos_of_nonneg hB0 (norm_nonneg _))
    exact hl0 (norm_le_zero_iff.1 h2)
  set c := ‖jacobianAtOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ / B with hc
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 hl0) hB0
  have hcle : ∀ n, c ≤ ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ := fun n => by
    rw [hc, div_le_iff₀ hB0, mul_comm]; exact hbound n
  refine ⟨⟨c, hcpos, hcle⟩, fun d hd1 => ?_⟩
  by_contra hcon
  push Not at hcon
  choose a ha hane hale using hcon
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hale 0)
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hstep : ∀ n, ‖jacobianAtOrigin fun m => (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ d := fun n =>
    (hlin n _ (ha n) (hane n)).trans ((pow_le_pow_left₀ (norm_nonneg _) (hale n) _).trans
      (pow_le_of_le_one hd0 hd1.le hp1))
  have hpow : ∀ n, ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ d ^ n := by
    intro n
    induction n with
    | zero => rw [h0, norm_one, pow_zero]
    | succ n ih =>
      have e : (fun m => ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
          fun m => subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := funext (hw n)
      rw [e, jacobianAtOrigin_subst (hw0 n), norm_mul, pow_succ, mul_comm (d ^ n)]
      exact mul_le_mul (hstep n) ih (norm_nonneg _) hd0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hcpos hd1
  linarith [hcle n, hpow n]

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end TowerDecomposition

section TowerFieldMapTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma subst_algebraMap {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (c : P) :
    subst w (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero hw0)]; exact AlgHom.commutes _ c

lemma apply_embedding_algebraMap_of_isTowerFieldMap {w : Fin j → G.O} (hw0 : ∀ m, constantCoeff (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) {σ : G.E →+* G.E}
    (hσ : IsTowerFieldMap G w σ) (c : P) : σ (G.ψ (algebraMap P G.O c)) = G.ψ (algebraMap P G.O c) :=
  hσ.2.1 _ _ (by rw [Subalgebra.coe_algebraMap]; exact (subst_algebraMap hw0 c).symm)

lemma isClosed_range_of_isIsometric (σ : G.E →+* G.E) (h : IsIsometric σ) : IsClosed (Set.range σ) :=
  (AddMonoidHomClass.isometry_of_norm σ h).isClosedEmbedding.isClosed_range

theorem isClosed_iInf_fieldRange_and_mem (hFE : FibersUnderBaseChange k p) {β : Fin j → G.O} (sq : ℕ → TowerDecomposition k p G β)
    (hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) (σ : ℕ → G.E →+* G.E)
    (hσ : ∀ n, IsTowerFieldMap G (sq n).w (σ n))
    (hd : ∀ d : ℝ, d < 1 → ∃ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 → d < ‖a‖) :
    IsClosed ((⨅ n, (σ n).fieldRange : Subfield G.E) : Set G.E) ∧
    (∀ c : P, G.ψ (algebraMap P G.O c) ∈ (⨅ n, (σ n).fieldRange)) ∧
    (∀ m, G.ψ (β m) ∈ (⨅ n, (σ n).fieldRange)) ∧
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
      d < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂ → ∀ a ∈ (⨅ n, (σ n).fieldRange), T₁ a = T₂ a) := by
  refine ⟨?_, fun c => Subfield.mem_iInf.2 fun n => ⟨_, apply_embedding_algebraMap_of_isTowerFieldMap G (hw0 n) (hσ n) c⟩,
    fun m => Subfield.mem_iInf.2 fun n => ⟨_, (hσ n).2.1 _ _ ((sq n).eq m)⟩, ?_⟩
  · rw [Subfield.coe_iInf]
    exact isClosed_iInter fun n => by
      rw [RingHom.coe_fieldRange]; exact isClosed_range_of_isIsometric G _ (hσ n).1
  · intro H _ _ _ T₁ T₂ d hd1 hP a ha
    obtain ⟨n, hn⟩ := hd d hd1
    have heq : T₁.comp (σ n) = T₂.comp (σ n) := by
      by_contra hne
      have hP' : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G (sq n).b d (T₁.comp (σ n)) (T₂.comp (σ n)) := by
        refine ⟨⟨fun x => ?_, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
        · simp only [RingHom.comp_apply]
          exact ⟨((hP.1.1 _).1).trans ((hσ n).1 x), ((hP.1.1 _).2).trans ((hσ n).1 x)⟩
        · simp only [RingHom.comp_apply, apply_embedding_algebraMap_of_isTowerFieldMap G (hw0 n) (hσ n) c]; exact hP.1.2.1 c
        · simp only [RingHom.comp_apply, (hσ n).2.1 _ _ ((sq n).eq m)]; exact hP.1.2.2 m
        · simp only [RingHom.comp_apply]; rw [← (hσ n).1 x]; exact hP.2 _
      obtain ⟨a', ha', hane, hale⟩ :=
        (hFE j P G (sq n).b (sq n).hpd).2.2.1 H _ _ d hd1 hP' hne
      linarith [hn a' ha' hane]
    obtain ⟨y, rfl⟩ := (Subfield.mem_iInf.1 ha) n
    exact RingHom.congr_fun heq y

end

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma constantCoeff_taylor_sub_C_eq_zero (x : G.E) : constantCoeff (G.taylor x - C x) = 0 := by
  rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasIntegralCoeffs_taylor_sub_C (x : G.E) (hx : ‖x‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G.taylor x - C x) := fun I => by
  classical
  rw [map_sub, coeff_C]
  split_ifs with h
  · subst h; rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (G.norm_coeff_taylor_le x I).trans hx

lemma jacobianAtOrigin_taylor_sub_C (x : Fin j → G.E) :
    jacobianAtOrigin (fun a => G.taylor (x a) - C (x a)) = jacobianAtOrigin (fun a => G.taylor (x a)) := by
  unfold jacobianAtOrigin
  congr 1
  ext a b
  simp only [Matrix.of_apply, map_sub, coeff_single_one_C, sub_zero]

lemma norm_embedding_le_one (f : G.O) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma subst_injective_of_jacobianAtOrigin_ne_zero (hN : UltrametricInverseFunction.{u}) (V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)
    (hV : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V a) ∧ constantCoeff (V a) = 0) (hl : jacobianAtOrigin V ≠ 0) {t t' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E}
    (h : subst V t = subst V t') : t = t' := by
  obtain ⟨⟨sV, hsV, -⟩, -⟩ := hN j G.E V hV hl
  have key : ∀ t, subst sV (subst V t) = t := fun t => by
    rw [subst_subst (fun a => (hV a).2) (fun a => (hsV a).1),
      show (fun a => subst sV (V a)) = fun a => X a from funext fun a => (hsV a).2.1, subst_X]
  rw [← key t, h, key]

lemma taylor_eq_subst_map_subst_of_isTowerFieldMap {w : Fin j → G.O} {σ : G.E →+* G.E} (hσ : IsTowerFieldMap G w σ) (U : Fin j → G.O)
    (s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (hsc : ∀ a, constantCoeff (s a) = 0)
    (hsF : ∀ a, subst (fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c))) (s a) = X a)
    (bb bt : G.O) (hb : σ (G.ψ bb) = G.ψ bt) :
    G.taylor (G.ψ bt) = subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a))))
      (map σ (subst s (G.taylor (G.ψ bb)))) := by
  set e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun a => G.taylor (G.ψ (w a)) - C (G.ψ (w a)) with he
  have he0 : ∀ a, constantCoeff (e a) = 0 := fun a => constantCoeff_taylor_sub_C_eq_zero G _
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c)) with hF
  have hF0 : ∀ c, constantCoeff (F c) = 0 := fun c => constantCoeff_taylor_sub_C_eq_zero G _
  have hmF0 : ∀ c, constantCoeff (map σ (F c)) = 0 := fun c => by
    rw [constantCoeff_map, hF0, map_zero]
  have hV : (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) = fun a => subst e (map σ (F a)) := by
    funext a
    rw [hσ.2.2, hF, map_sub, map_C, subst_sub (hasSubst_of_constantCoeff_eq_zero he0), subst_C]
  rw [← hb, hσ.2.2, hV, ← subst_subst hmF0 he0]
  congr 1
  rw [← map_subst (hasSubst_of_constantCoeff_eq_zero hF0), subst_subst hsc hF0, show (fun a => subst F (s a)) = fun a => X a from
    funext hsF, subst_X]

lemma norm_mul_pow_two_mul_le_of_le {γ l : ℝ} (hγ0 : 0 < γ) (hγl : γ ≤ l) {x : G.E} {d : ℕ} (hd : d ≠ 0)
    (h : ‖x‖ * l ^ (2 * d) ≤ l) : ‖x‖ * γ ^ (2 * d) ≤ γ := by
  have hl0 : 0 < l := hγ0.trans_le hγl
  have hq0 : 0 ≤ γ / l := (div_pos hγ0 hl0).le
  have hq1 : γ / l ≤ 1 := (div_le_one hl0).2 hγl
  have e1 : γ ^ (2 * d) = l ^ (2 * d) * (γ / l) ^ (2 * d) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hl0 _).ne']
  have e2 : (γ / l) ^ (2 * d) ≤ γ / l := pow_le_of_le_one hq0 hq1 (by omega)
  calc ‖x‖ * γ ^ (2 * d) = (‖x‖ * l ^ (2 * d)) * (γ / l) ^ (2 * d) := by rw [e1]; ring
    _ ≤ l * (γ / l) := mul_le_mul h e2 (pow_nonneg hq0 _) hl0.le
    _ = γ := by field_simp

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end TowerFieldMapTaylor

section TowerLevel

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

theorem nonempty_towerLevel (hN : UltrametricInverseFunction.{u}) (β : Fin j → G.O) (Kh : Subfield G.E) (γ : ℝ) (hγ0 : 0 < γ)
    (r : ℕ) (w : Fin j → G.O) (htow : IsArtinSchreierTower p r fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (σ : G.E →+* G.E) (hsig : IsTowerFieldMap G w σ) (hdeg : Module.finrank σ.fieldRange G.E = p ^ r)
    (htowT : IsArtinSchreierTower p r fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) (hKh : Kh ≤ σ.fieldRange)
    (U : Fin j → G.O) (hUint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hUmem : ∀ m, σ (G.ψ (U m)) ∈ Kh)
    (hbig : γ ≤ ‖jacobianAtOrigin fun m => G.taylor (G.ψ (U m))‖)
    (bb : Fin j → G.O) (hbb : ∀ m, σ (G.ψ (bb m)) = G.ψ (β m))
    (hmem : ∀ tn : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m, G.taylor (G.ψ (β m)) =
      subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) (tn m)) → ∀ m I, coeff I (tn m) ∈ Kh) :
    Nonempty (TowerLevel p G β Kh γ) := by
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c)) with hF
  have hFint : ∀ c, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F c) ∧ constantCoeff (F c) = 0 := fun c =>
    ⟨hasIntegralCoeffs_taylor_sub_C G _ (norm_embedding_le_one G _ (hUint c)), constantCoeff_taylor_sub_C_eq_zero G _⟩
  have hlF : jacobianAtOrigin F = jacobianAtOrigin fun m => G.taylor (G.ψ (U m)) := jacobianAtOrigin_taylor_sub_C G _
  have hbig' : γ ≤ ‖jacobianAtOrigin F‖ := by rw [hlF]; exact hbig
  have hl0 : jacobianAtOrigin F ≠ 0 := by
    intro h
    rw [h, norm_zero] at hbig'
    linarith
  obtain ⟨⟨s, hs, hsb⟩, -⟩ := hN j G.E F hFint hl0
  have htn : ∀ m, G.taylor (G.ψ (β m)) = subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a))))
      (map σ (subst s (G.taylor (G.ψ (bb m))))) := fun m =>
    taylor_eq_subst_map_subst_of_isTowerFieldMap G hsig U s (fun a => (hs a).1) (fun a => (hs a).2.2) (bb m) (β m) (hbb m)
  have hsle : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ := by
    intro m I
    by_cases hI : I.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff I).1 hI, coeff_zero_eq_constantCoeff_apply, (hs m).1, norm_zero,
        zero_mul]
      exact hγ0.le
    · exact norm_mul_pow_two_mul_le_of_le G hγ0 hbig' hI (hsb m I)
  let L : TowerLevel p G β Kh γ :=
    { r := r
      w := w
      tower := htow
      σ := σ
      sig := hsig
      deg := hdeg
      towT := htowT
      Kh_le := hKh
      U := U
      U_int := hUint
      U_mem := hUmem
      big := hbig
      tn := fun m => map σ (subst s (G.taylor (G.ψ (bb m))))
      tn_mem := hmem _ htn
      tn_eq := htn
      s := s
      s_inv := hs
      s_le := hsle }
  exact ⟨L⟩

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end TowerLevel

section FiberFiniteOrTowerLevels

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.DerivativeDefect

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem fiberFiniteOrTowerLevels_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hExistsTowerQuotient : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap k p) (hLI : ExistsLimitLatticeOfBoundedDet.{u}) (hLC : Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u})
    (hN : UltrametricInverseFunction.{u}) : FiberFiniteOrTowerLevels k p := by
  intro j P _ _ _ G β hβ
  classical
  right
  have hbig := hβ.big
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  haveI : CharP P p := charP_of_algebra k
  haveI : IsAlgClosed P := hbig.ac
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  choose nxt wn rn htw hwn hlin using fun S : TowerDecomposition k p G β => exists_towerDecomposition_succ G hBD hExistsTowerQuotient hQuotientHomogeneous hFE hTL S
  let sq : ℕ → TowerDecomposition k p G β := fun n => nxt^[n] (towerDecompositionBase G β hβ)
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have hw : ∀ n m, ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (wn (sq n) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun n m => by
    rw [hsq]; exact hwn _ m
  have hTs : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun n m => ((hTs n).1.1 m).2
  obtain ⟨⟨c, hc0, hc⟩, hd⟩ := exists_jacobianAtOrigin_lower_bound_and_fiber_norm_gt G hTL hβ sq (fun n => wn (sq n)) hw
    (fun n => hlin (sq n)) (jacobianAtOrigin_towerDecompositionBase G β hβ)
  choose σ hσ hdeg using fun n => (hExistsTowerFieldMap j P G hbig (sq n).r (sq n).w (sq n).tower).2
  have htowT : ∀ n, IsArtinSchreierTower p (sq n).r fun m => G.taylor (G.ψ ((sq n).w m)) - C (G.ψ ((sq n).w m)) :=
    fun n => (hExistsTowerFieldMap j P G hbig (sq n).r (sq n).w (sq n).tower).1
  obtain ⟨hKcl, hKP, hKβ, hKpart⟩ := isClosed_iInf_fieldRange_and_mem G hFE sq hw0 σ hσ hd
  obtain ⟨Uinf, Un, hUinf, hUn, hUn0, hUnb⟩ := exists_limit_subst_of_jacobianAtOrigin_bounded_below hLI hLC hN hmaxi
    (fun n m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun n m => (hTs n).1.1 m)
    (fun n => ⟨fun m => (wn (sq n) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), fun m => (hTL j P hmaxi _ _ (htw (sq n))).1.1 m,
      fun m => hw n m⟩) hc0 hc
  let UO : ℕ → Fin j → G.O := fun n i => ⟨Un n i, (G.O_eq _).2 ⟨1, (hUn n i).1⟩⟩
  let UiO : Fin j → G.O := fun i => ⟨Uinf i, (G.O_eq _).2 ⟨1, hUinf i⟩⟩
  have hσU : ∀ n i, σ n (G.ψ (UO n i)) = G.ψ (UiO i) := fun n i => (hσ n).2.1 _ _ (hUn n i).2.2
  set Kh : Subfield G.E := ⨅ n, (σ n).fieldRange with hKh
  have hUmem : ∀ i, G.ψ (UiO i) ∈ Kh := fun i => Subfield.mem_iInf.2 fun n => ⟨_, hσU n i⟩
  set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun a => G.taylor (G.ψ (UiO a)) - C (G.ψ (UiO a)) with hV
  have hVint : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V a) ∧ constantCoeff (V a) = 0 := fun a =>
    ⟨hasIntegralCoeffs_taylor_sub_C G _ (norm_embedding_le_one G _ (hUinf a)), constantCoeff_taylor_sub_C_eq_zero G _⟩
  have hlV : jacobianAtOrigin V ≠ 0 := by
    rw [hV, jacobianAtOrigin_taylor_sub_C]
    intro h
    have h1 := norm_jacobianAtOrigin_le_taylor_embedding G UiO
    rw [h, norm_zero] at h1
    have e : (fun a => (UiO a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        fun a => subst (fun m => ((sq 0).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (Un 0 a) := funext fun a => (hUn 0 a).2.2
    rw [e, jacobianAtOrigin_subst (hw0 0)] at h1
    rcases mul_eq_zero.1 (norm_le_zero_iff.1 h1) with h2 | h2
    · exact hUn0 0 h2
    · have := hc 0; rw [h2, norm_zero] at this; linarith
  have hVeq : ∀ n, (fun a => G.taylor (σ n (G.ψ (UO n a))) - C (σ n (G.ψ (UO n a)))) = V := fun n =>
    funext fun a => by rw [hσU]
  have hsol : ∀ N, ∃ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m I, coeff I (t m) ∈ (σ N).fieldRange) ∧
      ∀ m, G.taylor (G.ψ (β m)) = subst V (t m) := by
    intro N
    set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (UO N c)) - C (G.ψ (UO N c)) with hF
    have hFint : ∀ c, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F c) ∧ constantCoeff (F c) = 0 := fun c =>
      ⟨hasIntegralCoeffs_taylor_sub_C G _ (norm_embedding_le_one G _ (hUn N c).1), constantCoeff_taylor_sub_C_eq_zero G _⟩
    have hl0 : jacobianAtOrigin F ≠ 0 := by
      rw [hF, jacobianAtOrigin_taylor_sub_C]
      intro h
      have h1 := norm_jacobianAtOrigin_le_taylor_embedding G (UO N)
      rw [h, norm_zero] at h1
      exact hUn0 N (norm_le_zero_iff.1 h1)
    obtain ⟨⟨s, hs, -⟩, -⟩ := hN j G.E F hFint hl0
    refine ⟨fun m => map (σ N) (subst s (G.taylor (G.ψ ((sq N).b m)))),
      fun m I => RingHom.mem_fieldRange.2 ⟨_, rfl⟩, fun m => ?_⟩
    rw [taylor_eq_subst_map_subst_of_isTowerFieldMap G (hσ N) (UO N) s (fun a => (hs a).1) (fun a => (hs a).2.2) ((sq N).b m) (β m)
      ((hσ N).2.1 _ _ ((sq N).eq m)), hVeq N]
  have hKmem : ∀ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m, G.taylor (G.ψ (β m)) = subst V (t m)) →
      ∀ m I, coeff I (t m) ∈ Kh := by
    intro t ht m I
    refine Subfield.mem_iInf.2 fun N => ?_
    obtain ⟨t', ht'm, ht'⟩ := hsol N
    have : t m = t' m := subst_injective_of_jacobianAtOrigin_ne_zero G hN V hVint hlV ((ht m).symm.trans (ht' m))
    rw [this]; exact ht'm m I
  refine ⟨Kh, hKcl, hKP, hKβ, hKpart, fun γ hγ0 hγ1 => ?_⟩
  obtain ⟨n, hn⟩ := hUnb γ hγ1
  exact nonempty_towerLevel G hN β Kh γ hγ0 (sq n).r (sq n).w (sq n).tower (σ n) (hσ n) (hdeg n) (htowT n)
    (iInf_le _ n) (UO n) (fun m => (hUn n m).1) (fun m => by rw [hσU]; exact hUmem m)
    (hn.trans (norm_jacobianAtOrigin_le_taylor_embedding G (UO n))) (sq n).b (fun m => (hσ n).2.1 _ _ ((sq n).eq m))
    (fun tn htn => hKmem tn fun m => by rw [htn m, hVeq n])

end Desingularization.LogResolution.FiberSystems

end FiberFiniteOrTowerLevels
