import Desingularization.LogResolution.IsometricExtensions.DerivativeDefect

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
