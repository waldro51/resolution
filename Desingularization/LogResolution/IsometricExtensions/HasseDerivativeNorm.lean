import Desingularization.LogResolution.IsometricExtensions.BoundedLift

section BoundedFrobeniusDecomposition

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

omit [IsUltrametricDist P] in
lemma norm_iterateFrobeniusEquiv_symm_le (N : ℕ) (c : P) : ‖(iterateFrobeniusEquiv P p N).symm c‖ ≤ max 1 ‖c‖ := by
  have hy : ((iterateFrobeniusEquiv P p N).symm c) ^ p ^ N = c :=
    (iterateFrobeniusEquiv P p N).apply_symm_apply c
  rcases le_or_gt ‖(iterateFrobeniusEquiv P p N).symm c‖ 1 with h | h
  · exact le_trans h (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    conv_rhs => rw [← hy]
    rw [norm_pow]
    exact le_self_pow₀ h.le (pow_ne_zero _ hp.out.ne_zero)

omit [IsUltrametricDist P] in
lemma hasBoundedCoeffs_frobeniusRootPart (N : ℕ) (I : Fin j →₀ ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frobeniusRootPart p N I f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun K => ?_⟩
  rw [frobeniusRootPart, coeff_map]
  exact le_trans (norm_iterateFrobeniusEquiv_symm_le N _) (max_le_max le_rfl (by rw [coeff_exponentClassPart]; exact hC _))

noncomputable def boundedX (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Fin j → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := fun i => ⟨X i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i⟩

noncomputable def frobeniusDecompositionBounded (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : MvPolynomial (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  ∑ I ∈ exponentBox j (p ^ N), MvPolynomial.monomial I (⟨frobeniusRootPart p N I f, hasBoundedCoeffs_frobeniusRootPart N I f.2⟩ ^ p ^ N)

lemma map_frobeniusDecompositionBounded (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    MvPolynomial.map (boundedSubtype j P) (frobeniusDecompositionBounded p N f) = frobeniusDecomposition p N f := by
  simp only [frobeniusDecompositionBounded, frobeniusDecomposition, map_sum, MvPolynomial.map_monomial, map_pow]
  rfl

omit [Fact p.Prime] [CharP P p] [PerfectRing P p] in
lemma boundedSubtype_aeval (F : MvPolynomial (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) :
    boundedSubtype j P (MvPolynomial.aeval (boundedX j P) F) =
      MvPolynomial.aeval (fun i => (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (MvPolynomial.map (boundedSubtype j P) F) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map]
  have h1 : (boundedSubtype j P).comp (algebraMap (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) =
      (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).comp (boundedSubtype j P) := by
    ext x; simp
  rw [h1]; rfl

lemma isEvalWithPowCoeffs_frobeniusDecompositionBounded (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : IsEvalWithPowCoeffs p (boundedX j P) N f (frobeniusDecompositionBounded p N f) := by
  classical
  constructor
  · intro K
    rw [frobeniusDecompositionBounded, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  · apply Subtype.ext
    show boundedSubtype j P (MvPolynomial.aeval (boundedX j P) (frobeniusDecompositionBounded p N f)) = boundedSubtype j P f
    rw [boundedSubtype_aeval, map_frobeniusDecompositionBounded]; exact (isEvalWithPowCoeffs_frobeniusDecomposition N f.1).2

lemma boundedFormalPartialDeriv_eq_aeval_pderiv (N : ℕ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (i : Fin j) :
    (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hg i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =
      MvPolynomial.aeval (boundedX j P) (MvPolynomial.pderiv i (frobeniusDecompositionBounded p (N + 1) ⟨g, hg⟩)) := by
  apply Subtype.ext
  show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i g = boundedSubtype j P (MvPolynomial.aeval (boundedX j P) (MvPolynomial.pderiv i (frobeniusDecompositionBounded p (N + 1) ⟨g, hg⟩)))
  rw [boundedSubtype_aeval, ← MvPolynomial.pderiv_map, map_frobeniusDecompositionBounded]
  exact formalPartialDeriv_eq_aeval_pderiv_frobeniusDecomposition N g i

omit [PerfectRing P p] in
lemma charP_boundedSeries : CharP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) p :=
  charP_of_injective_ringHom (algebraMap P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).injective p

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eq_of_map_boundedSubtype_eq {a b : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)} (h : map (boundedSubtype j P) a = map (boundedSubtype j P) b) :
    a = b := by
  refine MvPowerSeries.ext fun K => Subtype.ext ?_
  have := congrArg (coeff K) h
  simpa [coeff_map] using this

noncomputable def mapIsometricBounded (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ((MvPowerSeries.map (g : P →+* P)).comp (boundedSubtype j P)).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun f => by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun I => by
      show ‖coeff I (map (g : P →+* P) f.1)‖ ≤ C
      rw [coeff_map]; exact le_of_eq_of_le (hg _) (hC I)⟩

lemma boundedSubtype_mapIsometricBounded (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    boundedSubtype j P (mapIsometricBounded g hg f) = map (g : P →+* P) f.1 := rfl

variable [CompleteSpace P]

noncomputable def compBounded {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1).toRingHom).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun f =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2

lemma boundedSubtype_compBounded {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : boundedSubtype j P (compBounded hτ hρ0 hρ1 f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f.1 := rfl

end

lemma constantCoeff_comp {j : ℕ} {P : Type u} [NormedField P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end BoundedFrobeniusDecomposition

section BoundedRestriction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def restrictBounded (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) where
  toFun f := liftBounded (T f.1) (hTb f.1 f.2)
  map_one' := eq_of_map_boundedSubtype_eq (by rw [map_boundedSubtype_liftBounded, map_one]; show T 1 = 1; exact map_one T)
  map_mul' f g := eq_of_map_boundedSubtype_eq (by
    rw [map_boundedSubtype_liftBounded, map_mul, map_boundedSubtype_liftBounded, map_boundedSubtype_liftBounded]; show T (f.1 * g.1) = _; exact map_mul T f.1 g.1)
  map_zero' := eq_of_map_boundedSubtype_eq (by rw [map_boundedSubtype_liftBounded, map_zero]; show T 0 = 0; exact map_zero T)
  map_add' f g := eq_of_map_boundedSubtype_eq (by
    rw [map_boundedSubtype_liftBounded, map_add, map_boundedSubtype_liftBounded, map_boundedSubtype_liftBounded]; show T (f.1 + g.1) = _; exact map_add T f.1 g.1)

lemma coeff_restrictBounded (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    ((coeff K (restrictBounded T hTb f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeff K (T f.1) := rfl

theorem coeff_apply_ringHom_eq_of_fixes_coords (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hT : IsTaylorExpansionInCoords β T)
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (S : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (hSβ : ∀ m, S ⟨β m, hb m⟩ = ⟨β m, hb m⟩) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    coeff K (T (S f).1) = (S ⟨coeff K (T f.1), hTb _ f.2 K⟩).1 := by
  haveI := charP_boundedSeries (j := j) (P := P) (p := p)
  have hc0 : ∀ h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, constantCoeff (restrictBounded T hTb h) = h := fun h => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_restrictBounded, coeff_zero_eq_constantCoeff_apply, hT.1]
  have hTOβ : ∀ m, restrictBounded T hTb ⟨β m, hb m⟩ = C ⟨β m, hb m⟩ + X m := fun m => eq_of_map_boundedSubtype_eq (by
    rw [map_add, map_C, map_X]
    show map (boundedSubtype j P) (liftBounded (T (β m)) _) = _
    rw [map_boundedSubtype_liftBounded, hT.2]; rfl)
  have hdet : IsUnit (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det := by
    have hbj : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := ⟨_, hJ.2⟩
    have hv : boundedSubtype j P (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det =
        Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
      rw [RingHom.map_det]; congr 1
    have : (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det =
        ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β, hbj⟩ := Subtype.ext hv
    rw [this]; exact isUnit_boundedSeries_of_hasConstantNorm hJ hbj
  have hΦ := ringHom_ext_of_isUnit_det_of_map_eq (p := p) (boundedX j P) (fun m => ⟨β m, hb m⟩)
    (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P))
    (fun N f => ⟨_, isEvalWithPowCoeffs_frobeniusDecompositionBounded N f⟩)
    (fun N m => ⟨_, isEvalWithPowCoeffs_frobeniusDecompositionBounded (N + 1) ⟨β m, hb m⟩, fun i => by rw [Matrix.of_apply]; exact boundedFormalPartialDeriv_eq_aeval_pderiv N (hb m) i⟩)
    ((restrictBounded T hTb).comp S) ((MvPowerSeries.map S).comp (restrictBounded T hTb))
    (fun f => by
      simp only [RingHom.comp_apply]
      rw [constantCoeff_map, hc0, hc0])
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [hSβ, hTOβ, map_add, map_C, map_X, hSβ])
    (by simp only [RingHom.comp_apply]; rw [hc0]; exact hdet.map S)
  have := congrArg (fun Φ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =>
    ((coeff K (Φ f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) hΦ
  simp only [RingHom.comp_apply, coeff_map] at this
  rw [coeff_restrictBounded] at this
  exact this

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end BoundedRestriction

section HasseDerivativeNorm

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems

open Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition in
theorem hasseDerivNormAtOriginEqSupNorm_of_charP {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : HasseDerivNormAtOriginEqSupNorm k := by
  intro j P _ _ _ β hBig hb hJ hHom
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : ExpChar P p := ExpChar.prime Fact.out
  haveI : IsAlgClosed P := hBig.ac
  haveI : PerfectRing P p := PerfectField.toPerfectRing p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨T0, hT0, hT0b⟩ := exists_isTaylorExpansionInCoords_hasBoundedCoeffs β hb hJ
  have huniq : ∀ T, IsTaylorExpansionInCoords β T → T = T0 := fun T hT => eq_of_isTaylorExpansionInCoords p β hJ.1 T T0 hT hT0
  refine ⟨⟨T0, hT0, fun T hT => huniq T hT⟩, fun T hT => ?_⟩
  obtain rfl := huniq T hT
  refine ⟨fun f K hf => hT0b f hf K, fun 𝒦 K c hc f hf hker I => ?_⟩
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  have hhb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := hT0b f hfb K
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hBig hhb (lt_of_lt_of_le hlt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hhb I))
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -⟩ := hHom P (RingHom.id P) hBig (fun x => rfl) a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (fun m => (hτ.1 m).2)
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, hρ m⟩
  have hg' : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), g.apply_symm_apply]
  have hvS : ∀ h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) h).1 =
      map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ h.1) := fun h => rfl
  have hSβ : ∀ m, ((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) ⟨β m, hb m⟩ = ⟨β m, hb m⟩ := by
    intro m
    apply Subtype.ext
    rw [hvS]
    have := hτβ m
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    show map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m)) = β m
    have hid : (g.symm : P →+* P).comp (g : P →+* P) = RingHom.id P := by ext x; simp
    rw [this, map_map, hid, MvPowerSeries.map_id, RingHom.id_apply]
  have key := coeff_apply_ringHom_eq_of_fixes_coords p β hb hJ T hT0 hT0b _ hSβ
  have hSint : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) ⟨f, hfb⟩).1 := by
    intro J
    rw [hvS, coeff_map]
    show ‖g.symm _‖ ≤ 1
    rw [hg']
    exact le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le hfb) J)
      (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le hfb) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))
  have hSker : ∀ K' ∈ 𝒦,
      coeff K' (T (((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) ⟨f, hfb⟩).1) = 0 := by
    intro K' hK'
    rw [key ⟨f, hfb⟩ K']
    have : (⟨coeff K' (T f), hT0b _ hfb K'⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = 0 := Subtype.ext (hker K' hK')
    rw [this, map_zero]
    rfl
  have hbound := hc _ hSint hSker
  rw [key ⟨f, hfb⟩ K, hvS, constantCoeff_map, constantCoeff_comp] at hbound
  have ea : (fun m => constantCoeff (τ m)) = a := funext hτ0
  rw [ea] at hbound
  have : ‖(g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum a (coeff K (T f)))‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (coeff K (T f))‖ := hg' _
  rw [this] at hbound
  linarith

end Desingularization.LogResolution.FiberSystems

end HasseDerivativeNorm
