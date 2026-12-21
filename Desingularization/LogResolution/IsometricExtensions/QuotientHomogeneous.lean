module

public import Desingularization.LogResolution.IsometricExtensions.AdmissibleSubstAtZero

@[expose] public section

section HomogeneityOfQuotientPolydisc

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q]

lemma hasConstantNorm_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) :=
  ⟨by rw [constantCoeff_map]; exact (map_ne_zero i).2 h.1, fun I => by
    rw [norm_coeff_map i hi, constantCoeff_map, hi]; exact h.2 I⟩

lemma isAdmissibleSubst_zero_of_isQuotientPolydisc {p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w :=
  fun m => ⟨(h.1 m).1, by rw [(h.1 m).2, norm_zero]⟩

lemma comp_eq_self_of_invariantsAreSeriesIn [IsUltrametricDist P] {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hinv : InvariantsAreSeriesIn Δ w) (hw0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (a : Fin j) : ∀ δ ∈ Δ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w a) = w a :=
  (hinv (w a) (hw0.hasBoundedCoeffs a)).2
    ⟨X a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a, (subst_X (hasSubst_of_constantCoeff_zero fun m => norm_le_zero_iff.1 (hw0 m).2) a).symm⟩

lemma map_comp_eq_map_map {R : Type u} [NormedField R] (i : P →+* Q) (g : Q →+* R) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g.comp i) f = map g (map i f) := by
  ext I; simp [coeff_map]

lemma norm_ringEquiv_comp_apply (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) :
    ∀ x, ‖((g : Q →+* Q).comp i) x‖ = ‖x‖ := fun x => by
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hg, hi]

end

section
variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

lemma charP_of_algebra (Q : Type u) [NormedField Q] [Algebra k Q] : CharP Q p :=
  charP_of_injective_algebraMap (algebraMap k Q).injective p

lemma isMaximalValuedField_of_isLargeValuedField {Q : Type u} [NormedField Q] [Algebra k Q] (h : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) : IsMaximalValuedField Q :=
  ⟨h.ac, h.sph, h.onto⟩

theorem isHomogeneousEverywhere_of_eq_subst_of_isArtinSchreierTower (hTL : TowerProperties.{u} p) (hIB : InvariantsBaseChange.{u} p) {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] (hPbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    {β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Δ' : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} {r : ℕ} (hρ : ρ < 1)
    (hfree : IsFreeAutGroup Δ' ρ) (hhom : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ') (htow : IsArtinSchreierTower p r w)
    (hcard : Δ'.encard = (p ^ r : ℕ)) (hinv : InvariantsAreSeriesIn Δ' w) (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m))
    (hβeq : ∀ m, β m = subst w (β' m)) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β' ∅ := by
  have : CharP P p := charP_of_algebra (k := k) P
  have hPmax := isMaximalValuedField_of_isLargeValuedField hPbig
  intro Q _ _ _ i hQ hi a ha
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : CharP Q p := charP_of_algebra (k := k) Q
  have hQmax := isMaximalValuedField_of_isLargeValuedField hQ
  obtain ⟨hquot, -, -, hbc⟩ := hTL j P hPmax r w htow
  have hw0 := isAdmissibleSubst_zero_of_isQuotientPolydisc hquot
  obtain ⟨-, -, hpts⟩ := hbc Q i hi
  have hne : ∃ a₀ : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (map i (w m)) = a m := by
    by_contra hc
    have hempty : {a₀ : Fin j → Q | InOpenUnitPolydisc a₀ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (map i (w m)) = a m} = ∅ := by
      ext a₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc ⟨a₀, h⟩
    have h2 := hpts hQ.ac a ha
    rw [hempty, Set.encard_empty] at h2
    have h3 : ((p ^ r : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast pow_ne_zero r hp.out.ne_zero
    exact h3 h2.symm
  obtain ⟨a₀, ha₀, ha₀e⟩ := hne
  obtain ⟨g, τ, hτc, hg, hτ, hτβ, hΔ1, -⟩ := hhom Q i hQ hi a₀ ha₀
  set i' : P →+* Q := (g : Q →+* Q).comp i with hi'def
  have hi' : ∀ x, ‖i' x‖ = ‖x‖ := norm_ringEquiv_comp_apply i hi g hg
  have hmap : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map i' f = map (g : Q →+* Q) (map i f) := fun f => map_comp_eq_map_map i _ f
  obtain ⟨hinvQ, -⟩ := hIB j P hPmax Δ' ρ r w hρ hfree htow hcard hinv Q i' hQmax hi'
  have htowQ : IsArtinSchreierTower p r (fun m => map i' (w m)) := (hbc Q i' hi').1
  obtain ⟨-, hsupQ, -, -⟩ := hTL j Q hQmax r _ htowQ
  have hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => map i (w m)) := isAdmissibleSubst_map i hi hw0
  have hWt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => map i' (w m)) := isAdmissibleSubst_map i' hi' hw0
  have hjw := hquot.2.1
  obtain ⟨ρτ, hρτ0, hρτ1, hτA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  have hjW : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i' (w m)) ≠ 0 := by
    rw [← map_jacobian, constantCoeff_map]; exact (map_ne_zero i').2 hjw.1
  have hτa : (fun m => constantCoeff (τ m)) = a₀ := funext hτc
  have hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i (w m)))‖ =
      ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i' (w m))‖ := by
    rw [constantCoeff_comp hτA hρτ0 hρτ1 (hasBoundedCoeffs_jacobian hV.hasBoundedCoeffs), hτa, ← map_jacobian, ← map_jacobian,
      norm_evalTsum_of_hasConstantNorm (hasConstantNorm_map i hi hjw) ha₀, constantCoeff_map, constantCoeff_map, hi, hi']
  have hinvC : ∀ a', ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (w a')) = subst (fun m => map i' (w m)) h := by
    intro a'
    have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (w a'))) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτA hρτ0 hρτ1.le (hV.hasBoundedCoeffs a')
    obtain ⟨h, hh, he⟩ := (hinvQ _ hF).1 (by
      rintro _ ⟨δ₀, hδ₀, rfl⟩
      obtain ⟨_, ⟨δ₁, hδ₁, rfl⟩, hδeq⟩ := hΔ1 _ ⟨δ₀, hδ₀, rfl⟩
      have hA0 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => map i' (δ₀ m)) := isPolydiscAutomorphism_map i' hi' (hfree.aut δ₀ hδ₀).1
      have hA1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => map i (δ₁ m)) := isPolydiscAutomorphism_map i hi (hfree.aut δ₁ hδ₁).1
      obtain ⟨r0, h00, h01, hB0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA0
      obtain ⟨r1, h10, h11, hB1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA1
      obtain ⟨r2, h20, h21, hB2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism (hfree.aut δ₁ hδ₁).1
      have hR0 : 0 ≤ max ρτ (max r0 r1) := le_max_of_le_left hρτ0
      have hR1 : max ρτ (max r0 r1) < 1 := max_lt hρτ1 (max_lt h01 h11)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB0 (le_trans (le_max_left r0 r1) (le_max_right _ _)))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left _ _)) hR0 hR1 (hV.hasBoundedCoeffs a')]
      have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map i' (δ₀ a)) (τ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (δ₁ m)) := by
        funext m; rw [hδeq m]; simp only [hmap]
      rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left _ _))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB1 (le_trans (le_max_right r0 r1) (le_max_right _ _))) hR0 hR1 (hV.hasBoundedCoeffs a'),
        ← map_comp i hi hB2 h20 h21 (hw0.hasBoundedCoeffs a'), comp_eq_self_of_invariantsAreSeriesIn hinv hw0 a' δ₁ hδ₁])
    exact ⟨h, hh, he⟩
  have hB : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (w m)) (map i (β' m))) =
      subst (fun m => map i' (w m)) (map i' (β' m)) := by
    intro m
    have hs := hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isAdmissibleSubst_zero hw0)
    have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (w m)) (map i (β' m)) = map i (β m) := by
      rw [comp_eq_subst_of_isAdmissibleSubst_zero hV, hβeq, map_subst hs]
    rw [h1, hτβ m]
    show (map (g : Q →+* Q)) (map i (β m)) = _
    rw [hβeq, ← hmap, map_subst hs]
  obtain ⟨τ', hτ'A, hτ'c, hτ'e⟩ := exists_isPolydiscAutomorphism_comp_eq_of_subst hV hτ hWt (fun g hg => (hsupQ g hg).2) hjW hinvC hjac
    (fun m => hasBoundedCoeffs_map i hi (hβ' m)) (fun m => hasBoundedCoeffs_map i' hi' (hβ' m)) hB
  refine ⟨g, τ', fun m => ?_, hg, hτ'A, fun m => ?_, by simp, by simp⟩
  · rw [hτ'c, constantCoeff_comp hτA hρτ0 hρτ1 (hV.hasBoundedCoeffs m), hτa]; exact ha₀e m
  · rw [hτ'e, hmap]

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end HomogeneityOfQuotientPolydisc

section PolydiscAutomorphismCoeffClose

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [hp : Fact p.Prime] [CharP P p]
  [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma constantCoeff_jacobian_taylor_sub_C (w : Fin j → G.O) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) =
      toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hasBoundedCoeffs_jacobian fun m => hasBoundedCoeffs_of_mem_boundedSubalgebra G (w m)) := by
  classical
  let M0 : Matrix (Fin j) (Fin j) G.O :=
    Matrix.of fun a b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (w a)) b)⟩
  have h1 : (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = G.O.val M0.det := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; rw [AlgHom.map_det]; rfl
  have h2 : toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hasBoundedCoeffs_jacobian fun m => hasBoundedCoeffs_of_mem_boundedSubalgebra G (w m)) = G.ψ M0.det := by
    unfold toGaussField; congr 1; exact Subtype.ext h1
  rw [h2, RingHom.map_det]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; rw [RingHom.map_det]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M0]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, map_sub, coeff_C,
    if_neg (by simp [Finsupp.single_eq_zero])]
  have := coeff_single_one_taylor_toGaussField G (hasBoundedCoeffs_of_mem_boundedSubalgebra G (w a)) b
  rw [sub_zero]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
  exact this

end

section

lemma isAdmissibleSubst_and_coeffClose_of_isPolydiscAutomorphism {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {ρ : ℝ}
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ 0) δ ∧ ∀ m, CoeffClose (max ρ 0) (δ m) (X m) := by
  have hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (h.1.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  refine ⟨fun m => ⟨(h.1.1 m).1, ?_⟩, fun m I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) I).trans ((h.2 m).trans (le_max_left _ _))⟩
  have : constantCoeff (δ m) = coeff 0 (δ m - X m) := by
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero]
  rw [this]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) 0).trans ((h.2 m).trans (le_max_left _ _))

lemma comp_sub_C {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {ρ : ℝ}
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (c : E) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F - C c) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F - C c := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hF (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)
  rw [sub_add_cancel, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C] at this
  rw [this, add_sub_cancel_right]

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end PolydiscAutomorphismCoeffClose

section ConjugatePairTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

theorem exists_isConjugatePair_taylor_of_genericConjugateToOrigin (hTL : TowerProperties.{u} p) (hIB : InvariantsBaseChange.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap.{u} k p) {j : ℕ}
    {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [Algebra k P]
    [PerfectRing P p] (hPbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β β' w : Fin j → G.O)
    (Δ : Set (Fin j → G.O)) {ρ : ℝ} {r : ℕ} (hρ : ρ < 1)
    (hfree : IsFreeAutGroup ((fun δ m => (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ) ρ) (hgen : GenericConjugateToOrigin k p G β Δ)
    (htow : IsArtinSchreierTower p r (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hcard : ((fun δ m => (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ).encard = (p ^ r : ℕ))
    (hinv : InvariantsAreSeriesIn ((fun δ m => (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ) (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hβeq : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
      (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧
      (∀ m, constantCoeff (τ m) = 0) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
        (fun m => map ξ (G.taylor (G.ψ (β' m)))) ∅ ∅ := by
  have : CharP P p := charP_of_algebra (k := k) P
  have hPmax := isMaximalValuedField_of_isLargeValuedField hPbig
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, hτ0, hg, hτ, hτβ, hΔ1, -⟩ := hgen
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : CharP Q p := charP_of_algebra (k := k) Q
  have hQmax := isMaximalValuedField_of_isLargeValuedField hQ
  obtain ⟨-, σ, hσ, -⟩ := hExistsTowerFieldMap j P G hPbig r w htow
  set wS : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hwS
  set iQ : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hiQ
  have hiQn : ∀ x, ‖iQ x‖ = ‖x‖ := by
    intro x
    rw [hiQ, RingHom.comp_apply, RingHom.comp_apply, hξ, G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) x) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  set i'' : P →+* Q := (g : Q →+* Q).comp iQ with hi''def
  have hi'' : ∀ x, ‖i'' x‖ = ‖x‖ := norm_ringEquiv_comp_apply iQ hiQn g hg
  have hmap : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map i'' f = map (g : Q →+* Q) (map iQ f) := fun f => map_comp_eq_map_map iQ _ f
  obtain ⟨hquot, -, -, hbc⟩ := hTL j P hPmax r wS htow
  have hw0 := isAdmissibleSubst_zero_of_isQuotientPolydisc hquot
  obtain ⟨hinvQ, -⟩ := hIB j P hPmax _ ρ r wS hρ hfree htow hcard hinv Q i'' hQmax hi''
  have htowQ : IsArtinSchreierTower p r (fun m => map i'' (wS m)) := (hbc Q i'' hi'').1
  obtain ⟨-, hsupQ, -, -⟩ := hTL j Q hQmax r _ htowQ
  set WE : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m)) with hWEdef
  have hWE : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 WE := by
    intro m
    constructor
    · intro I
      simp only [WE]
      rw [map_sub, coeff_C]
      split_ifs with hI
      · subst hI; rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
      · rw [sub_zero]
        exact (G.norm_coeff_taylor_le _ I).trans (by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hw0 m).1)
    · simp only [WE]; rw [map_sub, constantCoeff_C, G.constantCoeff_taylor, sub_self, norm_zero]
  set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map ξ (WE m) with hVdef
  have hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V := isAdmissibleSubst_map ξ hξ hWE
  have hWt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => map i'' (wS m)) := isAdmissibleSubst_map i'' hi'' hw0
  have hjw := hquot.2.1
  obtain ⟨ρτ, hρτ0, hρτ1, hτA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  have hτz : (fun m => constantCoeff (τ m)) = fun _ => (0 : Q) := funext hτ0
  have hjW : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i'' (wS m)) ≠ 0 := by
    rw [← map_jacobian, constantCoeff_map]; exact (map_ne_zero i'').2 hjw.1
  have hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian V))‖ = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i'' (wS m))‖ := by
    rw [constantCoeff_comp hτA hρτ0 hρτ1 (hasBoundedCoeffs_jacobian hV.hasBoundedCoeffs), hτz, evalTsum_zero, hVdef,
      ← map_jacobian, constantCoeff_map, hξ, ← map_jacobian, constantCoeff_map, hi'', hWEdef, constantCoeff_jacobian_taylor_sub_C G w,
      norm_toGaussField, supNorm_of_hasConstantNorm hjw]
  have hρ0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hρ1 : max ρ 0 < 1 := max_lt hρ (by norm_num)
  have hinvC : ∀ a', ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a') = subst (fun m => map i'' (wS m)) h := by
    intro a'
    have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a')) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτA hρτ0 hρτ1.le (hV.hasBoundedCoeffs a')
    obtain ⟨h, hh, he⟩ := (hinvQ _ hF).1 (by
      rintro _ ⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩
      obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hδeq⟩ := hΔ1 _ ⟨d₀, hd₀, rfl⟩
      have hd₁' : (fun m => (d₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ (fun δ m => (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ := ⟨d₁, hd₁, rfl⟩
      have hd₀' : (fun m => (d₀ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ (fun δ m => (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ := ⟨d₀, hd₀, rfl⟩
      obtain ⟨hA1, hC1⟩ := isAdmissibleSubst_and_coeffClose_of_isPolydiscAutomorphism (hfree.aut _ hd₁')
      have hT := isAdmissibleSubst_taylorSubConst G hρ0 hρ1 hA1 hC1
      have hTeq : (fun m => map ξ (G.taylor (G.ψ (d₁ m))) - C (ξ (G.ψ (G.u m)))) =
          fun m => map ξ (taylorSubConst G hA1.hasBoundedCoeffs m) := by
        funext m; simp only [taylorSubConst, map_sub, map_C]; rfl
      have hTA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ 0) (fun m => map ξ (taylorSubConst G hA1.hasBoundedCoeffs m)) := isAdmissibleSubst_map ξ hξ hT
      have hA0 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => map i'' (d₀ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := isPolydiscAutomorphism_map i'' hi'' (hfree.aut _ hd₀').1
      obtain ⟨r0, h00, h01, hB0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA0
      have hR0 : 0 ≤ max ρτ (max r0 (max ρ 0)) := le_max_of_le_left hρτ0
      have hR1 : max ρτ (max r0 (max ρ 0)) < 1 := max_lt hρτ1 (max_lt h01 hρ1)
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i'' (d₀ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a')) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a')
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB0 (le_trans (le_max_left r0 _) (le_max_right _ _)))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left _ _)) hR0 hR1 (hV.hasBoundedCoeffs a')]
      have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map i'' (d₀ a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (τ m)) =
          fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (taylorSubConst G hA1.hasBoundedCoeffs m)) := by
        funext m
        have h := hδeq m
        simp only at h
        rw [show map ξ (G.taylor (G.ψ (d₁ m))) - C (ξ (G.ψ (G.u m))) = map ξ (taylorSubConst G hA1.hasBoundedCoeffs m) from
          congrFun hTeq m] at h
        rw [h]; simp only [hmap]
      rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left _ _))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hTA (le_trans (le_max_right r0 _) (le_max_right _ _))) hR0 hR1 (hV.hasBoundedCoeffs a')]
      congr 1
      have hWEb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (WE a') := hWE.hasBoundedCoeffs a'
      rw [hVdef]; dsimp only
      rw [← map_comp ξ hξ hT hρ0 hρ1 hWEb, hWEdef]; dsimp only
      rw [comp_sub_C hT hρ0 hρ1 (hasBoundedCoeffs_taylor G _)]
      have h1 := comp_taylorSubConst_taylor_toGaussField G hρ0 hρ1 hA1 hC1 (hasBoundedCoeffs_of_mem_boundedSubalgebra G (w a'))
      have h2 : toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (d₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w a' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA1 hρ0 hρ1.le (hasBoundedCoeffs_of_mem_boundedSubalgebra G (w a'))) = G.ψ (w a') :=
        toGaussField_congr G _ (hasBoundedCoeffs_of_mem_boundedSubalgebra G (w a')) (comp_eq_self_of_invariantsAreSeriesIn hinv hw0 a' _ hd₁')
      rw [toGaussField_coe] at h1
      rw [h1, h2])
    exact ⟨h, hh, he⟩
  have hsW : HasSubst WE := hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isAdmissibleSubst_zero hWE)
  have hsw : HasSubst wS := hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isAdmissibleSubst_zero hw0)
  have hB : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (map (ξ.comp σ) (G.taylor (G.ψ (β' m))))) =
      subst (fun m => map i'' (wS m)) (map i'' (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    intro m
    have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (map (ξ.comp σ) (G.taylor (G.ψ (β' m)))) = map ξ (G.taylor (G.ψ (β m))) := by
      rw [comp_eq_subst_of_isAdmissibleSubst_zero hV, map_comp_eq_map_map σ ξ, hVdef]
      rw [← map_subst hsW, ← hσ.2.2, hσ.2.1 (β' m) (β m) (hβeq m)]
    rw [h1, hτβ m]
    show map (g : Q →+* Q) (map iQ (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = _
    rw [← hmap, hβeq, map_subst hsw]
  obtain ⟨τ', hτ'A, hτ'c, hτ'e⟩ := exists_isPolydiscAutomorphism_comp_eq_of_subst hV hτ hWt (fun g hg => (hsupQ g hg).2) hjW hinvC hjac
    (fun m => hasBoundedCoeffs_map (ξ.comp σ) (fun x => by rw [RingHom.comp_apply, hξ]; exact hσ.1 x)
      (hasBoundedCoeffs_taylor G _)) (fun m => hasBoundedCoeffs_map i'' hi'' (hasBoundedCoeffs_of_mem_boundedSubalgebra G (β' m))) hB
  have hiQ' : (((ξ.comp σ).comp G.ψ).comp (algebraMap P G.O)) = iQ := by
    ext c
    simp only [hiQ, RingHom.comp_apply]
    congr 1
    apply hσ.2.1
    show algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c = subst wS (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, subst_C]
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ.comp σ, g, τ', hQ,
    fun x => by rw [RingHom.comp_apply, hξ]; exact hσ.1 x, fun m => ?_, hg, hτ'A, fun m => ?_,
    by simp, by simp⟩
  · rw [hτ'c, constantCoeff_comp hτA hρτ0 hρτ1 (hV.hasBoundedCoeffs m), hτz, evalTsum_zero]
    exact constantCoeff_eq_zero_of_isAdmissibleSubst_zero hV m
  · rw [hτ'e, hiQ', hmap]

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end ConjugatePairTaylor

section QuotientHomogeneous

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem quotientHomogeneous_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : TowerProperties.{u} p) (hIB : InvariantsBaseChange.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap.{u} k p) : QuotientHomogeneous k p := by
  intro j P _ _ _ G β hβ Δ ρ r w β' hρ Δ' hfree hhom hgen htow hcard hinv hβeq
  have hPbig := hβ.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hPbig.sph
  have : CharP P p := charP_of_algebra (k := k) P
  have : IsAlgClosed P := hPbig.ac
  have : ExpChar P p := ExpChar.prime Fact.out
  have : PerfectRing P p := inferInstance
  obtain ⟨hquot, hsup, -, -⟩ := hTL j P (isMaximalValuedField_of_isLargeValuedField hPbig) r _ htow
  refine ⟨hPbig, ?_, ?_, ?_⟩
  · exact hasConstantNorm_jacobian_of_eq_subst (fun m => hasBoundedCoeffs_of_mem_boundedSubalgebra G (β' m)) (isAdmissibleSubst_zero_of_isQuotientPolydisc hquot) hquot.2.1
      (fun g hg => (hsup g hg).2) hβeq hβ.jc
  · exact isHomogeneousEverywhere_of_eq_subst_of_isArtinSchreierTower hTL hIB hPbig hρ hfree hhom htow hcard hinv (fun m => hasBoundedCoeffs_of_mem_boundedSubalgebra G (β' m)) hβeq
  · exact exists_isConjugatePair_taylor_of_genericConjugateToOrigin hTL hIB hExistsTowerFieldMap hPbig G β β' w Δ hρ hfree hgen htow hcard hinv hβeq

end Desingularization.LogResolution.FiberSystems

end QuotientHomogeneous
