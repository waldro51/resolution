module

public import Desingularization.BoundedPowerSeries.PolydiscSeriesSupNorm
public import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
public import Desingularization.LogResolution.UniformizationStates.BestApproximation
public import Desingularization.LogResolution.AdditivePolynomials.DeckGroupAction

@[expose] public section

section BoundedMove

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def toAffinoid (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

lemma norm_baseCoords_le_one (i : Fin j) : ‖U.u i‖ ≤ 1 := (U.opb.2 (fun _ => 0) 0).2 i

lemma completeSpace_of_framedSeriesSetting (U' : FramedSeriesSetting k p η j) : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U'.big.sph

lemma hasBoundedCoeffs_taylor (g : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨_, U.norm_coeff_taylor_le g⟩

lemma supNorm_taylor_le (g : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ‖g‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le g)

lemma hasBoundedCoeffs_boundedSeries (f : U.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 f.2

structure IsBoundedMove (d : ℝ) (δ : U.AA ≃+* U.AA) : Prop where
  d0 : 0 ≤ d
  d1 : d < 1
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  base : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d * ‖(y : P)‖

variable {U}
variable {d : ℝ} {δ : U.AA ≃+* U.AA} (hδ : IsBoundedMove U d δ)

def restrictSubfield : U.K' →+* U.K' where
  toFun x := ⟨(δ (toAffinoid U x) : P), (hδ.base _ x.2).1⟩
  map_one' := by
    ext; show ((δ (toAffinoid U 1) : U.AA) : P) = ((1 : U.AA) : P)
    rw [show toAffinoid U 1 = 1 from rfl, map_one]
  map_mul' x y := by
    ext; show ((δ (toAffinoid U (x * y)) : U.AA) : P) = ((δ (toAffinoid U x) * δ (toAffinoid U y) : U.AA) : P)
    rw [← map_mul]; rfl
  map_zero' := by
    ext; show ((δ (toAffinoid U 0) : U.AA) : P) = ((0 : U.AA) : P)
    rw [show toAffinoid U 0 = 0 from rfl, map_zero]
  map_add' x y := by
    ext; show ((δ (toAffinoid U (x + y)) : U.AA) : P) = ((δ (toAffinoid U x) + δ (toAffinoid U y) : U.AA) : P)
    rw [← map_add]; rfl

lemma coe_restrictSubfield (x : U.K') : ((restrictSubfield hδ x : U.K') : P) = (δ (toAffinoid U x) : P) := rfl

lemma norm_restrictSubfield (x : U.K') : ‖restrictSubfield hδ x‖ = ‖x‖ := hδ.iso (toAffinoid U x)

lemma norm_restrictSubfield_sub_le (x : U.K') : ‖restrictSubfield hδ x - x‖ ≤ d * ‖x‖ := hδ.base (toAffinoid U x) x.2 |>.2

noncomputable def substSeries (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ((U.taylor (restrictSubfield hδ (U.u i)) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C ((U.u i : U.K') : P)

lemma substSeries_sub_X (i : Fin j) :
    substSeries hδ i - X i = ((U.taylor (restrictSubfield hδ (U.u i) - U.u i) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [map_sub, Subalgebra.coe_sub, U.taylor_baseCoords, substSeries]; ring

lemma norm_coeff_substSeries_sub_X_le (i : Fin j) (J : Fin j →₀ ℕ) : ‖coeff J (substSeries hδ i - X i)‖ ≤ d := by
  rw [substSeries_sub_X]
  refine (U.norm_coeff_taylor_le _ J).trans ((norm_restrictSubfield_sub_le hδ _).trans ?_)
  simpa using mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U i) hδ.d0

lemma hasIntegralCoeffs_substSeries (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (substSeries hδ i) := fun J => by
  have e : substSeries hδ i = X i + (substSeries hδ i - X i) := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_substSeries_sub_X_le hδ i J).trans hδ.d1.le))
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasIntegralCoeffs_X i J

lemma isAdmissibleSubst_substSeries : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d (substSeries hδ) := fun m => ⟨hasIntegralCoeffs_substSeries hδ m, by
  have := norm_coeff_substSeries_sub_X_le hδ m 0
  rwa [map_sub, coeff_zero_X, sub_zero, coeff_zero_eq_constantCoeff_apply] at this⟩

noncomputable def compSubstRingHom : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  haveI := completeSpace_of_framedSeriesSetting U
  { toFun := fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    map_one' := by simp only [map_one, OneMemClass.coe_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _
    map_mul' := fun x y => by
      simp only [map_mul, Subalgebra.coe_mul]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_taylor U x) (hasBoundedCoeffs_taylor U y)
    map_zero' := by simp only [map_zero, ZeroMemClass.coe_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _
    map_add' := fun x y => by
      simp only [map_add, Subalgebra.coe_add]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_taylor U x) (hasBoundedCoeffs_taylor U y) }

lemma compSubstRingHom_baseCoords (i : Fin j) : compSubstRingHom hδ (U.u i) = ((U.taylor (restrictSubfield hδ (U.u i)) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_framedSeriesSetting U
  show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) _ = _
  rw [U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, substSeries]
  ring

theorem comp_substSeries_taylor (x : U.K') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ((U.taylor (restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_framedSeriesSetting U
  let φ' : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.O.val.toRingHom.comp U.taylor).comp (restrictSubfield hδ)
  have h := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.ringHom_eq_of_supNorm_sub_le U.opb (compSubstRingHom hδ) φ'
    (fun x => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_taylor U x))
    (fun x => hasBoundedCoeffs_taylor U _) (fun i => (compSubstRingHom_baseCoords hδ i).trans rfl)
    (fun i => by
      rw [compSubstRingHom_baseCoords]; exact (supNorm_taylor_le U _).trans ((norm_restrictSubfield hδ _).trans_le (norm_baseCoords_le_one U i)))
    hδ.d0 hδ.d1 (fun x => by
      change Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor (restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≤ _
      have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor (restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
          (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
            ((U.taylor (x - restrictSubfield hδ x) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [map_sub, Subalgebra.coe_sub]; ring
      rw [e]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_taylor U x))
        (hasBoundedCoeffs_taylor U x)) (hasBoundedCoeffs_taylor U _)).trans (max_le ?_ ?_)
      · exact (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.supNorm_comp_sub_le (hasIntegralCoeffs_substSeries hδ) hδ.d0 hδ.d1 (norm_coeff_substSeries_sub_X_le hδ) (hasBoundedCoeffs_taylor U x)).trans
          (mul_le_mul_of_nonneg_left (supNorm_taylor_le U x) hδ.d0)
      · refine (supNorm_taylor_le U _).trans ?_
        rw [← norm_neg, neg_sub]; exact norm_restrictSubfield_sub_le hδ x)
  exact congrArg (fun φ : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => φ x) h

noncomputable def boundedSeriesRingHom : U.O →+* U.O :=
  haveI := completeSpace_of_framedSeriesSetting U
  { toFun := fun f => ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
      (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_boundedSeries U f))⟩
    map_one' := by ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _
    map_mul' := fun f g => by
      ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_boundedSeries U f) (hasBoundedCoeffs_boundedSeries U g)
    map_zero' := by ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _
    map_add' := fun f g => by
      ext1; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1 (hasBoundedCoeffs_boundedSeries U f) (hasBoundedCoeffs_boundedSeries U g) }

lemma coe_boundedSeriesRingHom (f : U.O) : ((boundedSeriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

lemma boundedSeriesRingHom_taylor (x : U.K') : boundedSeriesRingHom hδ (U.taylor x) = U.taylor (restrictSubfield hδ x) :=
  Subtype.ext (comp_substSeries_taylor hδ x)

lemma supNorm_boundedSeriesRingHom_le (f : U.O) : Desingularization.NonarchimedeanAnalysis.supNorm ((boundedSeriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_substSeries hδ) hδ.d0 hδ.d1.le (hasBoundedCoeffs_boundedSeries U f)

lemma supNorm_boundedSeriesRingHom_sub_le (f : U.O) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((boundedSeriesRingHom hδ f - f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ d * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  haveI := completeSpace_of_framedSeriesSetting U
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.supNorm_comp_sub_le (hasIntegralCoeffs_substSeries hδ) hδ.d0 hδ.d1 (norm_coeff_substSeries_sub_X_le hδ) (hasBoundedCoeffs_boundedSeries U f)

lemma comp_sub_of_hasBoundedCoeffs [CompleteSpace P] {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  rw [eq_sub_iff_add_eq, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem boundedSeriesRingHom_symm_apply {d' : ℝ} (hδ' : IsBoundedMove U d' δ.symm) (f : U.O) : boundedSeriesRingHom hδ' (boundedSeriesRingHom hδ f) = f := by
  haveI := completeSpace_of_framedSeriesSetting U
  set ρ := max d d'
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hδ.d0
  have hρ1 : ρ < 1 := max_lt hδ.d1 hδ'.d1
  have ha : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (substSeries hδ) := fun m => ⟨(isAdmissibleSubst_substSeries hδ m).1, (isAdmissibleSubst_substSeries hδ m).2.trans (le_max_left _ _)⟩
  have ha' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (substSeries hδ') :=
    fun m => ⟨(isAdmissibleSubst_substSeries hδ' m).1, (isAdmissibleSubst_substSeries hδ' m).2.trans (le_max_right _ _)⟩
  apply Subtype.ext
  rw [coe_boundedSeriesRingHom, coe_boundedSeriesRingHom, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp ha' ha hρ0 hρ1 (hasBoundedCoeffs_boundedSeries U f)]
  have hX : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries hδ') (substSeries hδ m) = X m := by
    intro m
    rw [substSeries, comp_sub_of_hasBoundedCoeffs ha' hρ0 hρ1 (hasBoundedCoeffs_taylor U _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), comp_substSeries_taylor, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    have : restrictSubfield hδ' (restrictSubfield hδ (U.u m)) = U.u m := by
      apply Subtype.ext
      rw [coe_restrictSubfield]
      have : toAffinoid U (restrictSubfield hδ (U.u m)) = δ (toAffinoid U (U.u m)) := rfl
      rw [this, RingEquiv.symm_apply_apply]; rfl
    rw [this, U.taylor_baseCoords]; ring
  simp only [hX]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _

theorem supNorm_boundedSeriesRingHom {d' : ℝ} (hδ' : IsBoundedMove U d' δ.symm) (f : U.O) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((boundedSeriesRingHom hδ f : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  refine le_antisymm (supNorm_boundedSeriesRingHom_le hδ f) ?_
  conv_lhs => rw [← boundedSeriesRingHom_symm_apply hδ hδ' f]
  exact supNorm_boundedSeriesRingHom_le hδ' _

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end BoundedMove

section DenseSubringExtension

section OrthonormalRepresentation

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

lemma exists_best_approximation_of_sphericallyComplete (hK : Desingularization.AbsorbingWords.SphericallyComplete K') {r : ℕ} (m : Fin r → M) (w : M) :
    ∃ c : Fin r → M, (∀ l, c l ∈ K') ∧ ∀ c' : Fin r → M, (∀ l, c' l ∈ K') →
      ‖w - ∑ l, c l * m l‖ ≤ ‖w - ∑ l, c' l * m l‖ := by
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.AlgClosedValuedFields.BestApproximation.exists_forall_norm_sub_sum_smul_le (N := 1) K' hK r (fun l _ => m l) (fun _ => w)
  have key : ∀ c : Fin r → K', ((fun _ : Fin 1 => w) - ∑ i, (c i : M) • fun _ : Fin 1 => m i) =
      fun _ => w - ∑ l, (c l : M) * m l := by
    intro c; funext x; simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨fun l => c l, fun l => (c l).2, fun c' hc' => ?_⟩
  have := hc (fun l => ⟨c' l, hc' l⟩)
  rw [key, key, pi_norm_const, pi_norm_const] at this
  exact this

variable (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hv : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
  (A : Subring M) (hA : K'.toSubring ≤ A)
include hK hv hA

lemma exists_orthonormal_representation : ∀ (t : ℕ) (w : Fin t → M), (∀ i, w i ∈ A) → ∃ (r : ℕ) (m : Fin r → M) (a : Fin t → Fin r → M),
      (∀ l, m l ∈ A ∧ ‖m l‖ = 1) ∧ (∀ i l, a i l ∈ K') ∧
      (∀ c : Fin r → M, (∀ l, c l ∈ K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * m l‖) ∧
      ∀ i, w i = ∑ l, a i l * m l := by
  intro t
  induction t with
  | zero =>
    intro w _
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun l => Fin.elim0 l, fun i => Fin.elim0 i,
      fun _ _ l => Fin.elim0 l, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro w hw
    obtain ⟨r, m, a, hm, ha, horth, hwa⟩ := ih (fun i => w (Fin.castSucc i)) (fun i => hw _)
    obtain ⟨c, hcK, hc⟩ := exists_best_approximation_of_sphericallyComplete K' hK m (w (Fin.last t))
    set d := w (Fin.last t) - ∑ l, c l * m l with hd
    have hcA : ∀ l, c l ∈ A := fun l => hA (hcK l)
    have hdA : d ∈ A := A.sub_mem (hw _) (A.sum_mem fun l _ => A.mul_mem (hcA l) (hm l).1)
    by_cases hd0 : d = 0
    · refine ⟨r, m, Fin.lastCases c a, hm, ?_, horth, ?_⟩
      · intro i l
        induction i using Fin.lastCases with
        | last => simpa using hcK l
        | cast i => simpa using ha i l
      · intro i
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; rw [← sub_eq_zero, ← hd, hd0]
        | cast i => simpa using hwa i
    · obtain ⟨lam, hlK, hln⟩ := hv ‖d‖⁻¹ (by positivity)
      have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
      have hl0 : lam ≠ 0 := by
        intro h; rw [h, norm_zero] at hln; exact (inv_ne_zero hdn) hln.symm
      have hld : ‖lam * d‖ = 1 := by rw [norm_mul, hln, inv_mul_cancel₀ hdn]
      refine ⟨r + 1, Fin.snoc m (lam * d),
        Fin.lastCases (Fin.snoc c lam⁻¹) (fun i => Fin.snoc (a i) 0), ?_, ?_, ?_, ?_⟩
      · intro l
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact ⟨A.mul_mem (hA hlK) hdA, hld⟩
        | cast l => simpa using hm l
      · intro i l
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          induction l using Fin.lastCases with
          | last => simpa using K'.inv_mem hlK
          | cast l => simpa using hcK l
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          induction l using Fin.lastCases with
          | last => simpa using K'.zero_mem
          | cast l => simpa using ha i l
      · intro c' hc' l'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        set S := ∑ l : Fin r, c' (Fin.castSucc l) * m l with hS
        set e := c' (Fin.last r) with he
        have h1 : ‖e‖ ≤ ‖S + e * (lam * d)‖ := by
          by_cases he0 : e = 0
          · rw [he0, norm_zero]; exact norm_nonneg _
          have hel : e * lam ≠ 0 := mul_ne_zero he0 hl0
          have hrw : S + e * (lam * d) =
              (e * lam) * (w (Fin.last t) - ∑ l, (c l - c' (Fin.castSucc l) / (e * lam)) * m l) := by
            rw [hd, hS]
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
            have : ∀ l, e * lam * (c' (Fin.castSucc l) / (e * lam) * m l) = c' (Fin.castSucc l) * m l := by
              intro l; field_simp
            simp only [this]; ring
          have hmem : ∀ l, c l - c' (Fin.castSucc l) / (e * lam) ∈ K' := fun l =>
            K'.sub_mem (hcK l) (K'.div_mem (hc' _) (K'.mul_mem (hc' _) hlK))
          rw [hrw, norm_mul, norm_mul]
          calc ‖e‖ = ‖e‖ * ‖lam‖ * ‖d‖ := by rw [mul_assoc, hln, inv_mul_cancel₀ hdn, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hc _ hmem) (by positivity)
        have h2 : ‖S‖ ≤ ‖S + e * (lam * d)‖ := by
          have : S = (S + e * (lam * d)) + (-(e * (lam * d))) := by ring
          calc ‖S‖ = ‖(S + e * (lam * d)) + (-(e * (lam * d)))‖ := by rw [← this]
            _ ≤ max ‖S + e * (lam * d)‖ ‖-(e * (lam * d))‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ _ := by
              rw [norm_neg, norm_mul, hld, mul_one]; exact max_le le_rfl h1
        induction l' using Fin.lastCases with
        | last => exact h1
        | cast l => exact (horth (fun l => c' (Fin.castSucc l)) (fun l => hc' _) l).trans h2
      · intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul, hd]; ring
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          exact hwa i

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def denseSubring : Subring U.OO where
  carrier := {r | ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), r = ∑ i, U.jO (c i) * U.jA (m i)}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    refine ⟨s + t, Fin.append c c', Fin.append m m', ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  neg_mem' := by
    rintro _ ⟨s, c, m, rfl⟩
    exact ⟨s, fun i => -c i, m, by simp [Finset.sum_neg_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    refine ⟨s * t, fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
      fun i => m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2, ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
      ← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul]; ring

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨l, hl, hln⟩ := U.scal.2 r hr
  exact ⟨l, U.le₁ hl, hln⟩

variable {U} {d d' : ℝ} {δ : U.AA ≃+* U.AA} (hδ : IsBoundedMove U d δ) (hδ' : IsBoundedMove U d' δ.symm)
include hδ'

omit hδ' in
lemma sum_mul_eq_sum_taylor_mul_basis {r : ℕ} (bA : Fin r → U.AA) {s : ℕ} (c : Fin s → U.O) (aK : Fin s → Fin r → U.K')
    (m : Fin s → U.AA) (hmA : ∀ i, m i = ∑ l, toAffinoid U (aK i l) * bA l) :
    ∑ i, U.jO (c i) * U.jA (m i) = ∑ l, U.jO (∑ i, c i * U.taylor (aK i l)) * U.jA (bA l) := by
  simp_rw [hmA, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show U.jA (toAffinoid U (aK i l)) = U.jO (U.taylor (aK i l)) from U.compat _]; ring

omit hδ' in
lemma norm_sum_eq_of_orthogonal {r : ℕ} (bA : Fin r → U.AA) (hb1 : ∀ l, ‖(bA l : P)‖ ≤ 1)
    (horth : ∀ c : Fin r → P, (∀ l, c l ∈ U.K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * (bA l : P)‖)
    (C C' : Fin r → U.O) (bA' : Fin r → U.AA) (hb1' : ∀ l, ‖(bA' l : P)‖ ≤ 1)
    (horth' : ∀ c : Fin r → P, (∀ l, c l ∈ U.K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * (bA' l : P)‖)
    (hC : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm ((C' l : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm ((C l : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ‖∑ l, U.jO (C' l) * U.jA (bA' l)‖ = ‖∑ l, U.jO (C l) * U.jA (bA l)‖ := by
  have o1 := U.orthO r bA hb1 horth C
  have o2 := U.orthO r bA' hb1' horth' C'
  refine le_antisymm ((o2 _ (norm_nonneg _)).2 fun l => ?_) ((o1 _ (norm_nonneg _)).2 fun l => ?_)
  · rw [hC]; exact (o1 _ (norm_nonneg _)).1 le_rfl l
  · rw [← hC]; exact (o2 _ (norm_nonneg _)).1 le_rfl l

theorem norm_sum_boundedSeriesRingHom_mul_eq {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    ‖∑ i, U.jO (boundedSeriesRingHom hδ (c i)) * U.jA (δ (m i))‖ = ‖∑ i, U.jO (c i) * U.jA (m i)‖ := by
  obtain ⟨r, b, a, hb, ha, horth, hm⟩ :=
    exists_orthonormal_representation U.K' U.sph (exists_mem_coeffField_norm_eq U) U.AA U.aff.2.2.1 s (fun i => (m i : P)) (fun i => (m i).2)
  set bA : Fin r → U.AA := fun l => ⟨b l, (hb l).1⟩
  set aK : Fin s → Fin r → U.K' := fun i l => ⟨a i l, ha i l⟩
  have hmA : ∀ i, m i = ∑ l, toAffinoid U (aK i l) * bA l := fun i => by
    apply Subtype.ext
    rw [hm i]; push_cast; rfl
  have hmA' : ∀ i, δ (m i) = ∑ l, toAffinoid U (restrictSubfield hδ (aK i l)) * δ (bA l) := fun i => by
    rw [hmA i, map_sum]; simp only [map_mul]; rfl
  rw [sum_mul_eq_sum_taylor_mul_basis bA c aK m hmA, sum_mul_eq_sum_taylor_mul_basis (fun l => δ (bA l)) (fun i => boundedSeriesRingHom hδ (c i))
    (fun i l => restrictSubfield hδ (aK i l)) (fun i => δ (m i)) hmA']
  have hPsi : ∀ l, (∑ i, boundedSeriesRingHom hδ (c i) * U.taylor (restrictSubfield hδ (aK i l))) = boundedSeriesRingHom hδ (∑ i, c i * U.taylor (aK i l)) :=
    fun l => by rw [map_sum]; simp only [map_mul, boundedSeriesRingHom_taylor]
  simp_rw [hPsi]
  refine norm_sum_eq_of_orthogonal bA (fun l => (hb l).2.le) horth _ _ _ (fun l => by rw [hδ.iso]; exact (hb l).2.le)
    (fun c' hc' l => ?_) (fun l => supNorm_boundedSeriesRingHom hδ hδ' _)
  set y : Fin r → U.AA := fun l => δ.symm ⟨c' l, U.aff.2.2.1 (hc' l)⟩
  have hyK : ∀ l, (y l : P) ∈ U.K' := fun l => (hδ'.base _ (hc' l)).1
  have hsum : ∑ l, c' l * (δ (bA l) : P) = (δ (∑ l, y l * bA l) : P) := by
    rw [map_sum]; push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, RingEquiv.apply_symm_apply]; rfl
  have hyn : ‖(y l : P)‖ = ‖c' l‖ := hδ'.iso _
  rw [hsum, hδ.iso, ← hyn]
  have := horth (fun l => (y l : P)) hyK l
  simpa [bA] using this

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end OrthonormalRepresentation

section DenseSubringExtension

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

lemma exists_sum_mul_rep (r : denseSubring U) : ∃ x : Σ s : ℕ, (Fin s → U.O) × (Fin s → U.AA),
    (r : U.OO) = ∑ i, U.jO (x.2.1 i) * U.jA (x.2.2 i) := by
  obtain ⟨s, c, m, h⟩ := r.2
  exact ⟨⟨s, (c, m)⟩, h⟩

noncomputable def chosenRep (r : denseSubring U) : Σ s : ℕ, (Fin s → U.O) × (Fin s → U.AA) :=
  Classical.choose (exists_sum_mul_rep r)

lemma coe_eq_sum_chosenRep (r : denseSubring U) : (r : U.OO) = ∑ i, U.jO ((chosenRep r).2.1 i) * U.jA ((chosenRep r).2.2 i) :=
  Classical.choose_spec (exists_sum_mul_rep r)

variable {d d' : ℝ} {δ : U.AA ≃+* U.AA} (hδ : IsBoundedMove U d δ) (hδ' : IsBoundedMove U d' δ.symm)

noncomputable def sumImage {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO :=
  ∑ i, U.jO (boundedSeriesRingHom hδ (c i)) * U.jA (δ (m i))

include hδ' in
lemma sumImage_eq_of_sum_eq {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA)
    (h : ∑ i, U.jO (c i) * U.jA (m i) = ∑ i, U.jO (c' i) * U.jA (m' i)) :
    sumImage hδ c m = sumImage hδ c' m' := by
  have hn := norm_sum_boundedSeriesRingHom_mul_eq hδ hδ' (Fin.append c (fun i => -c' i)) (Fin.append m m')
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, map_neg, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, h, sub_self, norm_zero, norm_eq_zero] at hn
  exact sub_eq_zero.1 hn

lemma sumImage_append {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    sumImage hδ (Fin.append c c') (Fin.append m m') = sumImage hδ c m + sumImage hδ c' m' := by
  simp [sumImage, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma sumImage_finProd {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    sumImage hδ (fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2)
      (fun i => m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2) =
      sumImage hδ c m * sumImage hδ c' m' := by
  simp only [sumImage]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

lemma sum_mul_sum_eq_sum_finProd {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    (∑ i, U.jO (c i) * U.jA (m i)) * ∑ i, U.jO (c' i) * U.jA (m' i) =
      ∑ i : Fin (s * t), U.jO (c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2) *
        U.jA (m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

noncomputable def denseSubringHom : denseSubring U →+* U.OO where
  toFun r := sumImage hδ (chosenRep r).2.1 (chosenRep r).2.2
  map_one' := by
    rw [sumImage_eq_of_sum_eq hδ hδ' _ _ (fun _ : Fin 1 => (1 : U.O)) (fun _ => 1)
      (by rw [← coe_eq_sum_chosenRep]; simp)]
    simp [sumImage]
  map_mul' r r' := by
    show sumImage hδ _ _ = sumImage hδ _ _ * sumImage hδ _ _
    rw [← sumImage_finProd]; apply sumImage_eq_of_sum_eq hδ hδ'
    rw [← sum_mul_sum_eq_sum_finProd, ← coe_eq_sum_chosenRep, ← coe_eq_sum_chosenRep, ← coe_eq_sum_chosenRep]; rfl
  map_zero' := by
    rw [sumImage_eq_of_sum_eq hδ hδ' _ _ (Fin.elim0 : Fin 0 → U.O) Fin.elim0 (by rw [← coe_eq_sum_chosenRep]; simp)]
    simp [sumImage]
  map_add' r r' := by
    show sumImage hδ _ _ = sumImage hδ _ _ + sumImage hδ _ _
    rw [← sumImage_append]; apply sumImage_eq_of_sum_eq hδ hδ'
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
    rw [← coe_eq_sum_chosenRep, ← coe_eq_sum_chosenRep, ← coe_eq_sum_chosenRep]; rfl

lemma denseSubringHom_eq_sumImage (r : denseSubring U) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (h : (r : U.OO) = ∑ i, U.jO (c i) * U.jA (m i)) : denseSubringHom hδ hδ' r = sumImage hδ c m :=
  sumImage_eq_of_sum_eq hδ hδ' _ _ _ _ (by rw [← coe_eq_sum_chosenRep, h])

lemma norm_denseSubringHom (r : denseSubring U) : ‖denseSubringHom hδ hδ' r‖ = ‖r‖ := by
  show ‖sumImage hδ (chosenRep r).2.1 (chosenRep r).2.2‖ = ‖(r : U.OO)‖
  rw [coe_eq_sum_chosenRep r]
  exact norm_sum_boundedSeriesRingHom_mul_eq hδ hδ' _ _

omit hδ' in
lemma denseRange_denseSubring_subtype : DenseRange (denseSubring U).subtype := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨s, c, g, h⟩ := U.dense x r hr
  exact ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, by rw [dist_eq_norm]; exact h⟩

lemma isUniformInducing_denseSubring_subtype : IsUniformInducing (denseSubring U).subtype := isUniformEmbedding_subtype_val.isUniformInducing

lemma uniformContinuous_denseSubringHom : UniformContinuous (denseSubringHom hδ hδ') :=
  (AddMonoidHomClass.isometry_of_norm (denseSubringHom hδ hδ') fun r => norm_denseSubringHom hδ hδ' r).uniformContinuous

noncomputable def extendRingHom : U.OO →+* U.OO :=
  IsDenseInducing.extendRingHom isUniformInducing_denseSubring_subtype denseRange_denseSubring_subtype (uniformContinuous_denseSubringHom hδ hδ')

lemma extendRingHom_apply_coe (r : denseSubring U) : extendRingHom hδ hδ' r = denseSubringHom hδ hδ' r :=
  IsDenseInducing.extend_eq (isUniformInducing_denseSubring_subtype.isDenseInducing denseRange_denseSubring_subtype) (uniformContinuous_denseSubringHom hδ hδ').continuous r

lemma continuous_extendRingHom : Continuous (extendRingHom hδ hδ') :=
  (uniformContinuous_uniformly_extend isUniformInducing_denseSubring_subtype denseRange_denseSubring_subtype (uniformContinuous_denseSubringHom hδ hδ')).continuous

lemma norm_extendRingHom (x : U.OO) : ‖extendRingHom hδ hδ' x‖ = ‖x‖ := by
  refine DenseRange.induction_on denseRange_denseSubring_subtype x
    (isClosed_eq (continuous_norm.comp (continuous_extendRingHom hδ hδ')) continuous_norm) fun r => ?_
  show ‖extendRingHom hδ hδ' (r : U.OO)‖ = ‖(r : U.OO)‖
  rw [extendRingHom_apply_coe, norm_denseSubringHom]
  rfl

lemma extendRingHom_sum_mul {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    extendRingHom hδ hδ' (∑ i, U.jO (c i) * U.jA (m i)) = sumImage hδ c m := by
  have := extendRingHom_apply_coe hδ hδ' ⟨_, s, c, m, rfl⟩
  rw [denseSubringHom_eq_sumImage hδ hδ' _ c m rfl] at this
  exact this

lemma extendRingHom_ofAdjoinRange (y : U.AA) : extendRingHom hδ hδ' (U.jA y) = U.jA (δ y) := by
  have := extendRingHom_sum_mul hδ hδ' (fun _ : Fin 1 => (1 : U.O)) (fun _ => y)
  simpa [sumImage] using this

lemma extendRingHom_ofBoundedSeries (f : U.O) : extendRingHom hδ hδ' (U.jO f) = U.jO (boundedSeriesRingHom hδ f) := by
  have := extendRingHom_sum_mul hδ hδ' (fun _ : Fin 1 => f) (fun _ => (1 : U.AA))
  simpa [sumImage] using this

lemma extendRingHom_extendRingHom (hδ'' : IsBoundedMove U d δ.symm.symm) (x : U.OO) :
    extendRingHom hδ' hδ'' (extendRingHom hδ hδ' x) = x := by
  refine DenseRange.induction_on denseRange_denseSubring_subtype x
    (isClosed_eq ((continuous_extendRingHom hδ' hδ'').comp (continuous_extendRingHom hδ hδ')) continuous_id) fun r => ?_
  obtain ⟨s, c, m, hr⟩ := r.2
  show extendRingHom hδ' hδ'' (extendRingHom hδ hδ' (r : U.OO)) = (r : U.OO)
  rw [hr, extendRingHom_sum_mul, sumImage, extendRingHom_sum_mul, sumImage]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boundedSeriesRingHom_symm_apply hδ hδ' (c i), RingEquiv.symm_apply_apply]

include hδ' in
theorem exists_isIsometricExtension_of_isBoundedMove (hδ'' : IsBoundedMove U d δ.symm.symm) : ∃ Δ : U.OO ≃+* U.OO, U.IsIsometricExtension δ Δ ∧
    (∀ f : U.O, Δ (U.jO f) = U.jO (boundedSeriesRingHom hδ f)) ∧ Continuous Δ := by
  have hδ3 : IsBoundedMove U d' δ.symm.symm.symm := hδ'
  refine ⟨RingEquiv.ofRingHom (extendRingHom hδ hδ') (extendRingHom hδ' hδ'')
    (RingHom.ext fun x => extendRingHom_extendRingHom hδ' hδ'' hδ3 x)
    (RingHom.ext fun x => extendRingHom_extendRingHom hδ hδ' hδ'' x),
    ⟨fun f => norm_extendRingHom hδ hδ' f, fun y => extendRingHom_ofAdjoinRange hδ hδ' y,
    d, hδ.d1, fun f => ⟨boundedSeriesRingHom hδ f, extendRingHom_ofBoundedSeries hδ hδ' f, supNorm_boundedSeriesRingHom_sub_le hδ f⟩⟩,
    fun f => extendRingHom_ofBoundedSeries hδ hδ' f, continuous_extendRingHom hδ hδ'⟩

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end DenseSubringExtension

end DenseSubringExtension

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (D : DeckGroupAction U)

noncomputable def radius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  unfold radius
  have : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

lemma radius_lt_one (n : ℕ) : radius n < 1 := by
  unfold radius
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma radius_mono {n m : ℕ} (h : n ≤ m) : radius n ≤ radius m := by
  unfold radius
  have : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  linarith

lemma norm_sub_baseCoords_le_of_displacement_le {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : D.d δ ≤ ρ) (i : Fin j)
    (y : U.AA) (hy : (y : P) = U.u i) : ‖(δ y : P) - y‖ ≤ ρ :=
  (D.d_eq δ hδ ρ hρ).1 hd i y hy

def ballSubgroup (n : ℕ) : Subgroup (U.AA ≃+* U.AA) where
  carrier := {δ | δ ∈ D.Γ ∧ D.d δ ≤ radius n}
  mul_mem' := by
    rintro a b ⟨ha, had⟩ ⟨hb, hbd⟩
    refine ⟨D.Γ.mul_mem ha hb, (D.d_eq _ (D.Γ.mul_mem ha hb) _ (radius_nonneg n)).2 fun i y hy => ?_⟩
    show ‖((a (b y) : U.AA) : P) - y‖ ≤ _
    have e : ((a (b y) : U.AA) : P) - y = ((a (b y - y) : U.AA) : P) + (((a y : U.AA) : P) - y) := by
      rw [map_sub]; push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_sub_baseCoords_le_of_displacement_le D ha (radius_nonneg n) had i y hy))
    rw [D.iso a ha]; push_cast; exact norm_sub_baseCoords_le_of_displacement_le D hb (radius_nonneg n) hbd i y hy
  one_mem' := ⟨D.Γ.one_mem, (D.d_eq _ D.Γ.one_mem _ (radius_nonneg n)).2 fun i y hy => by
    show ‖(y : P) - y‖ ≤ _
    rw [sub_self, norm_zero]; exact radius_nonneg n⟩
  inv_mem' := by
    rintro a ⟨ha, had⟩
    refine ⟨D.Γ.inv_mem ha, (D.d_eq _ (D.Γ.inv_mem ha) _ (radius_nonneg n)).2 fun i y hy => ?_⟩
    have h1 := D.iso a ha (a⁻¹ y - y)
    have h2 : a (a⁻¹ y) = y := RingEquiv.apply_symm_apply a y
    rw [map_sub, h2] at h1
    push_cast at h1
    rw [← h1, norm_sub_rev]
    exact norm_sub_baseCoords_le_of_displacement_le D ha (radius_nonneg n) had i y hy

lemma conj_mem_ballSubgroup (n : ℕ) (γ : U.AA ≃+* U.AA) (hγ : γ ∈ D.Γ) (δ : U.AA ≃+* U.AA)
    (hδ : δ ∈ ballSubgroup D n) : γ * δ * γ⁻¹ ∈ ballSubgroup D n := by
  obtain ⟨hδΓ, hδd⟩ := hδ
  have hγi := D.Γ.inv_mem hγ
  refine ⟨D.Γ.mul_mem (D.Γ.mul_mem hγ hδΓ) hγi,
    (D.d_eq _ (D.Γ.mul_mem (D.Γ.mul_mem hγ hδΓ) hγi) _ (radius_nonneg n)).2 fun i y hy => ?_⟩
  set z := γ⁻¹ y with hz
  have hyK : (y : P) ∈ U.K' := hy ▸ (U.u i).2
  have hzK := (D.base _ hγi y hyK).1
  have hγz : γ z = y := RingEquiv.apply_symm_apply γ y
  show ‖((γ (δ z) : U.AA) : P) - y‖ ≤ _
  have e1 : ((γ (δ z) : U.AA) : P) - y = ((γ (δ z - z) : U.AA) : P) := by
    rw [map_sub, hγz]; push_cast; ring
  rw [e1, D.iso γ hγ]
  have e2 : ((δ z - z : U.AA) : P) = (((δ y : U.AA) : P) - y) + (((δ (z - y) : U.AA) : P) - ((z - y : U.AA) : P)) := by
    rw [map_sub]; push_cast; ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_sub_baseCoords_le_of_displacement_le D hδΓ (radius_nonneg n) hδd i y hy) ?_)
  have hwK : ((z - y : U.AA) : P) ∈ U.K' := by push_cast; exact U.K'.sub_mem hzK hyK
  refine (D.base δ hδΓ _ hwK).2.trans ?_
  have hw : ‖((z - y : U.AA) : P)‖ ≤ 1 := by
    push_cast
    refine (D.base _ hγi y hyK).2.trans ?_
    have h1 := (D.d_lt _ hγi)
    have h2 : ‖(y : P)‖ ≤ 1 := by rw [hy]; exact norm_baseCoords_le_one U i
    nlinarith [norm_nonneg (y : P)]
  have h0 := (D.d_lt δ hδΓ).1
  nlinarith

lemma finite_ballSubgroup (n : ℕ) : ((ballSubgroup D n : Subgroup (U.AA ≃+* U.AA)) : Set (U.AA ≃+* U.AA)).Finite :=
  D.fin (radius n) (radius_lt_one n)

lemma ballSubgroup_mono : Monotone (ballSubgroup D) := fun _ _ h _ hδ => ⟨hδ.1, hδ.2.trans (radius_mono h)⟩

lemma ballSubgroup_le_group (n : ℕ) : ballSubgroup D n ≤ D.Γ := fun _ hδ => hδ.1

lemma exists_mem_ballSubgroup (δ : U.AA ≃+* U.AA) (hδ : δ ∈ D.Γ) : ∃ n, δ ∈ ballSubgroup D n := by
  have h := D.d_lt δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h.2)
  refine ⟨n, hδ, ?_⟩
  unfold radius
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma isBoundedMove_displacement {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : IsBoundedMove U (D.d δ) δ :=
  ⟨(D.d_lt δ hδ).1, (D.d_lt δ hδ).2, D.iso δ hδ, D.base δ hδ⟩

lemma isBoundedMove_symm_displacement {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : IsBoundedMove U (D.d δ⁻¹) δ.symm :=
  isBoundedMove_displacement D (D.Γ.inv_mem hδ)

theorem exists_isIsometricExtension_of_mem_group {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : ∃ Δ : U.OO ≃+* U.OO, U.IsIsometricExtension δ Δ ∧
    (∀ f : U.O, Δ (U.jO f) = U.jO (boundedSeriesRingHom (isBoundedMove_displacement D hδ) f)) ∧ Continuous Δ :=
  exists_isIsometricExtension_of_isBoundedMove (isBoundedMove_displacement D hδ) (isBoundedMove_symm_displacement D hδ) (isBoundedMove_displacement D hδ)

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup
