module

public import Desingularization.LogResolution.OrthonormalFrames.FrobeniusRootExpansion
public import Desingularization.LogResolution.OrthonormalFrames.RenameSumEmptyEquiv
public import Desingularization.LogResolution.ContractionFlows.IsometricRingEquivMap
public import Desingularization.LogResolution.AdditivePolynomials.IntegralSeries
public import Desingularization.LogResolution.OrthonormalFrames.QuotientRelationFlatness

@[expose] public section

section EvalTsumNormBound

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma norm_evalTsum_lt_one_of_norm_coeff_le_one {σ : Type} [Finite σ] {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1)
    (h0 : constantCoeff f = 0) {u : σ → Q} (hu : ∀ l, ‖u l‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum u f‖ < 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hu
  have key : ‖Desingularization.NonarchimedeanAnalysis.evalTsum u f‖ ≤ ρ := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hρ0 fun I => ?_
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul, norm_zero]
      exact hρ0
    · rw [norm_mul]
      have h1 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I‖ ≤ ρ ^ I.degree := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hρ I
      have hdeg : 1 ≤ I.degree := by
        rcases Nat.eq_zero_or_pos I.degree with h | h
        · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
        · exact h
      have h2 : ρ ^ I.degree ≤ ρ := by
        calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hdeg
          _ = ρ := pow_one ρ
      calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I‖ ≤ 1 * ρ :=
            mul_le_mul (hf I) (h1.trans h2) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
  exact key.trans_lt hρ1

end

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end EvalTsumNormBound

section BaseSubfield

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma varsSubset_map {σ : Type} {A B : Type u} [CommRing A] [CommRing B] (i : A →+* B) (S : Set σ)
    {F : MvPowerSeries σ A} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset S F) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (map i F) := by
  intro I hI m hm
  refine hF I (fun h => hI ?_) m hm
  rw [coeff_map, h, map_zero]

lemma baseSubfield_le_state_model (Y : TaylorData L) : baseSubfield k t j ≤ Y.S.M := by
  unfold baseSubfield
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, hm, rfl⟩
  exact Y.S.base_mem ⟨m, hm⟩

lemma apply_baseSubfield_eq_C_of_baseElement {Q : Type u} [Field Q] [Algebra k Q] {m' : ℕ} (Y : TaylorData L)
    (F : Y.S.M →ₐ[k] MvPowerSeries (Fin m') Q) (Q' : K →ₐ[k] Q)
    (hgen : ∀ a : Fin j, F (baseElement Y a) = C (Q' (t (Fin.castLE hj a)))) :
    ∀ y : K, ∀ hy : y ∈ baseSubfield k t j, F ⟨y, baseSubfield_le_state_model Y hy⟩ = C (Q' y) := by
  intro y hy
  unfold baseSubfield at hy
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨m, hm, rfl⟩ := hz
    have : (⟨t m, baseSubfield_le_state_model Y (IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩)⟩ : Y.S.M) = baseElement Y ⟨m, hm⟩ :=
      Subtype.ext rfl
    rw [this, hgen]; rfl
  | algebraMap c =>
    have : (⟨algebraMap k K c, baseSubfield_le_state_model Y (IntermediateField.algebraMap_mem _ c)⟩ : Y.S.M) =
      algebraMap k Y.S.M c := rfl
    rw [this, F.commutes, MvPowerSeries.algebraMap_apply, Q'.commutes]
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, baseSubfield_le_state_model Y (add_mem hx hy)⟩ : Y.S.M) = ⟨x, baseSubfield_le_state_model Y hx⟩ + ⟨y, baseSubfield_le_state_model Y hy⟩ := rfl
    rw [this, map_add, ihx, ihy, map_add, map_add]
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, baseSubfield_le_state_model Y (mul_mem hx hy)⟩ : Y.S.M) = ⟨x, baseSubfield_le_state_model Y hx⟩ * ⟨y, baseSubfield_le_state_model Y hy⟩ := rfl
    rw [this, map_mul, ihx, ihy, map_mul, map_mul]
  | inv x hx ihx =>
    by_cases h0 : x = 0
    · subst h0
      have : (⟨(0 : K)⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩ : Y.S.M) = 0 := Subtype.ext (by simp)
      rw [this, map_zero, _root_.inv_zero, map_zero, map_zero]
    · have e1 : (⟨x, baseSubfield_le_state_model Y hx⟩ : Y.S.M) * ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩ = 1 :=
        Subtype.ext (by simp [h0])
      have e2 := congrArg F e1
      rw [map_mul, map_one, ihx] at e2
      have e3 : C (Q' x) * C (Q' x⁻¹) = (1 : MvPowerSeries (Fin m') Q) := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
      calc F ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩
          = (C (Q' x⁻¹) * C (Q' x)) * F ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩ := by
            rw [mul_comm (C (Q' x⁻¹)) (C (Q' x)), e3, one_mul]
        _ = C (Q' x⁻¹) * (C (Q' x) * F ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩) := mul_assoc _ _ _
        _ = C (Q' x⁻¹) := by rw [e2, mul_one]

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end BaseSubfield

section ExpansionPointInPolydisc

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma hasBoundedCoeffs_seriesMapAlgHom_seriesMap (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (h : Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.seriesMapAlgHom E'.i).comp Y.S.Φ h) := by
  refine ⟨‖L.η h‖, fun I => ?_⟩
  rw [AlgHom.comp_apply, Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.seriesMapAlgHom_apply, coeff_map]
  show ‖E'.i (coeff I (Y.S.Φ h))‖ ≤ _
  rw [E'.iso]; exact Y.S.vc.contr h I

theorem exists_inOpenUnitPolydisc_eq_expansion_of_agree [Fact p.Prime] [CharP k p] (Y : TaylorData L) (H : PolydiscHull L.η ⊤ (baseSubfield k t j) (n - j))
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) (hOv : IsHullOver H Ψ)
    (hPo : IsUniversalPolydisc L.η ⊤ (baseSubfield k t j) Ψ)
    (E' : BigIsometricExtension k E.Q) (Q Q' : K →ₐ[k] E'.Q) (x x' : Fin n → E'.Q) (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x')
    (hQ : ∀ h : Y.S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum x (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)))
    (hQ' : ∀ h : Y.S.M, Q' h = Desingularization.NonarchimedeanAnalysis.evalTsum x' (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)))
    (hb : ∀ m : Fin n, (m : ℕ) < j → x m = x' m)
    (g : E'.Q ≃ₐ[k] E'.Q) (hg : ∀ y, ‖g y‖ = ‖y‖) (hgQ : ∀ h, g (E'.i (L.η h)) = Q' h) :
    ∃ z : Fin (n - j) → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
      ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E'.i : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩))) := by
  classical
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have : IsAlgClosed E'.Q := E'.big.ac
  have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set i' : E.Q →ₐ[k] E'.Q := E'.i
  set Φs' : Y.S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q := (Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.seriesMapAlgHom i').comp Y.S.Φ
  have hΦb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φs' h) := hasBoundedCoeffs_seriesMapAlgHom_seriesMap Y E'
  have hΦapp : ∀ h, Φs' h = map (i' : E.Q →+* E'.Q) (Y.S.Φ h) := fun h => rfl
  set Ψb := recentredExpansion Φs' hΦb j hx'
  set A := Y.S.a
  have hA := Y.S.pow_mem
  set ΨK := frobeniusRootExpansion (p := p) A hA Ψb
  set φ := (iterateFrobeniusEquiv E'.Q p A).symm
  set gs : E'.Q →ₐ[k] E'.Q := (g.symm : E'.Q ≃ₐ[k] E'.Q).toAlgHom
  set Ψ'' : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q :=
    ((Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.seriesMapAlgHom gs).comp ΨK).comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom
  have hΨ''app : ∀ h : K, Ψ'' ⟨h, trivial⟩ = map (gs : E'.Q →+* E'.Q) (ΨK h) := fun h => rfl
  have hbase_b : ∀ y : K, ∀ hy : y ∈ baseSubfield k t j, Ψb ⟨y, baseSubfield_le_state_model Y hy⟩ = C (Q' y) := by
    refine apply_baseSubfield_eq_C_of_baseElement Y Ψb Q' fun a => ?_
    rw [recentredExpansion_apply, hΦapp]
    have hon : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (map (i' : E.Q →+* E'.Q) (Y.S.Φ (baseElement Y a))) :=
      varsSubset_map _ _ (Y.S.base ⟨Fin.castLE hj a, a.2⟩)
    rw [comp_shiftSubst_of_varsSubset j x' hon]
    exact congrArg C (hQ' (baseElement Y a)).symm
  have hsg : ∀ y, g.symm (g y) = y := fun y => g.symm_apply_apply y
  have hgs_norm : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by rw [← hg, g.apply_symm_apply]
  have hconstb : ∀ y : Y.S.M, constantCoeff (Ψb y) = Q' y := by
    intro y; rw [recentredExpansion_apply, constantCoeff_comp_shiftSubst j hx' (hΦb y), hQ']; rfl
  have hconstK : ∀ h : K, constantCoeff (ΨK h) = Q' h := by
    intro h
    rw [frobeniusRootExpansion_apply, constantCoeff_map, hconstb]
    show φ (Q' (h ^ p ^ A)) = _
    rw [map_pow, iterateFrobeniusEquiv_symm_pow_self]
  have hmax := hPo.max E' n Ψ''
    (fun h => by
      obtain ⟨h, -⟩ := h
      rw [hΨ''app, constantCoeff_map, hconstK, ← hgQ]
      exact hsg _)
    (fun h I => by
      obtain ⟨h, -⟩ := h
      rw [hΨ''app, coeff_map]
      show ‖g.symm (coeff I (ΨK h))‖ ≤ _
      rw [hgs_norm, frobeniusRootExpansion_apply, coeff_map]
      refine norm_iterateFrobeniusEquiv_symm_le A (norm_nonneg _) ?_
      rw [recentredExpansion_apply]
      refine (norm_coeff_comp_shiftSubst_le j hx' (hΦb _) I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun J => ?_)
      rw [hΦapp, coeff_map]
      show ‖E'.i (coeff J (Y.S.Φ _))‖ ≤ _
      rw [E'.iso]
      refine (Y.S.vc.contr _ J).trans (le_of_eq ?_)
      show ‖L.η (h ^ p ^ A)‖ = _
      rw [map_pow, norm_pow])
    (fun h hh => by
      have e0 : h = ⟨h.1, trivial⟩ := rfl
      rw [e0, hΨ''app, frobeniusRootExpansion_apply]
      have hq : h.1 ^ p ^ A ∈ baseSubfield k t j := pow_mem hh _
      have e : (⟨h.1 ^ p ^ A, hA h.1⟩ : Y.S.M) = ⟨h.1 ^ p ^ A, baseSubfield_le_state_model Y hq⟩ := rfl
      rw [e, hbase_b _ hq, map_C, map_C, map_pow]
      show C (g.symm (φ (Q' h.1 ^ p ^ A))) = _
      rw [iterateFrobeniusEquiv_symm_pow_self, ← hgQ, hsg])
  obtain ⟨τ, hτ, hτeq⟩ := hmax
  obtain ⟨c0, hc0, hc00, hc0eq⟩ := hOv
  set zz : Fin n → E'.Q := fun m => x m - x' m
  have hzz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc zz := fun m => by
    simp only [zz]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hx m) (by rw [norm_neg]; exact hx' m))
  set w : Fin n → E'.Q := fun m => φ (zz m)
  have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := fun m => norm_iterateFrobeniusEquiv_symm_lt_one A (hzz m)
  have hpt : (fun m : Fin n => x' m + if j ≤ (m : ℕ) then zz m else 0) = x := by
    funext m
    split_ifs with h
    · simp [zz]
    · rw [add_zero]; exact (hb m (by omega)).symm
  have hΨbB : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψb y) := by
    intro y
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx'
    rw [recentredExpansion_apply]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_shiftSubst j hρ1.le hρ) hρ0 hρ1.le (hΦb y)
  have claim1 : ∀ h : K, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum w (ΨK h) := by
    intro h
    rw [frobeniusRootExpansion_apply, evalTsum_map_iterateFrobeniusEquiv_symm A hzz (hΨbB _), recentredExpansion_apply, evalTsum_comp_shiftSubst j hx' hzz (hΦb _), hpt]
    have e := hQ ⟨h ^ p ^ A, hA h⟩
    rw [← hΦapp] at e
    rw [← e]
    show Q h = φ (Q (h ^ p ^ A))
    rw [map_pow, iterateFrobeniusEquiv_symm_pow_self]
  have claim2 : ∀ h : K, ΨK h = map (g : E'.Q →+* E'.Q) (Ψ'' ⟨h, trivial⟩) := by
    intro h
    rw [hΨ''app]
    ext I
    rw [coeff_map, coeff_map]
    exact (g.apply_symm_apply _).symm
  have hexB : ∀ h : K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (i' : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩)) := by
    intro h
    refine ⟨‖L.η h‖, fun I => ?_⟩
    rw [coeff_map]
    show ‖E'.i _‖ ≤ _
    rw [E'.iso]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    · exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  have hΨB : ∀ h : K, ∀ I, ‖coeff I (map (i' : E.Q →+* E'.Q) (Ψ ⟨h, trivial⟩))‖ ≤ ‖L.η h‖ := by
    intro h I
    rw [coeff_map]
    show ‖E'.i _‖ ≤ _
    rw [E'.iso]; exact hPo.contr _ I
  have hsubB : ∀ h : K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ (map (i' : E.Q →+* E'.Q) (Ψ ⟨h, trivial⟩))) := fun h =>
    ⟨‖L.η h‖, Desingularization.LogResolution.DeckTransformations.RestrictTaylor.norm_coeff_subst_le (fun l => (hτ l).1) (fun l => (hτ l).2) (hΨB h)⟩
  set u : Fin n → E'.Q := fun m => g.symm (w m)
  have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc u := fun m => by simp only [u]; rw [hgs_norm]; exact hw m
  set v : Fin (n - j) → E'.Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum u (τ l)
  have hv : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc v := fun l => norm_evalTsum_lt_one_of_norm_coeff_le_one (hτ l).1 (hτ l).2 hu
  have hc0i : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (i' : E.Q →+* E'.Q) (c0 l)) ∧ constantCoeff (map (i' : E.Q →+* E'.Q) (c0 l)) = 0 := by
    intro l
    refine ⟨fun I => ?_, by rw [constantCoeff_map, hc00, map_zero]⟩
    rw [coeff_map]; show ‖E'.i _‖ ≤ 1; rw [E'.iso]; exact (hc0.1 l).1 I
  set z : Fin (n - j) → E'.Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum v (map (i' : E.Q →+* E'.Q) (c0 l))
  have hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun l => norm_evalTsum_lt_one_of_norm_coeff_le_one (hc0i l).1 (hc0i l).2 hv
  refine ⟨z, hz, fun h => ?_⟩
  rw [claim1, claim2, hτeq]
  have e1 := Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.evalTsum_map_ringEquiv g.toRingEquiv hg hw (hsubB h)
  erw [e1]
  show g (Desingularization.NonarchimedeanAnalysis.evalTsum u (subst τ _)) = _
  refine congrArg g ?_
  rw [Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_subst (fun l => (hτ l).2) (fun l => (hτ l).1) hu (⟨_, hΨB h⟩)]
  rw [← hc0eq, map_subst (hasSubst_of_constantCoeff_zero hc00)]
  rw [Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.evalTsum_subst hc0i (hexB h) hv]

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end ExpansionPointInPolydisc

section ModelCoordinatesInPolydisc

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n j : ℕ} {A B : Type u} [NormedField A] [NormedField B]

lemma map_baseToAll (hj : j ≤ n) (i : A →+* B) (f : MvPowerSeries (Fin j) A) :
    map i (baseToAll hj f) = baseToAll hj (map i f) := by
  unfold baseToAll
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

lemma hasConstantNorm_map {m : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact (map_ne_zero i).2 hf.1
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hf.2 I

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem inOpenUnitPolydisc_modelCoords_and_eq_evalTsum [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TaylorData L)
    (E' : BigIsometricExtension k E.Q) (Q : K →ₐ[k] E'.Q) (a : Fin n → E'.Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h))) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m))) ∧
    ∀ h : Y.S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)))
      (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)) := by
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have hci : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)) ∧
      constantCoeff (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)) = 0 := by
    intro m
    refine ⟨fun I => ?_, by rw [constantCoeff_map, constantCoeff_modelCoords, map_zero]⟩
    rw [coeff_map]
    show ‖E'.i _‖ ≤ 1
    rw [E'.iso]
    exact coeffNormLeOne_modelCoords Y m I
  refine ⟨fun m => norm_evalTsum_lt_one_of_norm_coeff_le_one (hci m).1 (hci m).2 ha, fun h => ?_⟩
  rw [hQ, expansion_eq_subst_modelCoords hroot Y h, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_modelCoords Y))]
  exact Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.evalTsum_subst hci (hasBoundedCoeffs_seriesMapAlgHom_seriesMap Y E' h) ha

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end ModelCoordinatesInPolydisc

section AlgEquivOfDistLtOne

open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem exists_algEquiv_of_distLtOne (hSmallEmbExtendsToRingEquiv : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (E' : BigIsometricExtension k E.Q) (η' Q' : K →ₐ[k] E'.Q)
    (hn : Desingularization.NonarchimedeanAnalysis.DistLtOne (η' : K → E'.Q) Q') :
    ∃ g : E'.Q ≃ₐ[k] E'.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ y, ‖g y‖ = ‖y‖) ∧ ∀ h, g (η' h) = Q' h := by
  have : IsAlgClosed E'.Q := E'.big.ac
  obtain ⟨c, hc1, hc⟩ := hn
  let e := AlgEquiv.ofInjectiveField η'
  have he : ∀ h, e.symm ⟨η' h, ⟨h, rfl⟩⟩ = h := fun h => by
    apply e.injective; rw [AlgEquiv.apply_symm_apply]; rfl
  let Lf : Subfield E'.Q := η'.fieldRange.toSubfield
  let incl : Lf →+* η'.range :=
    { toFun := fun x => ⟨x.1, by obtain ⟨h, hh⟩ := x.2; exact ⟨h, hh⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let σ : Lf →+* E'.Q := ((Q' : K →+* E'.Q).comp (e.symm : η'.range →ₐ[k] K).toRingHom).comp incl
  have hσ : ∀ h, σ ⟨η' h, ⟨h, rfl⟩⟩ = Q' h := fun h => by
    show Q' (e.symm ⟨η' h, ⟨h, rfl⟩⟩) = _; rw [he]
  obtain ⟨ρ, hρ1, hρ2⟩ := hSmallEmbExtendsToRingEquiv E'.Q E'.big.sph Lf σ (by
    rintro ⟨y, ⟨h, rfl⟩⟩ hy
    have hy' : η' h ≠ 0 := fun e0 => hy (Subtype.ext e0)
    have hpos : 0 < ‖η' h‖ := norm_pos_iff.2 hy'
    show ‖σ ⟨η' h, ⟨h, rfl⟩⟩ - η' h‖ < ‖η' h‖
    rw [hσ]
    calc ‖Q' h - η' h‖ ≤ c * ‖η' h‖ := hc h
      _ < ‖η' h‖ := by nlinarith)
  have hρk : ∀ a : k, ρ (algebraMap k E'.Q a) = algebraMap k E'.Q a := by
    intro a
    have e1 : algebraMap k E'.Q a = η' (algebraMap k K a) := (η'.commutes a).symm
    calc ρ (algebraMap k E'.Q a) = ρ (η' (algebraMap k K a)) := by rw [e1]
      _ = σ ⟨η' (algebraMap k K a), ⟨algebraMap k K a, rfl⟩⟩ :=
        hρ2 (⟨η' (algebraMap k K a), ⟨algebraMap k K a, rfl⟩⟩ : Lf)
      _ = Q' (algebraMap k K a) := hσ _
      _ = algebraMap k E'.Q a := Q'.commutes a
  let g : E'.Q ≃ₐ[k] E'.Q := AlgEquiv.ofRingEquiv (f := ρ) hρk
  have hgi : ∀ y, y ≠ 0 → ‖g y - y‖ < ‖y‖ := hρ1
  refine ⟨g, hgi, fun y => ?_, fun h => ?_⟩
  · by_cases hy : y = 0
    · subst hy; simp
    · have h1 := hgi y hy
      calc ‖g y‖ = ‖(g y - y) + y‖ := by rw [sub_add_cancel]
        _ = max ‖g y - y‖ ‖y‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
        _ = ‖y‖ := max_eq_right h1.le
  · show ρ (η' h) = Q' h
    rw [← hσ]; exact hρ2 ⟨η' h, ⟨h, rfl⟩⟩

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end AlgEquivOfDistLtOne

section CountableConjugateExpansions

open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem exists_countable_set_of_conj_expansion [Fact p.Prime] [CharP k p] [PerfectField k] [CharP P p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFH : FiberSystems.FiberSystemHomogeneous k)
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hSmallEmbExtendsToRingEquiv : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    {v : Valuation K ℝ≥0} (hv : ∀ g, ‖ι g‖ = v g) {G : GroundField p K v} {s e' : ℕ} (hfr : ValuedPBasisFrame k p v G t s e')
    (Y : TaylorData L) (H : PolydiscHull L.η ⊤ (baseSubfield k t j) (n - j))
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) (hOv : IsHullOver H Ψ)
    (hPo : IsUniversalPolydisc L.η ⊤ (baseSubfield k t j) Ψ) (E' : BigIsometricExtension k E.Q) :
    ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E'.Q,
      Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E'.i (L.η h)) Q → (∀ h ∈ baseSubfield k t j, Q h = E'.i (L.η h)) → ∃ Q' ∈ S,
        ∃ g : E'.Q ≃ₐ[k] E'.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E'.i (L.η h)) = Q' h) ∧
          ∃ z : Fin (n - j) → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
            ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E'.i : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩))) := by
  classical
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set i' : E.Q →ₐ[k] E'.Q := E'.i
  set η' : K →ₐ[k] E'.Q := i'.comp L.η
  have hη' : ∀ g, ‖η' g‖ = v g := fun g => by
    show ‖E'.i (L.η g)‖ = _; rw [E'.iso, Y.iso]; exact hv g
  set Φ' : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q := (Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.seriesMapAlgHom i').comp Y.Φ
  have hVC' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ' := Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.isVirtualCoordinates_comp_of_norm_eq Y.vc i' E'.iso
  have hD := ((hD0 K v (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField hfr E'.big η' hη') (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hfr) n t
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) E'.Q E'.big η' hη').2 Φ' hVC').1
  set Zb : Set (Fin j → E'.Q) := {b | InOpenUnitPolydisc b ∧ ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum b (map (i' : E.Q →+* E'.Q) (baseMap Y.S hj l)) =
    i' (L.η (t (Fin.castLE hj l)))}
  have hZb : Zb.Countable := by
    obtain ⟨-, y, hy, -⟩ := hSep K n j Y.S.a t Y.S.M Y.S.base_mem (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) Y.S.pow_mem
    have hJ := Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.hasConstantNorm_jacobian_baseMap hVC hFH Y.S hj E.big
      (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding.cardLtResidueField_range_pointEmbedding Y) y hy
    have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun l => map (i' : E.Q →+* E'.Q) (baseMap Y.S hj l)) := by
      rw [Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.jacobian_map]; exact hasConstantNorm_map _ E'.iso hJ
    exact countable_fiber_of_hasConstantNorm_jacobian E'.big hFZ _ (fun l => ⟨‖L.η (baseElement Y l)‖, fun J => by
      rw [coeff_map]; show ‖E'.i _‖ ≤ _; rw [E'.iso]; exact Y.S.vc.contr (baseElement Y l) _⟩) hJ' _
  let Good : (Fin j → E'.Q) → Prop := fun b => ∃ Q : K →ₐ[k] E'.Q, (Desingularization.NonarchimedeanAnalysis.DistLtOne (η' : K → E'.Q) Q ∧
    ∀ h ∈ baseSubfield k t j, Q h = η' h) ∧ ∃ a : Fin n → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ (∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ' h)) ∧
      ∀ l : Fin j, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i' : E.Q →+* E'.Q) (modelCoords Y (Fin.castLE hj l))) = b l
  let Rep : (Fin j → E'.Q) → (K →ₐ[k] E'.Q) := fun b => if hb : Good b then hb.choose else η'
  refine ⟨Rep '' Zb, hZb.image Rep, fun Q hnear hBj => ?_⟩
  obtain ⟨a, ⟨ha, hQa⟩, -⟩ := hD Q hnear
  have hQa' : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) := hQa
  obtain ⟨hxI, hQx⟩ := inOpenUnitPolydisc_modelCoords_and_eq_evalTsum hroot Y E' Q a ha hQa'
  set x : Fin n → E'.Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m))
  set b : Fin j → E'.Q := fun l => x (Fin.castLE hj l)
  have hbZ : b ∈ Zb := by
    refine ⟨fun l => hxI _, fun l => ?_⟩
    have e := hQx (baseElement Y l)
    rw [state_seriesMap_baseElement, map_baseToAll, Desingularization.LogResolution.AnalyticFrames.FiberAtZero.evalTsum_baseToAll] at e
    rw [← hBj (t (Fin.castLE hj l)) (IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj l, l.2, rfl⟩)]
    exact e.symm
  have hgood : Good b := ⟨Q, ⟨hnear, hBj⟩, a, ha, hQa, fun l => rfl⟩
  have hRep : Rep b = hgood.choose := dif_pos hgood
  obtain ⟨⟨hnear', -⟩, a', ha', hQa'', hb'⟩ := hgood.choose_spec
  set Q' := hgood.choose
  obtain ⟨hx'I, hQx'⟩ := inOpenUnitPolydisc_modelCoords_and_eq_evalTsum hroot Y E' Q' a' ha' hQa''
  have hxx : ∀ m : Fin n, (m : ℕ) < j → x m = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)) := by
    intro m hm
    have e := hb' ⟨m, hm⟩
    have : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
    rw [this] at e
    rw [e]
    show x m = x (Fin.castLE hj ⟨m, hm⟩)
    rw [this]
  obtain ⟨g, hgG, hgn, hgQ⟩ := exists_algEquiv_of_distLtOne hSmallEmbExtendsToRingEquiv E' η' Q' hnear'
  obtain ⟨z, hz, hQz⟩ := exists_inOpenUnitPolydisc_eq_expansion_of_agree Y H Ψ hOv hPo E' Q Q' x _ hxI hx'I hQx hQx' hxx g hgn hgQ
  exact ⟨Q', ⟨b, hbZ, hRep⟩, g, hgG, hgQ, z, hz, hQz⟩

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end CountableConjugateExpansions
