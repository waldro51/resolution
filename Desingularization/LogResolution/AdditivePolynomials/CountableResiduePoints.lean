module

public import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
public import Desingularization.LogResolution.AdditivePolynomials.BoundedCoefficients
public import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation

@[expose] public section

section RingEquivNearIdentity

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

theorem norm_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (b - a) a
  rw [norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact absurd h (not_lt.2 h3)
    · exact h3

theorem norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (a b : P) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

@[reducible] noncomputable def sumLinearOrder (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

noncomputable def evalRingHom {L : Type u} [Ring L] (T : L →+* MvPowerSeries σ P) (hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x))
    (a : σ → P) (ha : ∀ m, ‖a m‖ < 1) : L →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum a (T x)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hT x) (hT y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hT x) (hT y)]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

theorem norm_baseCoords_le_one (T : UltrametricSetting p η n n' j) (i : Fin j) : ‖(T.u i : P)‖ ≤ 1 :=
  ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i)

theorem exists_ringEquiv_near_id_of_isGoodPoint (T : UltrametricSetting p η n n' j) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    (AA : Subring P) (hK : ∀ c ∈ T.K', c ∈ AA) (y : AA →+* P) (hy : IsGoodPoint T.K' AA y) :
    ∃ ρ : P ≃+* P, (∀ w, w ≠ 0 → ‖ρ w - w‖ < ‖w‖) ∧
      (∃ c : ℝ, c < 1 ∧ ∀ w ∈ T.KK, ‖ρ w - w‖ ≤ c * ‖w‖) ∧
      ∀ c (hc : c ∈ T.K'), y ⟨c, hK c hc⟩ = ρ c := by
  classical
  have : CompleteSpace P := GaussPointExtension.completeSpace_of_sphericallyComplete hbig.sph
  let := sumLinearOrder n n'
  obtain ⟨hyle, c, hc1, hyc⟩ := hy
  set e : Fin j → P := fun i => y ⟨T.u i, hK _ (T.u i).2⟩ - T.u i with he_def
  have hec : ∀ i, ‖e i‖ ≤ max c 0 := by
    intro i
    have h1 := hyc ⟨T.u i, hK _ (T.u i).2⟩ (T.u i).2
    have h2 := norm_baseCoords_le_one T i
    refine h1.trans ?_
    rcases le_total c 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_right h h2).trans (le_max_left _ _)
  have he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e := fun i => (hec i).trans_lt (max_lt hc1 one_pos)
  let E0 : BigIsometricExtension k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩
  obtain ⟨a, ha, hae⟩ := T.st_surj E0 e he
  have hmap : ∀ f : MvPowerSeries (Fin n ⊕ Fin n') P,
      map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := fun f => by ext; simp
  have hae' : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (T.st i) = e i := fun i => by
    have := hae i; rwa [hmap] at this
  have hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.taylor x) := fun x => ⟨‖x‖, T.norm_coeff_taylor_le x⟩
  obtain ⟨r, hr0, hr1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  let σL := evalRingHom T.taylor hT a ha
  have hσ : ∀ x : T.KK, ‖σL x - x‖ ≤ r * ‖(x : P)‖ := by
    intro x
    have := norm_evalTsum_sub_constantCoeff_le hr0 hr1 hra (norm_nonneg _) (T.norm_coeff_taylor_le x)
    rwa [T.constantCoeff_taylor] at this
  have hσ' : ∀ x : T.KK, x ≠ 0 → ‖σL x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : 0 < ‖(x : P)‖ := norm_pos_iff.2 (by exact_mod_cast hx)
    exact (hσ x).trans_lt (by nlinarith)
  have := hbig.ac
  obtain ⟨ρ, hρ1, hρ2⟩ := hSmallEmbeddingExtends P hbig.sph T.KK σL hσ'
  refine ⟨ρ, hρ1, ⟨r, hr1, fun w hw => ?_⟩, ?_⟩
  · have := hρ2 ⟨w, hw⟩; simp only at this; rw [this]; exact hσ ⟨w, hw⟩
  let φ : T.K' →+* P := y.comp (T.K'.subtype.codRestrict AA fun x => hK x x.2)
  let φ' : T.K' →+* P := σL.comp (Subfield.inclusion T.le₂)
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x => hyle _
  have hbd : ∀ x : T.K', ‖φ' x - φ x‖ ≤ max r (max c 0) * ‖x‖ := by
    intro x
    have h1 : ‖φ' x - (x : P)‖ ≤ r * ‖(x : P)‖ := hσ ⟨x, T.le₂ x.2⟩
    have h2 : ‖φ x - (x : P)‖ ≤ c * ‖(x : P)‖ := hyc _ x.2
    have h3 : φ' x - φ x = (φ' x - x) - (φ x - x) := by ring
    rw [h3]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (norm_nonneg _))
  have hagree : ∀ m, φ' (T.u m) = φ (T.u m) := by
    intro m
    have hst := T.st_eq m
    have ht : T.taylor ⟨T.u m, T.le₂ (T.u m).2⟩ = T.st m + C ((T.u m : T.K') : P) := by
      rw [hst]; ring
    change Desingularization.NonarchimedeanAnalysis.evalTsum a (T.taylor ⟨T.u m, T.le₂ (T.u m).2⟩) = y ⟨T.u m, hK _ (T.u m).2⟩
    rw [ht, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha ?_ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), hae', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, he_def]
    · ring
    · rw [hst]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hT _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have huniq := (hUU T.K' (Fin j) T.u T.opb P φ hφle).1 φ' (max r (max c 0))
    (max_lt hr1 (max_lt hc1 one_pos)) hbd hagree
  intro w hw
  have h1 : φ ⟨w, hw⟩ = φ' ⟨w, hw⟩ := by rw [huniq]
  have h2 := hρ2 ⟨w, T.le₂ hw⟩
  exact h1.trans h2.symm

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

end RingEquivNearIdentity

section LiftedTaylorSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem hasSubst_liftSeries (T : SettingWithHull p η n n' j m) : HasSubst T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (T.lift_int a).2

noncomputable def substLiftTaylor (T : SettingWithHull p η n n' j m) : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
  ((MvPowerSeries.substAlgHom (R := P) (hasSubst_liftSeries T)).toRingHom).comp T.taylor

theorem substLiftTaylor_apply (T : SettingWithHull p η n n' j m) (x : T.KK) : substLiftTaylor T x = subst T.lift (T.taylor x) := by
  simp [substLiftTaylor]

theorem constantCoeff_substLiftTaylor (T : SettingWithHull p η n n' j m) (x : T.KK) : constantCoeff (substLiftTaylor T x) = x := by
  have e : T.taylor x = (T.taylor x - C (x : P)) + C (x : P) := by ring
  rw [substLiftTaylor_apply, e, subst_add (hasSubst_liftSeries T), subst_C, map_add,
    constantCoeff_subst_eq_zero (hasSubst_liftSeries T) (fun a => (T.lift_int a).2), constantCoeff_C, zero_add]
  rw [map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

theorem substLiftTaylor_of_mem_coeffField (T : SettingWithHull p η n n' j m) (c : P) (hc : c ∈ T.K') : substLiftTaylor T ⟨c, T.le₂ hc⟩ = C c := by
  let Λ' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := (substLiftTaylor T).comp (Subfield.inclusion T.le₂)
  have := eq_C_of_pBasis (p := p) T.u T.opb.1 T.K'.subtype Λ' ?_ ?_ ⟨c, hc⟩
  · exact this
  · intro i
    change substLiftTaylor T ⟨T.u i, T.le₂ (T.u i).2⟩ = C ((T.u i : T.K') : P)
    have ht : T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩ = T.st i + C ((T.u i : T.K') : P) := by
      rw [T.st_eq i]; ring
    rw [substLiftTaylor_apply, ht, subst_add (hasSubst_liftSeries T), T.lift_st, subst_C, zero_add]
  · intro x; exact constantCoeff_substLiftTaylor T _

theorem norm_coeff_substLiftTaylor_le (T : SettingWithHull p η n n' j m) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (substLiftTaylor T x)‖ ≤ ‖(x : P)‖ := by
  rw [substLiftTaylor_apply]
  exact norm_coeff_subst_le (fun a => (T.lift_int a).2) (fun a => (T.lift_int a).1) (norm_nonneg _)
    (T.norm_coeff_taylor_le x) I

theorem sum_mul_mem_ambientField (T : SettingWithHull p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l * η (h l) ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hA l)) (T.L_le _)

theorem sum_smul_expansion_eq_substLiftTaylor (T : SettingWithHull p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l • T.H.ex ⟨h l, trivial⟩ = substLiftTaylor T ⟨_, sum_mul_mem_ambientField T A hA h⟩ := by
  have e : (⟨_, sum_mul_mem_ambientField T A hA h⟩ : T.KK) = ∑ l, (⟨A l, T.le₂ (hA l)⟩ : T.KK) * ⟨η (h l), T.L_le _⟩ := by
    apply Subtype.ext; simp
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, substLiftTaylor_of_mem_coeffField T _ (hA l), substLiftTaylor_apply, T.lift_L, smul_eq_C_mul]

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

end LiftedTaylorSubstitution

section GradedTrivialAutomorphism

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]

theorem norm_apply_of_trivialOnGraded (g : Q ≃ₐ[k] Q) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : Q) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem norm_symm_apply_of_norm_apply (g : Q ≃ₐ[k] Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

end

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem hasBoundedCoeffs_sum_smul {r : ℕ} (c : Fin r → Q) (f : Fin r → MvPowerSeries σ Q) (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ l, c l • f l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf l)

variable [CompleteSpace Q]

theorem evalTsum_sum_smul {a : σ → Q} (ha : ∀ m, ‖a m‖ < 1) {ι : Type*} (s : Finset ι) (c : ι → Q)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ l ∈ s, c l • f l) = ∑ l ∈ s, c l * Desingularization.NonarchimedeanAnalysis.evalTsum a (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf b)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf l)), ih,
      smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hf b), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

end

section
variable {P : Type u} [Field P]

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

end GradedTrivialAutomorphism

section ExpansionSupNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem supNorm_sum_symm_smul_expansion_eq (T : SettingWithHull p η n n' j m) (E : BigIsometricExtension k P) (Qf : K →ₐ[k] E.Q) (g₁ σ : E.Q ≃ₐ[k] E.Q)
    (hg₁ : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g₁) (hσ : IsIsometryFixing (E.i '' (T.K' : Set P)) σ) (z z' : Fin m → E.Q)
    (hz : ∀ l, ‖z l‖ ≤ 1) (hz' : ∀ l, ‖z' l‖ ≤ 1)
    (h1 : ∀ h, Qf h = g₁ (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩))))
    (h2 : ∀ h, Qf h = σ (Desingularization.NonarchimedeanAnalysis.evalTsum z' (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩))))
    {r : ℕ} (c : Fin r → E.Q) (hc : ∀ l, c l ∈ E.i '' (T.K' : Set P)) (hh : Fin r → K) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, g₁.symm (c l) • map (E.i : P →+* E.Q) (T.H.ex ⟨hh l, trivial⟩)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, c l • map (E.i : P →+* E.Q) (T.H.ex ⟨hh l, trivial⟩)) := by
  obtain ⟨g'', hg''G, hg''η, hg''N⟩ := T.H.trans E z hz
  obtain ⟨g', hg'G, hg'η, hg'N⟩ := T.H.trans E z' hz'
  let hl : Fin r → (⊤ : IntermediateField k K) := fun l => ⟨hh l, trivial⟩
  let φ : E.Q ≃ₐ[k] E.Q := ((g'.trans σ).trans g₁.symm).trans g''.symm
  have hφ : IsIsometryFixing (Set.range fun h : (⊤ : IntermediateField k K) => E.i (η h)) φ := by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [φ, AlgEquiv.trans_apply]
      rw [norm_symm_apply_of_norm_apply _ (norm_apply_of_trivialOnGraded _ hg''G), norm_symm_apply_of_norm_apply _ (norm_apply_of_trivialOnGraded _ hg₁), hσ.1, norm_apply_of_trivialOnGraded _ hg'G]
    · rintro _ ⟨h, rfl⟩
      simp only [φ, AlgEquiv.trans_apply]
      rw [hg'η h, ← h2 h, h1 h, AlgEquiv.symm_apply_apply, ← hg''η h, AlgEquiv.symm_apply_apply]
  have s1 := hg''N r (fun l => g''.symm (g₁.symm (c l))) hl
  simp only [AlgEquiv.apply_symm_apply] at s1
  have s2 := T.H.inv E φ hφ r (fun l => g'.symm (c l)) hl
  have e2 : ∀ l, φ (g'.symm (c l)) = g''.symm (g₁.symm (c l)) := by
    intro l
    simp only [φ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    rw [hσ.2 _ (hc l)]
  simp only [e2] at s2
  have s3 := hg'N r (fun l => g'.symm (c l)) hl
  simp only [AlgEquiv.apply_symm_apply] at s3
  exact s1.trans (s2.trans s3.symm)

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

end ExpansionSupNorm

section BasisApproximation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem exists_mem_norm_basis_sub_sum_lt_one (T : SettingWithHull p η n n' j m) (F : OrthonormalFlagFrame T.toUltrametricSetting) (hBall : ContractivePointsAreHullConjugates T) (E : BigIsometricExtension k P)
    (S : Set (K →ₐ[k] E.Q))
    (hS : ∀ Q : K →ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Q → (∀ h ∈ T.B₀, Q h = E.i (η h)) →
      ∃ Q' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E.i (η h)) = Q' h) ∧ ∃ z : Fin m → E.Q,
        Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧ ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩))))
    (AA : Subring P) (hK : ∀ c ∈ T.K', c ∈ AA) (hη : ∀ h, η h ∈ AA) (ψ : AA →+* P)
    (hψK : ∀ c (hc : c ∈ T.K'), ψ ⟨c, hK c hc⟩ = c)
    (hψη : ∃ c : ℝ, c < 1 ∧ ∀ h, ‖ψ ⟨η h, hη h⟩ - η h‖ ≤ c * ‖η h‖)
    (hx : ∀ a, F.x a ∈ AA) (hψx : ∀ a, ‖ψ ⟨F.x a, hx a⟩‖ ≤ 1)
    (hAA : (AA : Set P) = T.toUltrametricSetting.adjoinRangeClosure) (hψc : ∀ y, ‖ψ y‖ ≤ ‖(y : P)‖) :
    ∃ Q' ∈ S, ∀ a, ‖E.i (ψ ⟨F.x a, hx a⟩) - ∑ l, E.i (F.A a l) * Q' (F.h l)‖ < 1 := by
  classical
  have : CompleteSpace E.Q := GaussPointExtension.completeSpace_of_sphericallyComplete E.big.sph
  let ψη0 : K →+* P := ψ.comp ((η : K →+* P).codRestrict AA hη)
  have hcomm : ∀ c : k, ψη0 (algebraMap k K c) = algebraMap k P c := by
    intro c
    have hm : algebraMap k P c ∈ T.K' := T.le₁ (T.P₀_k c)
    change ψ ⟨η (algebraMap k K c), _⟩ = _
    have e : (⟨η (algebraMap k K c), hη _⟩ : AA) = ⟨algebraMap k P c, hK _ hm⟩ :=
      Subtype.ext (η.commutes c)
    rw [e, hψK _ hm]
  let ψη : K →ₐ[k] P := { ψη0 with commutes' := hcomm }
  let Qf : K →ₐ[k] E.Q := E.i.comp ψη
  have hQf : ∀ h, Qf h = E.i (ψ ⟨η h, hη h⟩) := fun h => rfl
  have hxval : ∀ a, ψ ⟨F.x a, hx a⟩ = ∑ l, F.A a l * ψ ⟨η (F.h l), hη _⟩ := by
    intro a
    have e : (⟨F.x a, hx a⟩ : AA) =
        ∑ l, (⟨F.A a l, hK _ (F.A_mem a l)⟩ : AA) * ⟨η (F.h l), hη _⟩ :=
      Subtype.ext (by simp [F.x_eq a])
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hψK _ (F.A_mem a l)]
  obtain ⟨cn, hcn1, hcn⟩ := hψη
  have hnear : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Qf := ⟨cn, hcn1, fun h => by
    show ‖Qf h - E.i (η h)‖ ≤ cn * ‖E.i (η h)‖
    rw [hQf, ← map_sub, E.iso, E.iso]; exact hcn h⟩
  have hB₀ : ∀ h ∈ T.B₀, Qf h = E.i (η h) := fun h hh => by
    rw [hQf, hψK _ (T.B₀_le h hh)]
  obtain ⟨Q', hQ'S, g₁, hg₁, hg₁Q', z, hz, hQz⟩ := hS Qf hnear hB₀
  obtain ⟨σ, hσ, z', hz', hQz'⟩ := hBall E Qf AA hAA ((E.i : P →+* E.Q).comp ψ)
    (fun y => by rw [RingHom.comp_apply, AlgHom.coe_toRingHom, E.iso]; exact hψc y)
    (fun y hy => by
      have e : y = ⟨(y : P), hK _ hy⟩ := rfl
      rw [RingHom.comp_apply, e, hψK _ hy]; rfl)
    (fun y h hy => by
      have e : y = ⟨η h, hη h⟩ := Subtype.ext hy
      rw [RingHom.comp_apply, e, hQf]; rfl)
  refine ⟨Q', hQ'S, fun a => ?_⟩
  let cc : Fin F.M → E.Q := fun l => E.i (F.A a l)
  have hcc : ∀ l, cc l ∈ E.i '' (T.K' : Set P) := fun l => ⟨_, F.A_mem a l, rfl⟩
  have hchain := supNorm_sum_symm_smul_expansion_eq T E Qf g₁ σ hg₁ hσ z z' (fun l => (hz l).le) hz' hQz hQz' cc hcc F.h
  set f := ∑ l, g₁.symm (cc l) • map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩) with hf
  have hexb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩)) := fun l =>
    hasBoundedCoeffs_map_of_isometry (E.i : P →+* E.Q) (fun x => E.iso x) (hasBoundedCoeffs_of_isRestricted (T.H.restr _))
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := hasBoundedCoeffs_sum_smul _ _ hexb
  have hR : ∑ l, cc l • map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩) =
      map (E.i : P →+* E.Q) (substLiftTaylor T ⟨_, sum_mul_mem_ambientField T (F.A a) (F.A_mem a) F.h⟩) := by
    rw [← sum_smul_expansion_eq_substLiftTaylor T (F.A a) (F.A_mem a) F.h, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
  have hxa : ‖∑ l, F.A a l * η (F.h l)‖ ≤ 1 := (F.x_eq a) ▸ F.x_le a
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := by
    rw [hf, hchain, hR, supNorm_map_of_isometry (E.i : P →+* E.Q) (fun x => E.iso x)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (norm_coeff_substLiftTaylor_le T _ I).trans hxa
  have hcoef : ∀ I, ‖coeff I f‖ ≤ 1 := fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hfb I).trans hsup
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hev := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ zero_le_one hcoef
  have hv1 : E.i (ψ ⟨F.x a, hx a⟩) = g₁ (Desingularization.NonarchimedeanAnalysis.evalTsum z f) := by
    rw [hxval, map_sum, hf, evalTsum_sum_smul hz _ _ _ hexb, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, ← hQz (F.h l)]; rfl
  have hv2 : g₁ (constantCoeff f) = ∑ l, E.i (F.A a l) * Q' (F.h l) := by
    rw [hf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : constantCoeff (map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩)) = E.i (η (F.h l)) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        T.H.const]; rfl
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, map_mul, AlgEquiv.apply_symm_apply, e, hg₁Q']
  rw [hv1, ← hv2, ← map_sub, norm_apply_of_trivialOnGraded _ hg₁]
  exact hev.trans_lt (by linarith)

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

end BasisApproximation

section CountableResiduePoints

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

theorem countableResiduePointsOfHull_of_ringHomUniqueAndDisplaced {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p)
    (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : CountableResiduePointsOfHull k p := by
  intro K P _ _ _ _ _ _ v η n n' j T0 _ _ _ hbig m T' F U ⟨hU⟩ hBall hCnt
  classical
  let E0 : BigIsometricExtension k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩
  obtain ⟨S, hSc, hS⟩ := hCnt E0
  let w : (K →ₐ[k] E0.Q) → (Fin U.M → P) := fun Q' a => ∑ l, U.A a l * Q' (U.h l)
  refine ⟨w '' S, hSc.image w, fun y hy hnear => ?_⟩
  have hK : ∀ c ∈ T'.K', c ∈ U.AA := fun c hc => U.aff.2.2.1 (hU.K' ▸ hc)
  have hy' : IsGoodPoint T'.K' U.AA y := hU.K' ▸ hy
  obtain ⟨ρ, hρ1, ⟨c2, hc2, hρ2⟩, hρK⟩ := exists_ringEquiv_near_id_of_isGoodPoint T'.toUltrametricSetting hbig hUU hSmallEmbeddingExtends U.AA hK y hy'
  have hρiso : ∀ x, ‖ρ x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact norm_eq_of_norm_sub_lt (hρ1 x hx)
  have hρs : ∀ t : P, ‖ρ.symm t - t‖ ≤ ‖t‖ ∧ (t ≠ 0 → ‖ρ.symm t - t‖ < ‖t‖) := by
    intro t
    have e : ‖ρ.symm t - t‖ = ‖ρ (ρ.symm t) - ρ.symm t‖ := by
      rw [RingEquiv.apply_symm_apply, norm_sub_rev]
    have e2 : ‖ρ.symm t‖ = ‖t‖ := by
      have := hρiso (ρ.symm t); rw [RingEquiv.apply_symm_apply] at this; exact this.symm
    by_cases ht : t = 0
    · subst ht; simp
    · have hs : ρ.symm t ≠ 0 := by simpa using ht
      have := hρ1 _ hs
      rw [e, ← e2]
      exact ⟨this.le, fun _ => this⟩
  let ψ : U.AA →+* P := (ρ.symm : P →+* P).comp y
  have hψK : ∀ c (hc : c ∈ T'.K'), ψ ⟨c, hK c hc⟩ = c := fun c hc => by
    change ρ.symm (y ⟨c, hK c hc⟩) = c
    rw [hρK c hc, RingEquiv.symm_apply_apply]
  obtain ⟨c1, hc1, hnear'⟩ := hnear
  have hψη : ∃ c : ℝ, c < 1 ∧ ∀ h, ‖ψ ⟨η h, U.hL h⟩ - η h‖ ≤ c * ‖η h‖ := by
    refine ⟨max c1 c2, max_lt hc1 hc2, fun h => ?_⟩
    change ‖ρ.symm (y ⟨η h, U.hL h⟩) - η h‖ ≤ _
    have e : ‖ρ.symm (y ⟨η h, U.hL h⟩) - η h‖ = ‖y ⟨η h, U.hL h⟩ - ρ (η h)‖ := by
      rw [← hρiso, map_sub, RingEquiv.apply_symm_apply]
    rw [e]
    have h1 : ‖y ⟨η h, U.hL h⟩ - η h‖ ≤ c1 * ‖η h‖ := hnear' h
    have h2 : ‖ρ (η h) - η h‖ ≤ c2 * ‖η h‖ := hρ2 _ (T'.L_le h)
    have e3 : y ⟨η h, U.hL h⟩ - ρ (η h) = (y ⟨η h, U.hL h⟩ - η h) - (ρ (η h) - η h) := by ring
    rw [e3]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hUx : ∀ a, U.x a = F.x (Fin.cast hU.M a) := by
    intro a
    rw [U.x_eq, F.x_eq]
    exact Fintype.sum_equiv (finCongr hU.M) _ _ fun l => by rw [hU.A, hU.h]; rfl
  have hx : ∀ b, F.x b ∈ U.AA := fun b => by
    have := (U.aff.1 (Fin.cast hU.M.symm b)).1
    rwa [hUx, Fin.cast_cast, Fin.cast_eq_self] at this
  have hψx : ∀ b, ‖ψ ⟨F.x b, hx b⟩‖ ≤ 1 := fun b => by
    change ‖ρ.symm (y ⟨F.x b, hx b⟩)‖ ≤ 1
    have := hρiso (ρ.symm (y ⟨F.x b, hx b⟩))
    rw [RingEquiv.apply_symm_apply] at this
    rw [← this]
    exact (hy.1 _).trans (F.x_le b)
  have hψc : ∀ a : U.AA, ‖ψ a‖ ≤ ‖(a : P)‖ := fun a => by
    change ‖ρ.symm (y a)‖ ≤ _
    have := hρiso (ρ.symm (y a))
    rw [RingEquiv.apply_symm_apply] at this
    rw [← this]
    exact hy.1 a
  obtain ⟨Q', hQ'S, hQ'⟩ := exists_mem_norm_basis_sub_sum_lt_one T' F hBall E0 S hS U.AA hK U.hL ψ hψK hψη hx hψx hU.AA hψc
  refine ⟨w Q', ⟨Q', hQ'S, rfl⟩, fun a => ?_⟩
  set b := Fin.cast hU.M a with hb
  have hW : w Q' a = ∑ l, F.A b l * Q' (F.h l) := by
    exact Fintype.sum_equiv (finCongr hU.M) _ _ fun l => by rw [hU.A, hU.h]; rfl
  have hyx : y ⟨U.x a, (U.aff.1 a).1⟩ = y ⟨F.x b, hx b⟩ := congrArg y (Subtype.ext (hUx a))
  have hQb := hQ' b
  change ‖ψ ⟨F.x b, hx b⟩ - ∑ l, F.A b l * Q' (F.h l)‖ < 1 at hQb
  rw [hW, hyx]
  have e : y ⟨F.x b, hx b⟩ - ∑ l, F.A b l * Q' (F.h l) =
      -(ρ.symm (y ⟨F.x b, hx b⟩) - y ⟨F.x b, hx b⟩) + (ψ ⟨F.x b, hx b⟩ - ∑ l, F.A b l * Q' (F.h l)) := by
    change _ = -(ρ.symm (y ⟨F.x b, hx b⟩) - y ⟨F.x b, hx b⟩) + (ρ.symm (y ⟨F.x b, hx b⟩) - _)
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hQb)
  rw [norm_neg]
  have hyb : ‖y ⟨F.x b, hx b⟩‖ ≤ 1 := (hy.1 _).trans (F.x_le b)
  by_cases ht : y ⟨F.x b, hx b⟩ = 0
  · rw [ht, map_zero, sub_zero, norm_zero]; exact one_pos
  · exact ((hρs _).2 ht).trans_le hyb

end Desingularization.LogResolution.AnalyticFrames

end CountableResiduePoints
