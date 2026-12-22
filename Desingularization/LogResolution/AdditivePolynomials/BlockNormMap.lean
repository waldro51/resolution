module

public import Desingularization.BoundedPowerSeries.MonomialEvaluation
public import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties
public import Desingularization.BoundedPowerSeries.IntegralSubstInverse
public import Desingularization.LogResolution.AdditivePolynomials.FiberSupNorm
public import Desingularization.LogResolution.UniformizationStates.OrthonormalFamily
public import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

section ExtendFiberByZero

section ExtendBaseByZero

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def extendBaseByZero (_hj : j ≤ n) (a : Fin j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else 0

lemma extendBaseByZero_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) : extendBaseByZero hj a (Fin.castLE hj m) = a m := by
  simp [extendBaseByZero, Fin.castLE]

lemma extendBaseByZero_of_not_mem_range (hj : j ≤ n) (a : Fin j → P) (i : Fin n) (hi : i ∉ Set.range (Fin.castLE hj)) :
    extendBaseByZero hj a i = 0 := by
  unfold extendBaseByZero
  split_ifs with h
  · exact absurd ⟨⟨i, h⟩, by ext; simp [Fin.castLE]⟩ hi
  · rfl

lemma extendBaseByZero_comp_castLE (hj : j ≤ n) (a : Fin j → P) : extendBaseByZero hj a ∘ Fin.castLE hj = a :=
  funext fun m => extendBaseByZero_castLE hj a m

lemma evalTsum_extendBaseByZero (hj : j ≤ n) (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a) f = Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj f 0) := by
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective (Fin.castLE_injective hj) _ (extendBaseByZero_of_not_mem_range hj a), extendBaseByZero_comp_castLE]
  congr 1
  funext J
  simp [fiberCoeff]

lemma norm_extendBaseByZero_lt_one (hj : j ≤ n) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (i : Fin n) : ‖extendBaseByZero hj a i‖ < 1 := by
  unfold extendBaseByZero; split_ifs
  · exact ha _
  · simp

variable (S : TangentModelData p ι t j) (hj : j ≤ n)

lemma hasBoundedCoeffs_fiberCoeff_seriesMap (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj (S.Φ h) I) :=
  ⟨‖ι h‖, fun _ => S.vc.contr h _⟩

variable [CompleteSpace P]

lemma hasBoundedCoeffs_fiberAt {a : Fin j → P} (ha : ∀ m, ‖a m‖ ≤ 1) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj a (S.Φ h)) :=
  ⟨‖ι h‖, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm ha _ (hasBoundedCoeffs_fiberCoeff_seriesMap S hj h I)).trans
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun _ => S.vc.contr h _)⟩

lemma fiberAt_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictToFiberAt hj (0 : Fin j → P) f = restrictToFiber (j := j) f := by
  funext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (fiberCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma hasBoundedCoeffs_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P)
    (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • F s) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF s)

lemma norm_sum_evalTsum_le_supNorm_of_sameBlock {a' : Fin j → P} (hsb : SameBlock S hj 0 a') {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ (h s))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) := by
  have ha' : ∀ m, ‖a' m‖ ≤ 1 := fun m => (hsb.1.2.1 m).le
  have e1 : ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ (h s)) =
      coeff 0 (∑ s, c s • restrictToFiberAt hj a' (S.Φ (h s))) := by
    simp only [map_sum, map_smul, smul_eq_mul, evalTsum_extendBaseByZero]
    rfl
  rw [e1]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sum_smul _ _ fun s => hasBoundedCoeffs_fiberAt S hj ha' _) 0).trans (le_of_eq ?_)
  have := hsb.2 r c h
  unfold blockNorm at this
  rw [← this]
  simp only [fiberAt_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma supNorm_eq_of_coeff_eq_mapDomain {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries τ P) (G : MvPowerSeries σ P)
    (h : ∀ I, coeff I G = coeff (Finsupp.mapDomain e I) F) : Desingularization.NonarchimedeanAnalysis.supNorm G = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  have : ∀ I, ‖coeff I G‖ = (fun J => ‖coeff J F‖) ((Finsupp.domCongr e).toEquiv I) := fun I => by
    simp [h, Finsupp.equivMapDomain_eq_mapDomain]
  simp only [this]
  exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun J => ‖coeff J F‖)

lemma supNorm_sum_smul_restrictToFiber_eq_expansion (S : TangentModelData p η t j) (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : IsHullOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h)))
    {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : ∑ s, c s • Ψ (h s) = subst cv (∑ s, c s • H.ex (h s)) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcex]
  rw [← supNorm_eq_of_coeff_eq_mapDomain e _ (∑ s, c s • Ψ (h s)) (fun I => by simp [map_sum, hΨ]), e1,
    Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq hs.1 hs.2 (hasBoundedCoeffs_sum_smul _ _ fun s => Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.hasBoundedCoeffs_of_isRestricted (H.restr _))]

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end ExtendBaseByZero

section TrivialOnGradedIsometry

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma sum_eq_sum_equivFin {M X : Type*} [AddCommMonoid X] (s : Finset M) (F : M → X) :
    ∑ h ∈ s, F h = ∑ i : Fin s.card, F (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s F]
  exact Fintype.sum_equiv s.equivFin _ _ (fun x => by simp)

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_apply_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  have : g x = x + (g x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma hasBoundedCoeffs_seriesMap (S : TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨‖η h‖, S.vc.contr h⟩

noncomputable def pointMonoidHom (S : TangentModelData p η t j) (e : Fin n → P) (he : ∀ i, ‖e i‖ < 1) : S.M →* P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum e (S.Φ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he (hasBoundedCoeffs_seriesMap S x) (hasBoundedCoeffs_seriesMap S y)]

lemma pointMonoidHom_apply (S : TangentModelData p η t j) (e : Fin n → P) (he : ∀ i, ‖e i‖ < 1) (h : S.M) :
    pointMonoidHom S e he h = Desingularization.NonarchimedeanAnalysis.evalTsum e (S.Φ h) := rfl

end
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ}

lemma norm_symm_apply_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g.symm x‖ = ‖x‖ := by
  have := norm_apply_of_trivialOnGraded hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

theorem exists_trivialOnGraded_evalTsum_expansion_of_close (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (H : PolydiscHull η M B₀ m)
    {ζ' ζ'' : Fin m → P} (hζ' : ∀ l, ‖ζ' l‖ ≤ 1) (hζ'' : ∀ l, ‖ζ'' l‖ ≤ 1)
    (hclose : ∀ l, ‖ζ'' l - ζ' l‖ < 1)
    (Q'' : M →* P) (hQ'' : ∀ h, Q'' h = Desingularization.NonarchimedeanAnalysis.evalTsum ζ'' (H.ex h)) :
    ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h : M, g (η (h : K)) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ' (H.ex h)) ∧
      ∃ ζ₀ : Fin m → P, (∀ l, ‖ζ₀ l‖ < 1) ∧ ∀ h, g.symm (Q'' h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ₀ (H.ex h) := by
  classical
  let E₀ : BigIsometricExtension k P := { Q := P, big := hbig, i := AlgHom.id k P, iso := fun _ => rfl }
  obtain ⟨g, hgG, hg, hn⟩ := H.trans E₀ ζ' hζ'
  have hmap : ∀ f : MvPowerSeries (Fin m) P, map (E₀.i : P →+* E₀.Q) f = f := fun f => by
    ext I; simp [E₀]
  have hg' : ∀ h : M, g (η (h : K)) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ' (H.ex h) := fun h => by
    have := hg h; rw [hmap] at this; exact this
  have hn' : ∀ (s : Finset M) (c : M → P),
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ h ∈ s, g (c h) • H.ex h) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ h ∈ s, c h • H.ex h) := fun s c => by
    rw [sum_eq_sum_equivFin s (fun h => g (c h) • H.ex h), sum_eq_sum_equivFin s (fun h => c h • H.ex h)]
    have := hn s.card (fun i => c (s.equivFin.symm i)) (fun i => s.equivFin.symm i)
    simp only [hmap] at this
    exact this
  have hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (H.ex h) := H.restr
  let Q₀ : M →* P := (g.symm.toRingEquiv.toRingHom.toMonoidHom).comp Q''
  have hQ₀ : ∀ h, Q₀ h = g.symm (Q'' h) := fun h => rfl
  have hgs : ∀ (s : Finset M) (c : M → P),
      ∑ h ∈ s, c h * g.symm (Q'' h) = g.symm (∑ h ∈ s, g (c h) * Q'' h) := fun s c => by
    rw [map_sum]; simp only [map_mul, AlgEquiv.symm_apply_apply]
  have hbd : ∀ (s : Finset M) (c : M → P), ‖∑ h ∈ s, c h * Q₀ h‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ h ∈ s, c h • H.ex h) := by
    intro s c
    simp only [hQ₀]
    rw [hgs, norm_symm_apply_of_trivialOnGraded hgG, ← hn' s c]
    simp only [hQ'']
    rw [← Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul s _ _ hζ'' fun h _ => hr h]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hζ'' _ (Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.hasBoundedCoeffs_of_isRestricted (Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.isRestricted_sum_smul _ _ _ fun h _ => hr h))
  obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.exists_eq_evalTsum_of_norm_sum_le_supNorm H.ex hr H.coord Q₀ hbd
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (a := fun l => ζ'' l - ζ' l) hclose
  refine ⟨g, hgG, hg', ζ₀, fun l => ?_, fun h => by rw [← hQ₀, hζ₀]⟩
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (H.coord l)
  rw [Finsupp.sum] at hc
  have hF : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ h ∈ c.support, g (c h) • H.ex h) := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.isRestricted_sum_smul _ _ _ fun h _ => hr h
  have e1 : ζ₀ l = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum ζ'' (∑ h ∈ c.support, g (c h) • H.ex h)) := by
    have : ζ₀ l = Desingularization.NonarchimedeanAnalysis.evalTsum ζ₀ (X l) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X _ _).symm
    rw [this, ← hc, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ₀1 fun h _ => hr h]
    simp only [← hζ₀, hQ₀]
    rw [hgs]
    simp only [hQ'']
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ'' fun h _ => hr h]
  have e0 : ∑ h ∈ c.support, c h * η h = 0 := by
    have := congrArg constantCoeff hc
    rw [map_sum, constantCoeff_X] at this
    simpa [H.const] using this
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum ζ' (∑ h ∈ c.support, g (c h) • H.ex h) = 0 := by
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ' fun h _ => hr h]
    rw [Finset.sum_congr rfl (fun h _ => by rw [← hg', ← map_mul]), ← map_sum, e0, map_zero]
  have hs1 : Desingularization.NonarchimedeanAnalysis.supNorm (∑ h ∈ c.support, g (c h) • H.ex h) = 1 := by
    rw [hn', hc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]
  rw [e1, norm_symm_apply_of_trivialOnGraded hgG, ← sub_zero (Desingularization.NonarchimedeanAnalysis.evalTsum ζ'' _), ← e2]
  calc _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ h ∈ c.support, g (c h) • H.ex h) * δ :=
        Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.norm_evalTsum_sub_evalTsum_le hζ'' hζ' hδ0 hδ hF
    _ = δ := by rw [hs1, one_mul]
    _ < 1 := hδ1

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end TrivialOnGradedIsometry

section ExtendFiberByZero

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def extendFiberByZero (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) : Fin n → P := fun i => if h : j ≤ (i : ℕ) then v ⟨i, h⟩ else 0

lemma extendFiberByZero_castLE (hj : j ≤ n) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Fin j) : extendFiberByZero v (Fin.castLE hj m) = 0 := by
  simp only [extendFiberByZero, Fin.castLE, Fin.val_mk]
  rw [dif_neg (not_le.2 m.2)]

lemma evalTsum_extendFiberByZero (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : Desingularization.NonarchimedeanAnalysis.evalTsum (extendFiberByZero v) f = Desingularization.NonarchimedeanAnalysis.evalTsum v (restrictToFiber (j := j) f) := by
  have h1 : extendFiberByZero v ∘ Subtype.val = v := funext fun i => by simp [extendFiberByZero, i.2]
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective Subtype.val_injective _ (fun i hi => ?_) f, h1]
  · rfl
  · unfold extendFiberByZero; rw [dif_neg]; intro h; exact hi ⟨⟨i, h⟩, rfl⟩

lemma norm_extendFiberByZero_lt_one {v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P} (hv : ∀ i, ‖v i‖ < 1) (i : Fin n) : ‖extendFiberByZero v i‖ < 1 := by
  unfold extendFiberByZero; split_ifs
  · exact hv _
  · simp

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma exists_evalTsum_expansion_eq_extendFiberByZero (S : TangentModelData p η t j) (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : IsHullOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h)))
    {ζ₀ : Fin (n - j) → P} (hζ₀ : ∀ l, ‖ζ₀ l‖ < 1) :
    ∃ v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ i, ‖v i‖ < 1) ∧ ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum ζ₀ (H.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendFiberByZero v) (S.Φ h) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  obtain ⟨G, hG, h1, -⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_integral_subst_inverse_of_norm_det_eq_one cv hs.1 hs.2
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hζ₀
  have hGA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ G := fun m => ⟨hG.1 m, by rw [hG.2 m, norm_zero]; exact hρ0⟩
  have hcvA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ cv := fun m => ⟨(hcA.1 m).1, by rw [hc0 m, norm_zero]; exact hρ0⟩
  set w : Fin (n - j) → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum ζ₀ (G l) with hw
  have hwρ : ∀ l, ‖w l‖ ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hGA hρ0 hρ1.le hρ
  have hcw : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum w (cv l) = ζ₀ l := fun l => by
    have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hGA hρ0 hρ1 hρ (hcA.1 l).1.hasBoundedCoeffs
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG.2] at e1
    have : subst G (cv l) = X l := by
      have := h1 (X l)
      rwa [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hc0)] at this
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at e1
    exact e1.symm
  refine ⟨w ∘ e.symm, fun i => (hwρ _).trans_lt hρ1, fun h => ?_⟩
  rw [evalTsum_extendFiberByZero]
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective e.injective (w ∘ e.symm) (fun i hi => absurd ⟨e.symm i, by simp⟩ hi)]
  have hser : (show MvPowerSeries (Fin (n - j)) P from
      fun J => coeff (Finsupp.mapDomain e J) (restrictToFiber (j := j) (S.Φ h))) = Ψ h := by
    ext I; exact (hΨ h I).symm
  rw [hser, Function.comp_assoc, e.symm_comp_self, Function.comp_id, ← hcex h,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hcvA hρ0 hρ1 hwρ (Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.hasBoundedCoeffs_of_isRestricted (H.restr h))]
  congr 1
  funext l
  exact (hcw l).symm

theorem eq_of_expansion_points_close (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p η t j) (hj : j ≤ n) (hP : IsometriesPermuteFibers S hj)
    (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : IsHullOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h)))
    {a' a'' : Fin j → P} (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') (ha'' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a'') {ζ' ζ'' : Fin (n - j) → P}
    (hζ' : ∀ l, ‖ζ' l‖ ≤ 1) (hζ'' : ∀ l, ‖ζ'' l‖ ≤ 1)
    (hQ' : ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ' (H.ex h))
    (hQ'' : ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a'') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ'' (H.ex h))
    (hclose : ∀ l, ‖ζ'' l - ζ' l‖ < 1) : a' = a'' := by
  let Q'' := pointMonoidHom S (extendBaseByZero hj a'') (norm_extendBaseByZero_lt_one hj ha'')
  obtain ⟨g, hgG, hg, ζ₀, hζ₀, hg0⟩ :=
    exists_trivialOnGraded_evalTsum_expansion_of_close hbig H hζ' hζ'' hclose Q'' (fun h => by rw [pointMonoidHom_apply, hQ''])
  obtain ⟨v, hv, hvΦ⟩ := exists_evalTsum_expansion_eq_extendFiberByZero S H e Ψ hO hΨ hζ₀
  have hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ h) := fun h => by rw [hg, hQ']
  obtain ⟨-, hiff⟩ := hP.1 g (extendBaseByZero hj a') (norm_apply_of_trivialOnGraded hgG) (norm_extendBaseByZero_lt_one hj ha') hga
  have hb : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ h) := fun h => by
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, S.vc.const h]; exact hga h
  have hc : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum (extendFiberByZero v) (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a'') (S.Φ h) := fun h => by
    rw [← hvΦ, ← hg0, AlgEquiv.apply_symm_apply, pointMonoidHom_apply]
  have := (hiff 0 (extendBaseByZero hj a') (extendFiberByZero v) (extendBaseByZero hj a'') (fun _ => by simp)
    (norm_extendBaseByZero_lt_one hj ha') (norm_extendFiberByZero_lt_one hv) (norm_extendBaseByZero_lt_one hj ha'') hb hc).1.1
    (fun m => by rw [extendFiberByZero_castLE hj]; rfl)
  funext m
  have := this m
  rwa [extendBaseByZero_castLE, extendBaseByZero_castLE] at this

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end ExtendFiberByZero

end ExtendFiberByZero

section ClosedSubfieldEvaluation

section OrthonormalCombinationBasis

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

lemma sum_smul_expansion_eq_zero_of_sum_mul_eq_zero (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {d : ℕ} (h' : Fin d → Y.S.M) (A : Fin d → Y.Kj) (h0 : ∑ l, (A l : P) * η (h' l) = 0) :
    ∑ l, (A l : P) • Y.Hj.ex (h' l) = 0 := by
  have hfib : ∑ l, (A l : P) • restrictToFiber (j := j) (Y.S.Φ (h' l)) = 0 := by
    ext I
    have := RootComponentDecomposition.norm_coeff_sum_smul_restrictToFiber_le Y hT1 hT2 hT3 h' A I
    rw [h0, norm_zero] at this
    rw [norm_le_zero_iff.1 this, map_zero]
  obtain ⟨e, Ψ, ⟨c, hcA, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  obtain ⟨G, hG, h1, -⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_integral_subst_inverse_of_norm_det_eq_one c hs.1 hs.2
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : subst c (∑ l, (A l : P) • Y.Hj.ex (h' l)) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcΨ]
    ext I
    have := congrArg (coeff (Finsupp.mapDomain e I)) hfib
    simp only [map_sum, MvPowerSeries.coeff_smul, map_zero] at this ⊢
    simp only [hΨ]
    exact this
  have := h1 (∑ l, (A l : P) • Y.Hj.ex (h' l))
  rw [e1, ← MvPowerSeries.coe_substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hG.2),
    map_zero] at this
  exact this.symm

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_orthonormal_combination_basis (K₀ : Subfield Ω) (hK : Desingularization.AbsorbingWords.SphericallyComplete K₀)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) {ι : Type*} (T : Finset ι) (f : ι → Ω) :
    ∃ (d : ℕ) (h' : Fin d → ι) (A : Matrix (Fin d) (Fin d) K₀),
      (∀ b, ‖∑ l, (A b l : Ω) * f (h' l)‖ = 1) ∧
      ClosureOfAdjoinRange.IsOrthonormalFamily K₀ (fun b => ∑ l, (A b l : Ω) * f (h' l)) ∧
      ∀ h ∈ T, ∃ β : Fin d → K₀, f h = ∑ b, (β b : Ω) * ∑ l, (A b l : Ω) * f (h' l) := by
  classical
  set s : Set Ω := f '' (T : Set ι) with hs
  obtain ⟨B, hBs, hspan, hli⟩ := exists_linearIndependent K₀ s
  have hBfin : B.Finite := (T.finite_toSet.image f).subset hBs
  set d := hBfin.toFinset.card
  let enum : Fin d ≃ hBfin.toFinset := hBfin.toFinset.equivFin.symm
  have hmem : ∀ i : Fin d, ((enum i : Ω)) ∈ s := fun i => hBs ((hBfin.mem_toFinset).1 (enum i).2)
  choose h' hh'T hh' using fun i => (hmem i)
  set w : Fin d → Ω := fun i => f (h' i) with hw
  have hwe : ∀ i, w i = (enum i : Ω) := fun i => hh' i
  have hwli : LinearIndependent K₀ w := by
    have : w = (Subtype.val : B → Ω) ∘ fun i => ⟨(enum i : Ω), (hBfin.mem_toFinset).1 (enum i).2⟩ := by
      funext i; exact hwe i
    rw [this]
    refine hli.comp _ fun i i' hii => ?_
    apply enum.injective
    have h2 : ((enum i : Ω)) = (enum i' : Ω) := congrArg (fun z : B => (z : Ω)) hii
    exact Subtype.ext h2
  obtain ⟨y, hy1, hyo, hys⟩ := ClosureOfAdjoinRange.exists_isOrthonormalFamily_norm_eq_one_mem_span hK honto d w hwli
  have hA : ∀ b, ∃ c : Fin d → K₀, ∑ l, c l • w l = y b := fun b =>
    (Submodule.mem_span_range_iff_exists_fun K₀).1 (hys b)
  choose A hA using hA
  have hAy : ∀ b, ∑ l, (A b l : Ω) * f (h' l) = y b := fun b => by
    rw [← hA b]; rfl
  have hyli : LinearIndependent K₀ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hyo g i
    have e : ∑ j, (g j : Ω) * y j = 0 := by rw [← hg]; rfl
    rw [e, norm_zero] at this
    exact_mod_cast norm_le_zero_iff.1 this
  have hspan_eq : Submodule.span K₀ (Set.range y) = Submodule.span K₀ (Set.range w) := by
    have : FiniteDimensional K₀ (Submodule.span K₀ (Set.range w)) :=
      FiniteDimensional.span_of_finite K₀ (Set.finite_range w)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hys b
    · rw [finrank_span_eq_card hyli, finrank_span_eq_card hwli]
  refine ⟨d, h', A, fun b => by rw [hAy, hy1], fun c i => by simp only [hAy]; exact hyo c i,
    fun h hh => ?_⟩
  have h1 : f h ∈ Submodule.span K₀ (Set.range w) := by
    have : f h ∈ Submodule.span K₀ s := Submodule.subset_span ⟨h, hh, rfl⟩
    rw [← hspan] at this
    refine Submodule.span_mono ?_ this
    intro x hx
    obtain ⟨i, hi⟩ := enum.surjective ⟨x, (hBfin.mem_toFinset).2 hx⟩
    exact ⟨i, by rw [hwe, hi]⟩
  rw [← hspan_eq] at h1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K₀).1 h1
  refine ⟨β, ?_⟩
  rw [← hβ]
  simp only [hAy]
  rfl

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end OrthonormalCombinationBasis

section FrameOfNormSurjective

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hT1 hT2 hT3

lemma expansion_eq_sum_smul_of_eq_sum_mul {d : ℕ} (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj) (h : Y.S.M)
    (β : Fin d → Y.Kj) (hβ : η h = ∑ b, (β b : P) * ∑ l, (A b l : P) * η (h' l)) :
    Y.Hj.ex h = ∑ b, (β b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
  set co : Fin d → Y.Kj := fun l => -(∑ b, β b * A b l) with hco
  have hrel := sum_smul_expansion_eq_zero_of_sum_mul_eq_zero Y hT1 hT2 hT3 (Fin.cons h h' : Fin (d + 1) → Y.S.M)
    (Fin.cons 1 co : Fin (d + 1) → Y.Kj) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hco]
      push_cast
      rw [hβ]
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, one_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
      ring)
  rw [Fin.sum_univ_succ] at hrel
  simp only [Fin.cons_zero, Fin.cons_succ, hco] at hrel
  push_cast at hrel
  rw [one_smul, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hrel
  rw [hrel]
  simp only [neg_smul, neg_neg, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem exists_frame_of_coeffField_norm_surjective (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r) :
    ∃ (d : ℕ) (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj)
      (γ : Fin (n - j) → Fin d → P), (∀ m b, ‖γ m b‖ ≤ 1) ∧
      (∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l)) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, (A b l : P) • Y.Hj.ex (h' l)) ≤ 1) := by
  classical
  have hc : ∀ m, ∃ c : Y.S.M →₀ P, (c.sum fun i a => a • Y.Hj.ex i) = X m := fun m =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (Y.Hj.coord m)
  choose c hc using hc
  set T : Finset Y.S.M := Finset.univ.biUnion fun m => (c m).support with hT
  obtain ⟨d, h', A, hn1, hONF, hβ⟩ :=
    exists_orthonormal_combination_basis Y.Kj Y.Kj_sph honto T (fun h : Y.S.M => η h)
  choose! β hβ using hβ
  have hex : ∀ h ∈ T, Y.Hj.ex h = ∑ b, (β h b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) :=
    fun h hh => expansion_eq_sum_smul_of_eq_sum_mul Y hT1 hT2 hT3 h' A h (β h) (hβ h hh)
  set γ : Fin (n - j) → Fin d → P := fun m b => ∑ h ∈ (c m).support, c m h * (β h b : P) with hγ
  have hX : ∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
    intro m
    rw [← hc m, Finsupp.sum]
    rw [Finset.sum_congr rfl fun h hh => by
      rw [hex h (Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, hh⟩)]]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc]
  refine ⟨d, h', A, γ, ?_, hX, ?_⟩
  rotate_left
  · intro b
    obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
    rw [← supNorm_sum_smul_restrictToFiber_eq_expansion Y.S Y.Hj e Ψ hO hΨ]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => ?_
    exact (RootComponentDecomposition.norm_coeff_sum_smul_restrictToFiber_le Y hT1 hT2 hT3 h' (A b) I).trans (hn1 b).le
  · intro m b
    have horth : ∀ (yy : Fin d → Y.Kj) a,
        ‖yy a‖ ≤ ‖∑ b, (yy b : P) * ∑ l, (A b l : P) * η (h' l)‖ := fun yy a => hONF yy a
    have := Y.hull_matrix_compatible d h' A horth (γ m) b
    rwa [← hX m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end FrameOfNormSurjective

section SameBlockPoint

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

theorem exists_point_evalTsum_expansion_of_sameBlock (S : TangentModelData p η t j) (hj : j ≤ n) (H : PolydiscHull η S.M B₀ (n - j))
    (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : IsHullOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h)))
    {a' : Fin j → P} (hsb : SameBlock S hj 0 a') :
    ∃ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (H.ex h) := by
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  obtain ⟨ζ, hζ1, hζ⟩ := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.exists_eq_evalTsum_of_norm_sum_le_supNorm H.ex H.restr H.coord (pointMonoidHom S (extendBaseByZero hj a') (norm_extendBaseByZero_lt_one hj ha'))
    (fun s c => by
      rw [sum_eq_sum_equivFin s (fun h => c h * _), sum_eq_sum_equivFin s (fun h => c h • H.ex h)]
      simp only [pointMonoidHom_apply]
      refine (norm_sum_evalTsum_le_supNorm_of_sameBlock S hj hsb _ _).trans (le_of_eq ?_)
      exact supNorm_sum_smul_restrictToFiber_eq_expansion S H e Ψ hO hΨ _ _)
  exact ⟨ζ, hζ1, fun h => hζ h⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

theorem sameBlock_partner_eq_of_frame_values_close (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hP : IsometriesPermuteFibers Y.S hj) {d : ℕ} (h' : Fin d → Y.S.M)
    (A : Matrix (Fin d) (Fin d) Y.Kj) (γ : Fin (n - j) → Fin d → P) (hγ1 : ∀ m b, ‖γ m b‖ ≤ 1)
    (hX : ∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l))
    {a' a'' : Fin j → P} (h1 : SameBlock Y.S hj 0 a') (h2 : SameBlock Y.S hj 0 a'')
    (hz : ∀ b, ‖∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a'') (Y.S.Φ (h' l)) -
      ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (Y.S.Φ (h' l))‖ < 1) : a' = a'' := by
  obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
  obtain ⟨ζ', hζ'1, hζ'⟩ := exists_point_evalTsum_expansion_of_sameBlock Y.S hj Y.Hj e Ψ hO hΨ h1
  obtain ⟨ζ'', hζ''1, hζ''⟩ := exists_point_evalTsum_expansion_of_sameBlock Y.S hj Y.Hj e Ψ hO hΨ h2
  refine eq_of_expansion_points_close hbig Y.S hj hP Y.Hj e Ψ hO hΨ h1.1.2.1 h2.1.2.1 hζ'1 hζ''1 hζ' hζ'' ?_
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (Y.Hj.ex h) := Y.Hj.restr
  have hYr : ∀ b, Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ l, (A b l : P) • Y.Hj.ex (h' l)) := fun b =>
    Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.isRestricted_sum_smul _ _ _ fun l _ => hr _
  have hev : ∀ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum ζ (X m) =
      ∑ b, γ m b * ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum ζ (Y.Hj.ex (h' l)) := fun ζ hζ m => by
    rw [hX m, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ fun b _ => hYr b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ fun l _ => hr _]
  intro l
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ζ'' l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ζ' l, hev ζ'' hζ''1, hev ζ' hζ'1, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun b _ => ?_) hρ1
  rw [← mul_sub, norm_mul]
  simp only [← hζ', ← hζ'']
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ1 l b)).trans (hρ b)

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SameBlockPoint

section SeriesMapCoefficients

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

lemma hasBoundedCoeffs_hasseDeriv {σ : Type} [Fintype σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    (I : σ →₀ ℕ) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I F) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun J => ?_⟩
  show ‖(∏ s, ((J s + I s).choose (I s) : Q)) * coeff (J + I) F‖ ≤ C
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC _)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun s _ => IsUltrametricDist.norm_natCast_le_one Q _

theorem coeff_seriesMap_mem_completedField (h : Y.S.M) (I : Fin n →₀ ℕ) : coeff I (Y.S.Φ h) ∈ Y.KKj := by
  have hm : (h : K) ∈ Y.S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  set h₀ : Y.S₀.M := ⟨h, hm⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (Y.S₀.Φ h₀)) := hasBoundedCoeffs_hasseDeriv I ⟨_, Y.S₀.vc.contr h₀⟩
  set f : Y.O := ⟨hasseDeriv I (Y.S₀.Φ h₀), (Y.O_eq _).2 hb⟩
  rw [Y.Φ_eq h₀ h I f rfl rfl]
  exact Y.O_le f

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SeriesMapCoefficients

section SpectralNormIntermediateField

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P]

noncomputable abbrev normedAlgebraIntermediateField (F : IntermediateField E P) : NormedAlgebra E F :=
  { (inferInstance : Algebra E F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : P)‖ ≤ ‖c‖ * ‖(x : P)‖
      rw [IntermediateField.coe_smul, norm_smul] }

lemma norm_eq_spectralValue_minpoly {x : P} (hx : IsIntegral E x) :
    ‖x‖ = spectralValue (minpoly E x) := by
  let _ := normedAlgebraIntermediateField (IntermediateField.adjoin E {x})
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx
  have h := NormedAlgebra.norm_eq_spectralNorm E (IntermediateField.AdjoinSimple.gen E x)
  have e : minpoly E (IntermediateField.AdjoinSimple.gen E x) = minpoly E x := by
    rw [← minpoly.algHom_eq (IntermediateField.adjoin E {x}).val Subtype.val_injective]; rfl
  rw [spectralNorm, e] at h
  exact h

theorem norm_algEquiv_apply_of_isIntegral (g : P ≃ₐ[E] P) {x : P} (hx : IsIntegral E x) : ‖g x‖ = ‖x‖ := by
  rw [norm_eq_spectralValue_minpoly hx, norm_eq_spectralValue_minpoly (hx.map g), minpoly.algEquiv_eq]

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SpectralNormIntermediateField

section ClosedSubfieldEvaluation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E]
  [NormedField P] [NormedAlgebra E P]

lemma isClosed_of_finiteDimensional (L : IntermediateField E P) [FiniteDimensional E L] : IsClosed (L : Set P) :=
  Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule L.toSubalgebra)

end

section
variable {P : Type u} [NormedField P] {σ : Type}

lemma monomialEval_mem {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) {b : σ → P}
    (hb : ∀ i, b i ∈ L) (I : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I ∈ L := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact prod_mem fun i _ => pow_mem (hb i) _

lemma evalTsum_mem_of_isClosed {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) (hL : IsClosed (L : Set P))
    {b : σ → P} (hb : ∀ i, b i ∈ L) {F : MvPowerSeries σ P} (hF : ∀ I, coeff I F ∈ L) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b F ∈ L := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  by_cases hs : Summable fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I
  · refine hL.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun I _ => mul_mem (hF I) (monomialEval_mem L hb I)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem L

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end ClosedSubfieldEvaluation

end ClosedSubfieldEvaluation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : TangentModelData p η t j) (hj : j ≤ n) (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
  (hfix : ∀ h I, g (coeff I (S.Φ h)) = coeff I (S.Φ h))
include hg hfix

lemma map_fiberCoeff_seriesMap (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    map (g : P →+* P) (fiberCoeff hj (S.Φ h) I) = fiberCoeff hj (S.Φ h) I := by
  ext J
  rw [coeff_map]
  exact hfix h _

lemma fiberAt_map_eq_map_fiberAt {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (h : S.M) :
    restrictToFiberAt hj (fun i => g (a₀ i)) (S.Φ h) = map (g : P →+* P) (restrictToFiberAt hj a₀ (S.Φ h)) := by
  ext I
  rw [coeff_map]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (fiberCoeff hj (S.Φ h) I) = g (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (fiberCoeff hj (S.Φ h) I))
  have key := PointwiseOrthonormalFrame.evalTsum_map (g : P →+* P) hg ha (hasBoundedCoeffs_fiberCoeff_seriesMap S hj h I)
  rw [map_fiberCoeff_seriesMap S hj g hg hfix] at key
  exact key

lemma blockNorm_map_eq {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockNorm S hj (fun i => g (a₀ i)) (fun s => g (c s)) h = blockNorm S hj a₀ c h := by
  unfold blockNorm
  simp only [fiberAt_map_eq_map_fiberAt S hj g hg hfix ha]
  have hsum : ∑ s, g (c s) • map (g : P →+* P) (restrictToFiberAt hj a₀ (S.Φ (h s))) =
      map (g : P →+* P) (∑ s, c s • restrictToFiberAt hj a₀ (S.Φ (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I
    simp [coeff_map, map_mul]
  rw [hsum, PointwiseOrthonormalFrame.supNorm_map (g : P →+* P) hg]

theorem sameBlock_zero_map {a' : Fin j → P} (hsb : SameBlock S hj 0 a') :
    SameBlock S hj 0 fun i => g (a' i) := by
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (a' i) := fun m => by rw [hg]; exact ha' m
  have hβ : ∀ m, map (g : P →+* P) (baseMap S hj m) = baseMap S hj m := fun m =>
    map_fiberCoeff_seriesMap S hj g hg hfix _ 0
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := fun m => hasBoundedCoeffs_fiberCoeff_seriesMap S hj _ 0
  refine ⟨⟨h0, hga, fun m => ?_⟩, fun r c h => ?_⟩
  · have e1 := PointwiseOrthonormalFrame.evalTsum_map (g : P →+* P) hg ha' (hβb m)
    have e0 := PointwiseOrthonormalFrame.evalTsum_map (g : P →+* P) hg h0 (hβb m)
    rw [hβ] at e1 e0
    simp only [Pi.zero_apply, map_zero] at e0
    calc Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m)) := e0
      _ = g (Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S hj m)) := by rw [hsb.1.2.2 m]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a' i)) (baseMap S hj m) := e1.symm
  · have e1 := blockNorm_map_eq S hj g hg hfix ha' (fun s => g.symm (c s)) h
    have e0 := blockNorm_map_eq S hj g hg hfix h0 (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at e1 e0
    rw [e1, ← hsb.2 r _ h]
    exact e0

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
