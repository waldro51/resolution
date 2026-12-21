module

public import Desingularization.BoundedPowerSeries.MonomialEvaluation
public import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties
public import Desingularization.BoundedPowerSeries.IntegralSubstInverse

@[expose] public section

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
