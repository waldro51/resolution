import Desingularization.LogResolution.AdditivePolynomials.CoefficientFieldTaylor

section BoundedSeriesSubring

open MvPowerSeries Topology
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j)

noncomputable abbrev bddSeriesSubring : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesClosure (substBaseSeries T) (taylorBddOfEmbedding T)

noncomputable def generatedClosedSubring : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_generatedClosedSubring : (generatedClosedSubring T : Set P) = T.adjoinRangeClosure := rfl

lemma mem_ambientField_of_mem_generatedClosedSubring {y : P} (hy : y ∈ generatedClosedSubring T) : y ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring :=
    Subring.closure_le.2 (by
      rintro y (hy | ⟨g, rfl⟩)
      · exact T.le₂ hy
      · exact T.L_le g)
  exact Subring.topologicalClosure_minimal _ h1 T.closed hy

noncomputable def substBaseSeriesToSubring : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* bddSeriesSubring T :=
  RingHom.codRestrict (substBaseSeries T) (bddSeriesSubring T) fun c => Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring_le_imagesClosure _ _ (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_left _ _ c)

lemma coe_substBaseSeriesToSubring (c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : (substBaseSeriesToSubring T c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) = substBaseSeries T c := rfl

section
variable (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)
include hTay

lemma taylorBdd_mem_imagesSubring_of_mem_closure {y : P} (hy : y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) :
    ∃ hK : y ∈ T.KK, taylorBdd T ⟨y, hK⟩ ∈ Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBaseSeries T) (taylorBddOfEmbedding T) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, rfl⟩
    · refine ⟨T.le₂ hx, ?_⟩
      have : taylorBdd T ⟨x, T.le₂ hx⟩ = substBaseSeries T (coeffFieldTaylorBdd T hTay ⟨x, hx⟩) := Subtype.ext (by
        rw [coe_taylorBdd, coe_substBaseSeries, coe_coeffFieldTaylorBdd]; exact taylor_eq_subst_coeffFieldTaylorAmbient T hTay ⟨x, hx⟩)
      rw [this]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_left _ _ _
    · exact ⟨T.L_le g, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_right _ _ g⟩
  | zero =>
    refine ⟨T.KK.zero_mem, ?_⟩
    have : (⟨0, T.KK.zero_mem⟩ : T.KK) = 0 := rfl
    rw [this, map_zero]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).zero_mem
  | one =>
    refine ⟨T.KK.one_mem, ?_⟩
    have : (⟨1, T.KK.one_mem⟩ : T.KK) = 1 := rfl
    rw [this, map_one]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).one_mem
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨T.KK.add_mem hx1 hy1, ?_⟩
    have : (⟨x + y, T.KK.add_mem hx1 hy1⟩ : T.KK) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    rw [this, map_add]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).add_mem hx2 hy2
  | neg x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨T.KK.neg_mem hx1, ?_⟩
    have : (⟨-x, T.KK.neg_mem hx1⟩ : T.KK) = -⟨x, hx1⟩ := rfl
    rw [this, map_neg]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).neg_mem hx2
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨T.KK.mul_mem hx1 hy1, ?_⟩
    have : (⟨x * y, T.KK.mul_mem hx1 hy1⟩ : T.KK) = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
    rw [this, map_mul]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).mul_mem hx2 hy2

lemma taylorBdd_mem_bddSeriesSubring {y : P} (hy : y ∈ generatedClosedSubring T) : taylorBdd T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T hy⟩ ∈ bddSeriesSubring T := by
  show _ ∈ closure (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBaseSeries T) (taylorBddOfEmbedding T) : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hy' : y ∈ closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P) := hy
  obtain ⟨y', hy'1, hd⟩ := Metric.mem_closure_iff.1 hy' ε hε
  obtain ⟨hK, hR⟩ := taylorBdd_mem_imagesSubring_of_mem_closure T hTay hy'1
  refine ⟨_, hR, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc _ ≤ ‖((⟨y, mem_ambientField_of_mem_generatedClosedSubring T hy⟩ - ⟨y', hK⟩ : T.KK) : P)‖ := norm_taylorBdd_le _ _
    _ = dist y y' := (dist_eq_norm _ _).symm
    _ < ε := hd

noncomputable def taylorToSubring : generatedClosedSubring T →+* bddSeriesSubring T where
  toFun y := ⟨taylorBdd T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩, taylorBdd_mem_bddSeriesSubring T hTay y.2⟩
  map_one' := Subtype.ext (map_one (taylorBdd T))
  map_mul' x y := Subtype.ext (map_mul (taylorBdd T) ⟨x, mem_ambientField_of_mem_generatedClosedSubring T x.2⟩ ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩)
  map_zero' := Subtype.ext (map_zero (taylorBdd T))
  map_add' x y := Subtype.ext (map_add (taylorBdd T) ⟨x, mem_ambientField_of_mem_generatedClosedSubring T x.2⟩ ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩)

lemma coe_taylorToSubring (y : generatedClosedSubring T) : (taylorToSubring T hTay y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) = taylorBdd T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩ := rfl

end

def bigIsometricExtensionSelf (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P where
  Q := P
  big := hBig
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma subst_map_subst_baseSeries {τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P}
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (g : P →+* P) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hst : ∀ i, subst τ (map g (T.st i)) = subst T.st (σ i)) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (map g (subst T.st c)) = subst T.st (subst σ (map g c)) := by
  have hs := hasSubst_baseSeries T
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hsσ : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hsg : HasSubst (fun i => map g (T.st i)) := hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, constantCoeff_baseSeries, map_zero]
  rw [map_subst hs, subst_comp_subst_apply hsg hsτ, subst_comp_subst_apply hsσ hs]
  simp only [hst]

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

end BoundedSeriesSubring

section BoundedSeriesRestriction

open MvPowerSeries Topology
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

noncomputable def bddRestrict {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}
    (F0 : MvPowerSeries σ P →+* MvPowerSeries σ P) (h : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F0 f)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ P where
  toFun f := ⟨F0 f, h f f.2⟩
  map_one' := Subtype.ext (map_one F0)
  map_mul' a b := Subtype.ext (map_mul F0 (a : MvPowerSeries σ P) b)
  map_zero' := Subtype.ext (map_zero F0)
  map_add' a b := Subtype.ext (map_add F0 (a : MvPowerSeries σ P) b)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j)

theorem exists_ringEquiv_bddSeriesSubring_eq_subst_map [CompleteSpace P] (g : P ≃ₐ[k] P) (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0)
    (hdet : ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (htay : ∀ h, subst τ (map (g : P →+* P) (T.taylor ⟨η h, T.L_le h⟩)) = T.taylor ⟨η h, T.L_le h⟩)
    (hst : ∀ i, subst τ (map (g : P →+* P) (T.st i)) = subst T.st (σ i)) :
    ∃ H : bddSeriesSubring T ≃+* bddSeriesSubring T, (∀ f, ‖H f‖ = ‖f‖) ∧
      ∀ f, ((H f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P) =
        subst τ (map (g : P →+* P) ((f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P)) := by
  have hτI : Desingularization.PolydiscAutomorphisms.SubstitutionInverse.IsIntegralZeroConst τ := ⟨fun i I => (hτ i).1 I, fun i => (hτ i).2⟩
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτI.2
  have hσI := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hσ hσ0
  have hg' : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ := hg
  let F0 : MvPowerSeries (Fin n ⊕ Fin n') P →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (MvPowerSeries.substAlgHom hsτ).toRingHom.comp (MvPowerSeries.map (g : P →+* P))
  have hF0 : ∀ f, F0 f = subst τ (map (g : P →+* P) f) := fun f => MvPowerSeries.substAlgHom_apply hsτ _
  let Hb := bddRestrict F0 fun f hf => by rw [hF0]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst hτI (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hg' hf)
  have hHb : ∀ f, (Hb f : MvPowerSeries (Fin n ⊕ Fin n') P) =
      subst τ (map (g : P →+* P) (f : MvPowerSeries _ P)) := fun f => hF0 _
  have hiso : ∀ f, ‖Hb f‖ = ‖f‖ := fun f => by
    rw [Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_boundedSeries_eq_supNorm, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_boundedSeries_eq_supNorm, hHb, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq hτI hdet (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hg' f.2), Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_map _ hg']
  have key := subst_map_subst_baseSeries T hτI.2 (g : P →+* P) hσ0 hst
  have hgs : ∀ x, ‖(g.symm : P →+* P) x‖ = ‖x‖ := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  obtain ⟨H, hH⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_ringEquiv_imagesClosure_of_isometry (substBaseSeries T) (taylorBddOfEmbedding T) Hb hiso
    (fun h => Subtype.ext (by rw [hHb, taylorBddOfEmbedding_apply, coe_taylorBdd]; exact htay h))
    (fun c => ⟨⟨subst σ (map (g : P →+* P) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst hσI.1 (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hg' c.2)⟩,
      Subtype.ext (by rw [hHb, coe_substBaseSeries, coe_substBaseSeries, key])⟩)
    (fun c' => by
      obtain ⟨c0, hc0, hc0'⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_hasBoundedCoeffs_subst_eq hσI.1 hσI.2 c'.2
      refine ⟨⟨map (g.symm : P →+* P) c0, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hgs hc0⟩, Subtype.ext ?_⟩
      rw [hHb, coe_substBaseSeries, coe_substBaseSeries, key]
      have hmm : map (g : P →+* P) (map (g.symm : P →+* P) c0) = c0 := by
        ext I; rw [coeff_map, coeff_map]; exact AlgEquiv.apply_symm_apply g _
      show subst T.st (subst σ (map (g : P →+* P) (map (g.symm : P →+* P) c0))) = _
      rw [hmm, hc0'])
  exact ⟨H, fun f => by show ‖(H f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P)‖ = ‖(f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P)‖; rw [hH]; exact hiso f,
    fun f => by rw [hH, hHb]⟩

section
variable (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)

theorem norm_sum_mul_taylorToSubring_le_iff_supNorm_le (hO : T.OrthonormalOverUnitBall) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (s : ℕ) (m : Fin s → generatedClosedSubring T)
    (hm1 : ∀ i, ‖(m i : P)‖ ≤ 1)
    (horth : ∀ c : Fin s → P, (∀ i, c i ∈ T.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * m i‖)
    (c : Fin s → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖∑ i, substBaseSeriesToSubring T (c i) * taylorToSubring T hTay (m i)‖ ≤ ρ ↔ ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ρ := by
  let eR : bddSeriesSubring T →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P).val.toRingHom.comp (bddSeriesSubring T).subtype
  have hnorm : ∀ f : bddSeriesSubring T, ‖f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (eR f) := fun f => rfl
  have hsum : eR (∑ i, substBaseSeriesToSubring T (c i) * taylorToSubring T hTay (m i)) =
      ∑ i, subst T.st (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * T.taylor ⟨m i, mem_ambientField_of_mem_generatedClosedSubring T (m i).2⟩ := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; show ((substBaseSeries T (c i) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P) * _ = _; rw [coe_substBaseSeries]; rfl
  constructor
  · intro h i
    have := hO s (fun i => ⟨m i, mem_ambientField_of_mem_generatedClosedSubring T (m i).2⟩) (fun i => ⟨(m i).2, hm1 i⟩) horth (bigIsometricExtensionSelf hBig)
      (fun i => (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun i => (c i).2) i
    rw [hnorm, hsum] at h
    refine this.trans (le_of_eq_of_le ?_ h)
    congr 1
  · intro h
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun i _ => ?_
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖substBaseSeriesToSubring T (c i)‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      show Desingularization.NonarchimedeanAnalysis.supNorm (((substBaseSeries T (c i) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P)) = _
      rw [coe_substBaseSeries]; exact T.st_iso _ (c i).2
    have h2 : ‖taylorToSubring T hTay (m i)‖ ≤ 1 := by
      show ‖taylorBdd T ⟨m i, mem_ambientField_of_mem_generatedClosedSubring T (m i).2⟩‖ ≤ 1
      exact (norm_taylorBdd_le T _).trans (hm1 i)
    rw [h1]
    calc Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ‖taylorToSubring T hTay (m i)‖ ≤ ρ * 1 :=
          mul_le_mul (h i) h2 (norm_nonneg _) hρ
      _ = ρ := mul_one ρ

end
end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

end BoundedSeriesRestriction
