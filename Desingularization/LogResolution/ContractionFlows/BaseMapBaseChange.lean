module

public import Desingularization.LogResolution.ContractionFlows.JacobianChainRule
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
public import Desingularization.CompleteValuedFields.IntegralSeries

@[expose] public section

section ConjugatePairBaseMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem exists_isConjugatePair_baseMap (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k) (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y))
    (hF : IsFiberSystem (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ)
    (hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map (i : P →+* Q) (DeckTransformations.baseMap S hj m))
        (fun m => map (i : P →+* Q) (DeckTransformations.baseMap S hj m))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have hSm' := Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm
  obtain ⟨Ψ', hΨ', hF'⟩ := (hVol S.M P n ⊥ (modelBasis S y) _ S.Φ hP hR hF hSm').1 Q i hi
  let a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
    intro l
    simp only [a']
    split_ifs with h
    · exact ha _
    · simp
  obtain ⟨g, τ, -, hg, -, hτ, hτc, hcmp, -, -⟩ :=
    (hFH S.M Q n ⊥ (modelBasis S y) _ Ψ' hQ hR hF'
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry _ i hi hSm')).2 a' ha'
  let τb : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))
  have hτbc : ∀ m, constantCoeff (τb m) = a m := by
    intro m
    simp only [τb]
    rw [constantCoeff_killCompl, hτc]
    simp [a']
  have hτbi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τb m) := fun m J => by
    simp only [τb]; rw [coeff_killCompl]; exact (hτ.1 _).1 _
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τb := fun m => ⟨hτbi m, by rw [hτbc]; exact hρ m⟩
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hg
  have hβ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τb (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) =
      map (g : Q →+* Q) (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) := by
    intro l
    have hon := S.base ⟨baseEmbedding hj l, l.2⟩
    have hren : rename (baseEmbedding hj) (DeckTransformations.baseMap S hj l) = S.Φ (modelBasis S y (baseEmbedding hj l)) := by
      rw [baseMap_eq S y hj, rename_killCompl_of_varsSubset hj]
      rw [modelBasis_of_lt S y _ l.2]
      exact hon
    rw [← killCompl_comp_rename hj, rename_map, hren, ← hΨ', hcmp, hΨ', killCompl_map,
      killCompl_map, ← baseMap_eq S y hj]
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) :=
    fun l => hasBoundedCoeffs_map _ hi (hasBoundedCoeffs_baseMap S hj l)
  have hchain := jacobian_comp_eq_mul hadm hbd hρ0 hρ1
  rw [show (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τb (map (i : P →+* Q) (DeckTransformations.baseMap S hj l))) =
      fun l => map (g : Q →+* Q) (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) from funext hβ,
    jacobian_map, jacobian_map] at hchain
  have hc := congrArg constantCoeff hchain
  rw [map_mul, constantCoeff_comp, constantCoeff_map] at hc
  have hcn := hasConstantNorm_map (i : P →+* Q) hi hCN
  have he := norm_evalTsum_of_hasConstantNorm hcn (a := fun m => constantCoeff (τb m))
    (fun m => by rw [hτbc]; exact ha m)
  have hn := congrArg norm hc
  have hgiso' : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hgiso
  rw [norm_mul, hgiso', he] at hn
  have hpos : 0 < ‖constantCoeff (map (i : P →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj)))‖ :=
    norm_pos_iff.2 hcn.1
  have hjac1 : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τb)‖ = 1 := by
    have h2 := hn.symm
    rw [mul_eq_left₀ hpos.ne'] at h2
    exact h2
  refine ⟨g.toRingEquiv, τb, hτbc, hgiso, ⟨fun m => ⟨hτbi m, by rw [hτbc]; exact ha m⟩, hjac1⟩,
    hβ, by simp, by simp⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

end ConjugatePairBaseMap

section ConstantNormSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p j : ℕ}

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => (0 : P)) f = constantCoeff f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, m ∈ I.support := by
      by_contra h
      push Not at h
      exact hI (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    rw [zero_pow (Finsupp.mem_support_iff.1 hm)]

lemma hasBoundedCoeffs_jacobian {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F a)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) :=
  hasBoundedCoeffs_det _ (fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF a) b)

lemma hasConstantNorm_of_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (subst w F)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm F := by
  obtain ⟨hw0, -, ⟨d, bas, hbas, hdec, horth⟩, -⟩ := hw
  have hw0' : ∀ m, constantCoeff (w m) = 0 := fun m => (hw0 m).2
  have hS : HasSubst w := hasSubst_of_constantCoeff_zero hw0'
  have hcc : constantCoeff (subst w F) = constantCoeff F := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0', constantCoeff_comp]
    simp only [hw0']
    exact evalTsum_zero F
  obtain ⟨e, he, he1⟩ := hdec 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  have hex : ∃ i, 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (e i) := by
    by_contra hno
    push Not at hno
    have hsum : (1 : P) = ∑ i, constantCoeff (e i) * constantCoeff (bas i) := by
      have := congrArg constantCoeff he1
      rw [map_one, map_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0', constantCoeff_comp]
      simp only [hw0']
      rw [evalTsum_zero]
    rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty] at hsum
      exact one_ne_zero hsum
    · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun i => constantCoeff (e i) * constantCoeff (bas i))
      rw [← hsum, norm_one, norm_mul] at hi
      have h1 : ‖constantCoeff (e i)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (e i) := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (he i) 0
      have h2 : ‖constantCoeff (bas i)‖ ≤ 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hbas i 0
      have := hno i
      nlinarith [norm_nonneg (constantCoeff (e i)), norm_nonneg (constantCoeff (bas i))]
  obtain ⟨i0, hi0⟩ := hex
  have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F * e i) := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hF (he i)
  have h3 := horth (fun i => F * e i) hb i0
  have hsum2 : ∑ i', subst w (F * e i') * bas i' = subst w F := by
    have : ∑ i', subst w (F * e i') * bas i' = subst w F * ∑ i', subst w (e i') * bas i' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [subst_mul hS, mul_assoc]
    rw [this, ← he1, mul_one]
  rw [hsum2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hF (he i0)] at h3
  have h4 : Desingularization.NonarchimedeanAnalysis.supNorm (subst w F) ≤ ‖constantCoeff F‖ := by
    rw [← hcc]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) h.2
  have h5 : Desingularization.NonarchimedeanAnalysis.supNorm F ≤ ‖constantCoeff F‖ := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F
    nlinarith
  exact ⟨fun h0 => h.1 (by rw [hcc, h0]), fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF I).trans h5⟩

variable [CompleteSpace P]

theorem hasConstantNorm_jacobian_of_jacobian_subst {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m))
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => subst w (β' m))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := by
  have hw0' : ∀ m, constantCoeff (w m) = 0 := fun m => (hw.1 m).2
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := fun m => ⟨(hw.1 m).1, by rw [hw0', norm_zero]⟩
  have h1 : (fun m => subst w (β' m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (β' m) :=
    funext fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0' _).symm
  rw [h1, jacobian_comp_eq_mul hadm hβ' le_rfl zero_lt_one] at h
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm le_rfl zero_le_one (hasBoundedCoeffs_jacobian hβ')
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian (fun m => (hw.1 m).1)⟩
  have h2 := hasConstantNorm_left_of_mul hb1 hb2 h
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0'] at h2
  exact hasConstantNorm_of_subst hw (hasBoundedCoeffs_jacobian hβ') h2

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

end ConstantNormSubstitution

section BaseMapBaseChange

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma fiberCoeff_map {Q : Type u} [NormedField Q] (φ : P →+* Q) (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : DeckTransformations.fiberCoeff hj (map φ f) I = map φ (DeckTransformations.fiberCoeff hj f I) := by
  ext J
  rw [coeff_map]
  rfl

lemma baseMap_of_isBaseChange (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n) (E : DeckTransformations.BigIsometricExtension k P)
    (S' : AlgClosedValuedFields.TangentModelData p (E.i.comp η) t j) (hS' : DeckTransformations.IsBaseChange S E S') (m : Fin j) :
    DeckTransformations.baseMap S' hj m = map (E.i : P →+* E.Q) (DeckTransformations.baseMap S hj m) := by
  unfold DeckTransformations.baseMap
  rw [hS'.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, fiberCoeff_map]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {b : Fin j → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (subst w F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)) F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact hρ0⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm hρ0 hρ1 hρ hF]

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

end BaseMapBaseChange
