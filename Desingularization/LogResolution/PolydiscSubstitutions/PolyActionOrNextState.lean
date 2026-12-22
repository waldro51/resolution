module

public import Desingularization.LogResolution.PolydiscSubstitutions.TangentModelOfVisible
public import Desingularization.LogResolution.PolydiscSubstitutions.IsometryIntegralCoeffs

@[expose] public section

section LinearIndependentConst

namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

lemma linearIndependent_const_of_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (x : V) (hx : x ≠ 0) :
    LinearIndependent F (fun _ : Fin (0 + 1) => x) := by
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact linearIndependent_unique_iff.2 hx

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end LinearIndependentConst

section FlowStartHull

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

def groundGeneratorIndex (e0 s i : ℕ) : ℕ := if i < e0 then i else s + (i - e0)

theorem exists_pBasis_anchor_of_fiberSystemCloseToConstant {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {p : ℕ}
    {v : Valuation K ℝ≥0} {G : GroundField p K v} {n : ℕ} {t : Fin n → K} {s e' j : ℕ}
    (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j) (η₂ : K →ₐ[k] Q) (hη₂ : ∀ g, ‖η₂ g‖ = v g)
    {m : ℕ} (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => η₂ h) (fun h => Ψ ⟨h, IntermediateField.mem_top⟩)) :
    ∃ (κM : Subfield (⊤ : IntermediateField k K)) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ),
      ρ < 1 ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧
      (∀ i, ((s0 i : (⊤ : IntermediateField k K)) : K) ∈ baseSubfield k t j) ∧
      Algebra.EssFiniteType κM (⊤ : IntermediateField k K) ∧
      (∀ c : κM, c ≠ 0 → ‖η₂ ((c : (⊤ : IntermediateField k K)) : K)‖ = 1) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (ss b : (⊤ : IntermediateField k K)) -
        C (η₂ ((ss b : (⊤ : IntermediateField k K)) : K))) ≤ ρ) := by
  classical
  obtain ⟨e0, d0, r, he0, hsd, hlt, hGs, -, -⟩ := hfr.lay
  have hidx : ∀ i : Fin G.e, groundGeneratorIndex e0 s i < n := by
    intro i; have := i.2; unfold groundGeneratorIndex; split_ifs <;> omega
  have hgs : ∀ i : Fin G.e, (G.s i : K) = t ⟨groundGeneratorIndex e0 s i, hidx i⟩ := by
    intro i
    have h1 : (G.s i : K) = seqOfFin t (groundGeneratorIndex e0 s i) := by rw [hGs i]; unfold groundGeneratorIndex; split_ifs <;> rfl
    rw [h1]; unfold seqOfFin; exact dif_pos (hidx i)
  let κM : Subfield (⊤ : IntermediateField k K) := G.kap.comap (algebraMap (⊤ : IntermediateField k K) K)
  let ψ : G.kap ≃+* κM :=
    { toFun := fun c => ⟨⟨(c : K), IntermediateField.mem_top⟩, by show (c : K) ∈ G.kap; exact c.2⟩
      invFun := fun c => ⟨((c : (⊤ : IntermediateField k K)) : K), c.2⟩
      left_inv := fun c => rfl
      right_inv := fun c => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hpsi : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => ψ (G.s i)) := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringEquiv ψ G.pb
  let A := {i : Fin G.e // groundGeneratorIndex e0 s i < j}
  let B := {i : Fin G.e // ¬ groundGeneratorIndex e0 s i < j}
  let σ : Fin (Fintype.card A) ⊕ Fin (Fintype.card B) ≃ Fin G.e :=
    (Equiv.sumCongr (Fintype.equivFin A).symm (Fintype.equivFin B).symm).trans
      (Equiv.sumCompl (fun i : Fin G.e => groundGeneratorIndex e0 s i < j))
  let s0 : Fin (Fintype.card A) → κM := fun a => ψ (G.s ((Fintype.equivFin A).symm a).1)
  let ss : Fin (Fintype.card B) → κM := fun b => ψ (G.s ((Fintype.equivFin B).symm b).1)
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) := by
    have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv σ hpsi
    convert this using 1
    funext x; rcases x with a | b <;> rfl
  obtain ⟨ρ, hρ, hb⟩ := hH3
  refine ⟨κM, _, _, s0, ss, ρ, hρ, hpb, fun a => ?_, ?_, fun c hc => ?_, fun b => ?_⟩
  · have hi : groundGeneratorIndex e0 s ((Fintype.equivFin A).symm a).1 < j := ((Fintype.equivFin A).symm a).2
    show (G.s ((Fintype.equivFin A).symm a).1 : K) ∈ baseSubfield k t j
    rw [hgs]
    exact IntermediateField.subset_adjoin k _ ⟨_, hi, rfl⟩
  · obtain ⟨S, hS⟩ := G.fg
    apply IntermediateField.fg_top_iff.1
    refine ⟨S.image fun x : K => (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k K)), ?_⟩
    rw [eq_top_iff]
    intro x _
    let L : Subfield K := (IntermediateField.adjoin κM
      ((S.image fun x : K => (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k K))) : Set _)).toSubfield.map
        (algebraMap (⊤ : IntermediateField k K) K)
    have hsub : (G.kap : Set K) ∪ (S : Set K) ⊆ L := by
      rintro y (hy | hy)
      · refine Subfield.mem_map.2 ⟨⟨y, IntermediateField.mem_top⟩, ?_, rfl⟩
        exact IntermediateField.algebraMap_mem _ (⟨⟨y, IntermediateField.mem_top⟩, hy⟩ : κM)
      · refine Subfield.mem_map.2 ⟨⟨y, IntermediateField.mem_top⟩, IntermediateField.subset_adjoin _ _ ?_, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, Finset.mem_coe.1 hy, rfl⟩)
    have hL : (x : K) ∈ L := by
      have := Subfield.closure_le.2 hsub
      rw [hS] at this
      exact this (Subfield.mem_top _)
    obtain ⟨x', hx', hxe⟩ := Subfield.mem_map.1 hL
    have : x' = x := Subtype.ext hxe
    rw [← this]; exact hx'
  · have hc' : ((c : (⊤ : IntermediateField k K)) : K) ≠ 0 := fun h => hc (Subtype.ext (Subtype.ext h))
    have h1 := G.triv ((c : (⊤ : IntermediateField k K)) : K) c.2 hc'
    rw [hη₂, h1]; simp
  · show Desingularization.NonarchimedeanAnalysis.supNorm (Ψ ⟨(G.s ((Fintype.equivFin B).symm b).1 : K), IntermediateField.mem_top⟩ -
      C (η₂ (G.s ((Fintype.equivFin B).symm b).1 : K))) ≤ ρ
    generalize (Fintype.equivFin B).symm b = ib
    obtain ⟨i, hi⟩ := ib
    dsimp only
    have hlt' := i.2
    have hge : e0 ≤ (i : ℕ) := by
      by_contra h
      apply hi; unfold groundGeneratorIndex; rw [if_pos (by omega)]; omega
    have hg : groundGeneratorIndex e0 s i = s + ((i : ℕ) - e0) := by unfold groundGeneratorIndex; rw [if_neg (by omega)]
    have hm1 : max j s ≤ groundGeneratorIndex e0 s i := by rw [hg] at hi ⊢; omega
    have hm2 : groundGeneratorIndex e0 s i < s + e' := by rw [hg]; omega
    have := hb ⟨_, hidx i⟩ hm1 hm2
    rw [hgs]; exact this

section
variable {k : Type u} [Field k] {p : ℕ}

theorem exists_hull_at_flowStart [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]
    (hStartBC : ExistsTaylorChartBaseChange k p) (hIndepReductions : IndependentReductionsOfGoodFiber k p) (hCC : ContractionHigherCoeffNormLt k p) (hHull : DeckTransformations.ExistsHull k p)
    (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystems.FiberSystemHomogeneous k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
    (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g) (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j)
    (Y : DescentLevel p η t (j + 1) hj .flat) (hsF : Y.sF = s) (heF : Y.eF = e') (hkap : Y.T.an.kap = G.kap) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hW : Δ.IsWound)
    (W : LineFlow Y) (Z : FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hG : IsGoodFiberSystem W y Ψ)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))) :
    ∃ (Z' : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q) (e : Z'.E.Q ≃ₐ[k] E'.Q)
      (H : PolydiscHull (E'.i.comp (Z.E.i.comp η)) ⊤ (baseSubfield k t j) (n - j)) (c d : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z'.E.Q),
      (∀ x, ‖e x‖ = ‖x‖) ∧ (∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h) ∧
      (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) ∧ constantCoeff (c l) = 0) ∧ (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) ∧
      (∀ l, subst c (d l) = X l) ∧
      ∀ h : K, subst d (map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) = map (e.symm : E'.Q →+* Z'.E.Q) (H.ex ⟨h, trivial⟩) := by
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  obtain ⟨hy, hF, hI⟩ := hG
  set η₂ : K →ₐ[k] Z.E.Q := Z.E.i.comp η with hη₂d
  have hη₂ : ∀ g, ‖η₂ g‖ = v g := fun g => by simp [η₂, Z.E.iso, hη]
  have hSm₂ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η₂) := cardLtResidueField_range_comp_of_isometry η Z.E.i Z.E.iso hSm
  obtain ⟨Ψ₂, hΨ₂, hF₂⟩ := (hFV K P (n - j) (baseSubfield k t j) y η Ψ hbig hy hF hSm).1 Z.E.Q Z.E.i Z.E.iso
  set φ := (IntermediateField.topEquiv (F := k) (E := K)) with hφ
  have hcompη : η₂.comp ((⊤ : IntermediateField k K).val.comp φ.symm.toAlgHom) = η₂ :=
    AlgHom.ext fun h => by simp [φ]
  have hPoly := FiberSystem.isUniversalPolydisc_of_isFiberSystem hFH η₂ ⊤ (baseSubfield k t j) φ (baseSubfield k t j) y Ψ₂ Z.E.big le_top
    (fun h => Iff.rfl) hy (by rw [hcompη]; exact hF₂) hSm₂
  obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z y Ψ ⟨hy, hF, hI⟩
  have hr : Set.range ⇑(Ψ₂.comp φ.toAlgHom) = Set.range fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
    ext f; constructor
    · rintro ⟨h, rfl⟩; exact ⟨h.1, by simp [hΨ₂, φ]⟩
    · rintro ⟨h, rfl⟩; exact ⟨φ.symm h, by simp [hΨ₂, φ]⟩
  have hJP : HasIndependentIntegralSpan (Ψ₂.comp φ.toAlgHom) :=
    ⟨z, fun l => ⟨by rw [hr]; exact mem_span_of_mem_span_subfield _ _ (hz l).1, (hz l).2⟩, hzind⟩
  have hts : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ baseSubfield k t j := fun m =>
    IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩
  have hStrictContraction : IsStrictContraction η₂ (Ψ₂.comp φ.toAlgHom) := by
    intro h hh I hI
    have := hCC K Z.E.Q v n s t (baseSubfield k t j) η₂ (Fin (n - j)) Ψ₂ hfr.gr hη₂ hts hF₂.ctr (h : K)
      (fun e => hh (Subtype.ext e)) I hI
    exact this
  have hH3' : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => η₂ h)
      (fun h => (Ψ₂.comp φ.toAlgHom) ⟨h, IntermediateField.mem_top⟩) := by
    obtain ⟨ρ, hρ, hb⟩ := hH3
    refine ⟨ρ, hρ, fun m h1 h2 => ?_⟩
    have e : (Ψ₂.comp φ.toAlgHom) ⟨t m, IntermediateField.mem_top⟩ = map (Z.E.i : P →+* Z.E.Q) (Ψ (t m)) := by
      simp [hΨ₂, φ]
    beta_reduce
    rw [e]; exact hb m h1 h2
  obtain ⟨κM, e0, e'', s0, ss, ρ, hρ, hpb, hs0B, hEFT, htriv, hbd⟩ := exists_pBasis_anchor_of_fiberSystemCloseToConstant hfr hsj η₂ hη₂ _ hH3'
  obtain ⟨E', H, Ψh, hΨh, hOv⟩ := hHull K Z.E.Q v G η₂ hfr.vff hfr.thick hη₂ hSm₂ Z.E.big ⊤ (baseSubfield k t j) 0 (n - j)
    (Ψ₂.comp φ.toAlgHom) (fun g => IntermediateField.mem_top) hPoly hJP hStrictContraction κM e0 e'' s0 ss ρ hρ hpb hs0B hEFT
    htriv hbd
  obtain ⟨Z', e, he, hei, -⟩ := hStartBC K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z E'
  have hes : ∀ x, ‖e.symm x‖ = ‖x‖ := norm_symm_apply_of_isometry e he
  have hei' : ∀ x, e.symm (E'.i (Z.E.i x)) = Z'.E.i x := fun x => by
    rw [← hei, AlgEquiv.symm_apply_apply]
  have hη' : ∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h := fun h => by
    simp only [AlgHom.comp_apply, hei']
  obtain ⟨c, hcA, hc0, hcH⟩ := hOv
  haveI : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨d₀, hd₀, hcd₀, hd₀c⟩ := exists_subst_inverse_of_isPolydiscAutomorphism hcA hc0
  have hHex : ∀ h : K, H.ex ⟨h, trivial⟩ =
      subst d₀ (map (E'.i : Z.E.Q →+* E'.Q) (map (Z.E.i : P →+* Z.E.Q) (Ψ h))) := by
    intro h
    rw [← subst_subst_of_subst_eq_X hc0 (fun l => (hd₀ l).2) hd₀c (H.ex ⟨h, trivial⟩), hcH, hΨh]
    simp [hΨ₂, φ]
  refine ⟨Z', E', e, H, fun l => map (e.symm : E'.Q →+* Z'.E.Q) (c l),
    fun l => map (e.symm : E'.Q →+* Z'.E.Q) (d₀ l), he, hη',
    fun l => hasIntegralCoeffs_map_and_constantCoeff_map _ hes ⟨(hcA.1 l).1, hc0 l⟩, fun l => hasIntegralCoeffs_map_and_constantCoeff_map _ hes (hd₀ l), fun l => ?_, fun h => ?_⟩
  · rw [← map_subst (hasSubst_of_constantCoeff_zero hc0), hcd₀, map_X]
  · rw [hHex, map_subst (hasSubst_of_constantCoeff_zero fun l => (hd₀ l).2)]
    congr 1
    ext I
    simp [coeff_map, hei']

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end FlowStartHull

section PolyActionOfNotVisible

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

section
variable {k : Type u} [Field k] {p : ℕ}

theorem polyAct_of_not_visible [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]
    (hStartBC : ExistsTaylorChartBaseChange k p) (hLift : ExistsLiftOfCentred k p) (hIndepReductions : IndependentReductionsOfGoodFiber k p) (hPrim : CoeffFieldSeparablyClosedInResidue k p)
    (hSet0 : ExistsCompatibleSetting k p) (hBeta : ExistsNormalFormSeriesOfNotVisible k p) (hCC : ContractionHigherCoeffNormLt k p) (hHull : DeckTransformations.ExistsHull k p)
    (hAlg4 : DeckTransformations.OrthonormalFrameExtension k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystems.FiberSystemHomogeneous k) (hUofS : AnalyticFrames.ExistsFramedSeriesSettingOfSetting k p)
    (hConst : DeckTransformations.ResidueClassesConstant k p) (hS0 : DeckTransformations.TensorFrobeniusIsometric k p) (hExistsCurve : AnalyticFrames.ExistsCurveOfFormalFlow k p) (hStableActionFamily : AnalyticFrames.StableActionImpliesFamily k p)
    (hArcDatumOfBoundedDerivations : AnalyticFrames.ArcDatumOfPFiniteOfBoundedDerivations k p) (hPA : PolyActOfArcDatumCardinality k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
    (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g) (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j)
    (Y : DescentLevel p η t (j + 1) hj .flat) (hsF : Y.sF = s) (heF : Y.eF = e') (hkap : Y.T.an.kap = G.kap) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hW : Δ.IsWound)
    (W : LineFlow Y) (hnv : ¬ W.IsVisible) (Z : FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hG : IsGoodFiberSystem W y Ψ)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))) :
    PolynomialAction k v := by
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hPF : IsPFiniteValued k v := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField hfr Y.T.big η hη
  have hThk : HasBoundedDerivations k v := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hfr
  obtain ⟨Z', E', e, H, c, d, he, hη', hc, hd, hcd, hdex⟩ :=
    exists_hull_at_flowStart hStartBC hIndepReductions hCC hHull hFV hFH v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z y Ψ hG hH3
  have hprim := hPrim K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z'
  obtain ⟨T₀, hTd⟩ := hSet0 K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z' hprim
  have hη'v : ∀ g, ‖(Z'.E.i.comp η) g‖ = v g := fun g => by simp [Z'.E.iso, hη]
  let H' : PolydiscHull (Z'.E.i.comp η) ⊤ T₀.B₀ (n - j) := hullOfIsometricAlgEquiv H e.symm (norm_symm_apply_of_isometry e he) hη' hTd.B
  obtain ⟨l, hl⟩ := hLift K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z' (n - j) (expansionOfHullTop H')
    (isContractingPolydisc_expansionOfHullTop H' hTd.B.symm)
  obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z' y Ψ hG
  obtain ⟨y', hy', hy'ind⟩ := exists_mem_span_range_norm_coeff_le_supNorm Z'.κ.fieldRange
    (fun h => map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) (fun h : K => H'.ex ⟨h, trivial⟩) hc hd hcd
    (fun h => hdex h) hz hzind
  let g' : Fin T₀.l ⊕ Fin (n - j) ≃ Fin n :=
    (Equiv.sumCongr (finCongr hTd.l_eq) (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))
  have hys : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T₀.tb fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := by
    have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv g' hfr.sep
    convert this using 1
    funext x; rcases x with i | l
    · show T₀.tb i = t _
      rw [hTd.tb_eq i.1 i.2 (by have h1 := i.2; have h2 := hTd.l_eq; omega)]
      congr 1
    · show t _ = t _
      congr 1
  let T' : SettingWithHull p (Z'.E.i.comp η) n 1 (j + 1) (n - j) :=
    { toUltrametricSetting := T₀
      big := Z'.E.big
      trd := trivial
      nK := by rw [hTd.l_eq]; omega
      ysep := ⟨_, hys⟩
      H := H'
      lift := l
      lift_int := hl.1
      lift_L := fun h => subst_taylor_eq_of_isLiftToFiber Z' T₀ hTd _ l hl h
      lift_st := fun i => subst_baseSeries_eq_zero_of_isLiftToFiber Z' T₀ hTd _ l hl i
      indep := ⟨y', fun l' => ⟨by
          rw [hTd.K']
          exact Submodule.span_mono (by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩) (hy' l').1, (hy' l').2⟩,
        hy'ind⟩ }
  obtain ⟨horth, hfrm⟩ := hAlg4 K Z'.E.Q v G (Z'.E.i.comp η) hfr.vff hfr.thick hη'v
    (cardLtResidueField_range_comp_of_isometry η Z'.E.i Z'.E.iso hSm) n 1 (j + 1) (n - j) T'
  obtain ⟨F', -, -⟩ := hfrm 0 (fun _ => 1) rfl (linearIndependent_const_of_ne_zero _ (by simp))
  have : CharP Z'.E.Q p := charP_of_injective_algebraMap (algebraMap k Z'.E.Q).injective p
  have hConstT : AnalyticFrames.FrobeniusPowApproxCoeffField T'.toUltrametricSetting := fun g hg => by
    obtain ⟨c, hc1, hc2⟩ := hConst K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' ⟨F'⟩ g hg
    exact ⟨0, c, hc1, by simpa using hc2⟩
  have hTens : AnalyticFrames.IsTensorNormAmbient T'.toUltrametricSetting := fun D =>
    hS0 K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' D
  obtain ⟨U, hUF, -⟩ := hUofS K Z'.E.Q v (Z'.E.i.comp η) n 1 (j + 1) T'.toUltrametricSetting hPF hThk hη'v
    Z'.E.big F' horth hConstT hTens
  obtain ⟨B⟩ := hBeta K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W hnv Z' T₀ hTd F' U hUF
  exact hPA K v hPF hThk (hArcDatumOfBoundedDerivations K v hPF hThk
    (hStableActionFamily K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v (hExistsCurve K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v ⟨B⟩)))

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end PolyActionOfNotVisible

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

theorem polyActOrNextState_of_existsFlow {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFlow : ExistsFlow k p) (hStart : ExistsTaylorChart k p) (hStartBC : ExistsTaylorChartBaseChange k p) (hLeaf : ExistsGoodFiberSystem k p)
    (hVis : NonemptyTangentModelDataOfVisible k p) (hLift : ExistsLiftOfCentred k p) (hIndepReductions : IndependentReductionsOfGoodFiber k p) (hPrim : CoeffFieldSeparablyClosedInResidue k p)
    (hSet0 : ExistsCompatibleSetting k p) (hBeta : ExistsNormalFormSeriesOfNotVisible k p) (hJD : NormDetectingFibersDescent k p) (hCC : ContractionHigherCoeffNormLt k p)
    (hStBC : DeckTransformations.StateBaseChangeExists k p) (hHull : DeckTransformations.ExistsHull k p) (hAlg4 : DeckTransformations.OrthonormalFrameExtension k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p)
    (hFH : FiberSystems.FiberSystemHomogeneous k) (hUofS : AnalyticFrames.ExistsFramedSeriesSettingOfSetting k p) (hConst : DeckTransformations.ResidueClassesConstant k p) (hS0 : DeckTransformations.TensorFrobeniusIsometric k p)
    (hExistsCurve : AnalyticFrames.ExistsCurveOfFormalFlow k p) (hStableActionFamily : AnalyticFrames.StableActionImpliesFamily k p) (hArcDatumOfBoundedDerivations : AnalyticFrames.ArcDatumOfPFiniteOfBoundedDerivations k p) (hPA : PolyActOfArcDatumCardinality k p)
    (hH3L : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstantAtFlowStartOfWound k p) (hH3D : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstantOfRelativePBasis k p) :
    DeckTransformations.PolyActOrNextState k p := by
  intro K P _ _ _ _ _ v G η hvff hthick hη hSm n t s e' j hj hfr hsj Y F Δ hsF heF hkap hO hW
  obtain ⟨W⟩ := hFlow K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap
  obtain ⟨y, Ψ, hG⟩ := hLeaf K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W
  obtain ⟨Z⟩ := hStart K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W
  obtain ⟨Ψ₂, hΨ₂, hF₂⟩ :=
    (hFV K P (n - j) (baseSubfield k t j) y η Ψ Y.T.big hG.1 hG.2.1 hSm).1 Z.E.Q Z.E.i Z.E.iso
  obtain ⟨l, hl⟩ := hLift K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z (n - j) Ψ₂ hF₂.ctr
  have hr : (⇑Ψ₂) = fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := funext hΨ₂
  have hl' : Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l := by
    rw [← hr]
    exact hl
  have hH3 := hH3L K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hO hW W Z y Ψ l hG hl'
  rw [hsF, heF] at hH3
  by_cases hv : W.IsVisible
  · right
    obtain ⟨S'⟩ := hVis K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W hv
    obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z y Ψ hG
    exact existsTangentModelState_of_visible hJD hStBC hFV hH3D (Nat.le_of_succ_le hj) hfr hsj hη hSm Y.T.big S' Z.E y Ψ
      hG.1 hG.2.1 hH3 _ z hz hzind
  · left
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.polynomialActionTransfer k K p v
      (polyAct_of_not_visible hStartBC hLift hIndepReductions hPrim hSet0 hBeta hCC hHull hAlg4 hFV hFH hUofS hConst hS0 hExistsCurve
        hStableActionFamily hArcDatumOfBoundedDerivations hPA v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W hv Z y Ψ hG hH3)

end Desingularization.LogResolution.ArtinSchreierFlows
