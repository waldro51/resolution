module

public import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyOrbitFactorization
public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness

@[expose] public section

section RestrictedSeriesSpecialization

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

def restrictedSeries (P : Subfield H) (m : ℕ) : Subring (MvPowerSeries (Fin m) P) where
  carrier := {c | IsRestricted c}
  mul_mem' := fun ha hb => isRestricted_mul ha hb
  one_mem' := by simpa using isRestricted_C (σ := Fin m) (1 : P)
  add_mem' := fun ha hb => isRestricted_add ha hb
  zero_mem' := fun δ hδ => by simp [not_le.2 hδ]
  neg_mem' := fun ha => isRestricted_neg ha

noncomputable def evalRingHom (hG : DeckTransformations.IsGaussVariables P w) : restrictedSeries P m →+* H where
  toFun c := Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c.1)
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' a b := by
    simp only [Subring.coe_mul, map_mul]
    exact evalTsum_mul hG.1 (isRestricted_map_subtype _ a.2) (isRestricted_map_subtype _ b.2)
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' a b := by
    simp only [Subring.coe_add, map_add]
    exact evalTsum_add hG.1 (isRestricted_map_subtype _ a.2) (isRestricted_map_subtype _ b.2)

lemma evalRingHom_apply (hG : DeckTransformations.IsGaussVariables P w) (c : restrictedSeries P m) :
    evalRingHom hG c = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c.1) := rfl

lemma evalRingHom_injective (hG : DeckTransformations.IsGaussVariables P w) : Function.Injective (evalRingHom hG) := by
  intro a b h
  have h2 := eq_of_evalTsum_eq P w hG (isRestricted_map_subtype _ a.2) (isRestricted_map_subtype _ b.2)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _) h
  apply Subtype.ext
  ext I
  have := congrArg (MvPowerSeries.coeff I) h2
  simp only [MvPowerSeries.coeff_map] at this
  exact this

variable [CompleteSpace P]

noncomputable def evalRestricted (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) : restrictedSeries P m →+* P where
  toFun c := Desingularization.NonarchimedeanAnalysis.evalTsum ω c.1
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' c d := evalTsum_mul hω c.2 d.2
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' c d := evalTsum_add hω c.2 d.2

noncomputable def specialization (hG : DeckTransformations.IsGaussVariables P w) (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) :
    (evalRingHom hG).range →+* P :=
  (evalRestricted ω hω).comp (RingEquiv.ofBijective (evalRingHom hG).rangeRestrict
    ⟨fun a b h => evalRingHom_injective hG (congrArg Subtype.val h),
      (evalRingHom hG).rangeRestrict_surjective⟩).symm.toRingHom

lemma specialization_apply (hG : DeckTransformations.IsGaussVariables P w) (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) (c : restrictedSeries P m)
    (h : evalRingHom hG c ∈ (evalRingHom hG).range) : specialization hG ω hω ⟨evalRingHom hG c, h⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω c.1 := by
  unfold specialization
  rw [RingHom.comp_apply]
  have : (RingEquiv.ofBijective (evalRingHom hG).rangeRestrict
      ⟨fun a b h => evalRingHom_injective hG (congrArg Subtype.val h),
        (evalRingHom hG).rangeRestrict_surjective⟩).symm ⟨evalRingHom hG c, h⟩ = c := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [this]; rfl

end

section
variable {H : Type u} [CommRing H] (T : Subring H)

noncomputable def liftCoeffsToSubring (F : H[X]) : T[X] := by
  classical
  exact ∑ i ∈ Finset.range (F.natDegree + 1),
    monomial i (if h : F.coeff i ∈ T then (⟨_, h⟩ : T) else 0)

lemma liftCoeffsToSubring_map_subtype (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) : (liftCoeffsToSubring T F).map T.subtype = F := by
  classical
  ext i
  rw [coeff_map, liftCoeffsToSubring, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases hi : i ≤ F.natDegree
  · rw [Finset.sum_eq_single i]
    · simp [hF i]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
  · rw [Finset.sum_eq_zero]
    · simp [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    · intro b hb
      have : b ≠ i := by
        intro e; rw [Finset.mem_range] at hb; omega
      simp [this]

lemma coeff_liftCoeffsToSubring (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) (i : ℕ) :
    (liftCoeffsToSubring T F).coeff i = ⟨F.coeff i, hF i⟩ := by
  apply Subtype.ext
  have := congrArg (fun G : H[X] => G.coeff i) (liftCoeffsToSubring_map_subtype T F hF)
  simpa [coeff_map] using this

lemma natDegree_liftCoeffsToSubring (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) :
    (liftCoeffsToSubring T F).natDegree = F.natDegree := by
  conv_rhs => rw [← liftCoeffsToSubring_map_subtype T F hF]
  exact (natDegree_map_eq_of_injective Subtype.val_injective _).symm

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end RestrictedSeriesSpecialization

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem minpolyRootConjugate_of_isometryExtends {p : ℕ} [Fact p.Prime] (hU : FiberSystems.IsometryExtends.{u}) : MinpolyRootConjugate.{u} p := by
  intro H _ _ _ _ P K' Kc Pc m w y hmaxi hK'P hsph hcard1 hcard2 hG hKc hy hPc mc fc hmc hfc
    ω ρ hω hroot
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hmaxi.sph
  have hyi : IsIntegral Kc y := hy.isIntegral
  have hle := closure_adjoinVariables_le hK'P hKc hPc
  have hfc' : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
      (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)) :=
    fun i => ⟨(hfc i).1, (hfc i).2.1, (hfc i).2.2.symm⟩
  set T := (Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation.evalRingHom hG).range with hT
  set muH := (minpolyMap hle y).map Pc.subtype with hmuH
  have hmuc : ∀ i, muH.coeff i = (((minpoly Kc y).coeff i : Kc) : H) := fun i => by
    rw [hmuH, coeff_map]; unfold minpolyMap; rw [coeff_map]; rfl
  have hmuT : ∀ i, muH.coeff i ∈ T := fun i =>
    ⟨⟨mc i, (hmc i).1⟩, by rw [evalRingHom_apply, hmuc]; exact (hmc i).2⟩
  have horb : ∀ q ∈ normalizedFactors (minpolyMap hle y), q ∈ minpolyOrbit hG hPc hle y (K' := K') := fun q hq =>
    mem_minpolyOrbit_of_mem_normalizedFactors (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hyi fc hfc' q hq
  have htw : ∀ (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (i : ℕ),
      (((minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom).map Pc.subtype).coeff i =
        Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation.evalRingHom hG ⟨_, isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1⟩ := by
    intro g hg i
    rw [evalRingHom_apply, coeff_map, coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc' g hg i]
    rfl
  have hqT : ∀ q ∈ normalizedFactors (minpolyMap hle y), ∀ i, (q.map Pc.subtype).coeff i ∈ T := by
    intro q hq i
    obtain ⟨g, hg, rfl⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 (horb q hq)).2
    exact ⟨_, (htw g hg i).symm⟩
  have e1 : muH = ((normalizedFactors (minpolyMap hle y)).map fun q => q.map Pc.subtype).prod := by
    rw [hmuH]
    conv_lhs => rw [minpolyMap_eq_prod_normalizedFactors hle y hyi]
    rw [Polynomial.map_multiset_prod]
  have hprod : liftCoeffsToSubring T muH =
      ((normalizedFactors (minpolyMap hle y)).map fun q => liftCoeffsToSubring T (q.map Pc.subtype)).prod := by
    apply Polynomial.map_injective T.subtype Subtype.val_injective
    rw [liftCoeffsToSubring_map_subtype T muH hmuT, Polynomial.map_multiset_prod, Multiset.map_map, e1]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    simp only [Function.comp_apply]
    exact (liftCoeffsToSubring_map_subtype T _ (hqT q hq)).symm
  have hsp : ∀ (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) (c : ℕ → restrictedSeries P m)
      (hc : ∀ i, Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation.evalRingHom hG (c i) = F.coeff i) (i : ℕ),
      ((liftCoeffsToSubring T F).map (specialization hG ω hω)).coeff i = Desingularization.NonarchimedeanAnalysis.evalTsum ω (c i).1 := by
    intro F hF c hc i
    rw [coeff_map, coeff_liftCoeffsToSubring T F hF i]
    have : (⟨F.coeff i, hF i⟩ : T) = ⟨Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation.evalRingHom hG (c i), ⟨c i, rfl⟩⟩ := Subtype.ext (hc i).symm
    rw [this]
    exact specialization_apply hG ω hω (c i) ⟨c i, rfl⟩
  have hdeg : ∀ (F : H[X]) (hF : ∀ i, F.coeff i ∈ T),
      ((liftCoeffsToSubring T F).map (specialization hG ω hω)).natDegree < F.natDegree + 1 := fun F hF =>
    Nat.lt_succ_of_le ((natDegree_map_le).trans (natDegree_liftCoeffsToSubring T F hF).le)
  have hmudeg : muH.natDegree = (minpoly Kc y).natDegree := by
    rw [hmuH, natDegree_map_eq_of_injective Subtype.val_injective]
    unfold minpolyMap
    exact natDegree_map_eq_of_injective (Subfield.inclusion hle).injective _
  have h0 : ((liftCoeffsToSubring T muH).map (specialization hG ω hω)).eval ρ = 0 := by
    rw [eval_eq_sum_range' (hmudeg ▸ hdeg muH hmuT)]
    rw [← hroot]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsp muH hmuT (fun i => ⟨mc i, (hmc i).1⟩)
      (fun i => by rw [evalRingHom_apply, hmuc]; exact (hmc i).2) i]
  rw [hprod, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨q, hq, hzq⟩ := h0
  obtain ⟨g, hg, rfl⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 (horb q hq)).2
  refine ⟨g, fun x => hg.1 x, fun x hx => Subtype.ext (hg.2 x hx), ?_⟩
  simp only [Function.comp_apply] at hzq
  set F := ((minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom).map Pc.subtype with hF
  have hFdeg : F.natDegree = (minpoly Pc y).natDegree := by
    rw [hF, natDegree_map_eq_of_injective Subtype.val_injective,
      natDegree_map_eq_of_injective (f := (closureExtensionEquiv hG Pc hPc g hg).toRingHom)
        (closureExtensionEquiv hG Pc hPc g hg).injective]
  rw [eval_eq_sum_range' (hFdeg ▸ hdeg F (hqT _ hq))] at hzq
  rw [← hzq]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsp F (hqT _ hq) (fun i => ⟨_, isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1⟩)
    (fun i => (htw g hg i).symm) i]

end Desingularization.LogResolution.DeckTransformations
