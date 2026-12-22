module

public import Desingularization.LogResolution.AdditivePolynomials.FrameReduction
public import Mathlib.RingTheory.Invariant.Basic

@[expose] public section

section InvariantTrace

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

section
variable {G B : Type u} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B]

def IsFiniteSumMulSmul (F : G → B) : Prop := ∃ (ι : Type) (_ : Fintype ι) (x y : ι → B), ∀ g, F g = ∑ i, x i * g • y i

lemma isFiniteSumMulSmul_one : IsFiniteSumMulSmul (fun _ : G => (1 : B)) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun g => by simp⟩

lemma isFiniteSumMulSmul_mul {F F' : G → B} (h : IsFiniteSumMulSmul F) (h' : IsFiniteSumMulSmul F') : IsFiniteSumMulSmul (fun g => F g * F' g) := by
  obtain ⟨ι, _, x, y, hF⟩ := h
  obtain ⟨ι', _, x', y', hF'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun k => x k.1 * x' k.2, fun k => y k.1 * y' k.2, fun g => ?_⟩
  show F g * F' g = _
  rw [hF, hF', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [smul_mul']; ring

lemma isFiniteSumMulSmul_prod (s : Finset G) (F : G → G → B) (h : ∀ d ∈ s, IsFiniteSumMulSmul (F d)) :
    IsFiniteSumMulSmul (fun g => ∏ d ∈ s, F d g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isFiniteSumMulSmul_one : IsFiniteSumMulSmul (fun _ : G => (1 : B)))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact isFiniteSumMulSmul_mul (h a (Finset.mem_insert_self _ _)) (ih fun d hd => h d (Finset.mem_insert_of_mem hd))

def invariantsSubring : Subring B where
  carrier := {b | ∀ g : G, g • b = b}
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  neg_mem' {a} ha g := by rw [smul_neg, ha g]

def trace (b : B) : B := ∑ g : G, g • b

lemma trace_mem_invariantsSubring (b : B) : trace (G := G) b ∈ invariantsSubring (G := G) := by
  intro h
  simp only [trace, Finset.smul_sum, smul_smul]
  exact Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun _ => rfl

instance instIsInvariantInvariantsSubring : Algebra.IsInvariant (invariantsSubring (G := G) (B := B)) B G :=
  ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

theorem exists_sum_smul_eq_one
    (hfree : ∀ d : G, d ≠ 1 → (1 : B) ∈ Ideal.span (Set.range fun b : B => d • b - b)) :
    ∃ w : B, ∑ g : G, g • w = 1 := by
  classical
  have hfac : ∀ d : G, ∃ F : G → B, IsFiniteSumMulSmul F ∧ F 1 = 1 ∧ (d ≠ 1 → F d = 0) := by
    intro d
    by_cases hd : d = 1
    · exact ⟨fun _ => 1, isFiniteSumMulSmul_one, rfl, fun h => absurd hd h⟩
    obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.1 (hfree d hd)
    choose b hb using fun i => (gg i).2
    have hs : ∑ i, f i * (d • b i - b i) = 1 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← hb i, smul_eq_mul]
    refine ⟨fun g => 1 - ∑ i, f i * (g • b i - b i), ?_, by simp, fun _ => by show 1 - _ = 0; rw [hs, sub_self]⟩
    refine ⟨Option (Fin n), inferInstance, fun o => o.elim (1 + ∑ i, f i * b i) (fun i => -f i),
      fun o => o.elim 1 b, fun g => ?_⟩
    rw [Fintype.sum_option]
    simp only [Option.elim, smul_one, mul_one, mul_sub, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring
  choose F hFrep hF1 hF0 using hfac
  obtain ⟨ι, _, x, y, hH⟩ := isFiniteSumMulSmul_prod Finset.univ F (fun d _ => hFrep d)
  have hH1 : ∀ g : G, (∏ d, F d g) = if g = 1 then 1 else 0 := by
    intro g
    split_ifs with hg
    · subst hg; exact Finset.prod_eq_one fun d _ => hF1 d
    · exact Finset.prod_eq_zero (Finset.mem_univ g) (hF0 g hg)
  have key : ∑ i, trace (G := G) (x i) * y i = 1 := by
    have e : ∀ σ : G, ∑ i, σ • x i * y i = σ • (if σ⁻¹ = (1 : G) then (1 : B) else 0) := by
      intro σ
      rw [← hH1, show (∏ d, F d σ⁻¹) = ∑ i, x i * σ⁻¹ • y i from hH σ⁻¹, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul', smul_inv_smul]
    simp only [trace, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [e, inv_eq_one]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro σ _ hσ; simp [hσ]
    · simp
  let A := invariantsSubring (G := G) (B := B)
  let T : Ideal ↥A := Ideal.span (Set.range fun b : B => (Subtype.mk (trace (G := G) b) (trace_mem_invariantsSubring b) : invariantsSubring (G := G) (B := B)))
  have hint : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have hmap : T.map (algebraMap A B) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← key]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem (algebraMap A B) (Ideal.subset_span (Set.mem_range_self
      (f := fun b : B => (Subtype.mk (trace (G := G) b) (trace_mem_invariantsSubring b) : invariantsSubring (G := G) (B := B))) (x i)))
  have hker : RingHom.ker (algebraMap A B) ≤ T := by
    intro a ha
    have : (a : B) = 0 := ha
    rw [show a = 0 from Subtype.ext this]; exact T.zero_mem
  have hT := (Ideal.map_eq_top_iff_of_ker_le (algebraMap A B) hker
    (fun b => Algebra.IsIntegral.isIntegral b)).1 hmap
  have h1 : (1 : ↥A) ∈ T := hT ▸ Submodule.mem_top
  obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.1 h1
  choose w hw using fun i => (gg i).2
  refine ⟨∑ i, (f i : B) * w i, ?_⟩
  have e1 := congrArg A.subtype hsum
  simp only [map_sum, map_one, Subring.coe_subtype, smul_eq_mul, Subring.coe_mul] at e1
  have hfix : ∀ i (g : G), g • (f i : B) = f i := fun i g => (f i).2 g
  calc ∑ g : G, g • ∑ i, (f i : B) * w i = ∑ i, (f i : B) * trace (G := G) (w i) := by
        simp only [Finset.smul_sum, smul_mul', hfix, trace, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i, (f i : B) * (gg i : B) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hw i]
    _ = 1 := e1

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end InvariantTrace

section UnitBallResidueRing

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def unitBall : Subring P where
  carrier := {y | y ∈ U.AA ∧ ‖y‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨U.AA.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨U.AA.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨U.AA.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨U.AA.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨U.AA.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def normLtOneIdeal : Ideal (unitBall U) where
  carrier := {y | ‖(y : P)‖ < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c {y} hy := by
    change ‖((c * y : unitBall U) : P)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    calc ‖(c : P)‖ * ‖(y : P)‖ ≤ 1 * ‖(y : P)‖ := mul_le_mul_of_nonneg_right c.2.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

lemma mem_normLtOneIdeal {y : unitBall U} : y ∈ normLtOneIdeal U ↔ ‖(y : P)‖ < 1 := Iff.rfl

instance instIsPrimeNormLtOneIdeal : (normLtOneIdeal U).IsPrime where
  ne_top' := by
    intro h
    have : (1 : unitBall U) ∈ normLtOneIdeal U := h ▸ Submodule.mem_top
    rw [mem_normLtOneIdeal] at this; simp at this
  mem_or_mem' {a b} hab := by
    rw [mem_normLtOneIdeal, Subring.coe_mul, norm_mul] at hab
    by_contra h
    push Not at h
    rw [mem_normLtOneIdeal, mem_normLtOneIdeal, not_lt, not_lt] at h
    have ha1 : ‖(a : P)‖ = 1 := le_antisymm a.2.2 h.1
    have hb1 : ‖(b : P)‖ = 1 := le_antisymm b.2.2 h.2
    rw [ha1, hb1, one_mul] at hab; exact lt_irrefl _ hab

abbrev residueRing := unitBall U ⧸ normLtOneIdeal U

def reduction : unitBall U →+* residueRing U := Ideal.Quotient.mk _

lemma reduction_eq_zero_iff (y : unitBall U) : reduction U y = 0 ↔ ‖(y : P)‖ < 1 := by
  rw [reduction, Ideal.Quotient.eq_zero_iff_mem, mem_normLtOneIdeal]

lemma reduction_eq_iff (y z : unitBall U) : reduction U y = reduction U z ↔ ‖(y : P) - z‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, reduction_eq_zero_iff]; rfl

lemma reduction_surjective : Function.Surjective (reduction U) := Ideal.Quotient.mk_surjective

abbrev subfieldIntegers := (NormedField.valuation (K := U.K')).valuationSubring

def integersToUnitBall : subfieldIntegers U →+* unitBall U where
  toFun a := ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2, mem_valuationSubring_iff_norm_le_one.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def residueFieldToResidueRing : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* residueRing U :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (subfieldIntegers U)) ((reduction U).comp (integersToUnitBall U)) (by
    intro a ha
    rw [RingHom.comp_apply, reduction_eq_zero_iff]
    have : IsLocalRing.residue _ a = 0 := (IsLocalRing.residue_eq_zero_iff a).2 ha
    exact (residue_eq_zero_iff_norm_lt_one a).1 this)

lemma residueFieldToResidueRing_residue (a : subfieldIntegers U) : residueFieldToResidueRing U (IsLocalRing.residue _ a) = reduction U (integersToUnitBall U a) := rfl

def frameUnitBall (a : Fin U.M) : unitBall U := ⟨U.x a, (U.aff.1 a).1, (U.aff.1 a).2⟩

def evalFrameUnitBall : MvPolynomial (Fin U.M) (subfieldIntegers U) →+* unitBall U := eval₂Hom (integersToUnitBall U) (frameUnitBall U)

def evalReducedFrame : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') →+* residueRing U := eval₂Hom (residueFieldToResidueRing U) (fun a => reduction U (frameUnitBall U a))

lemma evalReducedFrame_map_residue (G : MvPolynomial (Fin U.M) (subfieldIntegers U)) :
    evalReducedFrame U (map (IsLocalRing.residue _) G) = reduction U (evalFrameUnitBall U G) := by
  have : (evalReducedFrame U).comp (map (IsLocalRing.residue _)) = (reduction U).comp (evalFrameUnitBall U) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalReducedFrame, evalFrameUnitBall, residueFieldToResidueRing_residue]
    · intro i; simp [evalReducedFrame, evalFrameUnitBall]
  exact RingHom.congr_fun this G

lemma coe_evalFrameUnitBall (G : MvPolynomial (Fin U.M) (subfieldIntegers U)) :
    ((evalFrameUnitBall U G : unitBall U) : P) = evalCoeffField U.K' U.x (map (subfieldIntegers U).subtype G) := by
  have : (unitBall U).subtype.comp (evalFrameUnitBall U) = (eval₂Hom U.K'.subtype U.x).comp (map (subfieldIntegers U).subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalFrameUnitBall, integersToUnitBall]
    · intro i; simp [evalFrameUnitBall, frameUnitBall]
  exact RingHom.congr_fun this G

lemma exists_integral_lift_of_isReduction (G : MvPolynomial (Fin U.M) U.K') (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb) : ∃ G' : MvPolynomial (Fin U.M) (subfieldIntegers U),
    map (subfieldIntegers U).subtype G' = G ∧ map (IsLocalRing.residue _) G' = Gb := by
  classical
  rw [isReduction_iff] at h
  refine ⟨∑ β ∈ G.support, monomial β ⟨AddMonoidAlgebra.coeff G β, mem_valuationSubring_iff_norm_le_one.2 (h β).1⟩, ?_, ?_⟩
  · refine MvPolynomial.ext _ _ fun β => ?_
    rw [coeff_map, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl]; rfl
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro hβ; rw [coeff_monomial, if_pos rfl]
      exact Subtype.ext (notMem_support_iff.1 hβ)
  · refine MvPolynomial.ext _ _ fun β => ?_
    rw [coeff_map, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl, ← residueOfNormLeOne_coe]; exact (h β).2
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro hβ; rw [coeff_monomial, if_pos rfl]
      exact Subtype.ext (notMem_support_iff.1 hβ)

lemma isReduction_map_subtype (G' : MvPolynomial (Fin U.M) (subfieldIntegers U)) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (subfieldIntegers U).subtype G' : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (map (IsLocalRing.residue _) G') := by
  rw [isReduction_iff]
  intro β
  rw [coeff_map, coeff_map]
  exact ⟨mem_valuationSubring_iff_norm_le_one.1 (AddMonoidAlgebra.coeff G' β).2, residueOfNormLeOne_coe _⟩

lemma mem_residueIdeal_iff (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) : Gb ∈ U.I ↔ evalReducedFrame U Gb = 0 := by
  rw [U.I_eq]
  constructor
  · rintro ⟨G, hG, hlt⟩
    obtain ⟨G', rfl, rfl⟩ := exists_integral_lift_of_isReduction U G Gb hG
    rw [evalReducedFrame_map_residue, reduction_eq_zero_iff, coe_evalFrameUnitBall]; exact hlt
  · intro h
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
    refine ⟨_, isReduction_map_subtype U G', ?_⟩
    rw [evalReducedFrame_map_residue, reduction_eq_zero_iff, coe_evalFrameUnitBall] at h; exact h

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end UnitBallResidueRing

section ResidueRingAction

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def IsIsometry (δ : U.AA ≃+* U.AA) : Prop := ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖

def unitBallMap (δ : U.AA ≃+* U.AA) (hδ : IsIsometry U δ) : unitBall U →+* unitBall U where
  toFun y := ⟨δ ⟨y, y.2.1⟩, (δ _).2, by rw [hδ]; exact y.2.2⟩
  map_one' := Subtype.ext (by
    change ((δ 1 : U.AA) : P) = 1
    rw [map_one]; rfl)
  map_mul' a b := Subtype.ext (by
    change ((δ (⟨a, a.2.1⟩ * ⟨b, b.2.1⟩) : U.AA) : P) = _
    rw [map_mul]; rfl)
  map_zero' := Subtype.ext (by
    change ((δ 0 : U.AA) : P) = 0
    rw [map_zero]; rfl)
  map_add' a b := Subtype.ext (by
    change ((δ (⟨a, a.2.1⟩ + ⟨b, b.2.1⟩) : U.AA) : P) = _
    rw [map_add]; rfl)

lemma coe_unitBallMap (δ : U.AA ≃+* U.AA) (hδ : IsIsometry U δ) (y : unitBall U) :
    ((unitBallMap U δ hδ y : unitBall U) : P) = ((δ ⟨y, y.2.1⟩ : U.AA) : P) := rfl

def residueRingMap (δ : U.AA ≃+* U.AA) (hδ : IsIsometry U δ) : residueRing U →+* residueRing U :=
  Ideal.Quotient.lift _ ((reduction U).comp (unitBallMap U δ hδ)) (by
    intro y hy
    rw [RingHom.comp_apply, reduction_eq_zero_iff, coe_unitBallMap, hδ]
    exact hy)

lemma residueRingMap_reduction (δ : U.AA ≃+* U.AA) (hδ : IsIsometry U δ) (y : unitBall U) :
    residueRingMap U δ hδ (reduction U y) = reduction U (unitBallMap U δ hδ y) := rfl

lemma isIsometry_one : IsIsometry U 1 := fun _ => rfl

lemma residueRingMap_one (r : residueRing U) : residueRingMap U 1 (isIsometry_one U) r = r := by
  obtain ⟨y, rfl⟩ := reduction_surjective U r
  rfl

lemma residueRingMap_mul {δ ε : U.AA ≃+* U.AA} (hδ : IsIsometry U δ) (hε : IsIsometry U ε) (hδε : IsIsometry U (δ * ε)) (r : residueRing U) :
    residueRingMap U (δ * ε) hδε r = residueRingMap U δ hδ (residueRingMap U ε hε r) := by
  obtain ⟨y, rfl⟩ := reduction_surjective U r
  rfl

def mulSemiringActionResidueRing (H : Subgroup (U.AA ≃+* U.AA)) (hH : ∀ δ ∈ H, IsIsometry U δ) : MulSemiringAction H (residueRing U) where
  smul δ r := residueRingMap U δ (hH δ δ.2) r
  one_smul r := residueRingMap_one U r
  mul_smul δ ε r := residueRingMap_mul U (hH δ δ.2) (hH ε ε.2) _ r
  smul_zero δ := map_zero _
  smul_add δ := map_add _
  smul_one δ := map_one _
  smul_mul δ := map_mul _

lemma mulSemiringActionResidueRing_smul (H : Subgroup (U.AA ≃+* U.AA)) (hH : ∀ δ ∈ H, IsIsometry U δ) (δ : H) (r : residueRing U) :
    (mulSemiringActionResidueRing U H hH).smul δ r = residueRingMap U δ (hH δ δ.2) r := rfl

def IsCloseToIdentityOnSubfield (δ : U.AA ≃+* U.AA) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖

lemma residueRingMap_residueFieldToResidueRing {δ : U.AA ≃+* U.AA} (hδ : IsIsometry U δ) (hm : IsCloseToIdentityOnSubfield U δ) (r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :
    residueRingMap U δ hδ (residueFieldToResidueRing U r) = residueFieldToResidueRing U r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  rw [residueFieldToResidueRing_residue, residueRingMap_reduction, reduction_eq_iff]
  obtain ⟨c, hc, hcm⟩ := hm
  have h := (hcm ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2⟩ (a : U.K').2).2
  rw [coe_unitBallMap]
  refine lt_of_le_of_lt h ?_
  have ha : ‖((a : U.K') : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2
  by_cases hc0 : c ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc0 (norm_nonneg _)) one_pos
  · push Not at hc0
    calc c * ‖((a : U.K') : P)‖ ≤ c * 1 := mul_le_mul_of_nonneg_left ha hc0.le
      _ < 1 := by rw [mul_one]; exact hc

lemma exists_pow_pow_eq_of_mem_perfectSubfield (x : P) (hx : x ∈ U.P₀) : ∀ n : ℕ, ∃ y ∈ U.P₀, y ^ p ^ n = x := by
  intro n
  induction n with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    obtain ⟨z, hz, hzy⟩ := U.scal.1 y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul, hzy, hyx]⟩

lemma apply_perfectSubfield_eq {δ : U.AA ≃+* U.AA} (hm : IsCloseToIdentityOnSubfield U δ) (x : P) (hx : x ∈ U.P₀) :
    ((δ ⟨x, U.aff.2.2.1 (U.le₁ hx)⟩ : U.AA) : P) = x := by
  obtain ⟨c, hc, hcm⟩ := hm
  have hb : ∀ n : ℕ, ‖((δ ⟨x, U.aff.2.2.1 (U.le₁ hx)⟩ : U.AA) : P) - x‖ ≤ max c 0 ^ n * ‖x‖ := by
    intro n
    obtain ⟨y, hy, hyx⟩ := exists_pow_pow_eq_of_mem_perfectSubfield U x hx n
    have hyA : y ∈ U.AA := U.aff.2.2.1 (U.le₁ hy)
    have e1 : (⟨x, U.aff.2.2.1 (U.le₁ hx)⟩ : U.AA) = (⟨y, hyA⟩ : U.AA) ^ p ^ n := Subtype.ext (by
      rw [SubmonoidClass.coe_pow]; exact hyx.symm)
    rw [e1, map_pow, SubmonoidClass.coe_pow, ← hyx, ← sub_pow_char_pow, norm_pow, norm_pow]
    have h1 := (hcm ⟨y, hyA⟩ (U.le₁ hy)).2
    have h2 : ‖((δ ⟨y, hyA⟩ : U.AA) : P) - y‖ ≤ max c 0 * ‖y‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc ‖((δ ⟨y, hyA⟩ : U.AA) : P) - y‖ ^ p ^ n ≤ (max c 0 * ‖y‖) ^ p ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) h2 _
      _ = max c 0 ^ p ^ n * ‖y‖ ^ p ^ n := mul_pow _ _ _
      _ ≤ max c 0 ^ n * ‖y‖ ^ p ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_of_le_one (le_max_right _ _) (max_le hc.le zero_le_one)
            (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have ht : Filter.Tendsto (fun n : ℕ => max c 0 ^ n * ‖x‖) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right c 0) (max_lt hc one_pos)
    simpa using this.mul_const ‖x‖
  have h0 := ge_of_tendsto' ht hb
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end ResidueRingAction

section FrameMatrix

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {R : Type*} [CommRing R] {M : ℕ}

lemma lowerTriangular_mul_apply_eq_zero_of_lt (X Y : Matrix (Fin M) (Fin M) R) (hX : ∀ a l, a < l → X a l = 0)
    (hY : ∀ a l, a < l → Y a l = 0) (a b : Fin M) (hab : a < b) : (X * Y) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge a l with h | h
  · rw [hX a l h, zero_mul]
  · rw [hY l b (lt_of_le_of_lt h hab), mul_zero]

lemma lowerTriangular_mul_apply_diag (X Y : Matrix (Fin M) (Fin M) R) (hX : ∀ a l, a < l → X a l = 0)
    (hY : ∀ a l, a < l → Y a l = 0) (a : Fin M) : (X * Y) a a = X a a * Y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hY l a h, mul_zero]
    · rw [hX a l h, zero_mul]
  · simp

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def frameMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma frameMatrix_apply_eq_zero_of_lt : ∀ a l, a < l → frameMatrix U a l = 0 := fun a l h => Subtype.ext (U.tri a l h)

lemma frameMatrix_det_ne_zero : (frameMatrix U).det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular (frameMatrix U) (fun i j h => frameMatrix_apply_eq_zero_of_lt U i j h)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

lemma inv_frameMatrix_mul_frameMatrix : (frameMatrix U)⁻¹ * frameMatrix U = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (frameMatrix_det_ne_zero U))

lemma inv_frameMatrix_apply_eq_zero_of_lt : ∀ a l, a < l → (frameMatrix U)⁻¹ a l = 0 := by
  haveI : Invertible (frameMatrix U) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (frameMatrix_det_ne_zero U))
  have hb : (frameMatrix U).BlockTriangular OrderDual.toDual := fun i j h => frameMatrix_apply_eq_zero_of_lt U i j h
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  exact fun a l h => this h

lemma eta_generators_eq_sum_frame (l : Fin U.M) : η (U.h l) = ∑ b, (((frameMatrix U)⁻¹ l b : U.K') : P) * U.x b := by
  simp only [U.x_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ m, ∑ b, (((frameMatrix U)⁻¹ l b : U.K') : P) * (U.A b m * η (U.h m)) =
      (((frameMatrix U)⁻¹ * frameMatrix U) l m : U.K') * η (U.h m) := by
    intro m
    rw [Matrix.mul_apply]
    push_cast [frameMatrix]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [e, inv_frameMatrix_mul_frameMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

variable {δ : U.AA ≃+* U.AA} (hiso : IsIsometry U δ) (hm : IsCloseToIdentityOnSubfield U δ)
  (hfix : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩)
include hiso hm hfix

theorem exists_isLowerUnitriangular_linearSubst_residueRingMap : ∃ ρ : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'), IsLowerUnitriangular ρ ∧
    ∀ G, residueRingMap U δ hiso (evalReducedFrame U G) = evalReducedFrame U (linearSubst ρ G) := by
  classical
  have hK : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' := by
    obtain ⟨c, -, hc⟩ := hm; exact fun y hy => (hc y hy).1
  let dA : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨δ (ofSubfield U (frameMatrix U a l)), hK _ (frameMatrix U a l).2⟩
  have dA_tri : ∀ a l, a < l → dA a l = 0 := by
    intro a l h
    apply Subtype.ext
    change ((δ (ofSubfield U (frameMatrix U a l)) : U.AA) : P) = 0
    rw [frameMatrix_apply_eq_zero_of_lt U a l h]
    have : ofSubfield U 0 = 0 := rfl
    rw [this, map_zero]; rfl
  have dA_diag : ∀ a, dA a a = frameMatrix U a a := by
    intro a
    apply Subtype.ext
    exact apply_perfectSubfield_eq U hm (U.A a a) (U.diag a).1
  let Bm := dA * (frameMatrix U)⁻¹
  have hδx : ∀ a, ((δ ⟨U.x a, (U.aff.1 a).1⟩ : U.AA) : P) = ∑ b, ((Bm a b : U.K') : P) * U.x b := by
    intro a
    have e1 : (⟨U.x a, (U.aff.1 a).1⟩ : U.AA) = ∑ l, ofSubfield U (frameMatrix U a l) * ⟨η (U.h l), U.hL _⟩ := by
      apply Subtype.ext
      change U.x a = _
      rw [U.x_eq]; push_cast [ofSubfield, frameMatrix]; rfl
    rw [e1, map_sum]
    simp only [map_mul, hfix]
    push_cast
    simp only [eta_generators_eq_sum_frame U, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Bm, Matrix.mul_apply]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [dA]; ring
  have hBle : ∀ a b, ‖((Bm a b : U.K') : P)‖ ≤ 1 := by
    intro a b
    refine (U.orth (fun b => ((Bm a b : U.K') : P)) (fun b => (Bm a b).2) b).trans ?_
    rw [← hδx, hiso]; exact (U.aff.1 a).2
  let ρ : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
    fun a b => IsLocalRing.residue _ (⟨Bm a b, mem_valuationSubring_iff_norm_le_one.2 (hBle a b)⟩ : subfieldIntegers U)
  have hBtri : ∀ a b, a < b → Bm a b = 0 := fun a b h => lowerTriangular_mul_apply_eq_zero_of_lt _ _ dA_tri (inv_frameMatrix_apply_eq_zero_of_lt U) a b h
  have hBdiag : ∀ a, Bm a a = 1 := by
    intro a
    show (dA * (frameMatrix U)⁻¹) a a = 1
    rw [lowerTriangular_mul_apply_diag _ _ dA_tri (inv_frameMatrix_apply_eq_zero_of_lt U), dA_diag]
    have := congrFun (congrFun (inv_frameMatrix_mul_frameMatrix U) a) a
    rw [lowerTriangular_mul_apply_diag _ _ (inv_frameMatrix_apply_eq_zero_of_lt U) (frameMatrix_apply_eq_zero_of_lt U), Matrix.one_apply_eq] at this
    rw [mul_comm]; exact this
  refine ⟨ρ, ⟨fun a => ?_, fun a b h => ?_⟩, ?_⟩
  · have : (⟨Bm a a, mem_valuationSubring_iff_norm_le_one.2 (hBle a a)⟩ : subfieldIntegers U) = 1 := Subtype.ext (hBdiag a)
    simp only [ρ, this, map_one]
  · have : (⟨Bm a b, mem_valuationSubring_iff_norm_le_one.2 (hBle a b)⟩ : subfieldIntegers U) = 0 := Subtype.ext (hBtri a b h)
    simp only [ρ, this, map_zero]
  · have hxa : ∀ a, residueRingMap U δ hiso (reduction U (frameUnitBall U a)) = ∑ b, residueFieldToResidueRing U (ρ a b) * reduction U (frameUnitBall U b) := by
      intro a
      rw [residueRingMap_reduction]
      simp only [ρ, residueFieldToResidueRing_residue, ← map_mul, ← map_sum]
      congr 1
      apply Subtype.ext
      rw [coe_unitBallMap]
      change ((δ ⟨U.x a, (U.aff.1 a).1⟩ : U.AA) : P) = _
      rw [hδx]
      push_cast [integersToUnitBall, frameUnitBall]
      rfl
    have : (residueRingMap U δ hiso).comp (evalReducedFrame U) = (evalReducedFrame U).comp (linearSubst ρ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearSubst_C]
        simp only [evalReducedFrame, coe_eval₂Hom, eval₂_C]
        exact residueRingMap_residueFieldToResidueRing U hiso hm r
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have e : evalReducedFrame U (X a) = reduction U (frameUnitBall U a) := by simp [evalReducedFrame]
        rw [e, hxa]
        simp [evalReducedFrame, linearSubst, eval₂_X]
    exact fun G => RingHom.congr_fun this G

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end FrameMatrix

section AutomorphismSum

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma exists_uniform_constant_of_isCloseToIdentityOnSubfield (s : Finset (U.AA ≃+* U.AA)) (h : ∀ δ ∈ s, IsCloseToIdentityOnSubfield U δ) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ δ ∈ s, ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc0, hc1, hc⟩ := ih fun δ hδ => h δ (Finset.mem_insert_of_mem hδ)
    obtain ⟨c', hc'1, hc'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨max c c', le_max_of_le_left hc0, max_lt hc1 hc'1, fun δ hδ y hy => ?_⟩
    rcases Finset.mem_insert.1 hδ with rfl | hδ
    · exact ⟨(hc' y hy).1, (hc' y hy).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
    · exact ⟨(hc δ hδ y hy).1, (hc δ hδ y hy).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)

def automorphismFinset : Finset (U.AA ≃+* U.AA) := hE.toFinset

lemma mem_automorphismFinset {δ : U.AA ≃+* U.AA} : δ ∈ automorphismFinset U E hE ↔ δ ∈ E := by simp [automorphismFinset]

def automorphismSum (y : U.AA) : U.AA := ∑ δ ∈ automorphismFinset U E hE, δ y

lemma apply_automorphismSum_of_mem {ε : U.AA ≃+* U.AA} (hε : ε ∈ E) (y : U.AA) :
    ε (automorphismSum U E hE y) = automorphismSum U E hE y := by
  simp only [automorphismSum, map_sum]
  refine Finset.sum_nbij' (fun δ => ε * δ) (fun δ => ε⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
  · intro δ hδ
    rw [mem_automorphismFinset] at hδ ⊢
    exact E.mul_mem hε hδ
  · intro δ hδ
    rw [mem_automorphismFinset] at hδ ⊢
    exact E.mul_mem (E.inv_mem hε) hδ
  · intro δ _
    simp
  · intro δ _
    simp
  · intro δ _
    rfl

lemma automorphismSum_mul_of_invariant {t : U.AA} (ht : ∀ ε ∈ E, ε t = t) (y : U.AA) :
    automorphismSum U E hE (y * t) = automorphismSum U E hE y * t := by
  simp only [automorphismSum, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun δ hδ => by rw [ht δ ((mem_automorphismFinset U E hE).1 hδ)]

end

section
variable {P : Type u} [NormedField P]

lemma inv_mem_of_norm_one_sub_lt_one (A : Subring P) (hA : IsClosed (A : Set P)) {t : P} (ht : t ∈ A)
    (h1 : ‖1 - t‖ < 1) :
    t⁻¹ ∈ A := by
  have hs := hasSum_geometric_of_norm_lt_one h1
  rw [sub_sub_cancel] at hs
  refine hA.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  exact A.sum_mem fun i _ => A.pow_mem (A.sub_mem A.one_mem ht) _

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end AutomorphismSum

section ResiduallyFreeAction

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

lemma norm_eq_one_of_norm_sub_one_lt_one {P : Type u} [NormedField P] [IsUltrametricDist P] {t : P} (h : ‖t - 1‖ < 1) :
    ‖t‖ = 1 := by
  have e : t = 1 + (t - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one]
  exact max_eq_left h.le

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def IsResiduallyFree (δ : U.AA ≃+* U.AA) : Prop :=
  ∃ (s : ℕ) (a b : Fin s → U.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
    ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1

lemma one_mem_span_residueRingMap_sub_of_isResiduallyFree {δ : U.AA ≃+* U.AA} (hiso : IsIsometry U δ) (hf : IsResiduallyFree U δ) :
    (1 : residueRing U) ∈ Ideal.span (Set.range fun r : residueRing U => residueRingMap U δ hiso r - r) := by
  obtain ⟨s, a, b, hab, hlt⟩ := hf
  let a' : Fin s → unitBall U := fun i => ⟨a i, (a i).2, (hab i).1⟩
  let b' : Fin s → unitBall U := fun i => ⟨b i, (b i).2, (hab i).2⟩
  have e : (1 : residueRing U) = ∑ i, reduction U (a' i) * (residueRingMap U δ hiso (reduction U (b' i)) - reduction U (b' i)) := by
    simp only [residueRingMap_reduction, ← map_sub, ← map_mul, ← map_sum]
    rw [← map_one (reduction U), reduction_eq_iff]
    have e2 : ((1 : unitBall U) : P) - ((∑ i, a' i * (unitBallMap U δ hiso (b' i) - b' i) : unitBall U) : P) =
        -(∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1) := by
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, AddSubgroupClass.coe_sub,
        OneMemClass.coe_one, coe_unitBallMap, a', b']
      ring
    rw [e2, norm_neg]; exact hlt
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, IsIsometry U δ) (hfree : ∀ δ ∈ E, δ ≠ 1 → IsResiduallyFree U δ)
include hiso hfree

theorem exists_norm_le_one_automorphismSum_eq_one : ∃ χ : U.AA, ‖(χ : P)‖ ≤ 1 ∧ automorphismSum U E hE χ = 1 := by
  classical
  let _ : MulSemiringAction E (residueRing U) := mulSemiringActionResidueRing U E hiso
  have _ : Fintype E := hE.fintype
  have hfree' : ∀ d : E, d ≠ 1 → (1 : residueRing U) ∈ Ideal.span (Set.range fun b : residueRing U => d • b - b) := by
    intro d hd
    have hd' : (d : U.AA ≃+* U.AA) ≠ 1 := fun h => hd (Subtype.ext h)
    exact one_mem_span_residueRingMap_sub_of_isResiduallyFree U (hiso d d.2) (hfree d d.2 hd')
  obtain ⟨w, hw⟩ := exists_sum_smul_eq_one (G := E) (B := residueRing U) hfree'
  obtain ⟨w₀, rfl⟩ := reduction_surjective U w
  set t : U.AA := automorphismSum U E hE ⟨w₀, w₀.2.1⟩ with ht
  have htS : ‖(t : P)‖ ≤ 1 := by
    simp only [ht, automorphismSum]
    push_cast
    refine norm_sum_le_of_forall_le_of_nonneg _ _ zero_le_one fun δ hδ => ?_
    rw [hiso δ ((mem_automorphismFinset U E hE).1 hδ)]; exact w₀.2.2
  have hsum : (automorphismSum U E hE ⟨w₀, w₀.2.1⟩ : P) = ∑ g : E, ((unitBallMap U g (hiso g g.2) w₀ : unitBall U) : P) := by
    simp only [automorphismSum]
    push_cast
    rw [Finset.sum_subtype (automorphismFinset U E hE) (p := (· ∈ E)) (fun x => mem_automorphismFinset U E hE)]
    rfl
  have ht1 : ‖(t : P) - 1‖ < 1 := by
    have e : reduction U ⟨t, t.2, htS⟩ = reduction U 1 := by
      rw [map_one, ← hw]
      simp only [HSMul.hSMul, SMul.smul, mulSemiringActionResidueRing_smul, residueRingMap_reduction, ← map_sum]
      congr 1
      apply Subtype.ext
      push_cast
      rw [ht, hsum]
    rw [reduction_eq_iff] at e
    exact e
  have htn : ‖(t : P)‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one ht1
  have ht0 : (t : P) ≠ 0 := by intro h; rw [h, norm_zero] at htn; exact zero_ne_one htn
  have htinv : (t : P)⁻¹ ∈ U.AA := inv_mem_of_norm_one_sub_lt_one U.AA U.aff.2.1 t.2 (by rw [← norm_neg, neg_sub]; exact ht1)
  let ti : U.AA := ⟨(t : P)⁻¹, htinv⟩
  have htti : t * ti = 1 := Subtype.ext (by push_cast [ti]; exact mul_inv_cancel₀ ht0)
  have hinv : ∀ ε ∈ E, ε ti = ti := by
    intro ε hε
    have h1 : ε t = t := apply_automorphismSum_of_mem U E hE hε _
    have h2 : t * ε ti = 1 := by rw [← h1, ← map_mul, htti, map_one]
    calc ε ti = (ti * t) * ε ti := by rw [mul_comm ti t, htti, one_mul]
      _ = ti := by rw [mul_assoc, h2, mul_one]
  refine ⟨⟨w₀, w₀.2.1⟩ * ti, ?_, ?_⟩
  · push_cast [ti]
    rw [norm_mul, norm_inv, htn, inv_one, mul_one]; exact w₀.2.2
  · rw [automorphismSum_mul_of_invariant U E hE hinv, ← ht, htti]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end ResiduallyFreeAction
