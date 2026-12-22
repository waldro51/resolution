module

public import Desingularization.LogResolution.PurelyInseparableApproximation.SpectralNorm
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative

@[expose] public section

section IsometricInvariantApproximation

open Polynomial IntermediateField
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K : Type u} [NormedField K]
  [CompleteSpace K] [Algebra K P]

lemma exists_isometric_algHom_adjoin_gen_eq (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (α : P) (hα : IsIntegral K α)
    (ρ : P) (hρ : aeval ρ (minpoly K α) = 0) :
    ∃ σ : K⟮α⟯ →ₐ[K] P, σ (AdjoinSimple.gen K α) = ρ ∧ ∀ z, ‖σ z‖ = ‖(z : P)‖ := by
  let pb := IntermediateField.adjoin.powerBasis hα
  have hgen : pb.gen = AdjoinSimple.gen K α := IntermediateField.adjoin.powerBasis_gen hα
  let σ := pb.lift ρ (by rw [hgen, IntermediateField.minpoly_gen]; exact hρ)
  refine ⟨σ, by rw [← hgen]; exact pb.lift_gen _ _, ?_⟩
  by_cases hnt : ∃ c : K, 1 < ‖c‖
  · let _ : NontriviallyNormedField K := { (inferInstance : NormedField K) with non_trivial := hnt }
    have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun a b => by
        rw [← hK, ← hK, ← hK, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
    exact norm_adjoinSimple_algHom_apply_eq hK α hα σ
  · push Not at hnt
    have hK1 : ∀ c : K, ‖algebraMap K P c‖ ≤ 1 := fun c => (hK c).trans_le (hnt c)
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
    have hzI : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    have hz' : (z : P) ≠ 0 := by simpa using hz
    have hσz : σ z ≠ 0 := by simpa using hz
    rw [norm_eq_one_of_isIntegral_of_ne_zero hK1 _ (hzI.map σ) hσz,
      norm_eq_one_of_isIntegral_of_ne_zero hK1 (z : P) (hzI.map (K⟮α⟯.val)) hz']

lemma norm_multiset_prod_map_congr (s : Multiset P) (u v : P → P) (h : ∀ a ∈ s, ‖u a‖ = ‖v a‖) :
    ‖(s.map u).prod‖ = ‖(s.map v).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    rw [h a (Multiset.mem_cons_self _ _), ih fun b hb => h b (Multiset.mem_cons_of_mem hb)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {K : Type u} [NormedField K] [CompleteSpace K] [Algebra K P]

theorem exists_near_mem_purelyInseparableClosure_of_isIsometric_invariant (hU : FiberSystems.IsometryExtends.{u}) (hmaxi : FiberSystems.IsMaximalValuedField P)
    (hsmall : #K < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hunc : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (x : P)
    (hx : ∀ g : P ≃+* P, FiberSystems.IsIsometric g → (∀ c : K, g (algebraMap K P c) = algebraMap K P c) → g x = x)
    (r' : ℝ) (hr' : 0 < r') : ∃ t ∈ purelyInseparableClosure p (algebraMap K P).fieldRange, ‖x - t‖ ≤ r' := by
  haveI := hmaxi.ac
  set r := r' / 2 with hrdef
  have hr : 0 < r := by positivity
  have ext : ∀ (M : IntermediateField K P), #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) → ∀ σ : M →ₐ[K] P,
      (∀ z, ‖σ z‖ = ‖(z : P)‖) → ∃ g : P ≃+* P, FiberSystems.IsIsometric g ∧
        (∀ c : K, g (algebraMap K P c) = algebraMap K P c) ∧ ∀ z : M, g z = σ z := by
    intro M hM σ hσ
    obtain ⟨g, hg, hgz⟩ := hU P hmaxi M.toSubfield σ.toRingHom hσ (Or.inl ⟨hunc, hM⟩)
    refine ⟨g, hg, fun c => ?_, hgz⟩
    have := hgz ⟨algebraMap K P c, M.algebraMap_mem c⟩
    rw [this]
    exact σ.commutes c
  have card : ∀ y : P, #K⟮y⟯ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    intro y
    refine (cardinalMk_adjoin_le K {y}).trans_lt ?_
    have h1 : #({y} : Set P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
      rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans hunc
    exact max_lt (max_lt hsmall h1) hunc
  by_cases hA : ∃ α : P, IsIntegral K α ∧ ‖x - α‖ < r
  · obtain ⟨α, hα, hxα⟩ := hA
    set f := (minpoly K α).map (algebraMap K P) with hf
    have hroot : ∀ ρ ∈ f.roots, ‖α - ρ‖ ≤ r := by
      intro ρ hρ
      have hρ' : aeval ρ (minpoly K α) = 0 := by
        have := isRoot_of_mem_roots hρ; rwa [IsRoot, hf, eval_map_algebraMap] at this
      obtain ⟨σ, hσgen, hσ⟩ := exists_isometric_algHom_adjoin_gen_eq hK α hα ρ hρ'
      obtain ⟨g, hg, hgK, hgz⟩ := ext K⟮α⟯ (card α) σ hσ
      have hgx := hx g hg hgK
      have hgα : g α = ρ := by have := hgz (AdjoinSimple.gen K α); rwa [hσgen] at this
      have e : α - ρ = (α - x) + g (x - α) := by rw [map_sub, hgx, hgα]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_sub_rev]; exact hxα.le
      · rw [hg (x - α)]; exact hxα.le
    have hfK : ∀ n, f.coeff n ∈ (algebraMap K P).fieldRange := fun n => by
      rw [hf, coeff_map]; exact ⟨_, rfl⟩
    obtain ⟨t, ht, hαt⟩ := exists_near_mem_purelyInseparableClosure_of_roots_near (p := p) (r' := r') _ f ((minpoly.monic hα).map _)
      (by rw [hf, natDegree_map]; exact minpoly.natDegree_pos hα) hfK α hr.le
      (by rw [hrdef]; linarith) hroot
    refine ⟨t, ht, ?_⟩
    have e : x - t = (x - α) + (α - t) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by linarith) hαt)
  · push Not at hA
    exfalso
    obtain ⟨δ, hδ⟩ := hmaxi.onto (r / 2) (by positivity)
    have hδ0 : δ ≠ 0 := by intro h; rw [h, norm_zero] at hδ; linarith
    have htr : Transcendental K x := fun h => by
      have := hA x h.isIntegral; simp at this; linarith
    have htr2 : Transcendental K (x + δ) := fun h => by
      have := hA _ h.isIntegral
      rw [show x - (x + δ) = -δ by ring, norm_neg, hδ] at this; linarith
    have hpoly : ∀ h : K[X], ‖aeval (x + δ) h‖ = ‖aeval x h‖ := by
      intro h
      by_cases h0 : h = 0
      · simp [h0]
      set hP := h.map (algebraMap K P) with hhP
      have hsplit : C hP.leadingCoeff * (hP.roots.map fun a => X - C a).prod = hP :=
        C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
      have hev : ∀ y : P, aeval y h = hP.leadingCoeff * (hP.roots.map fun a => y - a).prod := by
        intro y
        rw [← eval_map_algebraMap, ← hhP]
        conv_lhs => rw [← hsplit]
        rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        congr 2
        apply Multiset.map_congr rfl
        intro a _; simp
      rw [hev, hev, norm_mul, norm_mul]
      congr 1
      apply norm_multiset_prod_map_congr
      intro a ha
      have hint : IsIntegral K a := by
        have hr0 := isRoot_of_mem_roots ha
        rw [IsRoot, hhP, eval_map_algebraMap] at hr0
        exact (IsAlgebraic.isIntegral ⟨h, h0, hr0⟩)
      have hxa := hA a hint
      rw [show x + δ - a = (x - a) + δ by ring]
      exact norm_add_eq_left_of_lt (by rw [hδ]; linarith)
    let e1 := RatFunc.algEquivOfTranscendental x htr
    let e2 := RatFunc.algEquivOfTranscendental (x + δ) htr2
    let σ : K⟮x⟯ →ₐ[K] P := (K⟮x + δ⟯.val).comp (e2.toAlgHom.comp e1.symm.toAlgHom)
    have hσ : ∀ z, ‖σ z‖ = ‖(z : P)‖ := by
      intro z
      obtain ⟨u, rfl⟩ := e1.surjective z
      have h1 := RatFunc.algEquivOfTranscendental_apply x htr u
      have h2 := RatFunc.algEquivOfTranscendental_apply (x + δ) htr2 u
      have h3 : σ (e1 u) = ((e2 u : K⟮x + δ⟯) : P) := by simp [σ]
      rw [h3, h2, h1, norm_div, norm_div, hpoly, hpoly]
    have hσx : σ (AdjoinSimple.gen K x) = x + δ := by
      simp [σ, e1, e2]
    obtain ⟨g, hg, hgK, hgz⟩ := ext K⟮x⟯ (card x) σ hσ
    have hgx := hx g hg hgK
    have := hgz (AdjoinSimple.gen K x)
    rw [hσx] at this
    have h4 : g x = x + δ := this
    rw [hgx] at h4
    exact hδ0 (by linear_combination -h4)

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end IsometricInvariantApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖t i‖ ≤ M) : ‖∑ i ∈ s, t i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}

noncomputable def monomialValue (w : Fin m → H) (I : Fin m →₀ ℕ) : H := I.prod fun j e => w j ^ e

lemma norm_monomialValue_le_one {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖monomialValue w I‖ ≤ 1 := by
  unfold monomialValue Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw j)

lemma evalTsum_eq_tsum (w : Fin m → H) (c : MvPowerSeries (Fin m) H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w c = ∑' I, coeff I c * monomialValue w I := rfl

lemma tendsToZeroCofinite_coeff_mul_monomialValue {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) {c : MvPowerSeries (Fin m) H}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : TendsToZeroCofinite fun I => coeff I c * monomialValue w I :=
  tendsToZeroCofinite_mul_of_norm_le hc (B := 1) (norm_monomialValue_le_one hw)

lemma summable_coeff_mul_monomialValue {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) {c : MvPowerSeries (Fin m) H}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : Summable fun I => coeff I c * monomialValue w I :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_coeff_mul_monomialValue hw hc)

noncomputable def truncFinset (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) H) :
    MvPolynomial (Fin m) H := ∑ I ∈ S, MvPolynomial.monomial I (coeff I c)

lemma coeff_truncFinset (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) H) (J : Fin m →₀ ℕ) :
    (truncFinset S c).coeff J = if J ∈ S then coeff J c else 0 := by
  classical
  unfold truncFinset
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma eval_truncFinset (w : Fin m → H) (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) H) :
    MvPolynomial.eval w (truncFinset S c) = ∑ I ∈ S, coeff I c * monomialValue w I := by
  unfold truncFinset
  rw [map_sum]
  simp [MvPolynomial.eval_monomial, monomialValue]

variable (P : Subfield H) (w : Fin m → H)

lemma norm_coeff_le_norm_evalTsum (hG : DeckTransformations.IsGaussVariables P w) {c : MvPowerSeries (Fin m) H} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hP : ∀ I, coeff I c ∈ P) (I0 : Fin m →₀ ℕ) : ‖coeff I0 c‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum w c‖ := by
  classical
  by_contra hlt
  push Not at hlt
  set ev := Desingularization.NonarchimedeanAnalysis.evalTsum w c
  set ε := (‖ev‖ + ‖coeff I0 c‖) / 2 with hε
  have hε1 : ‖ev‖ < ε := by rw [hε]; linarith
  have hε2 : ε < ‖coeff I0 c‖ := by rw [hε]; linarith
  have hεpos : 0 < ε := (norm_nonneg _).trans_lt hε1
  set S := (hc ε hεpos).toFinset ∪ {I0}
  have hS : ∀ I ∉ S, ‖coeff I c * monomialValue w I‖ ≤ ε := by
    intro I hI
    have : I ∉ (hc ε hεpos).toFinset := fun h => hI (Finset.mem_union_left _ h)
    rw [Set.Finite.mem_toFinset] at this
    simp only [Set.mem_ofPred_eq, not_le] at this
    rw [norm_mul]
    calc ‖coeff I c‖ * ‖monomialValue w I‖ ≤ ‖coeff I c‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_monomialValue_le_one hG.1 I) (norm_nonneg _)
      _ ≤ ε := by rw [mul_one]; exact this.le
  have htail := norm_tsum_sub_sum_le (summable_coeff_mul_monomialValue hG.1 hc) S hεpos.le hS
  have hgauss := hG.2 (truncFinset S c) (fun J => by
    rw [coeff_truncFinset]; split_ifs
    · exact hP J
    · exact P.zero_mem) I0
  rw [coeff_truncFinset, if_pos (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
    eval_truncFinset] at hgauss
  have h1 : ‖∑ I ∈ S, coeff I c * monomialValue w I‖ ≤ ε := by
    have e : ∑ I ∈ S, coeff I c * monomialValue w I = ev - (ev - ∑ I ∈ S, coeff I c * monomialValue w I) := by ring
    rw [e]
    exact (norm_sub_le_max _ _).trans (max_le hε1.le htail)
  linarith

lemma eq_of_evalTsum_eq (hG : DeckTransformations.IsGaussVariables P w) {c c' : MvPowerSeries (Fin m) H} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hc' : Desingularization.NonarchimedeanAnalysis.IsRestricted c') (hP : ∀ I, coeff I c ∈ P) (hP' : ∀ I, coeff I c' ∈ P)
    (h : Desingularization.NonarchimedeanAnalysis.evalTsum w c = Desingularization.NonarchimedeanAnalysis.evalTsum w c') : c = c' := by
  have h0 : Desingularization.NonarchimedeanAnalysis.evalTsum w (c - c') = 0 := by rw [evalTsum_sub hG.1 hc hc', h, sub_self]
  ext I
  have := norm_coeff_le_norm_evalTsum P w hG (isRestricted_sub hc hc') (fun I => by
    rw [map_sub]; exact P.sub_mem (hP I) (hP' I)) I
  rw [h0, norm_zero, map_sub] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}

noncomputable def integralTateSubring (P : Subfield H) (w : Fin m → H) (hw : ∀ j, ‖w j‖ ≤ 1) : Subring H where
  carrier := {y | DeckTransformations.MemTateAlgebra P w 1 y}
  one_mem' := by
    classical
    refine ⟨1, ?_, fun I => ?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one w⟩
    · simpa using (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin m) (1 : H))
    · rw [coeff_one]; split_ifs
      · exact ⟨P.one_mem, by simp⟩
      · exact ⟨P.zero_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc, hcP, rfl⟩ ⟨c', hc', hcP', rfl⟩
    refine ⟨c * c', isRestricted_mul hc hc', fun I => ?_, evalTsum_mul hw hc hc'⟩
    rw [coeff_mul]
    refine ⟨P.sum_mem fun x _ => P.mul_mem (hcP _).1 (hcP' _).1,
      norm_sum_le_of_forall_le _ _ zero_le_one fun x _ => ?_⟩
    rw [norm_mul]
    exact mul_le_one₀ (hcP _).2 (norm_nonneg _) (hcP' _).2
  zero_mem' := by
    refine ⟨0, fun δ hδ => by simp [not_le.2 hδ], fun I => ⟨by simp [P.zero_mem], by simp⟩,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero w⟩
  add_mem' := by
    rintro a b ⟨c, hc, hcP, rfl⟩ ⟨c', hc', hcP', rfl⟩
    refine ⟨c + c', isRestricted_add hc hc', fun I => ?_, evalTsum_add hw hc hc'⟩
    rw [map_add]
    exact ⟨P.add_mem (hcP I).1 (hcP' I).1,
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcP I).2 (hcP' I).2)⟩
  neg_mem' := by
    rintro a ⟨c, hc, hcP, rfl⟩
    refine ⟨-c, isRestricted_neg hc, fun I => ?_, ?_⟩
    · rw [map_neg, norm_neg]; exact ⟨P.neg_mem (hcP I).1, (hcP I).2⟩
    · have := evalTsum_sub hw (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin m) (0 : H)) hc
      rw [map_zero, zero_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, zero_sub] at this
      exact this

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
