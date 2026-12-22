module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.BoundedPowerSeries.ImagesClosure
public import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting

@[expose] public section

section GaussPoint

section SubfieldReduction

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

noncomputable abbrev subfieldValuationSubring {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) :=
  (NormedField.valuation (K := K')).valuationSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

lemma isReduction_map_subtype (G0 : MvPolynomial (Fin M) (subfieldValuationSubring K')) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((MvPolynomial.map (subfieldValuationSubring K').subtype G0 : MvPolynomial (Fin M) K') : MvPowerSeries (Fin M) K')
      (MvPolynomial.map (IsLocalRing.residue (subfieldValuationSubring K')) G0) := fun I =>
  ⟨G0.coeff I, by rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; rfl,
    by rw [MvPolynomial.coeff_map]⟩

lemma exists_lift_of_isReduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) :
    ∃ G0 : MvPolynomial (Fin M) (subfieldValuationSubring K'), MvPolynomial.map (subfieldValuationSubring K').subtype G0 = G ∧
      MvPolynomial.map (IsLocalRing.residue (subfieldValuationSubring K')) G0 = Gb := by
  classical
  choose a ha1 ha2 using h
  have hsupp : ∀ I, a I ≠ 0 → I ∈ G.support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.coeff_coe (R := K'), ← ha1 I]
    intro h0
    apply hI
    exact Subtype.ext h0
  let G0 : MvPolynomial (Fin M) (subfieldValuationSubring K') := ∑ I ∈ G.support, MvPolynomial.monomial I (a I)
  have hc : ∀ I, G0.coeff I = a I := fun I => by
    simp only [G0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hsupp I (Ne.symm hne))
  refine ⟨G0, ?_, ?_⟩
  · ext I
    rw [MvPolynomial.coeff_map, hc, ← MvPolynomial.coeff_coe (R := K'), ← ha1 I]
    rfl
  · ext I
    rw [MvPolynomial.coeff_map, hc, ha2]

lemma norm_evalCoeffField_map_subtype_le_one (hx : ∀ a, ‖x a‖ ≤ 1) (G0 : MvPolynomial (Fin M) (subfieldValuationSubring K')) :
    ‖evalCoeffField K' x (MvPolynomial.map (subfieldValuationSubring K').subtype G0)‖ ≤ 1 := by
  classical
  unfold evalCoeffField
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i))
  have := (G0.coeff d).2
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one] at this
  exact this

lemma evalCoeffField_mul (G H : MvPolynomial (Fin M) K') : evalCoeffField K' x (G * H) = evalCoeffField K' x G * evalCoeffField K' x H := by
  unfold evalCoeffField
  rw [MvPolynomial.eval₂_mul]

lemma evalCoeffField_add (G H : MvPolynomial (Fin M) K') : evalCoeffField K' x (G + H) = evalCoeffField K' x G + evalCoeffField K' x H := by
  unfold evalCoeffField
  rw [MvPolynomial.eval₂_add]

noncomputable def reductionIdeal (hx : ∀ a, ‖x a‖ ≤ 1) : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) where
  carrier := {Gb | ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalCoeffField K' x G‖ < 1}
  zero_mem' := ⟨0, by simpa using isReduction_map_subtype K' (0 : MvPolynomial (Fin M) (subfieldValuationSubring K')), by
    simp [evalCoeffField]⟩
  add_mem' := by
    rintro Gb Hb ⟨G, hG, hG1⟩ ⟨H, hH, hH1⟩
    obtain ⟨G0, rfl, rfl⟩ := exists_lift_of_isReduction K' hG
    obtain ⟨H0, rfl, rfl⟩ := exists_lift_of_isReduction K' hH
    refine ⟨MvPolynomial.map (subfieldValuationSubring K').subtype (G0 + H0), by
      rw [← map_add]; exact isReduction_map_subtype K' (G0 + H0), ?_⟩
    rw [map_add, evalCoeffField_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hG1 hH1)
  smul_mem' := by
    rintro Hb Gb ⟨G, hG, hG1⟩
    obtain ⟨G0, rfl, rfl⟩ := exists_lift_of_isReduction K' hG
    obtain ⟨H0, rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := (subfieldValuationSubring K'))) Hb
    refine ⟨MvPolynomial.map (subfieldValuationSubring K').subtype (H0 * G0), by
      rw [smul_eq_mul, ← map_mul]; exact isReduction_map_subtype K' (H0 * G0), ?_⟩
    rw [map_mul, evalCoeffField_mul, norm_mul]
    calc _ ≤ 1 * ‖evalCoeffField K' x (MvPolynomial.map (subfieldValuationSubring K').subtype G0)‖ :=
          mul_le_mul_of_nonneg_right (norm_evalCoeffField_map_subtype_le_one K' x hx H0) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hG1

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

end SubfieldReduction

section UncountableCoefficientBound

open Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_coeff_ne_zero_forall_norm_coeff_le {r : ℕ} (G : MvPolynomial (Fin r) P) (hG : G ≠ 0) :
    ∃ I0, G.coeff I0 ≠ 0 ∧ ∀ I, ‖G.coeff I‖ ≤ ‖G.coeff I0‖ := by
  classical
  have hne : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hG (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨I0, hI0, hmax⟩ := G.support.exists_max_image (fun I => ‖G.coeff I‖) hne
  refine ⟨I0, MvPolynomial.mem_support_iff.1 hI0, fun I => ?_⟩
  by_cases hI : I ∈ G.support
  · exact hmax I hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact norm_nonneg _

lemma exists_map_subtype_eq_of_coeff_mem {R : Type u} [CommRing R] {r : ℕ} (A : Subring R)
    (G : MvPolynomial (Fin r) R)
    (h : ∀ I, G.coeff I ∈ A) :
    ∃ G2 : MvPolynomial (Fin r) A, MvPolynomial.map A.subtype G2 = G := by
  classical
  refine ⟨∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, h I⟩, ?_⟩
  ext I
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hI
  · rfl
  · rw [map_zero, MvPolynomial.notMem_support_iff.1 hI]

theorem exists_uncountable_set_norm_coeff_le_norm_eval (F : Subfield P) (hF : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    ∃ S' : Set P, ¬ S'.Countable ∧ (∀ z ∈ S', ‖z‖ = 1) ∧ ∀ (r : ℕ) (z : Fin r → P),
      Function.Injective z → (∀ s, z s ∈ S') → ∀ G : MvPolynomial (Fin r) P, (∀ I, G.coeff I ∈ F) →
        ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval z G‖ := by
  classical
  set A : Subring P := F.toSubring ⊓ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).toSubring with hA
  have hAO : ∀ y : A, (A.subtype y : P) ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun y => (Subring.mem_inf.1 y.2).2
  let ι' : A →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := A.subtype.codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) hAO
  let res : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
  let R0 : Subring (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := (res.comp ι').range
  let ρ0 : A →+* R0 := (res.comp ι').rangeRestrict
  have hAF : #A ≤ #F :=
    mk_le_of_injective (f := fun y : A => (⟨y.1, (Subring.mem_inf.1 y.2).1⟩ : F))
      fun y y' h => by
        apply Subtype.ext
        have := congrArg Subtype.val h
        exact this
  have hR0 : #R0 < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    ((mk_le_of_surjective (RingHom.rangeRestrict_surjective (res.comp ι'))).trans hAF).trans_lt hF
  have : FaithfulSMul R0 (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    (faithfulSMul_iff_algebraMap_injective R0 (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).2 Subtype.val_injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis R0 (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  have hBunc : ¬ B.Countable := by
    intro hc
    have := hB.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin R0 (Set.range ((↑) : B → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    have h2 := Algebra.cardinalMk_adjoin_le R0 (Set.range ((↑) : B → Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    have h3 : #(Set.range ((↑) : B → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ≤ ℵ₀ := by
      rw [Subtype.range_coe]
      exact hc.le_aleph0
    have : #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
      refine h1.trans_lt (max_lt (h2.trans_lt ?_) h0)
      exact sup_lt_iff.2 ⟨sup_lt_iff.2 ⟨hR0, h3.trans_lt h0⟩, h0⟩
    exact lt_irrefl _ this
  have hsurj : Function.Surjective res := IsLocalRing.residue_surjective
  let a : Desingularization.NonarchimedeanAnalysis.NormResidueField P → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := Function.surjInv hsurj
  have ha : ∀ y, res (a y) = y := Function.surjInv_eq hsurj
  have hBne : ∀ b : B, (b : Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≠ 0 := fun b hb => by
    have h := hB.1
    unfold AlgebraicIndependent at h
    exact MvPolynomial.X_ne_zero b (h (by rw [MvPolynomial.aeval_X, map_zero]; exact hb))
  have hnorm : ∀ w : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P, res w ≠ 0 → ‖(w : P)‖ = 1 := fun w hw =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff w).1 ((IsLocalRing.residue_ne_zero_iff_isUnit w).1 hw)
  let f : B → P := fun b => ((a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)
  have hfinj : Function.Injective f := fun b b' h => by
    have h1 : a b = a b' := Subtype.ext h
    apply Subtype.ext
    rw [← ha b, ← ha b', h1]
  refine ⟨Set.range f, fun hc => hBunc ?_, ?_, ?_⟩
  · have : Countable (Set.range f) := hc.to_subtype
    have h2 : Countable B :=
      Function.Injective.countable (f := Set.rangeFactorization f)
        (fun x y h => hfinj (congrArg (fun t : Set.range f => (t : P)) h))
    exact Set.countable_coe_iff.1 h2
  · rintro _ ⟨b, rfl⟩
    exact hnorm _ (by rw [ha]; exact hBne b)
  · intro r z hz hzS G hCoeffMem I
    choose bs hbs using hzS
    have hbsinj : Function.Injective bs := fun s s' h => hz (by rw [← hbs s, ← hbs s', h])
    by_cases hG0 : G = 0
    · simp [hG0]
    obtain ⟨I0, hI0, hmax⟩ := exists_coeff_ne_zero_forall_norm_coeff_le G hG0
    set c := G.coeff I0
    set G' := MvPolynomial.C c⁻¹ * G with hG'
    have hG'c : ∀ J, G'.coeff J = c⁻¹ * G.coeff J := fun J => MvPolynomial.coeff_C_mul _ _ _
    have hG'A : ∀ J, G'.coeff J ∈ A := fun J => by
      rw [hG'c]
      refine Subring.mem_inf.2 ⟨F.mul_mem (F.inv_mem (hCoeffMem I0)) (hCoeffMem J), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 ?_⟩
      rw [norm_mul, norm_inv]
      exact inv_mul_le_one_of_le₀ (hmax J) (norm_nonneg _)
    obtain ⟨G2, hG2⟩ := exists_map_subtype_eq_of_coeff_mem A G' hG'A
    let w : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := MvPolynomial.eval₂ ι' (fun s => a (bs s)) G2
    have hw : (w : P) = MvPolynomial.eval z G' := by
      rw [← hG2, MvPolynomial.eval_map]
      have := MvPolynomial.eval₂_comp_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype ι' (fun s => a (bs s)) G2
      refine this.trans ?_
      congr 1
      funext s
      exact hbs s
    have hres : res w =
        MvPolynomial.aeval (fun s => ((bs s : B) : Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (MvPolynomial.map ρ0 G2) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have := MvPolynomial.eval₂_comp_left res ι' (fun s => a (bs s)) G2
      refine this.trans ?_
      congr 1
      funext s
      exact ha _
    have hc1 : G2.coeff I0 = 1 := by
      apply Subtype.ext
      have := congrArg (AddMonoidAlgebra.coeff · I0) hG2
      rw [MvPolynomial.coeff_map, hG'c] at this
      rw [show ((G2.coeff I0 : A) : P) = A.subtype (G2.coeff I0) from rfl, this,
        inv_mul_cancel₀ hI0]
      rfl
    have hne : MvPolynomial.map ρ0 G2 ≠ 0 := fun h => by
      have := congrArg (AddMonoidAlgebra.coeff · I0) h
      rw [MvPolynomial.coeff_map, hc1, map_one, MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
      exact one_ne_zero this
    have hind : AlgebraicIndependent R0 (fun s => ((bs s : B) : Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := hB.1.comp bs hbsinj
    unfold AlgebraicIndependent at hind
    have hw0 : res w ≠ 0 := fun h => hne (hind (by rw [← hres, h, map_zero]))
    have hw1 : ‖MvPolynomial.eval z G'‖ = 1 := by
      rw [← hw]
      exact hnorm w hw0
    have hev : MvPolynomial.eval z G' = c⁻¹ * MvPolynomial.eval z G := by
      rw [hG', map_mul, MvPolynomial.eval_C]
    have hc0 : c ≠ 0 := hI0
    have key : ‖MvPolynomial.eval z G‖ = ‖c‖ := by
      have h2 : MvPolynomial.eval z G = c * MvPolynomial.eval z G' := by
        rw [hev, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rw [h2, norm_mul, hw1, mul_one]
    rw [key]
    exact hmax I

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

end UncountableCoefficientBound

section GaussPoint

open Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_mvPolynomial_fin_one_eval_eq (G : Polynomial P) : ∃ Gm : MvPolynomial (Fin 1) P, (∀ I, Gm.coeff I = G.coeff (I 0)) ∧
    ∀ z0 : P, MvPolynomial.eval (fun _ => z0) Gm = G.eval z0 := by
  classical
  refine ⟨∑ n ∈ G.support, MvPolynomial.monomial (Finsupp.single (0 : Fin 1) n) (G.coeff n), ?_, ?_⟩
  · intro I
    have hI : I = Finsupp.single 0 (I 0) := by
      refine Finsupp.ext fun j => ?_
      fin_cases j; simp
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (I 0)]
    · rw [if_pos hI.symm]
    · intro n _ hn
      rw [if_neg]
      intro h; apply hn
      have := congrArg (fun J : Fin 1 →₀ ℕ => J 0) h
      simpa using this
    · intro h
      rw [Polynomial.notMem_support_iff.1 h]; simp
  · intro z0
    rw [map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)]

theorem hasGaussPoints_of_card_lt {k : Type u} [Field k] [Algebra k P] (N : Set P) (hk : ∀ c : k, algebraMap k P c ∈ N)
    (hN : Cardinal.mk N < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : HasGaussPoints k N := by
  intro S hS
  set F : Subfield P := (IntermediateField.adjoin k S).toSubfield
  have hk' : Cardinal.mk k ≤ Cardinal.mk N :=
    mk_le_of_injective (f := fun c : k => (⟨algebraMap k P c, hk c⟩ : N))
      fun c c' h => (algebraMap k P).injective (congrArg (fun t : N => (t : P)) h)
  have hF : Cardinal.mk F < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have h1 := IntermediateField.cardinalMk_adjoin_le (F := k) S
    exact lt_of_le_of_lt h1 (sup_lt_iff.2 ⟨sup_lt_iff.2 ⟨hk'.trans_lt hN,
      hS.trans_lt (add_lt_of_lt h0.le hN h0)⟩, h0⟩)
  obtain ⟨S', hunc, hn1, hg⟩ := exists_uncountable_set_norm_coeff_le_norm_eval F hF h0
  refine ⟨⟨S', hunc, fun r z hz hzS G hG => hg r z hz hzS G hG⟩, ?_⟩
  obtain ⟨z0, hz0⟩ : S'.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hunc (h ▸ Set.countable_empty)
  refine ⟨z0, hn1 z0 hz0, fun G hG i => ?_⟩
  obtain ⟨Gm, hc, he⟩ := exists_mvPolynomial_fin_one_eval_eq G
  have := hg 1 (fun _ => z0) (fun a b _ => Subsingleton.elim a b) (fun _ => hz0) Gm
    (fun I => by rw [hc]; exact hG _) (Finsupp.single 0 i)
  rwa [hc, he, Finsupp.single_eq_same] at this

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

end GaussPoint

end GaussPoint

section CoefficientFieldTaylor

open MvPowerSeries Topology
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j)

lemma norm_baseCoords_le_one (i : Fin j) : ‖((T.u i : T.K') : P)‖ ≤ 1 :=
  (T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma norm_coeff_baseSeries_le_one (i : Fin j) (I : Fin n ⊕ Fin n' →₀ ℕ) : ‖coeff I (T.st i)‖ ≤ 1 := by
  classical
  rw [T.st_eq, map_sub, coeff_C]
  split_ifs with hI
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor, sub_self, norm_zero]
    exact zero_le_one
  · rw [sub_zero]
    exact (T.norm_coeff_taylor_le _ I).trans (norm_baseCoords_le_one T i)

lemma constantCoeff_baseSeries (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasSubst_baseSeries : HasSubst T.st := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T)

noncomputable def substBaseSeries : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict (((MvPowerSeries.substAlgHom (hasSubst_baseSeries T)).comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val).toRingHom)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) fun f => by
      show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.substAlgHom (hasSubst_baseSeries T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [MvPowerSeries.substAlgHom_apply]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst_of_norm_coeff_le_one (norm_coeff_baseSeries_le_one T) (constantCoeff_baseSeries T) f.2

lemma coe_substBaseSeries (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : (substBaseSeries T f : MvPowerSeries (Fin n ⊕ Fin n') P) = subst T.st (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  show MvPowerSeries.substAlgHom (hasSubst_baseSeries T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [MvPowerSeries.substAlgHom_apply]

noncomputable def taylorBdd : T.KK →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict T.taylor (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) fun x => ⟨‖(x : P)‖, T.norm_coeff_taylor_le x⟩

lemma coe_taylorBdd (x : T.KK) : (taylorBdd T x : MvPowerSeries (Fin n ⊕ Fin n') P) = T.taylor x := rfl

lemma norm_taylorBdd_le (x : T.KK) : ‖taylorBdd T x‖ ≤ ‖(x : P)‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (T.norm_coeff_taylor_le x)

noncomputable def taylorBddOfEmbedding : K →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  (taylorBdd T).comp (RingHom.codRestrict (η : K →+* P) T.KK T.L_le)

lemma taylorBddOfEmbedding_apply (g : K) : taylorBddOfEmbedding T g = taylorBdd T ⟨η g, T.L_le g⟩ := rfl

section
variable (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)

instance instCharPK' : CharP T.K' p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff P p x, ← map_natCast T.K'.subtype x,
      map_eq_zero_iff _ Subtype.val_injective]

noncomputable def coeffFieldTaylor : T.K' →+* MvPowerSeries (Fin j) T.K' :=
  (hTay T.K' (Fin j) T.u T.opb).exists.choose

lemma isTaylorMap_coeffFieldTaylor : Desingularization.LogResolution.FiberSystems.IsTaylorMap T.u (coeffFieldTaylor T hTay) := (hTay T.K' (Fin j) T.u T.opb).exists.choose_spec

noncomputable def coeffFieldTaylorAmbient : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (MvPowerSeries.map T.K'.subtype).comp (coeffFieldTaylor T hTay)

lemma coeff_coeffFieldTaylorAmbient (x : T.K') (I : Fin j →₀ ℕ) : coeff I (coeffFieldTaylorAmbient T hTay x) = ((coeff I (coeffFieldTaylor T hTay x) : T.K') : P) := by
  rw [coeffFieldTaylorAmbient, RingHom.comp_apply, coeff_map]; rfl

lemma norm_coeff_coeffFieldTaylorAmbient_le (x : T.K') (I : Fin j →₀ ℕ) : ‖coeff I (coeffFieldTaylorAmbient T hTay x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_coeffFieldTaylorAmbient]; exact (isTaylorMap_coeffFieldTaylor T hTay).le x I

lemma constantCoeff_coeffFieldTaylorAmbient (x : T.K') : constantCoeff (coeffFieldTaylorAmbient T hTay x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffFieldTaylorAmbient, coeff_zero_eq_constantCoeff_apply,
    (isTaylorMap_coeffFieldTaylor T hTay).const]

lemma coeffFieldTaylorAmbient_baseCoords (i : Fin j) : coeffFieldTaylorAmbient T hTay (T.u i) = C ((T.u i : T.K') : P) + X i := by
  rw [coeffFieldTaylorAmbient, RingHom.comp_apply, (isTaylorMap_coeffFieldTaylor T hTay).gen, map_add, map_C, map_X]; rfl

noncomputable def coeffFieldTaylorBdd : T.K' →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  RingHom.codRestrict (coeffFieldTaylorAmbient T hTay) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun x => ⟨‖(x : P)‖, norm_coeff_coeffFieldTaylorAmbient_le T hTay x⟩

lemma coe_coeffFieldTaylorBdd (x : T.K') : (coeffFieldTaylorBdd T hTay x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeffFieldTaylorAmbient T hTay x := rfl

lemma constantCoeff_subst_baseSeries (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (subst T.st f) = constantCoeff f := by
  have h : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have hs := hasSubst_baseSeries T
  conv_lhs => rw [h]
  rw [← MvPowerSeries.substAlgHom_apply hs, map_add, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, subst_C, map_add,
    constantCoeff_C, constantCoeff_subst_eq_zero hs (constantCoeff_baseSeries T) (by rw [map_sub, constantCoeff_C, sub_self]),
    add_zero]

theorem taylor_eq_subst_coeffFieldTaylorAmbient (x : T.K') : T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (coeffFieldTaylorAmbient T hTay x) := by
  have hs := hasSubst_baseSeries T
  let φ₁ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylor.comp (Subfield.inclusion T.le₂)
  let φ₂ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (MvPowerSeries.substAlgHom hs).toRingHom.comp (coeffFieldTaylorAmbient T hTay)
  have h := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.ringHom_ext_of_isOrthonormalPBasis (Q := P) T.u T.opb φ₁ φ₂ (fun y => by
      show constantCoeff (T.taylor _) = constantCoeff (MvPowerSeries.substAlgHom hs (coeffFieldTaylorAmbient T hTay y))
      rw [T.constantCoeff_taylor, MvPowerSeries.substAlgHom_apply, constantCoeff_subst_baseSeries, constantCoeff_coeffFieldTaylorAmbient]; rfl) (fun i => by
      show T.taylor _ = MvPowerSeries.substAlgHom hs (coeffFieldTaylorAmbient T hTay (T.u i))
      rw [MvPowerSeries.substAlgHom_apply, coeffFieldTaylorAmbient_baseCoords, ← MvPowerSeries.substAlgHom_apply hs, map_add, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.substAlgHom_apply, subst_C, subst_X hs]
      have := T.st_eq i
      rw [this]; ring_nf; rfl)
  have := congrArg (fun φ => φ x) h
  simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_apply] at this
  exact this

end
end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

end CoefficientFieldTaylor

section BoundedSeriesRestriction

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

end BoundedSeriesRestriction

open MvPowerSeries Topology Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring Desingularization.PolydiscAutomorphisms.SubstitutionInverse

universe u
namespace Desingularization.LogResolution.AnalyticFrames

theorem existsFramedSeriesSettingOfSetting_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) : ExistsFramedSeriesSettingOfSetting k p := by
  intro K P _ _ _ _ _ _ v η n n' j T _ _ _ hBig F hOrth hConst hTens
  have : CompleteSpace P := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete hBig.sph
  have hxA : ∀ a, F.x a ∈ generatedClosedSubring T := fun a => by
    rw [F.x_eq a]
    refine Subring.le_topologicalClosure _ (Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ ?_)
    · exact Subring.subset_closure (Or.inl (F.A_mem a l))
    · exact Subring.subset_closure (Or.inr ⟨F.h l, rfl⟩)
  have hK'A : T.K'.toSubring ≤ generatedClosedSubring T := fun y hy =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hy))
  have hLA : ∀ g, η g ∈ generatedClosedSubring T := fun g =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨g, rfl⟩))
  let U : FramedSeriesSetting k p η j :=
    { big := hBig
      P₀ := T.P₀
      K' := T.K'
      N := T.KK
      AA := generatedClosedSubring T
      scal := ⟨T.P₀_perf, T.P₀_onto⟩
      P₀_k := T.P₀_k
      le₁ := T.le₁
      le₂ := fun y hy => mem_ambientField_of_mem_generatedClosedSubring T hy
      hL := hLA
      closedN := T.closed
      sph := T.sph
      tens := hTens
      u := T.u
      opb := T.opb
      bigN := hasGaussPoints_of_card_lt (T.KK : Set P) (fun c => T.le₂ (T.le₁ (T.P₀_k c))) T.small.1 T.small.2
      small := ⟨T.small.2, T.small.1⟩
      const := hConst
      M := F.M
      h := F.h
      A := F.A
      A_mem := F.A_mem
      diag := F.diag
      tri := F.tri
      x := F.x
      x_eq := F.x_eq
      orth := F.orth
      aff := ⟨fun a => ⟨hxA a, F.x_le a⟩, Subring.isClosed_topologicalClosure _, hK'A, F.aff⟩
      I := reductionIdeal T.K' F.x F.x_le
      I_eq := fun Gb => Iff.rfl
      OO := bddSeriesSubring T
      cO := (Subring.isClosed_topologicalClosure _).completeSpace_coe
      O := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P
      O_eq := fun f => Iff.rfl
      jA := taylorToSubring T hTay
      jO := substBaseSeriesToSubring T
      taylor := coeffFieldTaylorBdd T hTay
      constantCoeff_taylor := constantCoeff_coeffFieldTaylorAmbient T hTay
      taylor_baseCoords := coeffFieldTaylorAmbient_baseCoords T hTay
      norm_coeff_taylor_le := norm_coeff_coeffFieldTaylorAmbient_le T hTay
      compat := fun g => Subtype.ext (Subtype.ext (by
        rw [coe_taylorToSubring, coe_substBaseSeriesToSubring, coe_taylorBdd, coe_substBaseSeries, coe_coeffFieldTaylorBdd]
        exact taylor_eq_subst_coeffFieldTaylorAmbient T hTay g))
      orthO := fun s m hm1 horth c ρ hρ => norm_sum_mul_taylorToSubring_le_iff_supNorm_le T hTay hOrth hBig s m hm1 horth c ρ hρ
      dense := fun f ε hε => by
        have hf : (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) ∈ closure (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBaseSeries T) (taylorBddOfEmbedding T) : Set _) := f.2
        obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 hf ε hε
        obtain ⟨s, c, g, rfl⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_sum_eq_of_mem_imagesSubring _ _ hr
        refine ⟨s, c, g, ?_⟩
        have hco : (bddSeriesSubring T).subtype (∑ i, substBaseSeriesToSubring T (c i) * taylorToSubring T hTay ⟨η (g i), hLA (g i)⟩) =
            ∑ i, substBaseSeries T (c i) * taylorBddOfEmbedding T (g i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]; rfl
        show ‖(f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) - (bddSeriesSubring T).subtype _‖ < ε
        rw [hco, ← dist_eq_norm]; exact hd }
  have hFrom : U.BuiltFrom T F :=
    { P₀ := rfl
      K' := rfl
      N := rfl
      AA := rfl
      M := rfl
      u := fun i => rfl
      h := fun a => rfl
      A := fun a l => rfl
      e := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P).val.toRingHom.comp (bddSeriesSubring T).subtype
      e_iso := fun f => ⟨(f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P).2, rfl⟩
      e_A := fun y hy => rfl
      e_O := fun c => coe_substBaseSeries T c
      act := fun g τ σ hg hτ hdet hσ hσ0 htay hst => by
        obtain ⟨H, hHn, hHe⟩ := exists_ringEquiv_bddSeriesSubring_eq_subst_map T g τ σ hg.1 hτ hdet hσ hσ0 htay hst
        refine ⟨H, ⟨hHn, fun g' => ?_, hσ, hσ0, fun c c' hc => ?_⟩, hHe⟩
        · apply Subtype.ext; apply Subtype.ext
          rw [hHe]; exact htay g'
        · apply Subtype.ext; apply Subtype.ext
          rw [hHe]
          change subst τ (map (g : P →+* P) ((substBaseSeriesToSubring T c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries _ P)) =
            ((substBaseSeriesToSubring T c' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries _ P)
          rw [coe_substBaseSeriesToSubring, coe_substBaseSeriesToSubring, coe_substBaseSeries, coe_substBaseSeries,
            subst_map_subst_baseSeries T (fun m => (hτ m).2) (g : P →+* P) hσ0 hst, hc] }
  refine ⟨U, ⟨hFrom⟩, fun g hg => ?_⟩
  have hg' : IsIsometryFixing (Set.range fun h => (bigIsometricExtensionSelf hBig).i (η h)) g :=
    ⟨hg.1, fun x hx => hg.2 x (by obtain ⟨h, rfl⟩ := hx; exact ⟨h, rfl⟩)⟩
  obtain ⟨τ, σ, hτ, hdet, hσ, hσ0, htay, hst⟩ := T.act (bigIsometricExtensionSelf hBig) g hg'
  obtain ⟨H, hH, -⟩ := hFrom.act g τ σ hg hτ hdet hσ hσ0 (fun h => htay h) (fun i => hst i)
  exact ⟨H, σ, hH, trivial⟩

end Desingularization.LogResolution.AnalyticFrames
