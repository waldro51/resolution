module

public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.UniformizationStates.ArcSeriesEvaluation
public import Desingularization.LogResolution.AdditivePolynomials.DeckGroupAction

@[expose] public section

section NormResidueField

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev valuationSubring (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_valuationSubring_iff {x : E} : x ∈ valuationSubring E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_valuationSubring_iff_norm_eq_one (a : valuationSubring E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : valuationSubring E) : E)‖ ≤ 1 := mem_valuationSubring_iff.1 (w : valuationSubring E).2
    have h2 : ‖(((w⁻¹ : (valuationSubring E)ˣ) : valuationSubring E) : E)‖ ≤ 1 := mem_valuationSubring_iff.1 ((w⁻¹ : (valuationSubring E)ˣ) : valuationSubring E).2
    have h3 : ((w : valuationSubring E) : E) * (((w⁻¹ : (valuationSubring E)ˣ) : valuationSubring E) : E) = 1 := by
      calc _ = (((w : valuationSubring E) * ((w⁻¹ : (valuationSubring E)ˣ) : valuationSubring E) : valuationSubring E) : E) := rfl
        _ = ((1 : valuationSubring E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : valuationSubring E) : E), norm_nonneg (((w⁻¹ : (valuationSubring E)ˣ) : valuationSubring E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ valuationSubring E := mem_valuationSubring_iff.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma residue_valuationSubring_eq_zero_iff (a : valuationSubring E) : IsLocalRing.residue (valuationSubring E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_valuationSubring_iff_norm_eq_one]
  have := mem_valuationSubring_iff.1 a.2
  exact ⟨fun h => lt_of_le_of_ne this h, fun h => ne_of_lt h⟩

lemma norm_le_one_of_monic_eval_eq_zero {q : Polynomial (valuationSubring E)} (hq : q.Monic) {x : E}
    (hx : (q.map (valuationSubring E).subtype).eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  set n := q.natDegree
  have hq1 : (q.map (valuationSubring E).subtype).Monic := hq.map _
  have hn : (q.map (valuationSubring E).subtype).natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective (valuationSubring E).subtype_injective _
  rw [Polynomial.eval_eq_sum_range, hn] at hx
  rw [Finset.sum_range_succ] at hx
  have hlead : (q.map (valuationSubring E).subtype).coeff n = 1 := by
    rw [← hn]; exact hq1
  rw [hlead, one_mul] at hx
  have hbig : ∀ i ∈ Finset.range n, ‖(q.map (valuationSubring E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    intro i hi
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖((q.coeff i : valuationSubring E) : E)‖ ≤ 1 := mem_valuationSubring_iff.1 (q.coeff i).2
    calc ‖((q.coeff i : valuationSubring E) : E)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ i := one_mul _
      _ < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (lt_trans one_pos hlt) _
  have hsum : ‖∑ i ∈ Finset.range n, (q.map (valuationSubring E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Finset.eq_empty_or_nonempty (Finset.range n) with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact hpos
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _
        (fun i => ‖(q.map (valuationSubring E).subtype).coeff i * x ^ i‖) hne
      exact lt_of_le_of_lt
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax) (hbig j hj)
  have : x ^ n = -∑ i ∈ Finset.range n, (q.map (valuationSubring E).subtype).coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
  have h2 := congrArg norm this
  rw [norm_neg, norm_pow] at h2
  linarith

lemma isAlgClosed_normResidueField [IsAlgClosed E] : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField E) := by
  refine IsAlgClosed.of_exists_root _ (fun q hq hirr => ?_)
  have hl : q ∈ Polynomial.lifts (IsLocalRing.residue (valuationSubring E)) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hdeg1 : (q0.map (valuationSubring E).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (valuationSubring E).subtype_injective, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg1
  have hx1 := norm_le_one_of_monic_eval_eq_zero hmon hx
  refine ⟨IsLocalRing.residue (valuationSubring E) ⟨x, mem_valuationSubring_iff.2 hx1⟩, ?_⟩
  have h0 : q0.eval (⟨x, mem_valuationSubring_iff.2 hx1⟩ : valuationSubring E) = 0 := by
    apply (valuationSubring E).subtype_injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

noncomputable def residue (x : E) : Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (valuationSubring E) ⟨x, mem_valuationSubring_iff.2 h⟩ else 0

lemma residue_coe (a : valuationSubring E) : residue (a : E) = IsLocalRing.residue (valuationSubring E) a := by
  rw [residue, dif_pos (mem_valuationSubring_iff.1 a.2)]

lemma residue_add {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have := residue_coe (E := E) (⟨x, mem_valuationSubring_iff.2 hx⟩ + ⟨y, mem_valuationSubring_iff.2 hy⟩)
  rw [map_add, ← residue_coe, ← residue_coe] at this
  exact this

lemma residue_mul {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have := residue_coe (E := E) (⟨x, mem_valuationSubring_iff.2 hx⟩ * ⟨y, mem_valuationSubring_iff.2 hy⟩)
  rw [map_mul, ← residue_coe, ← residue_coe] at this
  exact this

lemma residue_neg {x : E} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  have := residue_coe (E := E) (-⟨x, mem_valuationSubring_iff.2 hx⟩)
  rw [map_neg, ← residue_coe] at this
  exact this

lemma residue_sub {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, ← sub_eq_add_neg]

lemma residue_one : residue (1 : E) = 1 := by
  have := residue_coe (E := E) 1
  rw [map_one] at this; exact this

lemma residue_zero : residue (0 : E) = 0 := by
  have := residue_coe (E := E) 0
  rw [map_zero] at this; exact this

lemma residue_pow {x : E} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

lemma residue_eq_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  have := residue_coe (E := E) ⟨x, mem_valuationSubring_iff.2 hx⟩
  rw [this, residue_valuationSubring_eq_zero_iff]

lemma residue_eq_zero_of_norm_lt_one {x : E} (hx : ‖x‖ < 1) : residue x = 0 := (residue_eq_zero_iff hx.le).2 hx

lemma residue_eq_residue_iff {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))

lemma residue_ne_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residue x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, residue_eq_zero_iff hx]
  exact ⟨fun h => le_antisymm hx (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

lemma exists_norm_le_one_residue_eq (c : Desingularization.NonarchimedeanAnalysis.NormResidueField E) : ∃ x : E, ‖x‖ ≤ 1 ∧ residue x = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, mem_valuationSubring_iff.1 a.2, residue_coe a⟩

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self _ _)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ s, f i) = ∏ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_mul (h a (Finset.mem_insert_self _ _)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i hi => h i (Finset.mem_insert_of_mem hi)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

def valuationSubringMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : valuationSubring E →+* valuationSubring E where
  toFun a := ⟨g a, mem_valuationSubring_iff.2 (by rw [hg]; exact mem_valuationSubring_iff.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomValuationSubringMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : IsLocalHom (valuationSubringMap g hg) := by
  refine ⟨fun a ha => ?_⟩
  rw [isUnit_valuationSubring_iff_norm_eq_one] at ha ⊢
  simpa [valuationSubringMap, hg] using ha

noncomputable def residueFieldMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  IsLocalRing.ResidueField.map (valuationSubringMap g hg)

lemma residueFieldMap_residue (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : E) : residueFieldMap g hg (residue x) = residue (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · have h1 := residue_coe (E := E) ⟨x, mem_valuationSubring_iff.2 hx⟩
    have h2 := residue_coe (E := E) (valuationSubringMap g hg ⟨x, mem_valuationSubring_iff.2 hx⟩)
    simp only at h1 h2
    rw [h1, residueFieldMap, IsLocalRing.ResidueField.map_residue, ← h2]; rfl
  · have hx' : ¬ ‖g x‖ ≤ 1 := by rwa [hg]
    rw [residue, dif_neg hx, residue, dif_neg hx', map_zero]

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end NormResidueField

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries (Fin m) P) := fun ε hε => by
  convert Set.finite_empty using 1; ext I; simp [not_le.2 hε]

lemma isRestricted_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := fun ε hε => by
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI ⊢
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  exact absurd hI (not_le.2 ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)))

lemma isRestricted_smul (c : P) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact isRestricted_zero
  intro ε hε
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine (hf (ε / ‖c‖) (div_pos hε hc')).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul] at hI ⊢
  rw [div_le_iff₀ hc']; linarith [mul_comm ‖c‖ ‖coeff I f‖]

lemma isRestricted_neg {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := by
  have := isRestricted_smul (-1 : P) hf; simpa using this

lemma isRestricted_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f - g) := by rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isRestricted_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isRestricted_coe_mvPolynomial (q : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (q : MvPowerSeries (Fin m) P) := fun ε hε => by
  refine (q.support.finite_toSet).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  simp only [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at hI; linarith

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖ ≤ C :=
    ⟨∑ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖, fun I hI =>
      Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI⟩
  refine ⟨max C 1, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖
  · exact (hC I (by simpa using hI)).trans (le_max_left _ _)
  · exact (le_of_lt (not_le.1 hI)).trans (le_max_right _ _)

lemma exists_norm_coeff_eq_supNorm {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hne : f ≠ 0) :
    ∃ I, ‖coeff I f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, coeff J f ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPowerSeries.ext fun J => by simpa using h J)
  have hpos : 0 < ‖coeff J f‖ := norm_pos_iff.2 hJ
  set S := (hf _ hpos).toFinset
  have hJS : J ∈ S := by simp [S]
  obtain ⟨I, hI, hmax⟩ := S.exists_max_image (fun I => ‖coeff I f‖) ⟨J, hJS⟩
  refine ⟨I, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun K => ?_)⟩
  by_cases hK : K ∈ S
  · exact hmax K hK
  · have : ‖coeff K f‖ < ‖coeff J f‖ := by simpa [S] using hK
    exact this.le.trans (hmax J hJS)

variable [CompleteSpace P]

lemma summable_coeff_mul_monomialEval {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : Summable fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm
  intro ε hε
  refine (hf ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, norm_mul] at hI ⊢
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I
  rw [one_pow] at this
  nlinarith [norm_nonneg (coeff I f), norm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I)]

lemma evalTsum_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.evalTsum a (f + g) = Desingularization.NonarchimedeanAnalysis.evalTsum a f + Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_add, add_mul]
  exact (summable_coeff_mul_monomialEval hf ha).tsum_add (summable_coeff_mul_monomialEval hg ha)

lemma evalTsum_smul (c : P) {f : MvPowerSeries (Fin m) P} {a : Fin m → P} :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (c • f) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma evalTsum_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) {a : Fin m → P} (ha : ∀ l, ‖a l‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, evalTsum_add (h b (Finset.mem_insert_self _ _))
      (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)) ha,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma evalTsum_sum_smul {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries (Fin m) P)
    (h : ∀ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f s)) {a : Fin m → P} (ha : ∀ l, ‖a l‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) := by
  rw [evalTsum_sum _ _ (fun s _ => isRestricted_smul _ (h s)) ha]
  simp only [evalTsum_smul]

lemma evalTsum_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.evalTsum a (f - g) = Desingularization.NonarchimedeanAnalysis.evalTsum a f - Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  have h := evalTsum_add hf (isRestricted_neg hg) ha
  rw [← sub_eq_add_neg] at h
  rw [h, sub_eq_add_neg]
  congr 1
  have := evalTsum_smul (-1 : P) (f := g) (a := a)
  simpa using this

end

section
variable {m : ℕ} {P : Type u} [NormedField P]

lemma evalTsum_zero_eq_constantCoeff (f : MvPowerSeries (Fin m) P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin m → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin m → P) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hl) (by simp [hl])
    rw [this, mul_zero]

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
