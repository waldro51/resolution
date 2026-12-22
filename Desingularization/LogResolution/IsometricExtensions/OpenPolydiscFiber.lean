module

public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

section IntegralNoConstantSeries

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ}

def IsIntegralNoConstant {E : Type u} [NormedField E] (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Prop :=
  ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W m) ∧ constantCoeff (W m) = 0

section
variable {E H : Type u} [NormedField E] [NormedField H] (ι : E →+* H)

lemma hasIntegralCoeffs_map (hι : IsIsometric ι) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι f) := fun I => by
  rw [coeff_map, hι]; exact hf I

lemma hasBoundedCoeffs_map (hι : IsIsometric ι) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩

lemma isIntegralNoConstant_map (hι : IsIsometric ι) {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) : IsIntegralNoConstant fun m => map ι (W m) := fun m =>
  ⟨hasIntegralCoeffs_map ι hι (hW m).1, by rw [constantCoeff_map, (hW m).2, map_zero]⟩

lemma IsIntegralNoConstant.isAdmissibleSubst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IsIntegralNoConstant W) {ρ : ℝ} (hρ : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ W := fun m =>
  ⟨(hW m).1, by rw [(hW m).2, norm_zero]; exact hρ⟩

lemma IsIntegralNoConstant.hasSubst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) : HasSubst W :=
  hasSubst_of_constantCoeff_zero fun m => (hW m).2

end

section
variable {E H : Type u} [NormedField E] [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : E →+* H)

lemma subst_eq_comp {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IsIntegralNoConstant W) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : subst W F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W F :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hW m).2) F).symm

theorem evalTsum_map_subst (hι : IsIsometric ι) {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (subst W F)) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))) (map ι F) := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  rw [map_subst hW.hasSubst, subst_eq_comp (isIntegralNoConstant_map ι hι hW)]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp ((isIntegralNoConstant_map ι hι hW).isAdmissibleSubst h0) h0 h1 hρ (hasBoundedCoeffs_map ι hι hF)

lemma norm_evalTsum_le {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IsIntegralNoConstant W) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {e : Fin j → H} (he : ∀ m, ‖e m‖ ≤ ρ) (m : Fin j) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (W m)‖ ≤ ρ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (hW.isAdmissibleSubst h0) h0 h1 he m

lemma inOpenUnitPolydisc_evalTsum {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IsIntegralNoConstant W) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (W m) := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  exact fun m => (norm_evalTsum_le hW h0 h1.le hρ m).trans_lt h1

lemma norm_evalTsum_sub_constantCoeff_le {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ I, ‖coeff I F‖ ≤ A) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {e : Fin j → H} (he : ∀ m, ‖e m‖ ≤ ρ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e F - constantCoeff F‖ ≤ A * ρ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := ⟨A, hF⟩
  have he' : ∀ m, ‖e m‖ < 1 := fun m => (he m).trans_lt h1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C e (constantCoeff F), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub he' hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ A 1 (F - C (constantCoeff F)) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast (fun I => ?_) (fun J hJ => ?_) h0
    · rw [map_sub, coeff_C]
      split_ifs with hI
      · subst hI; simp [hA]
      · simpa using hF I
    · rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
      subst hJ; simp
  simpa [pow_one] using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow h0 h1.le he hA hfil

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_pow_sub_pow_le {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖x ^ n - y ^ n‖ ≤ 1 * ‖x - y‖ :=
            mul_le_mul hx ih (norm_nonneg _) zero_le_one
        _ = ‖x - y‖ := one_mul _
    · rw [norm_mul, norm_pow]
      calc ‖x - y‖ * ‖y‖ ^ n ≤ ‖x - y‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hy) (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → H} {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ d) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : a i * ∏ x ∈ s, a x - b i * ∏ x ∈ s, b x =
        a i * (∏ x ∈ s, a x - ∏ x ∈ s, b x) + (a i - b i) * ∏ x ∈ s, b x := by ring
    rw [e]
    have hB : ‖∏ x ∈ s, b x‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x _ => hb x
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a i‖ * _ ≤ 1 * d := mul_le_mul (ha i) ih (norm_nonneg _) zero_le_one
        _ = d := one_mul _
    · rw [norm_mul]
      calc ‖a i - b i‖ * _ ≤ d * 1 := mul_le_mul (hab i) hB (norm_nonneg _) hd
        _ = d := mul_one _

lemma norm_monomialEval_sub_le {e e' : Fin j → H} (he : ∀ m, ‖e m‖ ≤ 1) (he' : ∀ m, ‖e' m‖ ≤ 1) {d : ℝ}
    (hd : 0 ≤ d) (hee : ∀ m, ‖e m - e' m‖ ≤ d) (I : Fin j →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e' I‖ ≤ d := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  refine norm_prod_sub_prod_le _ hd (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (he i)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (he' i)
  · exact (norm_pow_sub_pow_le (he i) (he' i) _).trans (hee i)

variable [CompleteSpace H]

theorem norm_evalTsum_sub_evalTsum_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) {e e' : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (he' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e') {d : ℝ} (hd : 0 ≤ d) (hee : ∀ m, ‖e m - e' m‖ ≤ d) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e f - Desingularization.NonarchimedeanAnalysis.evalTsum e' f‖ ≤ d := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval he hb).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval he' hb)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hd fun I => ?_
  rw [← mul_sub, norm_mul]
  calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e' I‖ ≤ 1 * d :=
        mul_le_mul (hf I) (norm_monomialEval_sub_le (fun m => (he m).le) (fun m => (he' m).le) hd hee I)
          (norm_nonneg _) zero_le_one
    _ = d := one_mul _

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma prod_const_pow (c : H) (I : Fin j →₀ ℕ) : (I.prod fun _ e => c ^ e) = c ^ I.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

lemma monomialEval_const_mul (c : H) (y : Fin j → H) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => c * y m) I = c ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [← prod_const_pow c I, ← Finsupp.prod_mul]
  simp only [mul_pow]

lemma coeff_rescale_const (c : H) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (I : Fin j →₀ ℕ) :
    coeff I (rescale (fun _ => c) G) = c ^ I.degree * coeff I G := by
  rw [coeff_rescale, prod_const_pow]

lemma evalTsum_const_mul (c : H) (y : Fin j → H) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => c * y m) G = Desingularization.NonarchimedeanAnalysis.evalTsum y (rescale (fun _ => c) G) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [coeff_rescale_const, monomialEval_const_mul]; ring

lemma rescale_subst (c : H) {s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hs : ∀ m, constantCoeff (s m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    rescale (fun _ => c) (subst s F) = subst (fun m => rescale (fun _ => c) (s m)) F := by
  rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hs)
    (HasSubst.smul_X _)]
  congr 1; funext m; rw [rescale_eq_subst]

variable [CompleteSpace H]

theorem evalTsum_subst_of_weighted_coeff_le {s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hs0 : ∀ m, constantCoeff (s m) = 0) {γ l : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hsb : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ)
    (hl0 : 0 ≤ l) (hl : l < γ ^ 2) {c : H} (hc : ‖c‖ = γ ^ 2) {x : Fin j → H}
    (hx : ∀ m, ‖x m‖ ≤ l) :
    (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (s m)‖ ≤ l / γ) ∧
    ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.evalTsum x (subst s F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (s m)) F := by
  have hg2 : 0 < γ ^ 2 := by positivity
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact hg2.ne'
  set ρ := l / γ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hl0 hg2.le
  have hρ1 : ρ < 1 := (div_lt_one hg2).2 hl
  set y : Fin j → H := fun m => c⁻¹ * x m with hy
  have hxy : x = fun m => c * y m := by funext m; simp [hy, hc0]
  have hyb : ∀ m, ‖y m‖ ≤ ρ := fun m => by
    rw [hy, norm_mul, norm_inv, hc, hρ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hx m) (inv_nonneg.2 hg2.le)
  set s' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => rescale (fun _ => c) (s m) with hs'
  have hcs : ∀ m I, ‖coeff I (s' m)‖ ≤ γ := fun m I => by
    rw [hs', coeff_rescale_const, norm_mul, norm_pow, hc, ← pow_mul, mul_comm]
    exact hsb m I
  have hs'0 : ∀ m, constantCoeff (s' m) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hs', coeff_rescale_const,
      coeff_zero_eq_constantCoeff_apply, hs0, mul_zero]
  have hA : IsIntegralNoConstant s' := fun m => ⟨fun I => (hcs m I).trans hγ1, hs'0 m⟩
  have hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (s m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (s' m) := fun m => by rw [hxy, evalTsum_const_mul]
  refine ⟨fun m => ?_, fun F hF => ?_⟩
  · rw [hev]
    have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ γ 1 (s' m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast (hcs m) (fun J hJ => by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
      subst hJ; rw [coeff_zero_eq_constantCoeff_apply, hs'0]) hρ0
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hyb hγ0.le hfil
    calc _ ≤ γ * ρ ^ 1 := this
      _ = l / γ := by rw [pow_one, hρ]; field_simp
  · rw [hxy, evalTsum_const_mul, rescale_subst c hs0, ← hxy, subst_eq_comp hA]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (hA.isAdmissibleSubst hρ0) hρ0 hρ1 hyb hF]
    congr 1; funext m; rw [hev]

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

end IntegralNoConstantSeries

section ArtinSchreierMapFiber

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

section
variable {α β : Type*}

lemma encard_le_mul {S : Set α} {T : Set β} (f : α → β) (hf : Set.MapsTo f S T) {a b : ℕ}
    (hT : T.encard ≤ a) (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.encard ≤ b) : S.encard ≤ a * b := by
  classical
  have hTf : T.Finite := Set.finite_of_encard_le_coe hT
  have hS : S ⊆ ⋃ y ∈ hTf.toFinset, {x ∈ S | f x = y} := by
    intro x hx
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    exact ⟨f x, hf hx, hx, rfl⟩
  calc S.encard ≤ (⋃ y ∈ hTf.toFinset, {x ∈ S | f x = y}).encard := Set.encard_le_encard hS
    _ ≤ ∑ y ∈ hTf.toFinset, {x ∈ S | f x = y}.encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ y ∈ hTf.toFinset, (b : ℕ∞) := Finset.sum_le_sum fun y hy =>
        hfib y (hTf.mem_toFinset.1 hy)
    _ = (hTf.toFinset.card : ℕ∞) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = T.encard * b := by rw [hTf.encard_eq_coe_toFinset_card]
    _ ≤ a * b := by gcongr

lemma encard_eq_mul {S : Set α} {T : Set β} (f : α → β) (hf : Set.MapsTo f S T) {a b : ℕ}
    (hT : T.encard = a) (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.encard = b) : S.encard = a * b := by
  classical
  have hTf : T.Finite := Set.finite_of_encard_le_coe hT.le
  have hS' : S = ⋃ y ∈ T, {x ∈ S | f x = y} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨f x, hf hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hd : T.PairwiseDisjoint fun y => {x ∈ S | f x = y} := by
    intro y _ y' _ hne
    exact Set.disjoint_left.2 fun x hx hx' => hne (hx.2.symm.trans hx'.2)
  rw [hS', hTf.encard_biUnion hd, finsum_mem_congr rfl hfib,
    finsum_mem_eq_finite_toFinset_sum _ hTf, Finset.sum_const, nsmul_eq_mul,
    ← hTf.encard_eq_coe_toFinset_card, hT]

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_le_norm_sub_of_norm_lt {a b : H} (h : ‖b‖ < ‖a‖) : ‖a‖ ≤ ‖a - b‖ := by
  by_contra hc
  push Not at hc
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at this
  exact absurd this (not_le.2 (max_lt hc h))

theorem norm_le_max_of_norm_pow_sub_mul_le {p : ℕ} (hp : 2 ≤ p) {π y : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖y ^ p - π ^ (p - 1) * y‖ ≤ c) : ‖y‖ ≤ max ‖π‖ (c ^ ((p : ℝ)⁻¹)) := by
  by_contra hlt
  push Not at hlt
  have h1 : ‖π‖ < ‖y‖ := (le_max_left _ _).trans_lt hlt
  have h2 : c ^ ((p : ℝ)⁻¹) < ‖y‖ := (le_max_right _ _).trans_lt hlt
  have hy0 : 0 < ‖y‖ := (norm_nonneg _).trans_lt h1
  have hp0 : p ≠ 0 := by omega
  have hlt2 : ‖π ^ (p - 1) * y‖ < ‖y ^ p‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖π‖ ^ (p - 1) * ‖y‖ < ‖y‖ ^ (p - 1) * ‖y‖ :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h1 (norm_nonneg _) (by omega)) hy0
      _ = ‖y‖ ^ p := by rw [← pow_succ]; congr 1; omega
  have h3 := (norm_le_norm_sub_of_norm_lt hlt2).trans h
  rw [norm_pow] at h3
  have h4 : c < ‖y‖ ^ p := by
    calc c = (c ^ ((p : ℝ)⁻¹)) ^ p := (Real.rpow_inv_natCast_pow hc hp0).symm
      _ < ‖y‖ ^ p := pow_lt_pow_left₀ h2 (Real.rpow_nonneg hc _) hp0
  linarith

lemma max_norm_rpow_inv_lt_one {p : ℕ} (hp : 2 ≤ p) {π : H} (hπ : ‖π‖ < 1) {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    max ‖π‖ (c ^ ((p : ℝ)⁻¹)) < 1 :=
  max_lt hπ (Real.rpow_lt_one hc hc1 (inv_pos.2 (by exact_mod_cast (by omega : 0 < p))))

lemma norm_lt_one_of_pow_sub_mul_eq {p : ℕ} (hp : 2 ≤ p) {π y d : H} (hπ : ‖π‖ < 1) (hd : ‖d‖ < 1)
    (h : y ^ p - π ^ (p - 1) * y = d) : ‖y‖ < 1 :=
  (norm_le_max_of_norm_pow_sub_mul_le hp (norm_nonneg d) (h ▸ le_rfl)).trans_lt (max_norm_rpow_inv_lt_one hp hπ (norm_nonneg d) hd)

theorem norm_sub_eq_of_pow_sub_mul_eq {p : ℕ} [Fact p.Prime] [CharP H p] {π y y' : H}
    (h : y ^ p - π ^ (p - 1) * y = y' ^ p - π ^ (p - 1) * y') (hne : y ≠ y') : ‖y - y'‖ = ‖π‖ := by
  have hp := (Fact.out : p.Prime).two_le
  set d := y - y' with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have e1 : d ^ p = π ^ (p - 1) * d := by
    rw [hd, sub_pow_char]; linear_combination h
  have e2 : d ^ (p - 1) = π ^ (p - 1) := by
    have : d ^ p = d ^ (p - 1) * d := by rw [← pow_succ]; congr 1; omega
    rw [this] at e1
    exact mul_right_cancel₀ hd0 e1
  have e3 : ‖d‖ ^ (p - 1) = ‖π‖ ^ (p - 1) := by rw [← norm_pow, ← norm_pow, e2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 e3

noncomputable def artinSchreierPoly (p : ℕ) (π d : H) : H[X] := X ^ p - C (π ^ (p - 1)) * X - C d

lemma eval_artinSchreierPoly (p : ℕ) (π d y : H) : (artinSchreierPoly p π d).eval y = y ^ p - π ^ (p - 1) * y - d := by
  simp [artinSchreierPoly]

lemma natDegree_artinSchreierPoly {p : ℕ} (hp : 2 ≤ p) (π d : H) : (artinSchreierPoly p π d).natDegree = p := by
  unfold artinSchreierPoly
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt, sub_eq_add_neg,
    natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  · rw [natDegree_neg, natDegree_X_pow]
    exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by omega)
  · rw [natDegree_neg, natDegree_C, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    · omega
    · rw [natDegree_neg, natDegree_X_pow]
      exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by omega)

lemma artinSchreierPoly_ne_zero {p : ℕ} (hp : 2 ≤ p) (π d : H) : artinSchreierPoly p π d ≠ 0 := by
  intro h
  have := natDegree_artinSchreierPoly hp π d
  rw [h, natDegree_zero] at this; omega

lemma separable_artinSchreierPoly {p : ℕ} [Fact p.Prime] [CharP H p] {π : H} (hπ : π ≠ 0) (d : H) :
    (artinSchreierPoly p π d).Separable := by
  rw [separable_def]
  have hder : derivative (artinSchreierPoly p π d) = C (-(π ^ (p - 1))) := by
    simp [artinSchreierPoly, derivative_X_pow, CharP.cast_eq_zero, -map_pow]
  rw [hder]
  exact ⟨0, C (-(π ^ (p - 1)))⁻¹, by
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (neg_ne_zero.2 (pow_ne_zero _ hπ)), C_1]⟩

end

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]

def artinSchreierMap (p : ℕ) (a : Fin j) (π : H) (y : Fin j → H) : Fin j → H :=
  fun m => if m = a then y a ^ p - π ^ (p - 1) * y a else y m

lemma inOpenUnitPolydisc_artinSchreierMap {p : ℕ} (hp : 2 ≤ p) {a : Fin j} {π : H} (hπ : ‖π‖ < 1) {y : Fin j → H}
    (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (artinSchreierMap p a π y) := by
  intro m
  unfold artinSchreierMap
  split_ifs with hm
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hy a) (by omega)
    · rw [norm_neg, norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
        (pow_lt_one₀ (norm_nonneg _) hπ (by omega)) (hy a).le
  · exact hy m

lemma encard_artinSchreierMap_fiber_le {p : ℕ} (hp : 2 ≤ p) (a : Fin j) (π : H) (t : Fin j → H) :
    {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t}.encard ≤ p := by
  classical
  have hmaps : Set.MapsTo (fun y : Fin j → H => y a) {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t}
      ((artinSchreierPoly p π (t a)).roots.toFinset : Set H) := by
    rintro y ⟨_, hy⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots (artinSchreierPoly_ne_zero hp _ _), IsRoot, eval_artinSchreierPoly, ← hy]
    simp [artinSchreierMap]
  have hinj : Set.InjOn (fun y : Fin j → H => y a) {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t} := by
    rintro y ⟨_, hy⟩ y' ⟨_, hy'⟩ (e : y a = y' a)
    funext m
    by_cases hm : m = a
    · rw [hm, e]
    · have h1 := congrFun hy m; have h2 := congrFun hy' m
      simp only [artinSchreierMap, if_neg hm] at h1 h2
      rw [h1, h2]
  refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_artinSchreierPoly hp π (t a)).le)

lemma encard_artinSchreierMap_fiber_eq {p : ℕ} [Fact p.Prime] [CharP H p] [IsAlgClosed H] (a : Fin j) {π : H}
    (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {t : Fin j → H} (ht : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc t) :
    {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t}.encard = p := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have hinj : Set.InjOn (fun y : Fin j → H => y a) {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t} := by
    rintro y ⟨_, hy⟩ y' ⟨_, hy'⟩ (e : y a = y' a)
    funext m
    by_cases hm : m = a
    · rw [hm, e]
    · have h1 := congrFun hy m; have h2 := congrFun hy' m
      simp only [artinSchreierMap, if_neg hm] at h1 h2
      rw [h1, h2]
  have himg : (fun y : Fin j → H => y a) '' {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t} =
      ((artinSchreierPoly p π (t a)).roots.toFinset : Set H) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots (artinSchreierPoly_ne_zero hp _ _), IsRoot, eval_artinSchreierPoly, sub_eq_zero]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      have := congrFun hy a
      simpa [artinSchreierMap] using this
    · intro hr
      refine ⟨Function.update t a r, ⟨fun m => ?_, ?_⟩, by simp⟩
      · by_cases hm : m = a
        · subst hm; simpa using norm_lt_one_of_pow_sub_mul_eq hp hπ (ht m) hr
        · simpa [Function.update_of_ne hm] using ht m
      · funext m
        by_cases hm : m = a
        · subst hm; simpa [artinSchreierMap] using hr
        · simp [artinSchreierMap, hm]
  rw [← hinj.encard_image, himg, Set.encard_coe_eq_coe_finsetCard,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_artinSchreierPoly hπ0 _)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_artinSchreierPoly hp]

end
end Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

end ArtinSchreierMapFiber

section OpenPolydiscFiber

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ}

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : E} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma isIntegralNoConstant_subst {W V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) (hV : IsIntegralNoConstant V) : IsIntegralNoConstant fun m => subst W (V m) := by
  intro m
  have h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (V m)) ∧ ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (V m))‖ ≤ 0 :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp (hW.isAdmissibleSubst le_rfl) (hV.isAdmissibleSubst le_rfl) le_rfl zero_le_one m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hW m).2)] at h
  exact ⟨h.1, norm_le_zero_iff.1 h.2⟩

lemma artinSchreierSubst_apply_self (p : ℕ) (a : Fin j) (π : E) : artinSchreierSubst p a π a = X a ^ p - C (π ^ (p - 1)) * X a := by
  simp [artinSchreierSubst]

lemma artinSchreierSubst_apply_of_ne (p : ℕ) {a m : Fin j} (π : E) (hm : m ≠ a) : artinSchreierSubst p a π m = X m := by
  simp [artinSchreierSubst, hm]

lemma isIntegralNoConstant_artinSchreierSubst {p : ℕ} (hp : 1 ≤ p) (a : Fin j) {π : E} (hπ : ‖π‖ ≤ 1) : IsIntegralNoConstant (artinSchreierSubst p a π) := by
  intro m
  rcases eq_or_ne m a with rfl | hm
  · rw [artinSchreierSubst_apply_self]
    refine ⟨(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j E).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j E).pow_mem (hasIntegralCoeffs_X m) p)
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j E).mul_mem (hasIntegralCoeffs_C ?_) (hasIntegralCoeffs_X m)), ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
    · simp [zero_pow (by omega : p ≠ 0)]
  · rw [artinSchreierSubst_apply_of_ne p π hm]; exact ⟨hasIntegralCoeffs_X m, by simp⟩

lemma isIntegralNoConstant_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsAutFixingOrigin v) : IsIntegralNoConstant v := fun m => ⟨(hv.1.1 m).1, hv.2 m⟩

theorem isIntegralNoConstant_of_isArtinSchreierTower {p : ℕ} (hp : 1 ≤ p) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) : IsIntegralNoConstant W := by
  induction h with
  | base v hv => exact isIntegralNoConstant_of_isAutFixingOrigin hv
  | step r w a π v _ _ hπ1 hv ih => exact isIntegralNoConstant_subst ih (isIntegralNoConstant_subst (isIntegralNoConstant_artinSchreierSubst hp a hπ1.le) (isIntegralNoConstant_of_isAutFixingOrigin hv))

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → E) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)])
    rw [this, mul_zero]

variable [CompleteSpace E]

theorem exists_inverse_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsAutFixingOrigin v) : ∃ v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, IsIntegralNoConstant v' ∧
    (∀ m, subst v (v' m) = X m) ∧ ∀ m, subst v' (v m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hv.1
  have hvA := isIntegralNoConstant_of_isAutFixingOrigin hv
  have h0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E)) (h1 m)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (hvA.isAdmissibleSubst le_rfl) le_rfl zero_lt_one (fun _ => by simp) (hσ.1 m).1.hasBoundedCoeffs,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at this
    have e0 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E) (v m)) = 0 := by
      funext m; rw [evalTsum_zero, hvA m |>.2]; rfl
    rw [e0, evalTsum_zero] at this
    exact this
  refine ⟨σ', fun m => ⟨(hσ.1 m).1, h0 m⟩, fun m => ?_, fun m => ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2]; exact h1 m
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]; exact h2 m

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : E →+* H)

noncomputable def evalMapped (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (e : Fin j → H) : Fin j → H :=
  fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))

def fiberInOpenPolydisc (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (z : Fin j → H) : Set (Fin j → H) := {e | InOpenUnitPolydisc e ∧ evalMapped ι W e = z}

variable {ι}

lemma inOpenUnitPolydisc_evalMapped (hι : IsIsometric ι) {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalMapped ι W e) := inOpenUnitPolydisc_evalTsum (isIntegralNoConstant_map ι hι hW) he

lemma evalMapped_evalMapped_of_subst_eq_X (hι : IsIsometric ι) {W V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) (hV : IsIntegralNoConstant V)
    (h : ∀ m, subst W (V m) = X m) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) : evalMapped ι V (evalMapped ι W e) = e := by
  funext m
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))) (map ι (V m)) = e m
  rw [← evalTsum_map_subst ι hι hW (hV m).1.hasBoundedCoeffs he, h m, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma eq_of_evalMapped_eq (hι : IsIsometric ι) {W V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsIntegralNoConstant W) (hV : IsIntegralNoConstant V)
    (h : ∀ m, subst W (V m) = X m) {e e' : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) (he' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e')
    (hee : evalMapped ι W e = evalMapped ι W e') : e = e' := by
  rw [← evalMapped_evalMapped_of_subst_eq_X hι hW hV h he, ← evalMapped_evalMapped_of_subst_eq_X hι hW hV h he', hee]

lemma evalMapped_artinSchreierSubst (_hι : IsIsometric ι) (p : ℕ) (a : Fin j) (π : E) {y : Fin j → H} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    evalMapped ι (artinSchreierSubst p a π) y = artinSchreierMap p a (ι π) y := by
  funext m
  simp only [evalMapped, artinSchreierMap]
  rcases eq_or_ne m a with rfl | hm
  · rw [if_pos rfl, artinSchreierSubst_apply_self, map_sub (map ι), map_pow (map ι), map_mul (map ι), map_X, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X,
      map_pow ι]
  · rw [if_neg hm, artinSchreierSubst_apply_of_ne p π hm, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalMapped_subst_artinSchreierSubst_subst (hι : IsIsometric ι) {p : ℕ} (hp : 1 ≤ p) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hw : IsIntegralNoConstant w) (a : Fin j)
    {π : E} (hπ : ‖π‖ ≤ 1) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    evalMapped ι (fun m => subst w (subst (artinSchreierSubst p a π) (v m))) e = evalMapped ι v (artinSchreierMap p a (ι π) (evalMapped ι w e)) := by
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalMapped ι w e) := inOpenUnitPolydisc_evalMapped hι hw he
  have hASv := isIntegralNoConstant_subst (isIntegralNoConstant_artinSchreierSubst hp a hπ) hv
  funext m
  show Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (subst w (subst (artinSchreierSubst p a π) (v m)))) = _
  rw [evalTsum_map_subst ι hι hw (hASv m).1.hasBoundedCoeffs he]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (evalMapped ι w e) (map ι (subst (artinSchreierSubst p a π) (v m))) = _
  rw [evalTsum_map_subst ι hι (isIntegralNoConstant_artinSchreierSubst hp a hπ) (hv m).1.hasBoundedCoeffs hy]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (evalMapped ι (artinSchreierSubst p a π) (evalMapped ι w e)) (map ι (v m)) = _
  rw [evalMapped_artinSchreierSubst hι p a π hy]; rfl

end
end Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

end OpenPolydiscFiber
