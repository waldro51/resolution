module

public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
public import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section CoeffSlice

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {α β : Type} {Q : Type u} [CommRing Q]

instance instInlCof : Filter.TendstoCofinite (Sum.inl : β → β ⊕ Fin 1) := ⟨Sum.inl_injective.tendsto_cofinite⟩

noncomputable def coeffSlice (e : ℕ) (H : MvPowerSeries (Option α) Q) : MvPowerSeries α Q :=
  fun I => coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H

lemma coeff_coeffSlice (e : ℕ) (H : MvPowerSeries (Option α) Q) (I : α →₀ ℕ) :
    coeff I (coeffSlice e H) = coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H :=
  rfl

noncomputable def liftSubst (S : α → MvPowerSeries β Q) : Option α → MvPowerSeries (β ⊕ Fin 1) Q :=
  fun o => o.elim (X (Sum.inr 0)) fun l => rename Sum.inl (S l)

noncomputable def inlAddSingleInr (K : β →₀ ℕ) (e : ℕ) : β ⊕ Fin 1 →₀ ℕ :=
  Finsupp.embDomain ⟨Sum.inl, Sum.inl_injective⟩ K + Finsupp.single (Sum.inr 0) e

lemma inlAddSingleInr_apply_inl (K : β →₀ ℕ) (e : ℕ) (m : β) : inlAddSingleInr K e (Sum.inl m) = K m := by
  simp only [inlAddSingleInr, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨Sum.inl, Sum.inl_injective⟩) K m

lemma inlAddSingleInr_apply_inr (K : β →₀ ℕ) (e : ℕ) (a : Fin 1) : inlAddSingleInr K e (Sum.inr a) = e := by
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simp only [inlAddSingleInr, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma exists_eq_inlAddSingleInr (L : β ⊕ Fin 1 →₀ ℕ) : ∃ K e, L = inlAddSingleInr K e := by
  refine ⟨Finsupp.comapDomain Sum.inl L Sum.inl_injective.injOn, L (Sum.inr 0), ?_⟩
  ext x
  rcases x with m | a
  · rw [inlAddSingleInr_apply_inl, Finsupp.comapDomain_apply]
  · rw [inlAddSingleInr_apply_inr, Subsingleton.elim a 0]

lemma coeff_inlAddSingleInr_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (inlAddSingleInr K e) (rename Sum.inl G) = if e = 0 then coeff K G else 0 := by
  split_ifs with he
  · subst he
    simp only [inlAddSingleInr, Finsupp.single_zero, add_zero]
    exact coeff_embDomain_rename ⟨Sum.inl, Sum.inl_injective⟩ G K
  · apply coeff_rename_eq_zero
    rintro ⟨K', hK'⟩
    have := congrArg (fun L => L (Sum.inr 0)) hK'
    simp only [inlAddSingleInr_apply_inr] at this
    rw [Finsupp.mapDomain_notin_range] at this
    · exact he this.symm
    · simp

lemma coeff_inlAddSingleInr_X_pow_mul_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e e' : ℕ) :
    coeff (inlAddSingleInr K e) ((X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ e' * rename Sum.inl G) =
      if e' = e then coeff K G else 0 := by
  classical
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases hle : e' ≤ e
  · have h1 : Finsupp.single (Sum.inr 0) e' ≤ inlAddSingleInr K e := by
      intro x
      rcases x with m | a
      · simp
      · rw [inlAddSingleInr_apply_inr, Subsingleton.elim a 0, Finsupp.single_eq_same]; exact hle
    have h2 : inlAddSingleInr K e - Finsupp.single (Sum.inr 0) e' = inlAddSingleInr K (e - e') := by
      ext x
      rcases x with m | a
      · simp [inlAddSingleInr_apply_inl]
      · rw [Subsingleton.elim a 0]; simp [inlAddSingleInr_apply_inr]
    rw [if_pos h1, h2, one_mul, coeff_inlAddSingleInr_rename]
    by_cases he : e' = e
    · simp [he]
    · rw [if_neg (by omega), if_neg he]
  · have h1 : ¬ Finsupp.single (Sum.inr 0) e' ≤ inlAddSingleInr K e := by
      intro h; have := h (Sum.inr 0); rw [inlAddSingleInr_apply_inr, Finsupp.single_eq_same] at this; omega
    rw [if_neg h1, if_neg (by omega)]

end

section
variable {α β : Type} [Fintype α] {Q : Type u} [CommRing Q]

lemma finsum_comp_of_injective_of_support_subset {γ δ M : Type*} [AddCommMonoid M] {f : δ → M} {g : γ → δ}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

noncomputable def someAddSingleNone (e : ℕ) (I : α →₀ ℕ) : Option α →₀ ℕ :=
  Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e

lemma someAddSingleNone_some (e : ℕ) (I : α →₀ ℕ) (l : α) : someAddSingleNone e I (some l) = I l := by
  simp only [someAddSingleNone, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨some, Option.some_injective α⟩) I l

lemma someAddSingleNone_none (e : ℕ) (I : α →₀ ℕ) : someAddSingleNone e I none = e := by
  simp only [someAddSingleNone, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma someAddSingleNone_injective (e : ℕ) : Function.Injective (someAddSingleNone (α := α) e) := by
  intro I I' h
  ext l
  have := congrArg (fun d => d (some l)) h
  simpa [someAddSingleNone_some] using this

lemma eq_someAddSingleNone (d : Option α →₀ ℕ) :
    d = someAddSingleNone (d none) (Finsupp.comapDomain some d (Option.some_injective α).injOn) := by
  ext o
  cases o with
  | none => rw [someAddSingleNone_none]
  | some l => rw [someAddSingleNone_some, Finsupp.comapDomain_apply]

lemma prod_liftSubst_pow (S : α → MvPowerSeries β Q) (d : Option α →₀ ℕ) :
    d.prod (fun o k => liftSubst S o ^ k) =
      (X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ d none *
        rename Sum.inl (∏ l, S l ^ d (some l)) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun o => pow_zero _), Fintype.prod_option, map_prod]
  simp [liftSubst, map_pow]

theorem coeff_inlAddSingleInr_subst_liftSubst (S : α → MvPowerSeries β Q) (hS : ∀ l, constantCoeff (S l) = 0)
    (H : MvPowerSeries (Option α) Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (inlAddSingleInr K e) (subst (liftSubst S) H) = coeff K (subst S (coeffSlice e H)) := by
  classical
  have hsR : HasSubst (liftSubst S) := hasSubst_of_constantCoeff_zero fun o => by
    cases o with
    | none => simp [liftSubst]
    | some l => simp [liftSubst, constantCoeff_rename, hS]
  have hsS : HasSubst S := hasSubst_of_constantCoeff_zero hS
  rw [coeff_subst hsR, coeff_subst hsS]
  have h1 : ∀ d : Option α →₀ ℕ, coeff d H • coeff (inlAddSingleInr K e) (d.prod fun o k => liftSubst S o ^ k) =
      if d none = e then coeff d H • coeff K (∏ l, S l ^ d (some l)) else 0 := by
    intro d
    rw [prod_liftSubst_pow, coeff_inlAddSingleInr_X_pow_mul_rename]
    split_ifs <;> simp
  simp_rw [h1]
  rw [finsum_comp_of_injective_of_support_subset (someAddSingleNone_injective e) (g := someAddSingleNone e)]
  · refine finsum_congr fun I => ?_
    rw [if_pos (someAddSingleNone_none e I), coeff_coeffSlice]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    simp only [someAddSingleNone_some]
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨hde, -⟩ := hd
    refine ⟨Finsupp.comapDomain some d (Option.some_injective α).injOn, ?_⟩
    conv_rhs => rw [eq_someAddSingleNone d, hde]

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

end CoeffSlice

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {α β : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma coeffNormLeOne_rename_inl {G : MvPowerSeries β Q} (hG : CoeffNormLeOne G) : CoeffNormLeOne (rename (Sum.inl : β → β ⊕ Fin 1) G) := by
  intro L
  obtain ⟨K, e, rfl⟩ := exists_eq_inlAddSingleInr L
  rw [coeff_inlAddSingleInr_rename]
  split_ifs
  · exact hG K
  · simp

lemma coeffNormLeOne_X {σ : Type} (s : σ) : CoeffNormLeOne (X s : MvPowerSeries σ Q) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma coeffNormLeOne_liftSubst {S : α → MvPowerSeries β Q} (hS : ∀ l, CoeffNormLeOne (S l)) (o : Option α) : CoeffNormLeOne (liftSubst S o) := by
  cases o with
  | none => exact coeffNormLeOne_X _
  | some l => exact coeffNormLeOne_rename_inl (hS l)

lemma constantCoeff_liftSubst {S : α → MvPowerSeries β Q} (hS : ∀ l, constantCoeff (S l) = 0) (o : Option α) :
    constantCoeff (liftSubst S o) = 0 := by
  cases o with
  | none => simp [liftSubst]
  | some l => simp [liftSubst, constantCoeff_rename, hS]

lemma hasBoundedCoeffs_subst_of_coeffNormLeOne {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h0 : ∀ s, constantCoeff (a s) = 0)
    (hi : ∀ s, CoeffNormLeOne (a s)) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun L => Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le h0 hi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf) L⟩

lemma supNorm_subst_le_of_coeffNormLeOne {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h0 : ∀ s, constantCoeff (a s) = 0)
    (hi : ∀ s, CoeffNormLeOne (a s)) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun L => Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le h0 hi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf) L

theorem supNorm_le_supNorm_subst_liftSubst [Fintype α] {S : α → MvPowerSeries β Q} (hS0 : ∀ l, constantCoeff (S l) = 0)
    (hSi : ∀ l, CoeffNormLeOne (S l)) (hiso : ∀ c : MvPowerSeries α Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst S c))
    {H : MvPowerSeries (Option α) Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.supNorm H ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (liftSubst S) H) := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (liftSubst S) H) := hasBoundedCoeffs_subst_of_coeffNormLeOne (constantCoeff_liftSubst hS0) (coeffNormLeOne_liftSubst hSi) hH
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_
  rw [eq_someAddSingleNone d]
  set e := d none
  set I := Finsupp.comapDomain some d (Option.some_injective α).injOn
  have hsl : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeffSlice e H) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm H, fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH _⟩
  calc ‖coeff (someAddSingleNone e I) H‖ = ‖coeff I (coeffSlice e H)‖ := rfl
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (coeffSlice e H) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hsl I
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst S (coeffSlice e H)) := hiso _ hsl
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (liftSubst S) H) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => by
        rw [← coeff_inlAddSingleInr_subst_liftSubst S hS0 H K e]
        exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb _

noncomputable def negNoneSubst : Option α → MvPowerSeries (Option α) Q :=
  fun o => o.elim (-X none) fun l => X (some l)

lemma negNoneSubst_eq_smul_X : (negNoneSubst : Option α → MvPowerSeries (Option α) Q) =
    (fun o : Option α => o.elim (-1 : Q) fun _ => 1) • X := by
  funext o
  cases o <;> simp [negNoneSubst]

lemma norm_coeff_subst_negNoneSubst (H : MvPowerSeries (Option α) Q) (d : Option α →₀ ℕ) :
    ‖coeff d (subst (negNoneSubst (Q := Q)) H)‖ = ‖coeff d H‖ := by
  rw [negNoneSubst_eq_smul_X, ← rescale_eq_subst, coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  rw [Finset.prod_eq_one (fun o _ => by cases o <;> simp), one_mul]

lemma hasBoundedCoeffs_subst_negNoneSubst {H : MvPowerSeries (Option α) Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (negNoneSubst (Q := Q)) H) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm H, fun d => by rw [norm_coeff_subst_negNoneSubst]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH d⟩

lemma supNorm_subst_negNoneSubst {H : MvPowerSeries (Option α) Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.supNorm (subst (negNoneSubst (Q := Q)) H) = Desingularization.NonarchimedeanAnalysis.supNorm H := by
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_)
  · rw [norm_coeff_subst_negNoneSubst]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH d
  · rw [← norm_coeff_subst_negNoneSubst]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_subst_negNoneSubst hH) d

theorem coeff_someAddSingleNone_zero_subst [Fintype α] {φ : α → MvPowerSeries (Option α) Q}
    (h0 : ∀ m, constantCoeff (φ m) = 0)
    (hφ : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries α Q))
    (h : MvPowerSeries α Q) (I : α →₀ ℕ) : coeff (someAddSingleNone 0 I) (subst φ h) = coeff I h := by
  classical
  have hs : HasSubst φ := hasSubst_of_constantCoeff_zero h0
  let e : α ↪ Option α := ⟨some, Option.some_injective α⟩
  have hk : ∀ m, killCompl e (φ m) = X m := by
    intro m
    ext J
    rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
    exact hφ m J
  have ho : someAddSingleNone 0 I = Finsupp.embDomain e I := by simp [someAddSingleNone, e]
  rw [coeff_subst hs, ho]
  have h1 : ∀ d : α →₀ ℕ, coeff (Finsupp.embDomain e I) (d.prod fun s k => φ s ^ k) =
      if d = I then 1 else 0 := by
    intro d
    rw [← coeff_killCompl, map_finsuppProd]
    simp only [map_pow, hk]
    rw [← monomial_one_eq, coeff_monomial]
    split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1.symm h2) | (exact absurd h2.symm h1)
  simp_rw [h1, smul_ite, smul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl, smul_eq_mul, mul_one]

lemma supNorm_le_supNorm_subst_of_coeff_some_eq_X [Fintype α] {φ : α → MvPowerSeries (Option α) Q}
    (h0 : ∀ m, constantCoeff (φ m) = 0) (hi : ∀ m, CoeffNormLeOne (φ m))
    (hφ : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries α Q))
    {h : MvPowerSeries α Q} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) : Desingularization.NonarchimedeanAnalysis.supNorm h ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst φ h) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by
    rw [← coeff_someAddSingleNone_zero_subst h0 hφ h I]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_subst_of_coeffNormLeOne h0 hi hh) _

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem exists_inverse_of_isAutFixingOrigin {χ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hχ : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin χ) :
    ∃ G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G m) ∧ constantCoeff (G m) = 0) ∧
      (∀ m, subst χ (G m) = X m) ∧ ∀ m, subst G (χ m) = X m := by
  have hlin : ∀ a b, coeff (Finsupp.single b 1) (χ a) = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)) := by
    intro a b
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (χ a)).det‖ = 1 := by
    have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (χ a)) =
        (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)).map constantCoeff := by
      ext a b
      rw [Matrix.of_apply, hlin]
      rfl
    rw [this, show ((Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)).map constantCoeff).det =
      constantCoeff (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)).det from (RingHom.map_det _ _).symm]
    exact hχ.1.2
  obtain ⟨G, hGA, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hχ.1.1 m).1) hχ.2 hdet
  have hG0 : ∀ m, constantCoeff (G m) = 0 := fun m => norm_le_zero_iff.1 (hGA m).2
  refine ⟨G, fun m => ⟨(hGA m).1, hG0 m⟩, fun m => ?_, fun m => ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hχ.2]
    exact h1 m
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG0]
    exact h2 m

theorem supNorm_subst_of_isAutFixingOrigin {χ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hχ : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin χ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  obtain ⟨G, hG, -, h2⟩ := exists_inverse_of_isAutFixingOrigin hχ
  have hsχ : HasSubst χ := hasSubst_of_constantCoeff_zero hχ.2
  have hsG : HasSubst G := hasSubst_of_constantCoeff_zero fun m => (hG m).2
  refine le_antisymm (supNorm_subst_le_of_coeffNormLeOne hχ.2 (fun m => (hχ.1.1 m).1) hg) ?_
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst χ g) := hasBoundedCoeffs_subst_of_coeffNormLeOne hχ.2 (fun m => (hχ.1.1 m).1) hg
  have : subst G (subst χ g) = g := by
    rw [subst_comp_subst_apply hsχ hsG, funext h2, subst_self]
    rfl
  calc Desingularization.NonarchimedeanAnalysis.supNorm g = Desingularization.NonarchimedeanAnalysis.supNorm (subst G (subst χ g)) := by rw [this]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) := supNorm_subst_le_of_coeffNormLeOne (fun m => (hG m).2) (fun m => (hG m).1) hb

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
