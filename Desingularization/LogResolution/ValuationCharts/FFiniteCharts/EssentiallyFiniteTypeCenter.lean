module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartsOfAffineModels
public import Desingularization.LogResolution.AbhyankarInequality.IndependentValuesResidues
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section

section AlgebraicIndependentResidues

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIndependence
open Desingularization.LogResolution.ThickLocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def valuationSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : Subalgebra k Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' {a b} ha hb := by
    show w (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := by
    show w (algebraMap k Ω c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [hw c hc]

theorem exists_surjective_residueMap (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (ρ : valuationSubalgebra hw →ₐ[k] κ),
      Function.Surjective ρ ∧ ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1 := by
  classical
  let I : Ideal (valuationSubalgebra hw) :=
    { carrier := {f | w (f : Ω) < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show w ((c : Ω) * x) < 1
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (by positivity) hx }
  have hI : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x hIdealLe hx hxJ => ?_⟩
    · have : w ((1 : valuationSubalgebra hw) : Ω) < 1 := h
      simp at this
    · have h1 : w (x : Ω) = 1 := le_antisymm x.2 (not_lt.mp hx)
      have hx0 : (x : Ω) ≠ 0 := fun h0 => by simp [h0] at h1
      have hinv : (x : Ω)⁻¹ ∈ valuationSubalgebra hw := by
        show w (x : Ω)⁻¹ ≤ 1
        rw [map_inv₀, h1, inv_one]
      have : (⟨(x : Ω)⁻¹, hinv⟩ : valuationSubalgebra hw) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
      rw [← this]; exact J.mul_mem_left _ hxJ
  let _ : Field (valuationSubalgebra hw ⧸ I) := Ideal.Quotient.field I
  refine ⟨valuationSubalgebra hw ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ k I,
    Ideal.Quotient.mkₐ_surjective k I, fun f => ?_⟩
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rfl

section
variable (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {κ : Type u} [Field κ] [Algebra k κ]
  (ρ : valuationSubalgebra hw →ₐ[k] κ) (hρ : ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1)
include hρ
theorem algebraicIndependentResidues_iff {m : ℕ} (W : Fin m → valuationSubalgebra hw) :
    Desingularization.AlgebraicIndependentResidues k w (fun l => (W l : Ω)) ↔ AlgebraicIndependent k (fun l => ρ (W l)) := by
  have key : ∀ P : MvPolynomial (Fin m) k, MvPolynomial.aeval (fun l => (W l : Ω)) P =
      ((MvPolynomial.aeval W P : valuationSubalgebra hw) : Ω) := fun P =>
    (DFunLike.congr_fun (MvPolynomial.comp_aeval W (valuationSubalgebra hw).val) P).symm
  have key2 : ∀ P : MvPolynomial (Fin m) k, MvPolynomial.aeval (fun l => ρ (W l)) P =
      ρ (MvPolynomial.aeval W P) := fun P =>
    (DFunLike.congr_fun (MvPolynomial.comp_aeval W ρ) P).symm
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [key2, hρ, ← key, h1] at hP
    exact lt_irrefl _ hP
  · intro h P hne
    rw [key]
    rcases (show w (MvPolynomial.aeval W P : Ω) ≤ 1 from (MvPolynomial.aeval W P).2).lt_or_eq with hlt | heq
    · exact absurd (h P (by rw [key2, hρ]; exact hlt)) hne
    · exact heq

end

theorem aeval_fin_cons {n : ℕ} (f : Ω) (W : Fin n → Ω) (P : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial.aeval (Fin.cons f W : Fin (n + 1) → Ω) P =
      ((MvPolynomial.finSuccEquiv k n P).map (MvPolynomial.aeval W).toRingHom).eval f := by
  rw [eval_map]
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem exists_monic_of_not_algebraicIndependentResidues_cons (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {R : Subalgebra k Ω} (hR : ∀ f ∈ R, w f ≤ 1)
    (hinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) {n : ℕ} {W : Fin n → Ω} (hWR : ∀ l, W l ∈ R) (hW : Desingularization.AlgebraicIndependentResidues k w W) {f : Ω}
    (hf : w f ≤ 1) (hn : ¬ Desingularization.AlgebraicIndependentResidues k w (Fin.cons f W : Fin (n + 1) → Ω)) :
    ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1 := by
  unfold Desingularization.AlgebraicIndependentResidues at hn
  push Not at hn
  obtain ⟨P, hP, h1⟩ := hn
  have hmem : ∀ {m : ℕ} (S : Subalgebra k Ω) (U : Fin m → Ω), (∀ l, U l ∈ S) → ∀ P : MvPolynomial (Fin m) k,
      MvPolynomial.aeval U P ∈ S := fun S U hU P => by
    have : MvPolynomial.aeval U P ∈ Algebra.adjoin k (Set.range U) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
    exact Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hU l) this
  have h2 : w (MvPolynomial.aeval (Fin.cons f W : Fin (n + 1) → Ω) P) < 1 :=
    lt_of_le_of_ne (hmem (valuationSubalgebra hw) _ (fun l => Fin.cases hf (fun j => hR _ (hWR j)) l) P) h1
  rw [aeval_fin_cons] at h2
  set Q := MvPolynomial.finSuccEquiv k n P
  have hQ : Q ≠ 0 := by simpa [Q] using hP
  have hc : w (MvPolynomial.aeval W Q.leadingCoeff) = 1 := hW _ (leadingCoeff_ne_zero.2 hQ)
  have hc0 : (MvPolynomial.aeval W).toRingHom Q.leadingCoeff ≠ 0 := fun h => by
    rw [show MvPolynomial.aeval W Q.leadingCoeff = 0 from h] at hc; simp at hc
  refine ⟨C (MvPolynomial.aeval W Q.leadingCoeff)⁻¹ * Q.map (MvPolynomial.aeval W).toRingHom, ?_, fun i => ?_, ?_⟩
  · refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hc0]
    exact inv_mul_cancel₀ hc0
  · rw [coeff_C_mul, coeff_map]
    exact R.mul_mem (hinv _ (hmem R W hWR _) hc) (hmem R W hWR _)
  · rw [eval_mul, eval_C, map_mul, map_inv₀, hc, inv_one, one_mul]; exact h2

theorem bddAbove_card_algebraicIndependentResidues (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) [Algebra.EssFiniteType k Ω] :
    BddAbove {m | ∃ W : Fin m → Ω, Desingularization.AlgebraicIndependentResidues k w W} := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k Ω)
  refine ⟨n, fun m ⟨W, hW⟩ => ?_⟩
  have h := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_of_fin_zero (v := w) fun i => i.elim0) hW).lift_cardinalMk_le_trdeg
  rw [hn] at h
  simp at h
  exact_mod_cast h

theorem exists_monic_of_algebraicIndependentResidues (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) [Algebra.EssFiniteType k Ω] {R : Subalgebra k Ω}
    (hR : ∀ f ∈ R, w f ≤ 1) (hinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) {W : Fin (Desingularization.residueTrdeg k w) → Ω} (hWR : ∀ l, W l ∈ R)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) {f : Ω} (hf : w f ≤ 1) :
    ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1 :=
  exists_monic_of_not_algebraicIndependentResidues_cons hw hR hinv hWR hW hf fun h => by
    have : Desingularization.residueTrdeg k w + 1 ≤ Desingularization.residueTrdeg k w := le_csSup (bddAbove_card_algebraicIndependentResidues hw) ⟨_, h⟩
    omega

theorem exists_algebraicIndependentResidues_of_integral (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) [Algebra.EssFiniteType k Ω] {R : Subalgebra k Ω}
    (hR : ∀ f ∈ R, w f ≤ 1) (hinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (hint : ∀ f, w f ≤ 1 → ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1) :
    ∃ W : Fin (Desingularization.residueTrdeg k w) → Ω, (∀ l, W l ∈ R) ∧ Desingularization.AlgebraicIndependentResidues k w W := by
  classical
  have h0 : Desingularization.AlgebraicIndependentResidues k w (Fin.elim0 : Fin 0 → Ω) := Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_of_fin_zero hw _
  obtain ⟨U, hU⟩ : Desingularization.residueTrdeg k w ∈ {m | ∃ W : Fin m → Ω, Desingularization.AlgebraicIndependentResidues k w W} := Nat.sSup_mem ⟨0, _, h0⟩ (bddAbove_card_algebraicIndependentResidues hw)
  let T : Set ℕ := {m | ∃ W : Fin m → Ω, (∀ l, W l ∈ R) ∧ Desingularization.AlgebraicIndependentResidues k w W}
  have hTb : BddAbove T := (bddAbove_card_algebraicIndependentResidues hw).mono (by rintro m ⟨W, -, h⟩; exact ⟨W, h⟩)
  obtain ⟨W, hWR, hW⟩ : sSup T ∈ T := Nat.sSup_mem (s := T) ⟨0, Fin.elim0, fun l => l.elim0, h0⟩ hTb
  suffices e : sSup T = Desingularization.residueTrdeg k w from e ▸ ⟨W, hWR, hW⟩
  refine le_antisymm (le_csSup (bddAbove_card_algebraicIndependentResidues hw) ⟨W, hW⟩) ?_
  obtain ⟨F, _, _, ρ, -, hρ⟩ := exists_surjective_residueMap hw
  have e1 : ∀ {m : ℕ} {V : Fin m → Ω}, Desingularization.AlgebraicIndependentResidues k w V → ∀ l, V l ∈ valuationSubalgebra hw := fun {m V} h l =>
    (by simpa using h (MvPolynomial.X l) (MvPolynomial.X_ne_zero l) : w (V l) = 1).le
  let W' : Fin (sSup T) → valuationSubalgebra hw := fun l => ⟨W l, e1 hW l⟩
  let U' : Fin (Desingularization.residueTrdeg k w) → valuationSubalgebra hw := fun l => ⟨U l, e1 hU l⟩
  let A := Algebra.adjoin k (Set.range fun l => ρ (W' l))
  let E := Subalgebra.algebraicClosure A F
  have step : ∀ (S : Subalgebra k Ω) (hS : S ≤ valuationSubalgebra hw), (∀ r (hr : r ∈ S), ρ ⟨r, hS hr⟩ ∈ E) → ∀ f : valuationSubalgebra hw,
      (∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ S) ∧ w (G.eval (f : Ω)) < 1) → ρ f ∈ E := by
    rintro S hS hE f ⟨G, hG, hc, hv⟩
    let φ : S →+* E := ((ρ.toRingHom.comp (Subalgebra.inclusion hS).toRingHom).codRestrict E.toSubring fun r => hE r r.2)
    obtain ⟨G', hG', -, hm⟩ := lifts_and_degree_eq_and_monic (f := S.val.toRingHom)
      ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hG
    have hz : ρ ((G'.map (Subalgebra.inclusion hS).toRingHom).eval f) = 0 := by
      rw [hρ]
      convert hv using 2
      rw [← hG', eval_map, eval_map]
      exact hom_eval₂ G' _ (valuationSubalgebra hw).val.toRingHom f
    have hI : IsIntegral E (ρ f) := ⟨G'.map φ, hm.map φ, by
      rw [eval₂_map, ← hz, eval_map]
      exact (hom_eval₂ G' _ ρ.toRingHom f).symm⟩
    have : Algebra.IsAlgebraic A E := ⟨fun a => (isAlgebraic_algebraMap_iff (R := A) (S := E) (A := F) Subtype.val_injective).1 a.2⟩
    exact hI.trans_isAlgebraic A
  have hRE : ∀ r (hr : r ∈ R), ρ ⟨r, hR r hr⟩ ∈ E := by
    intro r hr
    by_contra hne
    have h1 : AlgebraicIndependent k fun o : Option _ => o.elim (ρ ⟨r, hR r hr⟩) fun l => ρ (W' l) :=
      AlgebraicIndependent.option_iff.2 ⟨(algebraicIndependentResidues_iff hw ρ hρ W').1 hW, hne⟩
    let V : Fin (sSup T + 1) → valuationSubalgebra hw := Fin.cons ⟨r, hR r hr⟩ W'
    have h2 : AlgebraicIndependent k fun l => ρ (V l) := by
      convert h1.comp (finSuccEquiv _) (finSuccEquiv _).injective using 1
      funext l; refine Fin.cases ?_ (fun j => ?_) l <;> simp [V]
    have : sSup T + 1 ≤ sSup T := le_csSup hTb ⟨_, fun l => Fin.cases hr (fun j => hWR j) l, (algebraicIndependentResidues_iff hw ρ hρ V).2 h2⟩
    omega
  have hUi := (algebraicIndependentResidues_iff hw ρ hρ U').1 hU
  have hsub : (Set.range fun l => ρ (U' l)) ⊆ (AlgebraicIndependent.matroid k F).closure (Set.range fun l => ρ (W' l)) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨l, rfl⟩
    exact step R (fun f hf => hR f hf) hRE (U' l) (hint _ (U' l).2)
  have h3 := (AlgebraicIndependent.matroid_indep_iff.2 hUi.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h3
  have h4 := h3.trans (Matroid.eRk_le_encard _ _)
  rw [← Set.image_univ, hUi.injective.encard_image, ← Set.image_univ] at h4
  have h5 := h4.trans (Set.encard_image_le _ _)
  simpa using h5

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIndependence

end AlgebraicIndependentResidues

section EssentiallyFiniteTypeCenter

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem val_injective : Function.Injective (K.val) := Subtype.val_injective

theorem map_comap_val_of_le {S : Subalgebra k Ω} (h : S ≤ K.toSubalgebra) : (S.comap K.val).map K.val = S := by
  ext f
  simp only [Subalgebra.mem_map, Subalgebra.mem_comap]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hf
    exact ⟨⟨f, h hf⟩, hf, rfl⟩

theorem coe_mem_map_val_iff {S : Subalgebra k K} {f : K} : (f : Ω) ∈ S.map K.val ↔ f ∈ S := by
  simp only [Subalgebra.mem_map]
  constructor
  · rintro ⟨g, hg, hgf⟩
    have hgf' : g = f := Subtype.ext hgf
    rwa [← hgf']
  · intro hf
    exact ⟨f, hf, rfl⟩

theorem map_val_le_toSubalgebra (S : Subalgebra k K) : S.map K.val ≤ K.toSubalgebra := by
  rintro _ ⟨g, -, rfl⟩
  exact g.2

theorem exists_div_iff_mem_centerSubalgebra (S : Subalgebra k K) (f : K) :
    (∃ g ∈ S, ∃ h ∈ S, Desingularization.restrict w K h = 1 ∧ f = g / h) ↔ (f : Ω) ∈ centerSubalgebra w (S.map K.val) := by
  rw [mem_centerSubalgebra]
  constructor
  · rintro ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨g, coe_mem_map_val_iff.2 hg, h, coe_mem_map_val_iff.2 hh, h1, by simp⟩
  · rintro ⟨g, hg, h, hh, h1, hf⟩
    obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.1 hg
    obtain ⟨h', hh', rfl⟩ := Subalgebra.mem_map.1 hh
    exact ⟨g', hg', h', hh', h1, Subtype.ext (by simpa using hf)⟩

theorem isFractionRing_of_forall_eq_div {S : Subalgebra k K}
    (hS : ∀ f : K, ∃ g ∈ S, ∃ h ∈ S, h ≠ 0 ∧ f = g / h) : IsFractionRing S K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · have hy : (y : S) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    refine IsUnit.mk0 _ ?_
    intro h0
    apply hy
    exact Subtype.ext h0
  · obtain ⟨g, hg, h, hh, h0, rfl⟩ := hS z
    have hh0 : (⟨h, hh⟩ : S) ∈ nonZeroDivisors S :=
      mem_nonZeroDivisors_of_ne_zero fun e => h0 (congrArg Subtype.val e)
    refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh0⟩), ?_⟩
    change g / h * h = g
    rw [div_mul_cancel₀ _ h0]
  · have hxy' : x = y := Subtype.ext hxy
    rw [hxy']

theorem eq_one_of_mul_eq_one {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : a * b = 1) : w a = 1 := by
  have h : w a * w b = 1 := by rw [← map_mul, hab, map_one]
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = w a * w b := h.symm
    _ ≤ w a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ = w a := mul_one _

theorem coe_zpow (f : K) (a : ℤ) : ((f ^ a : K) : Ω) = (f : Ω) ^ a := map_zpow₀ K.val f a

theorem prod_comp_finCast {α : Type*} [CommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) :
    ∏ i : Fin n, f (Fin.cast h.symm i) = ∏ i, f i := by
  subst h
  rfl

theorem sum_comp_finCast {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) :
    ∑ i : Fin n, f (Fin.cast h.symm i) = ∑ i, f i := by
  subst h
  rfl

theorem prop_comp_finCast {α : Type*} {m n : ℕ} (h : m = n) (P : ∀ n, (Fin n → α) → Prop) (x : Fin m → α)
    (hx : P m x) : P n (fun i => x (Fin.cast h.symm i)) := by
  subst h
  exact hx

theorem isUnitTimesMonomial_of_eq_mul_prod_zpow {R' : Subalgebra k K} {n : ℕ} (x : Fin n → R') {e : Ω}
    (he : e ∈ R'.map K.val) (he1 : w e = 1) (hinv : e⁻¹ ∈ R'.map K.val) (a : Fin n → ℤ) (ψ : K)
    (hψ : (ψ : Ω) = e * ∏ i, ((x i : K) : Ω) ^ a i) : Desingularization.IsUnitTimesMonomial R' x ψ := by
  obtain ⟨e', he', rfl⟩ := Subalgebra.mem_map.1 he
  obtain ⟨e'', he'', hinv'⟩ := Subalgebra.mem_map.1 hinv
  have h0 : (e' : Ω) ≠ 0 := by
    intro h
    simp [h] at he1
  have h1 : (⟨e', he'⟩ : R') * ⟨e'', he''⟩ = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change (e' : Ω) * e'' = 1
    rw [show ((e'' : K) : Ω) = (e' : Ω)⁻¹ from hinv', mul_inv_cancel₀ h0]
  refine ⟨⟨⟨e', he'⟩, ⟨e'', he''⟩, h1, by rw [mul_comm]; exact h1⟩, a, ?_⟩
  apply Subtype.ext
  rw [hψ]
  simp [coe_zpow]

theorem exists_eq_mul_prod_zpow_of_isUnitTimesMonomial {R' : Subalgebra k K} {n : ℕ} {x : Fin n → R'} {ψ : K}
    (hR : ∀ f : R', Desingularization.restrict w K f ≤ 1) (h : Desingularization.IsUnitTimesMonomial R' x ψ) :
    ∃ e ∈ R'.map K.val, w e = 1 ∧ ∃ a : Fin n → ℤ, (ψ : Ω) = e * ∏ i, ((x i : K) : Ω) ^ a i := by
  obtain ⟨e, a, rfl⟩ := h
  refine ⟨(((e : R') : K) : Ω), coe_mem_map_val_iff.2 (e : R').2, ?_, a, by simp [coe_zpow]⟩
  refine eq_one_of_mul_eq_one (b := (((e⁻¹ : R'ˣ) : R') : K)) (hR _) (hR _) ?_
  exact congrArg (fun g : R' => ((g : K) : Ω)) e.mul_inv

theorem essFiniteType_centerSubalgebra_of_fg {B : Subalgebra k Ω} (hB : B.FG) : Algebra.EssFiniteType k (centerSubalgebra w B) := by
  have hBR : B ≤ centerSubalgebra w B := le_centerSubalgebra B
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Algebra B (centerSubalgebra w B) := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  have : IsScalarTower k B (centerSubalgebra w B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid B :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M (centerSubalgebra w B) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : B) : Ω) = 1 := y.2
      have h0 : ((y : B) : Ω) ≠ 0 := by
        intro h
        rw [h] at hy
        simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, inv_mem_centerSubalgebra (hBR (y : B).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 z.2
      have h0 : h ≠ 0 := by
        intro h'
        rw [h'] at hh1
        simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B (centerSubalgebra w B) x : centerSubalgebra w B) : Ω) = algebraMap B (centerSubalgebra w B) y :=
        congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  have : Algebra.EssFiniteType B (centerSubalgebra w B) := Algebra.EssFiniteType.of_isLocalization (centerSubalgebra w B) M
  exact Algebra.EssFiniteType.comp k B (centerSubalgebra w B)

theorem multiplicativelyIndependentValues_restrict_iff {m : ℕ} (x : Fin m → K) : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  simp only [Desingularization.MultiplicativelyIndependentValues, Desingularization.restrict, Valuation.comap_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, h2⟩
  · exact fun h => h1 i (Subtype.ext h)
  · exact fun h => h1 i (by simp [h])

variable {κ : Subfield Ω} {L : IntermediateField κ Ω}

theorem rationalRank_restrict_eq_of_coe_eq (h : (L : Set Ω) = K) : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w K) := by
  have hm : ∀ f, f ∈ L ↔ f ∈ K := fun f => Set.ext_iff.1 h f
  unfold Desingularization.rationalRank
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => ⟨x i, (hm _).1 (x i).2⟩, (multiplicativelyIndependentValues_restrict_iff _).2 ((multiplicativelyIndependentValues_restrict_iff x).1 hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun i => ⟨x i, (hm _).2 (x i).2⟩, (multiplicativelyIndependentValues_restrict_iff _).2 ((multiplicativelyIndependentValues_restrict_iff x).1 hx)⟩

theorem restrict_algebraMap_eq_one_of_isAffineModel {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) : ∀ c : κ, c ≠ 0 → Desingularization.restrict w L (algebraMap κ L c) = 1 := fun c hc =>
  eq_one_of_mul_eq_one (w := w) (a := (c : Ω)) (b := ((c⁻¹ : κ) : Ω)) (hA.2.1 _ (hA.ground_subset _ c.2)) (hA.2.1 _ (hA.ground_subset _ (c⁻¹).2))
    (by rw [← Subfield.coe_mul, mul_inv_cancel₀ hc]; rfl)

theorem essFiniteType_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (h : (L : Set Ω) = K) {A : Subalgebra k Ω}
    (hA : IsAffineModel κ w K A) : Algebra.EssFiniteType κ L := by
  obtain ⟨S, hS⟩ := toGroundSubalgebra_fg hk hA
  refine IntermediateField.essFiniteType_iff.2 ⟨S, le_antisymm ?_ fun f hf => ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    have hz' : z ∈ toGroundSubalgebra A hA.ground_subset := hS ▸ Algebra.subset_adjoin hz
    rw [h]
    exact hA.le_toSubalgebra hz'
  · obtain ⟨g, hg, d, hd, rfl⟩ := (hA.2.2 f).1 (Set.ext_iff.1 h f |>.1 hf)
    have key : ∀ z ∈ A, z ∈ IntermediateField.adjoin κ (S : Set Ω) := fun z hz =>
      IntermediateField.algebra_adjoin_le_adjoin κ (S : Set Ω) (by rw [hS]; exact hz)
    exact div_mem (key g hg) (key d hd)

theorem isAffineModel_ofGroundSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {A₀ : Subalgebra k Ω} (hA₀ : IsAffineModel κ w K A₀)
    {B : Subalgebra κ Ω} (hB : B.FG) (h1 : ∀ f ∈ B, w f ≤ 1) (hK : ∀ f, f ∈ K ↔ ∃ g ∈ B, ∃ h ∈ B, f = g / h) :
    IsAffineModel κ w K (ofGroundSubalgebra hk B) := by
  obtain ⟨S, rfl⟩ := hB
  exact ⟨⟨fun c hc => (Algebra.adjoin κ (S : Set Ω)).algebraMap_mem ⟨c, hc⟩, hA₀.1.2.1, S, ofGroundSubalgebra_adjoin hk _⟩, h1, hK⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials

end EssentiallyFiniteTypeCenter
