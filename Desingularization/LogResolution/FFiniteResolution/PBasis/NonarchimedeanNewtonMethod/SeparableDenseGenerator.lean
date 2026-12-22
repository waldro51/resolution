module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.SeparableApproximation
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableClosure
public import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentation
public import Desingularization.LogResolution.FFiniteResolution.PBasis.GroundFieldChangeReductions

@[expose] public section

section SeparableApproximationOfClosure

open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {Jc : Type*} [Fintype Jc] {eI : Jc → α ⊕ β → ℕ} {ex : kst → Jc → kst} {c0 : α → K0} {alK : kst → K0}
variable {γ J : Type*} [Fintype γ] [DecidableEq γ] [Fintype J]
variable {P : γ ⊕ β → J → MvPolynomial γ kst}
variable (w : Valuation E ℝ≥0)

theorem valuation_eval₂_le_pow_of_degree_le (χ : kst →+* E) (hχ : ∀ c, w (χ c) ≤ 1) (g : γ → E) {B : ℝ≥0} (hB : 1 ≤ B)
    (hg : ∀ i, w (g i) ≤ B) (Dm : ℕ) (Q : MvPolynomial γ kst)
    (hdeg : ∀ m ∈ Q.support, ∑ i ∈ m.support, m i ≤ Dm) : w (eval₂ χ g Q) ≤ B ^ Dm := by
  rw [eval₂_eq]
  refine Valuation.map_sum_le w fun m hm => ?_
  rw [map_mul]
  calc _ ≤ 1 * B ^ Dm := mul_le_mul' (hχ _)
        (valuation_prod_pow_le_of_sum_le w (V := Sum.elim g (fun _ : Unit => (0 : E))) hB (fun i => by simpa using hg i) m (hdeg m hm))
    _ = B ^ Dm := one_mul _

theorem valuation_aeval_systemRightSide_sub_self_le_max [hp : Fact p.Prime] [CharP E p] (s : α ⊕ β → kst) (χ : kst →+* E)
    (hex : ∀ c, c = ∑ I, (∏ i, s i ^ eI I i) * ex c I ^ p) {ρ0 : ℝ≥0} (hρ : ρ0 ≤ 1)
    (hcl : ∀ c, w (χ c - alK c) ≤ ρ0) (hc0 : ∀ i, (c0 i : E) = χ (s (Sum.inl i))) (hs1 : ∀ i, w (χ (s i)) ≤ 1)
    (hχ1 : ∀ c, w (χ c) ≤ 1) (g : γ → E) (T : J → E)
    (hP : ∀ j, Sum.elim g (fun k => χ (s (Sum.inr k))) j = ∑ I, T I * (eval₂ χ g (P j I)) ^ p)
    (T' : J → K0) {η : ℝ≥0} (hTT : ∀ I, w ((T' I : E) - T I) ≤ η)
    {B Tb : ℝ≥0} (hB : 1 ≤ B) (hg : ∀ i, w (g i) ≤ B) (hT' : ∀ I, w (T' I : E) ≤ Tb)
    (Dm : ℕ) (hdeg : ∀ j I, ∀ m ∈ (P j I).support, ∑ i ∈ m.support, m i ≤ Dm) (n : ℕ) (j : γ ⊕ β) :
    w (aeval (Sum.elim g (fun k => χ (s (Sum.inr k)))) (systemRightSide p K0 eI ex c0 alK P T' n j) -
      Sum.elim g (fun k => χ (s (Sum.inr k))) j) ≤ max (Tb * (B ^ Dm * ρ0 ^ (n + 1)) ^ p) (η * (B ^ Dm) ^ p) := by
  rw [aeval_systemRightSide]
  conv_lhs => rw [hP j]
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun I _ => ?_
  set F := aeval (Sum.elim g (fun k => χ (s (Sum.inr k)))) (expandedPolynomial p K0 eI ex c0 alK P n j I)
  set G := eval₂ χ g (P j I)
  have e : (T' I : E) * F ^ p - T I * G ^ p = (T' I : E) * (F - G) ^ p + ((T' I : E) - T I) * G ^ p := by
    rw [sub_pow_char]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow]
    refine mul_le_mul' (hT' I) (pow_le_pow_left' ?_ _)
    show w (aeval (Sum.elim g (fun k => χ (s (Sum.inr k)))) (expandedPolynomial p K0 eI ex c0 alK P n j I) - eval₂ χ g (P j I)) ≤ _
    rw [aeval_expandedPolynomial, eval₂_eq, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun m hm => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← sub_mul, map_mul, Valuation.map_sub_swap]
    calc _ ≤ ρ0 ^ (n + 1) * B ^ Dm :=
          mul_le_mul' (valuation_sub_aeval_truncatedExpansion_le p K0 w s χ hex hρ hcl hc0 hs1 n _)
            (valuation_prod_pow_le_of_sum_le w (V := Sum.elim g (fun k => χ (s (Sum.inr k)))) hB (fun i => by simpa using hg i) m
              (hdeg j I m hm))
      _ = B ^ Dm * ρ0 ^ (n + 1) := mul_comm _ _
  · rw [map_mul, map_pow]
    exact mul_le_mul' (hTT I) (pow_le_pow_left' (valuation_eval₂_le_pow_of_degree_le w χ hχ1 g hB hg Dm _ (hdeg j I)) _)

end

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {γ J : Type*} [Fintype γ] [DecidableEq γ] [Fintype J]
variable (w : Valuation E ℝ≥0)

theorem exists_separable_approximation_of_coeffs_mem_closure [hp : Fact p.Prime] [CharP E p] (hc : IsCompleteValuation w) (R0 : Subring E)
    (s : α ⊕ β → kst) (χ : kst →+* E) {Jc : Type*} [Fintype Jc] (eI : Jc → α ⊕ β → ℕ) (ex : kst → Jc → kst)
    (hex : ∀ c, c = ∑ I, (∏ i, s i ^ eI I i) * ex c I ^ p)
    (c0 : α → K0) (hc0 : ∀ i, (c0 i : E) = χ (s (Sum.inl i)))
    (alK : kst → K0) (hal1 : ∀ c, w (alK c : E) ≤ 1) {ρ0 : ℝ≥0} (hρ : ρ0 < 1) (hcl : ∀ c, w (χ c - alK c) ≤ ρ0)
    (P : γ ⊕ β → J → MvPolynomial γ kst) (T : J → E) (g : γ → E)
    (hP : ∀ j, Sum.elim g (fun k => χ (s (Sum.inr k))) j = ∑ I, T I * (eval₂ χ g (P j I)) ^ p)
    (hTapp : ∀ η : ℝ≥0, 0 < η → ∃ T' : J → K0, (∀ I, (T' I : E) ∈ R0) ∧ ∀ I, w ((T' I : E) - T I) < η)
    (hRal : ∀ c, (alK c : E) ∈ R0) (hRχ : ∀ c, χ c ∈ R0) (hRg : ∀ i, g i ∈ R0)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (h' : γ → E) (z' : β → E), (∀ i, w (h' i - g i) < δ) ∧
      (∀ k, w (z' k - (χ (s (Sum.inr k)) - alK (s (Sum.inr k)))) < δ) ∧
      (∀ i, h' i ∈ closure w R0) ∧ (∀ k, z' k ∈ closure w R0) ∧
      (∀ i, IsIntegral K0 (h' i) ∧ IsSeparable K0 (h' i)) ∧ (∀ k, IsIntegral K0 (z' k) ∧ IsSeparable K0 (z' k)) ∧
      (∀ i, g i ∈ closure w (Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z'))) ∧
      (∀ c, χ c ∈ closure w (Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z'))) := by
  classical
  have hp2 := hp.out.two_le
  have hρ1 : ρ0 ≤ 1 := hρ.le
  have hχ1 : ∀ c, w (χ c) ≤ 1 := fun c => by
    have e : χ c = (χ c - alK c) + alK c := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le ((hcl _).trans hρ1) (hal1 _))
  have hs1 : ∀ i, w (χ (s i)) ≤ 1 := fun i => hχ1 _
  have h0 : ∀ i, w (c0 i : E) ≤ 1 := fun i => by rw [hc0]; exact hs1 _
  have hTcl : ∀ I, T I ∈ closure w K0 := fun I => (mem_closure_iff w).2 fun η hη => by
    obtain ⟨T', -, hT'⟩ := hTapp η hη
    exact ⟨T' I, (T' I).2, by rw [Valuation.map_sub_swap]; exact hT' I⟩
  set Dm : ℕ := Finset.univ.sup fun jI : (γ ⊕ β) × J => (P jI.1 jI.2).support.sup fun m => ∑ i ∈ m.support, m i
  have hdeg : ∀ j I, ∀ m ∈ (P j I).support, ∑ i ∈ m.support, m i ≤ Dm := fun j I m hm =>
    (Finset.le_sup (f := fun m : γ →₀ ℕ => ∑ i ∈ m.support, m i) hm).trans
      (Finset.le_sup (f := fun jI : (γ ⊕ β) × J => (P jI.1 jI.2).support.sup fun m => ∑ i ∈ m.support, m i)
        (Finset.mem_univ (j, I)))
  set B : ℝ≥0 := max 1 (supValuation w g)
  have hB : 1 ≤ B := le_max_left _ _
  have hgB : ∀ i, w (g i) ≤ B := fun i => (le_supValuation w g i).trans (le_max_right _ _)
  set Tb : ℝ≥0 := max 1 (supValuation w T)
  have hTb : 1 ≤ Tb := le_max_left _ _
  have hT : ∀ I, w (T I) ≤ Tb := fun I => (le_supValuation w T I).trans (le_max_right _ _)
  set L : ℝ≥0 := B ^ Dm
  have hL : 1 ≤ L := one_le_pow₀ hB
  set r : ℝ≥0 := min 1 (1 / (2 * Tb * L ^ p)) with hr
  have hr0 : 0 < r := lt_min one_pos (by
    have : 0 < 2 * Tb * L ^ p := by positivity
    positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  set xpt : γ ⊕ β → E := Sum.elim g (fun k => χ (s (Sum.inr k)))
  set eps : ℕ → ℝ≥0 := fun n => Tb * (L * ρ0 ^ (n + 1)) ^ p
  have hbnd : ∀ V : γ ⊕ β → E, supValuation w (V - xpt) ≤ r →
      (∀ i, w (V (Sum.inl i)) ≤ B) ∧ (∀ k, w (V (Sum.inr k)) ≤ 1) := by
    intro V hV
    have key : ∀ l, w (V l) ≤ max r (w (xpt l)) := fun l => by
      have e : V l = (V l - xpt l) + xpt l := by ring
      rw [e]; exact (Valuation.map_add _ _ _).trans (max_le_max (le_supValuation w (V - xpt) l |>.trans hV) le_rfl)
    refine ⟨fun i => (key _).trans (max_le (hr1.trans hB) (by simpa [xpt] using hgB i)), fun k => (key _).trans
      (max_le hr1 (by simpa [xpt] using hs1 _))⟩
  have hconG : ∀ (K : Subfield E) (cK : α → K) (aK : kst → K) (TK : J → K), (∀ c, w (aK c : E) ≤ 1) →
      (∀ i, w (cK i : E) ≤ 1) → (∀ I, w (TK I : E) ≤ Tb) → ∀ n V V', supValuation w (V - xpt) ≤ r → supValuation w (V' - xpt) ≤ r →
      supValuation w ((fun j => aeval V (systemRightSide p K eI ex cK aK P TK n j)) - (fun j => aeval V' (systemRightSide p K eI ex cK aK P TK n j)))
        ≤ supValuation w (V - V') / 2 := by
    intro K cK aK TK ha hcK hTK n V V' hV hV'
    have hd : supValuation w (V - V') ≤ r :=
      (supValuation_sub_le_max w V xpt V').trans (max_le hV (by rw [supValuation_sub_comm]; exact hV'))
    obtain ⟨h1, h2⟩ := hbnd V hV
    obtain ⟨h1', h2'⟩ := hbnd V' hV'
    refine supValuation_le w fun j => ?_
    refine (valuation_aeval_systemRightSide_sub_le w Dm hdeg ha hcK hTK hB h1 h2 h1' h2' (fun l => le_supValuation w (V - V') l) n j).trans ?_
    exact mul_mul_pow_le_half_of_le p hp2 hTb hL hr hd
  have heps : ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ n ≥ N, eps n < η := fun η hη =>
    exists_mul_pow_lt_of_lt_one p (by omega) hTb hL hρ hη
  have h00 : supValuation w (xpt - xpt) ≤ r := by rw [sub_self]; exact supValuation_zero_le w r
  have hxR : ∀ l, xpt l ∈ R0 := fun l => by
    cases l with
    | inl i => simpa [xpt] using hRg i
    | inr k => simpa [xpt] using hRχ _
  have hc0R : ∀ i, (c0 i : E) ∈ R0 := fun i => by rw [hc0]; exact hRχ _
  obtain ⟨N1, hN1⟩ := heps (min δ r) (lt_min hδ hr0)
  have hε1 : eps N1 < min δ r := hN1 N1 le_rfl
  set η1 : ℝ≥0 := min 1 (min δ r / (2 * L ^ p)) with hη1
  have hL0 : 0 < L ^ p := pow_pos (lt_of_lt_of_le one_pos hL) _
  have hη10 : 0 < η1 := lt_min one_pos (div_pos (lt_min hδ hr0) (by positivity))
  have hη1L : η1 * L ^ p < min δ r := by
    calc η1 * L ^ p ≤ min δ r / (2 * L ^ p) * L ^ p := mul_le_mul' (min_le_right _ _) le_rfl
      _ = min δ r / 2 := by field_simp
      _ < min δ r := NNReal.half_lt_self (lt_min hδ hr0).ne'
  obtain ⟨T', hT'R, hT'T⟩ := hTapp η1 hη10
  have hT'b : ∀ I, w (T' I : E) ≤ Tb := fun I => by
    have e : (T' I : E) = ((T' I : E) - T I) + T I := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le ((hT'T I).le.trans ((min_le_left _ _).trans hTb)) (hT I))
  set Ψ1 : (γ ⊕ β → E) → (γ ⊕ β → E) := fun V j => aeval V (systemRightSide p K0 eI ex c0 alK P T' N1 j)
  have hfix1 : supValuation w (Ψ1 xpt - xpt) ≤ max (eps N1) (η1 * L ^ p) := supValuation_le w fun j =>
    valuation_aeval_systemRightSide_sub_self_le_max p K0 w s χ hex hρ1 hcl hc0 hs1 hχ1 g T hP T' (fun I => (hT'T I).le) hB hgB hT'b Dm hdeg N1 j
  have hε1' : max (eps N1) (η1 * L ^ p) < min δ r := max_lt hε1 hη1L
  obtain ⟨Y, hYfix, hYnv, hYcl⟩ := exists_apply_eq_self_mem_closure_of_contracting w hc Ψ1 xpt xpt r _ (hε1'.le.trans (min_le_right _ _))
    h00 (hconG K0 c0 alK T' hal1 h0 hT'b N1) hfix1 R0 hxR
    (fun V hV j => aeval_systemRightSide_mem R0 hT'R hRal hc0R hV N1 j)
  set h' : γ → E := fun i => Y (Sum.inl i)
  set z' : β → E := fun k => Y (Sum.inr k) - alK (s (Sum.inr k))
  have hYδ : ∀ l, w (Y l - xpt l) < δ := fun l =>
    ((le_supValuation w (Y - xpt) l).trans hYnv).trans_lt (hε1'.trans_le (min_le_left _ _))
  have hsep : ∀ l, IsIntegral K0 (Y l) ∧ IsSeparable K0 (Y l) := by
    refine isIntegral_and_isSeparable_of_jacobian_det_ne_zero (fun j => X j - systemRightSide p K0 eI ex c0 alK P T' N1 j) Y (fun j => ?_) ?_
    · rw [map_sub, aeval_X]
      have := congrFun hYfix j
      simp only [Ψ1] at this
      rw [this, sub_self]
    · have hM : (Matrix.of fun i j => aeval Y (pderiv j (X i - systemRightSide p K0 eI ex c0 alK P T' N1 i))) = 1 := by
        ext i j
        rw [Matrix.of_apply, map_sub, pderiv_systemRightSide, sub_zero, pderiv_X, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_apply, hij, Ne.symm hij]
      rw [hM, Matrix.det_one]; exact one_ne_zero
  have hsepz : ∀ k, IsIntegral K0 (z' k) ∧ IsSeparable K0 (z' k) := fun k => by
    have h2 : IsSeparable K0 (z' k) :=
      Field.isSeparable_sub (hsep (Sum.inr k)).2 (isSeparable_algebraMap (alK (s (Sum.inr k))))
    exact ⟨h2.isIntegral, h2⟩
  set Kb : Subfield E := closureSubfield w K0
  set c0b : α → Kb := fun i => ⟨c0 i, subset_closure w _ (c0 i).2⟩
  set alKb : kst → Kb := fun c => ⟨alK c, subset_closure w _ (alK c).2⟩
  set Tbb : J → Kb := fun I => ⟨T I, hTcl I⟩
  set K1 : Subfield E := Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z')
  have hK01 : ∀ a ∈ K0, a ∈ K1 := fun a ha => Subfield.subset_closure (Or.inl (Or.inl ha))
  have hY1 : ∀ l, Y l ∈ K1 := fun l => by
    cases l with
    | inl i => exact Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    | inr k =>
      have e : Y (Sum.inr k) = z' k + alK (s (Sum.inr k)) := by simp [z']
      rw [e]
      exact K1.add_mem (Subfield.subset_closure (Or.inr ⟨k, rfl⟩)) (hK01 _ (alK _).2)
  have hYr : supValuation w (Y - xpt) ≤ r := hYnv.trans (hε1'.le.trans (min_le_right _ _))
  have hClK : ∀ a ∈ closure w K0, a ∈ closure w K1 := fun a ha => closure_mono w (fun b hb => hK01 b hb) ha
  have hxK1 : ∀ l, xpt l ∈ closure w K1 := by
    intro l
    refine mem_closure_of_mem_closure_closure w ((mem_closure_iff w).2 fun η hη => ?_)
    obtain ⟨N2, hN2⟩ := heps (min η r) (lt_min hη hr0)
    have hε2 := hN2 N2 le_rfl
    have hpres : ∀ V : γ ⊕ β → E, (∀ l, V l ∈ closure w K1) → ∀ j,
        aeval V (systemRightSide p Kb eI ex c0b alKb P Tbb N2 j) ∈ closure w K1 := by
      intro V hV j
      have hT1 : ∀ I, ((Tbb I : Kb) : E) ∈ (closureSubfield w K1).toSubring := fun I => hClK _ (hTcl I)
      have ha1 : ∀ c, ((alKb c : Kb) : E) ∈ (closureSubfield w K1).toSubring := fun c => subset_closure w _ (hK01 _ (alK c).2)
      have hc1 : ∀ i, ((c0b i : Kb) : E) ∈ (closureSubfield w K1).toSubring := fun i => subset_closure w _ (hK01 _ (c0 i).2)
      have hV1 : ∀ l, V l ∈ (closureSubfield w K1).toSubring := hV
      exact aeval_systemRightSide_mem (closureSubfield w K1).toSubring hT1 ha1 hc1 hV1 N2 j
    have hfix2 : supValuation w ((fun j => aeval xpt (systemRightSide p Kb eI ex c0b alKb P Tbb N2 j)) - xpt) ≤ eps N2 :=
      supValuation_le w fun j => valuation_aeval_systemRightSide_sub_self_le p Kb w s χ hex hρ1 hcl hc0 hs1 g hP hB hgB hT Dm hdeg N2 j
    obtain ⟨Y2, -, hY2nv, hY2cl⟩ := exists_apply_eq_self_mem_closure_of_contracting w hc (fun V j => aeval V (systemRightSide p Kb eI ex c0b alKb P Tbb N2 j))
      xpt Y r (eps N2) (hε2.le.trans (min_le_right _ _)) hYr (hconG Kb c0b alKb Tbb hal1 h0 hT N2) hfix2
      (closure w K1) (fun l => subset_closure w _ (hY1 l)) (fun V hV j => hpres V hV j)
    refine ⟨Y2 l, mem_closure_of_mem_closure_closure w (hY2cl l), ?_⟩
    rw [Valuation.map_sub_swap]
    exact ((le_supValuation w (Y2 - xpt) l).trans hY2nv).trans_lt (hε2.trans_le (min_le_left _ _))
  have hχK1 : ∀ c, χ c ∈ closure w K1 := by
    intro c
    refine mem_closure_of_mem_closure_closure w ((mem_closure_iff w).2 fun η hη => ?_)
    obtain ⟨N3, hN3⟩ := exists_pow_lt_of_lt_one hη hρ
    refine ⟨aeval (fun k => χ (s (Sum.inr k))) (truncatedExpansion p K0 eI ex c0 alK N3 c), ?_, ?_⟩
    · exact aeval_truncatedExpansion_mem (closureSubfield w K1).toSubring (fun c => subset_closure w _ (hK01 _ (alK c).2))
        (fun i => subset_closure w _ (hK01 _ (c0 i).2))
        (fun k => (by simpa [xpt] using hxK1 (Sum.inr k) : χ (s (Sum.inr k)) ∈ _root_.Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation.closure w K1)) N3 c
    · refine (valuation_sub_aeval_truncatedExpansion_le p K0 w s χ hex hρ1 hcl hc0 hs1 N3 c).trans_lt ?_
      exact (pow_le_pow_of_le_one zero_le hρ1 (Nat.le_succ N3)).trans_lt hN3
  refine ⟨h', z', fun i => by simpa [xpt] using hYδ (Sum.inl i), fun k => ?_, fun i => hYcl _, fun k => ?_,
    fun i => hsep _, hsepz, fun i => by simpa [xpt] using hxK1 (Sum.inl i), hχK1⟩
  · have e : z' k - (χ (s (Sum.inr k)) - alK (s (Sum.inr k))) = Y (Sum.inr k) - xpt (Sum.inr k) := by
      simp [z', xpt]
    rw [e]; exact hYδ _
  · exact (closureSubring w R0).sub_mem (hYcl _) (subset_closure w _ (hRal _))

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end SeparableApproximationOfClosure

section SeparablePrimitiveElement

section SeparablePrimitiveElementDefs

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

def ExistsSeparablePrimitiveElement : Prop :=
  ∀ (Ω : Type u) [Field Ω] (κ' : Subfield Ω) {m : ℕ} (t₀ : Fin m → Ω) {ι : Type} [Fintype ι] (h : ι → Ω),
    (∀ i, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) (h i) ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) (h i)) →
    ∃ y : Ω, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) =
        (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range h) : Set Ω)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end SeparablePrimitiveElementDefs

section SeparablePrimitiveElement

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open IntermediateField

theorem existsSeparablePrimitiveElement : ExistsSeparablePrimitiveElement.{u} := by
  intro Ω _ κ' m t₀ ι _ h hh
  set E := IntermediateField.adjoin κ' (Set.range t₀) with hE
  set K := IntermediateField.adjoin E (Set.range h) with hK
  have : Finite (Set.range h) := Set.finite_range h |>.to_subtype
  have : FiniteDimensional E K :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hh i).1)
  have : Algebra.IsSeparable E K :=
    (isSeparable_adjoin_iff_isSeparable E Ω).2 (by rintro _ ⟨i, rfl⟩; exact (hh i).2)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E K
  have hsepα : IsSeparable E (α : Ω) :=
    IsSeparable.map K.val Subtype.val_injective (Algebra.IsSeparable.isSeparable E α)
  have hKy : IntermediateField.adjoin E {(α : Ω)} = K := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact α.2
    · intro x hx
      have hmem : (⟨x, hx⟩ : K) ∈ (IntermediateField.adjoin E {α} : IntermediateField E K) := by
        rw [hα]; exact IntermediateField.mem_top
      have h2 : x ∈ (IntermediateField.adjoin E {α}).map K.val := ⟨⟨x, hx⟩, hmem, rfl⟩
      rw [adjoin_map, Set.image_singleton] at h2
      exact h2
  refine ⟨(α : Ω), hsepα.isIntegral, hsepα, ?_⟩
  have e1 := adjoin_adjoin_left κ' (Set.range t₀) {(α : Ω)}
  have e2 := adjoin_adjoin_left κ' (Set.range t₀) (Set.range h)
  rw [Set.insert_eq, Set.union_comm, ← e1, ← e2, hKy]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end SeparablePrimitiveElement

end SeparablePrimitiveElement

open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

theorem existsSeparableDenseGenerator (p : ℕ) [hp : Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsSeparableDenseGenerator.{u} p := by
  intro Ω _ _ _ w hc κ L hFF hValFFinite κ' ι ρ hρ hιρ hκ'triv hκ'L m N t₀ τ hτ ht₀ hτcl
  classical
  haveI : Algebra.EssFiniteType κ L := hValFFinite.1
  obtain ⟨s, f, M, h, σ, P, hsf, hσ, hP, hfrac⟩ := Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox.exists_generators_frobenius_presentation p κ L hFF τ hτ
  set E0 : IntermediateField κ' Ω := IntermediateField.adjoin κ' (Set.range t₀)
  set K0 : Subfield Ω := E0.toSubfield
  set Lsub : Subfield Ω := L.toSubfield
  set R0 : Subring Ω := (closureSubfield w Lsub).toSubring
  have hE0L : ∀ a ∈ K0, a ∈ closure w Lsub := by
    intro a ha
    have hle : K0 ≤ closureSubfield w Lsub := by
      show E0.toSubfield ≤ closureSubfield w Lsub
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · exact (mem_closure_iff w).2 (hκ'L _ c.2)
      · exact (mem_closure_iff w).2 (ht₀ i _ rfl)
    exact hle ha
  set sfun : Empty ⊕ s → κ := Sum.elim (fun e => e.elim) (fun u => u.1)
  set eI : s → Empty ⊕ s → ℕ := fun u i => if i = Sum.inr u then 1 else 0
  set ex : κ → s → κ := fun c u => f c u.1
  have hex : ∀ c, c = ∑ u, (∏ i, sfun i ^ eI u i) * ex c u ^ p := by
    intro c
    have hmon : ∀ u : s, (∏ i, sfun i ^ eI u i) = u.1 := by
      intro u
      rw [Fintype.prod_eq_single (Sum.inr u) (fun i hi => by simp [eI, hi])]
      simp [eI, sfun]
    simp only [hmon]
    conv_lhs => rw [hsf c]
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  set χ : κ →+* Ω := κ.subtype
  have memE0 : ∀ a ∈ κ', a ∈ K0 := fun a ha => by
    show a ∈ E0
    exact IntermediateField.algebraMap_mem E0 ⟨a, ha⟩
  set alK : κ → K0 := fun c => ⟨ι c, memE0 _ (ι c).2⟩
  have hal1 : ∀ c, w (alK c : Ω) ≤ 1 := fun c => by
    by_cases h0 : ι c = 0
    · simp [alK, h0]
    · exact (hκ'triv (ι c) h0).le
  have hcl : ∀ c, w (χ c - alK c) ≤ ρ := fun c => by
    rw [Valuation.map_sub_swap]; exact hιρ c
  set c0 : Empty → K0 := fun e => e.elim
  set P' : Fin M ⊕ s → (Fin N → Fin p) → MvPolynomial (Fin M) κ := Sum.elim P (fun u => P (σ u.1))
  set T : (Fin N → Fin p) → Ω := fun I => ((pMonomial p τ I : L) : Ω)
  set g : Fin M → Ω := fun i => (h i : Ω)
  have hxa : ∀ Q : MvPolynomial (Fin M) κ, ((aeval h Q : L) : Ω) = eval₂ χ g Q := fun Q => by
    rw [aeval_def]
    have := MvPolynomial.eval₂_comp_left (L.val : L →+* Ω) (algebraMap κ L) h Q
    exact this
  have hgi : ∀ i, g i = ∑ I, T I * (eval₂ χ g (P i I)) ^ p := fun i => by
    have e := congrArg (fun z : L => (z : Ω)) (hP i)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow, hxa] at e
    exact e
  have hP'' : ∀ j, Sum.elim g (fun u => χ (sfun (Sum.inr u))) j = ∑ I, T I * (eval₂ χ g (P' j I)) ^ p := by
    intro j
    cases j with
    | inl i => exact hgi i
    | inr u =>
      have e : χ (sfun (Sum.inr u)) = g (σ u.1) := by
        simp only [χ, sfun, g, Sum.elim_inr, hσ u.1 u.2]; rfl
      simp only [Sum.elim_inr]
      rw [e]; exact hgi _
  have hTcl : ∀ I, T I ∈ closure w K0 := by
    intro I
    have : ∀ j, ((τ j : L) : Ω) ∈ closureSubfield w K0 := fun j => (mem_closure_iff w).2 (hτcl j _ rfl)
    show ((pMonomial p τ I : L) : Ω) ∈ closureSubfield w K0
    unfold pMonomial
    simp only [IntermediateField.coe_prod, IntermediateField.coe_pow]
    exact (closureSubfield w K0).prod_mem fun j _ => (closureSubfield w K0).pow_mem (this j) _
  have hTapp : ∀ η : ℝ≥0, 0 < η → ∃ T' : (Fin N → Fin p) → K0, (∀ I, (T' I : Ω) ∈ R0) ∧
      ∀ I, w ((T' I : Ω) - T I) < η := by
    intro η hη
    have := fun I => (mem_closure_iff w).1 (hTcl I) η hη
    choose T' hT'K hT'η using this
    refine ⟨fun I => ⟨T' I, hT'K I⟩, fun I => hE0L _ (hT'K I), fun I => ?_⟩
    rw [Valuation.map_sub_swap]; exact hT'η I
  have hLR : ∀ a ∈ Lsub, a ∈ R0 := fun a ha => subset_closure w _ ha
  have hRal : ∀ c, (alK c : Ω) ∈ R0 := fun c => (mem_closure_iff w).2 (hκ'L _ (ι c).2)
  have hRχ : ∀ c, χ c ∈ R0 := fun c => hLR _ (IntermediateField.algebraMap_mem L c)
  have hRg : ∀ i, g i ∈ R0 := fun i => hLR _ (h i).2
  obtain ⟨h', z', -, -, hh'R, hz'R, hh'sep, hz'sep, hgK1, hχK1⟩ :=
    exists_separable_approximation_of_coeffs_mem_closure p K0 w hc R0 sfun χ eI ex hex c0 (fun e => e.elim) alK hal1 hρ hcl P' T g hP'' hTapp hRal hRχ hRg 1
      one_pos
  set H : Fin M ⊕ s → Ω := Sum.elim h' z'
  have hHsep : ∀ i, IsIntegral E0 (H i) ∧ IsSeparable E0 (H i) := fun i => by
    cases i with
    | inl i => exact hh'sep i
    | inr u => exact hz'sep u
  set H2 : Fin (Fintype.card (Fin M ⊕ s)) → Ω := fun i => H ((Fintype.equivFin (Fin M ⊕ s)).symm i)
  have hH2 : Set.range H2 = Set.range H := (Fintype.equivFin (Fin M ⊕ s)).symm.surjective.range_comp H
  obtain ⟨y, hyi, hys, hyeq⟩ := existsSeparablePrimitiveElement Ω κ' t₀ H2 (fun i => hHsep _)
  rw [hH2] at hyeq
  refine ⟨y, hyi, hys, ?_, ?_⟩
  · intro a ha
    set K1 : Subfield Ω := Subfield.closure ((K0 : Set Ω) ∪ Set.range h' ∪ Set.range z')
    have hK1 : ∀ z ∈ K1, z ∈ (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) := by
      intro z hz
      rw [hyeq]
      have hle : K1 ≤ (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range H)).toSubfield := by
        refine Subfield.closure_le.2 ?_
        rintro z ((hz | ⟨i, rfl⟩) | ⟨u, rfl⟩)
        · exact IntermediateField.adjoin.mono κ' _ _ Set.subset_union_left hz
        · exact IntermediateField.subset_adjoin κ' _ (Or.inr ⟨Sum.inl i, rfl⟩)
        · exact IntermediateField.subset_adjoin κ' _ (Or.inr ⟨Sum.inr u, rfl⟩)
      exact hle hz
    have hR : (Algebra.adjoin κ (Set.range h)).toSubring ≤ (closureSubfield w K1).toSubring.comap L.val.toRingHom := by
      rw [Algebra.adjoin_eq_ring_closure]
      refine Subring.closure_le.2 ?_
      rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · exact hχK1 c
      · exact hgK1 i
    obtain ⟨a', ha', b', hb', hb0, hab⟩ := hfrac ⟨a, ha⟩
    have ha2 : a = ((a' : L) : Ω) / ((b' : L) : Ω) := by
      have hb0' : ((b' : L) : Ω) ≠ 0 := by
        intro h0; apply hb0; exact Subtype.ext h0
      rw [eq_div_iff hb0']
      have := congrArg (fun z : L => (z : Ω)) hab
      simpa using this
    have hmem : a ∈ closure w K1 := by
      rw [ha2]
      exact (closureSubfield w K1).div_mem (hR ha') (hR hb')
    exact (mem_closure_iff w).1 (closure_mono w hK1 hmem)
  · intro a ha
    rw [hyeq] at ha
    have hle : (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range H)).toSubfield ≤ closureSubfield w Lsub := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨c, rfl⟩ | (⟨i, rfl⟩ | ⟨i, rfl⟩))
      · exact (mem_closure_iff w).2 (hκ'L _ c.2)
      · exact (mem_closure_iff w).2 (ht₀ i _ rfl)
      · cases i with
        | inl i => exact mem_closure_of_mem_closure_closure w (hh'R i)
        | inr u => exact mem_closure_of_mem_closure_closure w (hz'R u)
    exact (mem_closure_iff w).1 (hle ha)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
