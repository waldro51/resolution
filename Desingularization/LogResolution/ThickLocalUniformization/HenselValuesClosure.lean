module

public import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesExtendToSubrings
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionIdentityPrinciple
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring

@[expose] public section

section IdentityPrinciple

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

theorem existsTwistedRingHomOfHenselValues : ExistsTwistedRingHomOfHenselValues.{u} := by
  classical
  intro Ω _ _ _ _ κ p e _ _ t A h hA hid D _ _ Hs hHs g hg hl χ hχ
  letI := algebraOfLE h
  have hL := henselValues.closedUnderRingOperations (F := Ω) κ (normLtOneIdeal A)
  have hAi := isAdmissible_normLtOneIdeal_subtype hA
  obtain ⟨σ, hσ, htw⟩ := hl
  have h0 : ∀ b, ∃ G, IsPresentedFunctionWithResidue κ (normLtOneIdeal A) G 0 ∧ σ b = G A.subtype := fun b => by
    obtain ⟨⟨_, G, a, hG, e1⟩, h1⟩ := hσ b
    refine ⟨G, hL.2.2.1 G a 0 hG ?_, e1⟩
    have h2 := (hL.2.2.2.2.1 G a hG _ hAi).1
    rw [← e1] at h2
    rw [sub_zero, mem_normLtOneIdeal_iff hA]
    have : (a : Ω) = σ b - (σ b - A.subtype a) := by simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt h1 h2)
  choose G hG hGσ using h0
  have hser := fun c => isPresentedFunctionWithResidue_tsum t G (fun _ => 0) (fun _ => zero_mem _) hG (t.T c)
  have hval : ∀ c, (∑' d : Fin e →₀ ℕ, A.subtype (algebraMap κ A (t.T c d)) * ∏ i, G i A.subtype ^ d i) =
      g (algebraMap κ D c) := fun c => by
    have := Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t κ.subtype (fun c => hA _ (h c.2)) σ (fun b => (hσ b).2) _ htw c
    simp only [hGσ] at this
    exact this.symm
  have hmem : ∀ d, g d ∈ henselValues κ A := fun d => by
    have hd : d ∈ Algebra.adjoin κ Hs := hHs ▸ Algebra.mem_top
    induction hd using Algebra.adjoin_induction with
    | mem x hx => exact hg x hx
    | algebraMap c => exact ⟨h, _, _, hser c, (hval c).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact (subring κ A h).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (subring κ A h).mul_mem hx hy
  choose _ fa ra hfa hv using hmem
  have hΓ : ∀ d F, IsHenselFunction κ (normLtOneIdeal A) F → F A.subtype = g d → F χ = fa d χ := by
    rintro d F ⟨b, hF⟩ hFd
    have hD := (hL.2.1 _ _ _ _ hF (hL.2.1 _ _ _ _ (hfa d) (hfa d)).2.2).1
    have := hid _ ⟨_, hD⟩ (by simp only [hFd, ← hv d, add_neg_cancel]) χ hχ
    simpa only [← sub_eq_add_neg, sub_eq_zero] using this
  let Γ : D →+* Ω :=
    { toFun := fun d => fa d χ
      map_one' := (hΓ 1 _ ⟨_, hL.1 1⟩ (by simp)).symm.trans (by simp)
      map_zero' := (hΓ 0 _ ⟨_, hL.1 0⟩ (by simp)).symm.trans (by simp)
      map_mul' := fun x y => (hΓ (x * y) _ ⟨_, (hL.2.1 _ _ _ _ (hfa x) (hfa y)).2.1⟩
        (by show fa x A.subtype * fa y A.subtype = g (x * y); rw [map_mul, hv x, hv y])).symm
      map_add' := fun x y => (hΓ (x + y) _ ⟨_, (hL.2.1 _ _ _ _ (hfa x) (hfa y)).1⟩
        (by show fa x A.subtype + fa y A.subtype = g (x + y); rw [map_add, hv x, hv y])).symm }
  have hGs : ∀ b, ‖G b χ‖ < 1 := fun b => by simpa using (hL.2.2.2.2.1 _ _ (hG b) χ hχ).1
  refine ⟨Γ, fun d => ⟨⟨_, ⟨_, hfa d⟩, (hv d).symm⟩, hΓ d⟩, fun b => G b χ, hGs, ?_⟩
  obtain ⟨χ', hχ', -⟩ := twistExistsUnique t Ω (χ.comp (algebraMap κ A)) (fun b => G b χ) (fun _ => hχ.1 _) hGs
  have : Γ.comp (algebraMap κ D) = χ' := by
    ext c
    rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t _ (fun _ => hχ.1 _) _ hGs _ hχ' c]
    exact (hΓ _ _ ⟨_, hser c⟩ (hval c)).symm
  rw [this]; exact hχ'

theorem identityPrinciple_of_isThickPBasisRing (p : ℕ) [Fact p.Prime] {K Ω : Type u} [Field K] [CharP K p] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] (v : Valuation K ℝ≥0) (R : Subring K) {D : ℕ} (t : Fin D → K) (hT : IsThickPBasisRing p v R t)
    (P : K →+* Ω) (hP : ∀ f, ‖P f‖₊ = v f) (κ : Subfield Ω) (h : κ.toSubring ≤ R.map P) : IdentityPrinciple κ (R.map P) h := by
  letI := algebraOfLE h
  let ε : R ≃+* R.map P := R.equivMapOfInjective P P.injective
  letI : Algebra κ R := (ε.symm.toRingHom.comp (algebraMap κ (R.map P))).toAlgebra
  have hA : ∀ x ∈ R.map P, ‖x‖ ≤ 1 := by
    rintro _ ⟨r, hr, rfl⟩
    have : ‖P r‖₊ ≤ 1 := by rw [hP]; exact hT.le hr
    exact_mod_cast this
  rintro F ⟨a, hF⟩ h0 π hπ
  have hm : ∀ r : R, r ∈ (normLtOneIdeal (R.map P)).comap ε.toRingHom ↔ v (r : K) < 1 := fun r => by
    rw [Ideal.mem_comap, mem_normLtOneIdeal_iff hA, ← hP]
    show ‖P r‖ < 1 ↔ _
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  have hF' := isPresentedFunctionWithResidue_comp (I' := (normLtOneIdeal (R.map P)).comap ε.toRingHom) (RingHom.id κ) ε.symm.toRingHom (fun _ => rfl)
    (fun b hb => by rw [Ideal.mem_comap]; simpa using hb) hF
  have e1 : ∀ ρ : R.map P →+* Ω, (ρ.comp ε.toRingHom).comp ε.symm.toRingHom = ρ := fun ρ => by ext x; simp
  have := (henselFunctionIdentityPrinciple p κ K Ω v R D t hT P hP).1 _ hm _ ⟨_, hF'⟩
    (by show F ((((R.map P).subtype).comp ε.toRingHom).comp ε.symm.toRingHom) = 0; rw [e1]; exact h0)
    (π.comp ε.toRingHom) ⟨fun _ => hπ.1 _, fun _ hb => hπ.2 _ hb⟩
  rwa [e1] at this

end Desingularization.LogResolution.ThickLocalUniformization

end IdentityPrinciple

section HenselValuesDescent

open Polynomial Filter Topology
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem finite_setOf_eval_lt_of_dist_eq_one {S : Set Ω} (hS1 : ∀ s ∈ S, w s ≤ 1)
    (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → w (s - s') = 1) (p : Polynomial Ω) (M : ℝ≥0)
    (hM : ∃ i, w (p.coeff i) = M) : {s | s ∈ S ∧ w (p.eval s) < M}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 1)
  obtain ⟨i₀, hi₀⟩ := hM
  have hM0 : M ≠ 0 := by
    obtain ⟨c, hc⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    intro h; have := (hs hc).2; simp [h] at this
  have hinj : Set.InjOn (id : Ω → Ω) s := Set.injOn_id _
  have hint : ∀ i ∈ s, ∀ n, w ((Lagrange.basis s id i).coeff n) ≤ 1 := by
    intro i hi n
    have hl : Lagrange.basis s id i ∈ Polynomial.lifts w.integer.subtype := by
      refine Subsemiring.prod_mem _ fun j hj => ?_
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      have hjs : j ∈ s := Finset.mem_of_mem_erase hj
      have h1 : w (i - j) = 1 := hS2 i (hs hi).1 j (hs hjs).1 hj'.symm
      have hinv : (i - j)⁻¹ ∈ w.integer := by
        rw [Valuation.mem_integer_iff, map_inv₀, h1, inv_one]
      have hneg : -j ∈ w.integer := by
        rw [Valuation.mem_integer_iff, Valuation.map_neg]; exact hS1 j (hs hjs).1
      have e : Lagrange.basisDivisor (id i) (id j) =
          C (w.integer.subtype ⟨_, hinv⟩) * (X + C (w.integer.subtype ⟨_, hneg⟩)) := by
        simp [Lagrange.basisDivisor, sub_eq_add_neg]
      rw [e]
      exact Subsemiring.mul_mem _ (C_mem_lifts _ _) (Subsemiring.add_mem _ (X_mem_lifts _) (C_mem_lifts _ _))
    obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts _).1 hl n
    rw [← hr]; exact (Valuation.mem_integer_iff _ _).1 r.2
  have hdeg : p.degree < (s.card : WithBot ℕ) := by
    rw [hcard]; refine lt_of_le_of_lt degree_le_natDegree ?_; exact_mod_cast Nat.lt_succ_self _
  have hpq := Lagrange.eq_interpolate (f := p) hinj hdeg
  have hc : p.coeff i₀ = ∑ i ∈ s, p.eval i * (Lagrange.basis s id i).coeff i₀ := by
    conv_lhs => rw [hpq]
    show (∑ i ∈ s, C (p.eval (id i)) * Lagrange.basis s id i).coeff i₀ = _
    rw [finsetSum_coeff]; simp only [coeff_C_mul, id]
  have hlt : w (p.coeff i₀) < M := by
    rw [hc]
    refine Valuation.map_sum_lt _ hM0 fun i hi => ?_
    rw [map_mul]
    calc w (p.eval i) * w ((Lagrange.basis s id i).coeff i₀) ≤ w (p.eval i) * 1 :=
          mul_le_mul_of_nonneg_left (hint i hi i₀) bot_le
      _ = w (p.eval i) := mul_one _
      _ < M := (hs hi).2
  exact absurd hi₀ hlt.ne
end

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_eval_le (P : Polynomial Ω) {x : Ω} (hx : ‖x‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ‖P.coeff i‖ ≤ M) : ‖P.eval x‖ ≤ M := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)

def quotientPairs (L : Subfield Ω) (c c₀ : Ω) : Subring (Ω × Ω) where
  carrier := {q | ∃ G H : L[X], ‖aeval c H‖ = 1 ∧ ‖aeval c₀ H‖ = 1 ∧ q = (aeval c G / aeval c H, aeval c₀ G / aeval c₀ H)}
  one_mem' := ⟨1, 1, by simp, by simp, by simp [Prod.ext_iff]⟩
  zero_mem' := ⟨0, 1, by simp, by simp, by simp [Prod.ext_iff]⟩
  mul_mem' := by
    rintro _ _ ⟨G, H, h1, h2, rfl⟩ ⟨G', H', h1', h2', rfl⟩
    exact ⟨G * G', H * H', by simp [h1, h1'], by simp [h2, h2'], by simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨G, H, h1, h2, rfl⟩ ⟨G', H', h1', h2', rfl⟩
    have n : ∀ {x : Ω}, ‖x‖ = 1 → x ≠ 0 := fun h h0 => by simp [h0] at h
    exact ⟨G * H' + H * G', H * H', by simp [h1, h1'], by simp [h2, h2'], by
      simp [div_add_div _ _ (n h1) (n h1'), div_add_div _ _ (n h2) (n h2')]⟩
  neg_mem' := by
    rintro _ ⟨G, H, h1, h2, rfl⟩
    exact ⟨-G, H, h1, h2, by simp [neg_div]⟩

theorem norm_snd_le_norm_fst_of_mem_quotientPairs {L : Subfield Ω} {c c₀ : Ω} (hG : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ L) → ∀ i, ‖P.coeff i‖ ≤ ‖P.eval c‖)
    (h0 : ‖c₀‖ ≤ 1) {q : Ω × Ω} (hq : q ∈ quotientPairs L c c₀) : ‖q.2‖ ≤ ‖q.1‖ := by
  obtain ⟨G, H, h1, h2, rfl⟩ := hq
  simp only [norm_div, h1, h2, div_one]
  rw [← eval_map_algebraMap, ← eval_map_algebraMap]
  exact norm_eval_le _ h0 (norm_nonneg _) (hG _ fun i => by rw [coeff_map]; exact (G.coeff i).2)

omit [IsUltrametricDist Ω] in
theorem mk_self_mem_quotientPairs {L : Subfield Ω} (c c₀ : Ω) {l : Ω} (hl : l ∈ L) : (l, l) ∈ quotientPairs L c c₀ :=
  ⟨C ⟨l, hl⟩, 1, by simp, by simp, by simp [Prod.ext_iff]; rfl⟩

omit [IsUltrametricDist Ω] in
theorem exists_aeval_eq_eval {L : Subfield Ω} (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ L) : ∃ Q : L[X], ∀ x : Ω, aeval x Q = P.eval x := by
  obtain ⟨Q, rfl⟩ := (mem_lifts (f := algebraMap L Ω) P).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hP i⟩, rfl⟩)
  exact ⟨Q, fun x => (eval_map_algebraMap Q x).symm⟩

omit [IsUltrametricDist Ω] in
theorem eval_mem {R : Subring Ω} (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ R) {x : Ω} (hx : x ∈ R) : P.eval x ∈ R := by
  rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx i)

end Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization

theorem henselValuesDescendFromGaussExtension : HenselValuesDescendFromGaussExtension.{u} := by
  classical
  rintro Ω _ _ _ κ L R R' hκ hR hRL c hG hc hR' S hSi hSR hS2 _ ⟨h', f, a, hf, rfl⟩ hcl
  letI := algebraOfLE h'
  letI := algebraOfLE hκ
  choose G H hGR hHR hH1 hx using hR'
  have hR'1 : ∀ x ∈ R', ‖x‖ ≤ 1 := fun x hxx => by
    rw [hx x hxx, norm_div, hH1, div_one]
    exact norm_eval_le _ hc zero_le_one fun i => hR.le _ (hGR x hxx i)
  obtain ⟨U, haU, hU⟩ := Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization.exists_isPresentedFunctionWithResidue_comap hf
  have hfin : ∀ u : R', {s | s ∈ S ∧ ‖(H u u.2).eval s‖ < 1}.Finite := fun u => by
    have hex : ∃ i, ‖(H u u.2).coeff i‖ = 1 := by
      by_contra hne
      push Not at hne
      have hlt : ∀ i, ‖(H u u.2).coeff i‖₊ < 1 := fun i => by
        have := lt_of_le_of_ne (hR.le _ (hHR u u.2 i)) (hne i); exact_mod_cast this
      have h1 : ((Finset.range ((H u u.2).natDegree + 1)).sup fun i => ‖(H u u.2).coeff i‖₊) < 1 :=
        (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hlt i
      have h2 := norm_eval_le (H u u.2) hc (NNReal.coe_nonneg ((Finset.range ((H u u.2).natDegree + 1)).sup
          fun i => ‖(H u u.2).coeff i‖₊)) fun i => by
        by_cases hi : i < (H u u.2).natDegree + 1
        · exact_mod_cast Finset.le_sup (f := fun i => ‖(H u u.2).coeff i‖₊) (Finset.mem_range.2 hi)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact NNReal.coe_nonneg _
      rw [hH1] at h2
      exact absurd (by exact_mod_cast h2) (not_le.2 h1)
    obtain ⟨i, hi⟩ := hex
    have := finite_setOf_eval_lt_of_dist_eq_one (w := NormedField.valuation (K := Ω)) (S := S)
      (fun s hs => by have := hR.le s (hSR hs); exact_mod_cast this)
      (fun s hs s' hs' hne => NNReal.eq (hS2 s hs s' hs' hne)) (H u u.2) 1 ⟨i, NNReal.eq hi⟩
    exact this.subset fun s hs => ⟨hs.1, by have := hs.2; exact_mod_cast this⟩
  obtain ⟨c₀, hc₀S, hc₀⟩ := hSi.exists_notMem_finite (U.finite_toSet.biUnion fun u _ => hfin u)
  have hc₀R : c₀ ∈ R := hSR hc₀S
  have hH0 : ∀ u : U, ‖(H u.1 u.1.2).eval c₀‖ = 1 := fun u =>
    le_antisymm (hR.le _ (eval_mem _ (hHR _ _) hc₀R))
      (not_lt.1 fun hlt => hc₀ (Set.mem_biUnion (Finset.mem_coe.2 u.2) ⟨hc₀S, hlt⟩))
  let B := MvPolynomial U κ
  let ev : B →+* R' := (MvPolynomial.aeval (R := κ) fun u : U => u.1).toRingHom
  let sp : B →+* R := (MvPolynomial.aeval (R := κ) fun u : U =>
    (⟨(G u.1 u.1.2).eval c₀ * ((H u.1 u.1.2).eval c₀)⁻¹, mul_mem (eval_mem _ (hGR _ _) hc₀R)
      (hR.inv _ (eval_mem _ (hHR _ _) hc₀R) (hH0 u))⟩ : R)).toRingHom
  have hevX : ∀ u : U, ev (MvPolynomial.X u) = u.1 := fun u => MvPolynomial.aeval_X _ _
  have hspX : ∀ u : U, (sp (MvPolynomial.X u) : Ω) = (G u.1 u.1.2).eval c₀ * ((H u.1 u.1.2).eval c₀)⁻¹ :=
    fun u => congrArg Subtype.val (MvPolynomial.aeval_X _ u)
  have hp : ∀ b : B, ((ev b : Ω), (sp b : Ω)) ∈ quotientPairs L c c₀ := fun b => by
    induction b using MvPolynomial.induction_on with
    | C x =>
      have e1 : ev (MvPolynomial.C x) = algebraMap κ R' x := AlgHom.commutes _ x
      have e2 : sp (MvPolynomial.C x) = algebraMap κ R x := AlgHom.commutes _ x
      rw [e1, e2]; exact mk_self_mem_quotientPairs c c₀ (hRL (hκ x.2))
    | add x y hx' hy' => simpa only [map_add, Subring.coe_add, Prod.mk_add_mk] using add_mem hx' hy'
    | mul_X x u hx' =>
      have hu : ((ev (MvPolynomial.X u) : Ω), (sp (MvPolynomial.X u) : Ω)) ∈ quotientPairs L c c₀ := by
        obtain ⟨G', hG'⟩ := exists_aeval_eq_eval (L := L) _ fun i => hRL (hGR u.1 u.1.2 i)
        obtain ⟨H', hH'⟩ := exists_aeval_eq_eval (L := L) _ fun i => hRL (hHR u.1 u.1.2 i)
        refine ⟨G', H', by rw [hH', hH1], by rw [hH', hH0], ?_⟩
        rw [hevX, hspX, hG', hH', hG', hH', ← hx u.1 u.1.2, div_eq_mul_inv]
      simpa only [map_mul, Subring.coe_mul, Prod.mk_mul_mk] using mul_mem hx' hu
  have hc₀1 := hR.le _ hc₀R
  obtain ⟨f', hf', hff⟩ := hU B ev (fun x => (MvPolynomial.aeval (R := κ) fun u : U => u.1).commutes x) (fun u hu => ⟨MvPolynomial.X ⟨u, hu⟩, hevX _⟩)
    (MvPolynomial.X ⟨a, haU⟩) (hevX _)
  have hI : ∀ b ∈ (normLtOneIdeal R').comap ev, sp b ∈ normLtOneIdeal R := fun b hb =>
    (mem_normLtOneIdeal_iff hR.le _).2 ((norm_snd_le_norm_fst_of_mem_quotientPairs hG hc₀1 (hp b)).trans_lt ((mem_normLtOneIdeal_iff hR'1 _).1 hb))
  refine ⟨hκ, _, _, isPresentedFunctionWithResidue_comp (I' := normLtOneIdeal R) (RingHom.id κ) sp (fun x => AlgHom.commutes _ x) hI hf', ?_⟩
  obtain ⟨s, hs⟩ := exists_seq_tendsto_of_isHenselFunction (F := Ω) ⟨_, hf'⟩
  have h1 := hs (R'.subtype.comp ev) ⟨fun b => hR'1 _ (ev b).2, fun b hb => (mem_normLtOneIdeal_iff hR'1 _).1 hb⟩
  have h0 := hs (R.subtype.comp sp) ⟨fun b => hR.le _ (sp b).2, fun b hb => (mem_normLtOneIdeal_iff hR.le _).1 (hI b hb)⟩
  rw [hff _ (isAdmissible_normLtOneIdeal_subtype hR'1)] at h1
  have hl : ∀ l ∈ L, ‖f' (R.subtype.comp sp) - l‖ ≤ ‖f R'.subtype - l‖ := fun l hl =>
    le_of_tendsto_of_tendsto' (h0.sub_const l).norm (h1.sub_const l).norm fun n =>
      norm_snd_le_norm_fst_of_mem_quotientPairs hG hc₀1 (sub_mem (hp (s n)) (mk_self_mem_quotientPairs c c₀ hl))
  show f R'.subtype = f' (R.subtype.comp sp)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨l, hlL, hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
  rw [dist_eq_norm] at hd ⊢
  have : f R'.subtype - f' (R.subtype.comp sp) = (f R'.subtype - l) - (f' (R.subtype.comp sp) - l) := by ring
  rw [this]
  exact (norm_sub_le_max _ _).trans (max_le hd.le ((hl l hlL).trans hd.le))

end Desingularization.LogResolution.ThickLocalUniformization

end HenselValuesDescent

open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]

theorem exists_finset_of_mem_localHenselizationOver [IsAlgClosed Ω] (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (hw : ∀ x, (w x : ℝ) = ‖x‖) (B : Subalgebra k Ω)
    (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (z : Ω) (hz : z ∈ localHenselizationOver κ w B) :
    ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subring Ω) (h : κ.toSubring ≤ A) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), letI := algebraOfLE h
        ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue κ (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F A.subtype = z := by
  rw [localHenselizationOver_eq] at hz
  obtain ⟨U, z₀, h1, h2, h3, h4⟩ := henselValuesExtendToSubrings Ω κ _ (isValuationLocal_centerSubring w hw B hB).le z hz
  exact ⟨U, z₀, h1, fun x hx => (mem_centerSubring_iff w B x).1 (h2 hx), h3, h4⟩

omit [IsUltrametricDist Ω] [CompleteSpace Ω] in
theorem exists_polynomial_eval_of_mem_sup_adjoin (B : Subalgebra k Ω) (c : Ω) {g : Ω} (hg : g ∈ B ⊔ Algebra.adjoin k {c}) :
    ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ B) ∧ g = G.eval c := by
  rw [← Algebra.adjoin_eq B, ← Algebra.adjoin_union] at hg
  have : ∃ G : Polynomial B, g = Polynomial.aeval c G := by
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
      · exact ⟨Polynomial.X, by simpa using hx⟩
    | algebraMap r => exact ⟨Polynomial.C ⟨_, B.algebraMap_mem r⟩, by simp⟩
    | add x y _ _ hx hy => obtain ⟨G, rfl⟩ := hx; obtain ⟨G', rfl⟩ := hy; exact ⟨G + G', by simp⟩
    | mul x y _ _ hx hy => obtain ⟨G, rfl⟩ := hx; obtain ⟨G', rfl⟩ := hy; exact ⟨G * G', by simp⟩
  obtain ⟨G, rfl⟩ := this
  exact ⟨G.map (algebraMap B Ω), fun i => by rw [Polynomial.coeff_map]; exact (G.coeff i).2,
    (Polynomial.eval_map_algebraMap G c).symm⟩

theorem mem_localHenselizationOver_of_mem_sup_adjoin (κ L : Subfield Ω) (w : Valuation Ω ℝ≥0) (hw : ∀ x, (w x : ℝ) = ‖x‖) (B : Subalgebra k Ω)
    (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (hκ : κ.toSubring ≤ centerSubring w B) (hBL : ∀ x ∈ B, x ∈ L) (c : Ω) (hc : ‖c‖ ≤ 1)
    (hG : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ L) → ∀ i, ‖P.coeff i‖ ≤ ‖P.eval c‖)
    (S : Set Ω) (hS : S.Infinite) (hSB : S ⊆ B) (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ‖s - s'‖ = 1)
    {f : Ω} (hf : f ∈ localHenselizationOver κ w (B ⊔ Algebra.adjoin k {c})) (hcl : f ∈ closure (L : Set Ω)) : f ∈ localHenselizationOver κ w B := by
  rw [localHenselizationOver_eq] at hf ⊢
  have hle : ∀ x ∈ B, x ∈ centerSubring w B := fun x hx =>
    (mem_centerSubring_iff w B x).2 ⟨x, hx, 1, B.one_mem, map_one w, by simp⟩
  refine henselValuesDescendFromGaussExtension Ω κ L _ _ hκ (isValuationLocal_centerSubring w hw B hB) (fun x hx => ?_) c hG hc (fun x hx => ?_) S hS
    (fun s hs => hle s (hSB hs)) hS2 f hf hcl
  · obtain ⟨g, hg, h, hh, -, rfl⟩ := (mem_centerSubring_iff w B x).1 hx
    exact L.div_mem (hBL g hg) (hBL h hh)
  · obtain ⟨g, hg, h, hh, h1, rfl⟩ := (mem_centerSubring_iff w _ x).1 hx
    obtain ⟨G, hGc, rfl⟩ := exists_polynomial_eval_of_mem_sup_adjoin B c hg
    obtain ⟨H, hHc, rfl⟩ := exists_polynomial_eval_of_mem_sup_adjoin B c hh
    exact ⟨G, H, fun i => hle _ (hGc i), fun i => hle _ (hHc i), by rw [← hw, h1]; rfl, rfl⟩

theorem exists_ringHom_closure_of_henselValues [IsAlgClosed Ω] (κ : Subfield Ω) {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) (A : Subring Ω)
    (h : κ.toSubring ≤ A) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) (hid : IdentityPrinciple κ A h) (g : Ω →+* Ω) (Hs : Set Ω)
    (hHs : ∀ x ∈ Hs, g x ∈ henselValues κ A) (ρ : ℝ) (hρ : ρ < 1) (hg : ∀ c : κ, ‖g c - c‖ ≤ ρ)
    (hs : ∀ b, g (t.s b) - t.s b ∈ henselValues κ A) (χ : A →+* Ω) (hχ : IsAdmissible (normLtOneIdeal A) χ) : letI := algebraOfLE h
    ∃ Γ : Algebra.adjoin κ Hs →+* Ω, (∀ d : Algebra.adjoin κ Hs, (∃ F, IsHenselFunction κ (normLtOneIdeal A) F ∧ F A.subtype = g d) ∧
        ∀ F, IsHenselFunction κ (normLtOneIdeal A) F → F A.subtype = g d → F χ = Γ d) ∧
      ∃ ρ' : ℝ, ρ' < 1 ∧ ∀ c : κ, ‖Γ (algebraMap κ _ c) - χ ⟨c, h c.2⟩‖ ≤ ρ' := by
  obtain ⟨Γ, h1, σ, -, -, ρ', h2, h3⟩ := existsTwistedRingHomOfHenselValues Ω κ p e t A h hA hid (Algebra.adjoin κ Hs)
    (Subtype.val ⁻¹' Hs) (Algebra.adjoin_adjoin_coe_preimage) (g.comp (Algebra.adjoin κ Hs).val.toRingHom)
    (fun d hd => hHs _ hd)
    ⟨fun b => g (t.s b) - t.s b, fun b => ⟨hs b, (hg _).trans_lt hρ⟩, fun b => by simp; rfl, ρ, hρ, fun c => hg c⟩ χ hχ
  exact ⟨Γ, h1, ρ', h2, h3⟩

end Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization
