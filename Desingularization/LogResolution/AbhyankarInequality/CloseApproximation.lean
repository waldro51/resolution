module

public import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties
public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions

@[expose] public section

section ProductEstimates

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.Henselization.TypeFourApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_mul_sub_mul_le {δ : ℝ≥0} (hδ : δ ≤ 1) {x a y b : Ω} (hx : w (x - a) ≤ δ * w x)
    (hy : w (y - b) ≤ δ * w y) : w (x * y - a * b) ≤ δ * w (x * y) := by
  have hb : w b ≤ w y := by
    have e : b = y - (y - b) := by ring
    rw [e]; refine (w.map_sub _ _).trans (max_le le_rfl (hy.trans ?_))
    calc δ * w y ≤ 1 * w y := by gcongr
      _ = w y := one_mul _
  have e : x * y - a * b = x * (y - b) + (x - a) * b := by ring
  rw [e, map_mul w x y]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w x * w (y - b) ≤ w x * (δ * w y) := by gcongr
      _ = δ * (w x * w y) := by ring
  · rw [map_mul]
    calc w (x - a) * w b ≤ (δ * w x) * w y := by gcongr
      _ = δ * (w x * w y) := by ring

theorem valuation_inv_sub_inv_le {δ : ℝ≥0} (hδ : δ < 1) {x a : Ω} (hx : w (x - a) ≤ δ * w x) :
    w (x⁻¹ - a⁻¹) ≤ δ * w x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h0 : w a = 0 := by simpa using hx
    rw [(Valuation.zero_iff w).1 h0]; simp
  · have hpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx0)
    have hlt : w (x - a) < w x := hx.trans_lt (by
      calc δ * w x < 1 * w x := by gcongr
        _ = w x := one_mul _)
    have hwa : w a = w x := w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact hlt)
    have ha0 : a ≠ 0 := by
      intro h; rw [h, map_zero] at hwa; exact hpos.ne' hwa.symm
    have e : x⁻¹ - a⁻¹ = (a - x) * (x⁻¹ * a⁻¹) := by field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_inv₀, w.map_sub_swap, hwa]
    calc w (x - a) * ((w x)⁻¹ * (w x)⁻¹) ≤ (δ * w x) * ((w x)⁻¹ * (w x)⁻¹) := by gcongr
      _ = δ * (w x)⁻¹ := by field_simp

theorem valuation_prod_sub_prod_le {δ : ℝ≥0} (hδ : δ ≤ 1) (x y : Ω) (m : Multiset Ω)
    (h : ∀ τ ∈ m, w (x - y) ≤ δ * w (x - τ)) :
    w ((m.map fun τ => x - τ).prod - (m.map fun τ => y - τ).prod) ≤
      δ * w (m.map fun τ => x - τ).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons τ m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine valuation_mul_sub_mul_le hδ ?_ (ih fun t ht => h t (Multiset.mem_cons_of_mem ht))
    have e : x - τ - (y - τ) = x - y := by ring
    rw [e]; exact h τ (Multiset.mem_cons_self _ _)

theorem exists_lt_and_le_of_forall_lt (f : Ω → ℝ≥0) (ρ : ℝ≥0) (m : Multiset Ω) (h : ∀ τ ∈ m, ρ < f τ) :
    ∃ s, ρ < s ∧ ∀ τ ∈ m, s ≤ f τ := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨ρ + 1, lt_add_one ρ, by simp⟩
  | cons a m ih =>
    obtain ⟨s, hs, hsm⟩ := ih fun τ hτ => h τ (Multiset.mem_cons_of_mem hτ)
    refine ⟨min (f a) s, lt_min (h a (Multiset.mem_cons_self _ _)) hs, fun τ hτ => ?_⟩
    rcases Multiset.mem_cons.1 hτ with rfl | hτ
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hsm τ hτ)

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf]

theorem aeval_eq_leadingCoeff_mul_prod_roots (T : Ω) (p : Cf[X]) :
    aeval T p = algebraMap Cf Ω p.leadingCoeff *
      ((p.roots.map (algebraMap Cf Ω)).map fun τ => T - τ).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun a _ => by simp

theorem mem_of_mem_map_roots {p : Cf[X]} {τ : Ω} (h : τ ∈ p.roots.map (algebraMap Cf Ω)) : τ ∈ Cf := by
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
  exact a.2

theorem sup_adjoin_induction (T : Ω) (M : Ω → Prop)
    (hC : ∀ c ∈ Cf, M c) (hmul : ∀ a b, M a → M b → M (a * b))
    (hX : ∀ c ∈ Cf, M (T - c)) (hXi : ∀ c ∈ Cf, M (T - c)⁻¹) :
    ∀ x ∈ Cf ⊔ k⟮T⟯, M x := by
  intro x hx
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars, mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  rw [div_eq_mul_inv, aeval_eq_leadingCoeff_mul_prod_roots, aeval_eq_leadingCoeff_mul_prod_roots, mul_inv, ← Multiset.prod_map_inv]
  have h1 : M 1 := by simpa using hC 1 Cf.one_mem
  refine hmul _ _ (hmul _ _ (hC _ (r.leadingCoeff).2) ?_) (hmul _ _ ?_ ?_)
  · refine Multiset.prod_induction _ _ hmul h1 ?_
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hb
    exact hX τ (mem_of_mem_map_roots Cf hτ)
  · rw [← map_inv₀]; exact hC _ (s.leadingCoeff⁻¹).2
  · refine Multiset.prod_induction _ _ hmul h1 ?_
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hb
    exact hXi τ (mem_of_mem_map_roots Cf hτ)

theorem exists_map_eq_of_coeff_mem (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ Cf) :
    ∃ G₀ : Cf[X], G₀.map (algebraMap Cf Ω) = G :=
  (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩)

end

end Desingularization.LogResolution.Henselization.TypeFourApproximation

end ProductEstimates

section TypeFourDistance

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.Henselization.TypeFourApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf] {T : Ω}

theorem not_mem_of_isTypeFour (hT : IsTypeFour w Cf T) : T ∉ Cf := fun h => by
  have h1 := HenselizationField.valDist_le_valuation_sub w T Cf h
  rw [sub_self, map_zero] at h1
  exact absurd (lt_of_lt_of_le hT.1 h1) (lt_irrefl 0)

theorem valDist_lt_of_isTypeFour (hT : IsTypeFour w Cf T) {τ : Ω} (hτ : τ ∈ Cf) : LocalMonomialization.valDist w T Cf < w (T - τ) :=
  lt_of_le_of_ne (HenselizationField.valDist_le_valuation_sub w T Cf hτ) (hT.2 τ hτ).symm

theorem exists_radius_eval_sub_lt_eval_of_isTypeFour (hT : IsTypeFour w Cf T) (G : Polynomial Ω) (hG0 : G ≠ 0) (hG : ∀ i, G.coeff i ∈ Cf) :
    ∃ s : ℝ≥0, LocalMonomialization.valDist w T Cf < s ∧
      ∀ c ∈ Cf, w (T - c) < s → w (G.eval c - G.eval T) < w (G.eval T) := by
  obtain ⟨G₀, rfl⟩ := exists_map_eq_of_coeff_mem Cf G hG
  have hG₀ : G₀ ≠ 0 := by rintro rfl; exact hG0 (Polynomial.map_zero _)
  obtain ⟨m, hm⟩ : ∃ m, m = G₀.roots.map (algebraMap Cf Ω) := ⟨_, rfl⟩
  have hmC : ∀ τ ∈ m, τ ∈ Cf := fun τ hτ => mem_of_mem_map_roots Cf (hm ▸ hτ)
  obtain ⟨s, hs, hsm⟩ := exists_lt_and_le_of_forall_lt (fun τ => w (T - τ)) _ m fun τ hτ => valDist_lt_of_isTypeFour Cf hT (hmC τ hτ)
  refine ⟨s, hs, fun c hc hcs => ?_⟩
  have hs0 : 0 < s := lt_of_le_of_lt zero_le hs
  simp only [eval_map_algebraMap, aeval_eq_leadingCoeff_mul_prod_roots Cf]
  rw [← hm]
  have hδ : w (T - c) / s < 1 := (div_lt_one hs0).2 hcs
  have hbound : ∀ τ ∈ m, w (T - c) ≤ w (T - c) / s * w (T - τ) := fun τ hτ => by
    calc w (T - c) = w (T - c) / s * s := by rw [div_mul_cancel₀ _ hs0.ne']
      _ ≤ w (T - c) / s * w (T - τ) := by gcongr; exact hsm τ hτ
  have hP := valuation_prod_sub_prod_le hδ.le T c m hbound
  have hne : (m.map fun τ => T - τ).prod ≠ 0 := by
    refine Multiset.prod_ne_zero ?_
    intro h0
    obtain ⟨τ, hτ, h0⟩ := Multiset.mem_map.1 h0
    exact not_mem_of_isTypeFour Cf hT (by rw [sub_eq_zero.1 h0]; exact hmC τ hτ)
  have hL : 0 < w (algebraMap Cf Ω G₀.leadingCoeff) := by
    refine pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ?_)
    rw [map_ne_zero_iff _ (algebraMap Cf Ω).injective]; exact leadingCoeff_ne_zero.2 hG₀
  have hPT : 0 < w (m.map fun τ => T - τ).prod := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hne)
  rw [← mul_sub, map_mul, map_mul, w.map_sub_swap]
  calc w (algebraMap Cf Ω G₀.leadingCoeff) * w ((m.map fun τ => T - τ).prod - (m.map fun τ => c - τ).prod)
      ≤ w (algebraMap Cf Ω G₀.leadingCoeff) * (w (T - c) / s * w (m.map fun τ => T - τ).prod) := by
        gcongr
    _ < w (algebraMap Cf Ω G₀.leadingCoeff) * w (m.map fun τ => T - τ).prod := by
        gcongr; exact mul_lt_of_lt_one_left hPT hδ

theorem exists_polynomial_approx_inv_sub {T τ c : Ω} (hτ : τ ∈ Cf) (hc : c ∈ Cf) (hcτ : w (T - c) < w (T - τ))
    {δ : ℝ≥0} (hδ : 0 < δ) : ∃ G₀ : Cf[X], w ((T - τ)⁻¹ - aeval T G₀) ≤ δ * w (T - τ)⁻¹ := by
  have hTτ : T - τ ≠ 0 := by
    intro h; rw [h, map_zero] at hcτ; exact absurd hcτ (not_lt_of_ge zero_le)
  have hwτc : w (τ - c) = w (τ - T) := w.map_eq_of_sub_lt (by
    rw [show τ - c - (τ - T) = T - c by ring, w.map_sub_swap τ T]; exact hcτ)
  have hτc : τ - c ≠ 0 := by
    intro h; rw [h, map_zero, w.map_sub_swap] at hwτc
    exact hTτ ((Valuation.zero_iff w).1 hwτc.symm)
  have hu : w ((T - c) / (τ - c)) < 1 := by
    rw [map_div₀, hwτc, w.map_sub_swap τ T]
    exact (div_lt_one (lt_of_le_of_lt zero_le hcτ)).2 hcτ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hu
  let e : Cf := ⟨(τ - c)⁻¹, Cf.inv_mem (Cf.sub_mem hτ hc)⟩
  let c' : Cf := ⟨c, hc⟩
  refine ⟨-Polynomial.C e * ∑ i ∈ Finset.range n, (Polynomial.C e * (X - Polynomial.C c')) ^ i, ?_⟩
  have haev : aeval T (-Polynomial.C e * ∑ i ∈ Finset.range n, (Polynomial.C e * (X - Polynomial.C c')) ^ i) =
      -(τ - c)⁻¹ * ∑ i ∈ Finset.range n, ((T - c) / (τ - c)) ^ i := by
    simp [e, c', div_eq_mul_inv, mul_comm]
  have hgeom := geom_sum_mul ((T - c) / (τ - c)) n
  have key : (T - τ)⁻¹ - -(τ - c)⁻¹ * ∑ i ∈ Finset.range n, ((T - c) / (τ - c)) ^ i =
      ((T - c) / (τ - c)) ^ n * (T - τ)⁻¹ := by
    have hS : ∑ i ∈ Finset.range n, ((T - c) / (τ - c)) ^ i =
        (((T - c) / (τ - c)) ^ n - 1) * (τ - c) / (T - τ) := by
      rw [eq_div_iff hTτ, ← hgeom]; field_simp; ring
    rw [hS]; field_simp; ring
  rw [haev, key, map_mul, map_pow]
  gcongr

end

end Desingularization.LogResolution.Henselization.TypeFourApproximation

end TypeFourDistance

section TypeFourPoint

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.Henselization.TypeFourApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf] {T : Ω}

theorem exists_polynomial_approx_of_mem_henselization (hT : IsTypeFour w Cf T) (a : Ω) (ha : a ∈ Desingularization.henselization w (Cf ⊔ k⟮T⟯)) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ Cf) ∧ w (a - G.eval T) < ε := by
  obtain ⟨h, hh, hah⟩ := ha.2 ε hε
  suffices H : ∃ G₀ : Cf[X], w (h - aeval T G₀) < ε by
    obtain ⟨G₀, hG₀⟩ := H
    refine ⟨G₀.map (algebraMap Cf Ω), fun i => by rw [coeff_map]; exact (G₀.coeff i).2, ?_⟩
    rw [eval_map_algebraMap, show a - aeval T G₀ = (a - h) + (h - aeval T G₀) by ring]
    exact w.map_add_lt hah hG₀
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨0, by simpa using hε⟩
  have hwh : 0 < w h := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hh0)
  have hwh' := hwh.ne'
  obtain ⟨δ₀, hδ₀, hδ₀h⟩ : ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ * w h < ε := by
    refine ⟨ε / (2 * w h), by positivity, ?_⟩
    calc ε / (2 * w h) * w h = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  set δ := min δ₀ 1 with hδdef
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδpos : 0 < δ := lt_min hδ₀ one_pos
  let M : Ω → Prop := fun x => ∃ G₀ : Cf[X], w (x - aeval T G₀) ≤ δ * w x
  have hM : M h := by
    refine sup_adjoin_induction Cf T M (fun c hc => ⟨Polynomial.C ⟨c, hc⟩, by simp⟩) ?_
      (fun c hc => ⟨X - Polynomial.C ⟨c, hc⟩, by simp⟩) ?_ h hh
    · rintro x y ⟨Gx, hx⟩ ⟨Gy, hy⟩
      exact ⟨Gx * Gy, by rw [map_mul]; exact valuation_mul_sub_mul_le hδ1 hx hy⟩
    · intro τ hτ
      obtain ⟨c, hc, hcτ⟩ := HenselizationField.exists_mem_valuation_sub_lt_of_valDist_lt w T Cf (valDist_lt_of_isTypeFour Cf hT hτ)
      exact exists_polynomial_approx_inv_sub Cf hτ hc hcτ hδpos
  obtain ⟨G₀, hG₀⟩ := hM
  refine ⟨G₀, hG₀.trans_lt (lt_of_le_of_lt ?_ hδ₀h)⟩
  gcongr; exact min_le_left _ _

theorem exists_sub_lt_of_mem_henselization_of_isTypeFour (hT : IsTypeFour w Cf T) (a : Ω) (ha : a ∈ Desingularization.henselization w (Cf ⊔ k⟮T⟯)) (ha0 : a ≠ 0) :
    ∃ c ∈ Cf, w (a - c) < w a := by
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
  obtain ⟨G, hGc, hG⟩ := exists_polynomial_approx_of_mem_henselization Cf hT a ha _ hwa
  have hGT : w (G.eval T) = w a := w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact hG)
  have hG0 : G ≠ 0 := by
    rintro rfl; rw [eval_zero, map_zero] at hGT; exact hwa.ne' hGT.symm
  obtain ⟨s, hs, hsc⟩ := exists_radius_eval_sub_lt_eval_of_isTypeFour Cf hT G hG0 hGc
  obtain ⟨c, hc, hcs⟩ := HenselizationField.exists_mem_valuation_sub_lt_of_valDist_lt w T Cf hs
  refine ⟨G.eval c, ?_, ?_⟩
  · obtain ⟨G₀, rfl⟩ := exists_map_eq_of_coeff_mem Cf G hGc
    rw [eval_map_algebraMap, show c = algebraMap Cf Ω ⟨c, hc⟩ from rfl,
      aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (G₀.eval _).2
  · rw [show a - G.eval c = (a - G.eval T) + (G.eval T - G.eval c) by ring]
    refine w.map_add_lt hG ?_
    rw [w.map_sub_swap, ← hGT]
    exact hsc c hc hcs

end

end Desingularization.LogResolution.Henselization.TypeFourApproximation

namespace Desingularization.LogResolution.Henselization

theorem typeFourPointProperties_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOn k Ω w) : TypeFourPointProperties k Ω w := by
  intro Cf T hC hT
  have := hC
  exact ⟨fun s hs => HenselizationField.exists_mem_valuation_sub_lt_of_valDist_lt w T Cf hs,
    fun G hG0 hG => TypeFourApproximation.exists_radius_eval_sub_lt_eval_of_isTypeFour Cf hT G hG0 hG,
    fun a ha ε hε => TypeFourApproximation.exists_polynomial_approx_of_mem_henselization Cf hT a ha ε hε,
    fun a ha ha0 => TypeFourApproximation.exists_sub_lt_of_mem_henselization_of_isTypeFour Cf hT a ha ha0⟩

end Desingularization.LogResolution.Henselization

end TypeFourPoint

section IntegralExchange

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.Henselization.TypeFourApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem forall_mem_isInClosure_of_approx (L E : IntermediateField k Ω) (hLE : L ≤ E) {θ : ℝ≥0} (hθ : θ < 1)
    (hstep : ∀ g ∈ E, ∃ a ∈ L, w (g - a) ≤ θ * w g) : ∀ g ∈ E, IsInClosure w L g := by
  have hn : ∀ n : ℕ, ∀ g ∈ E, ∃ a ∈ L, w (g - a) ≤ θ ^ n * w g := by
    intro n
    induction n with
    | zero => intro g _; exact ⟨0, L.zero_mem, by simp⟩
    | succ n ih =>
      intro g hg
      obtain ⟨a₁, ha₁, h₁⟩ := hstep g hg
      obtain ⟨a₂, ha₂, h₂⟩ := ih (g - a₁) (E.sub_mem hg (hLE ha₁))
      refine ⟨a₁ + a₂, L.add_mem ha₁ ha₂, ?_⟩
      rw [show g - (a₁ + a₂) = g - a₁ - a₂ by ring]
      calc w (g - a₁ - a₂) ≤ θ ^ n * w (g - a₁) := h₂
        _ ≤ θ ^ n * (θ * w g) := by gcongr
        _ = θ ^ (n + 1) * w g := by ring
  intro g hg ε hε
  rcases eq_or_ne (w g) 0 with h0 | h0
  · exact ⟨0, L.zero_mem, by rw [sub_zero, h0]; exact hε⟩
  have hpos : 0 < w g := pos_iff_ne_zero.2 h0
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (show 0 < ε / w g from div_pos hε hpos) hθ
  obtain ⟨a, ha, h⟩ := hn n g hg
  refine ⟨a, ha, h.trans_lt ?_⟩
  calc θ ^ n * w g < ε / w g * w g := mul_lt_mul_of_pos_right hn' hpos
    _ = ε := div_mul_cancel₀ _ h0

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf]

theorem mem_of_isAlgebraic {x : Ω} (h : IsAlgebraic Cf x) : x ∈ Cf := by
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one Cf x
    (IsAlgClosed.degree_eq_one_of_irreducible Cf (minpoly.irreducible h.isIntegral))
  rw [← hy]; exact y.2

theorem isIntegral_sup_adjoin_exchange {T T' : Ω} (hT' : T' ∉ Cf)
    (h : IsIntegral (Cf ⊔ k⟮T⟯ : IntermediateField k Ω) T') :
    IsIntegral (Cf ⊔ k⟮T'⟯ : IntermediateField k Ω) T := by
  rw [← restrictScalars_adjoin_eq_sup] at h ⊢
  have h1 : IsIntegral Cf⟮T⟯ T' := h
  have h2 : IsAlgebraic (Algebra.adjoin Cf {T}) T' :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 h1.isAlgebraic
  have hbot : ∀ x : Ω, IsAlgebraic (Algebra.adjoin Cf (∅ : Set Ω)) x → x ∈ Cf := by
    intro x hx
    rw [Algebra.adjoin_empty] at hx
    exact mem_of_isAlgebraic Cf (Subalgebra.isAlgebraic_of_isAlgebraic_bot hx)
  have hex := (AlgebraicIndependent.matroid Cf Ω).closure_exchange (X := ∅) (e := T') (f := T) (by
    rw [AlgebraicIndependent.matroid_closure_eq, AlgebraicIndependent.matroid_closure_eq,
      LawfulSingleton.insert_empty_eq]
    refine ⟨(Subalgebra.mem_algebraicClosure _ _).2 h2, fun hm => hT' (hbot T' ?_)⟩
    exact (Subalgebra.mem_algebraicClosure _ _).1 hm)
  rw [AlgebraicIndependent.matroid_closure_eq, LawfulSingleton.insert_empty_eq] at hex
  have h3 : IsAlgebraic (Algebra.adjoin Cf {T'}) T := (Subalgebra.mem_algebraicClosure _ _).1 hex.1
  have h4 : IsIntegral Cf⟮T'⟯ T := ((IntermediateField.isAlgebraic_adjoin_iff).2 h3).isIntegral
  exact h4

end

end Desingularization.LogResolution.Henselization.TypeFourApproximation

end IntegralExchange

section CloseApproximation

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization

theorem henselizationEqOfCloseApprox_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOn k Ω w) (hDerT : ExistsDerivationByCoordinate k Ω w)
    (hSepCrit : SeparableOfDerivationNeZero k Ω) : LocalMonomialization.HenselizationEqOfCloseApprox k Ω w := by
  intro Cf T T' hC hT' hlt
  have := hC
  set ρ := LocalMonomialization.valDist w T Cf with hρ
  set F : IntermediateField k Ω := Cf ⊔ k⟮T⟯ with hF
  set L : IntermediateField k Ω := Cf ⊔ k⟮T'⟯ with hL
  set E := HenselizationField.henselizationField w F with hE
  have hρpos : 0 < ρ := lt_of_le_of_lt zero_le hlt
  have hT'L : T' ∈ L := (le_sup_right : k⟮T'⟯ ≤ L) (mem_adjoin_simple_self k T')
  have hGenMemField : T ∈ F := (le_sup_right : k⟮T⟯ ≤ F) (mem_adjoin_simple_self k T)
  have hT'C : T' ∉ Cf := fun h => by
    have h1 := HenselizationField.valDist_le_valuation_sub w T Cf h
    rw [w.map_sub_swap] at h1
    exact absurd (h1.trans_lt hlt) (lt_irrefl _)
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between ((div_lt_one hρpos).2 hlt)
  have hθρ : w (T' - T) < θ * ρ := (div_lt_iff₀ hρpos).1 hθ1
  have hθpos : 0 < θ := lt_of_le_of_lt zero_le hθ1
  have hθc : ∀ c ∈ Cf, w (T - T') ≤ θ * w (T - c) := fun c hc => by
    rw [w.map_sub_swap]
    exact hθρ.le.trans (by gcongr; exact HenselizationField.valDist_le_valuation_sub w T Cf hc)
  have happrox : ∀ h ∈ F, ∃ a ∈ L, w (h - a) ≤ θ * w h := by
    refine TypeFourApproximation.sup_adjoin_induction Cf T (fun x => ∃ a ∈ L, w (x - a) ≤ θ * w x)
      (fun c hc => ⟨c, (le_sup_left : Cf ≤ L) hc, by simp⟩) ?_ ?_ ?_
    · rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      exact ⟨a * b, L.mul_mem ha hb, TypeFourApproximation.valuation_mul_sub_mul_le hθ2.le hx hy⟩
    · intro c hc
      exact ⟨T' - c, L.sub_mem hT'L ((le_sup_left : Cf ≤ L) hc), by
        rw [show T - c - (T' - c) = T - T' by ring]; exact hθc c hc⟩
    · intro c hc
      refine ⟨(T' - c)⁻¹, L.inv_mem (L.sub_mem hT'L ((le_sup_left : Cf ≤ L) hc)), ?_⟩
      refine TypeFourApproximation.valuation_inv_sub_inv_le hθ2 ?_
      rw [show T - c - (T' - c) = T - T' by ring]; exact hθc c hc
  have hFE : ∀ x ∈ F, x ∈ E := fun x hx => HenselizationField.self_subset_henselization w F hx
  have hCE : Cf ≤ E := fun x hx => hFE x ((le_sup_left : Cf ≤ F) hx)
  have hT'E : T' ∈ E := hT'
  have hLE : L ≤ E := sup_le hCE (adjoin_simple_le_iff.2 hT'E)
  have hstep : ∀ g ∈ E, ∃ a ∈ L, w (g - a) ≤ θ * w g := by
    intro g hg
    rcases eq_or_ne g 0 with rfl | hg0
    · exact ⟨0, L.zero_mem, by simp⟩
    have hwg : 0 < w g := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hg0)
    obtain ⟨h, hh, hgh⟩ := ((HenselizationField.mem_henselization_iff w F).1 hg).2 (θ * w g) (mul_pos hθpos hwg)
    have hwh : w h = w g := w.map_eq_of_sub_lt (by
      rw [w.map_sub_swap]; exact hgh.trans (mul_lt_of_lt_one_left hwg hθ2))
    obtain ⟨a, ha, hha⟩ := happrox h hh
    refine ⟨a, ha, ?_⟩
    rw [show g - a = (g - h) + (h - a) by ring]
    exact (w.map_add _ _).trans (max_le hgh.le (hwh ▸ hha))
  have hclos := TypeFourApproximation.forall_mem_isInClosure_of_approx L E hLE hθ2 hstep
  have hTE : T ∈ E := hFE T hGenMemField
  obtain ⟨D, hD0, hD1, -, hDb⟩ := hDerT Cf E T hC (HenselizationField.coe_henselizationField w F) hρpos
  have hDs : D ⟨T', hT'E⟩ ≠ 0 := by
    intro h0
    have hsub : D (⟨T', hT'E⟩ - ⟨T, hTE⟩) = -1 := by
      rw [map_sub, h0, hD1 ⟨T, hTE⟩ rfl]; ring
    have hb := hDb (⟨T', hT'E⟩ - ⟨T, hTE⟩)
    have hco : ((⟨T', hT'E⟩ - ⟨T, hTE⟩ : E) : Ω) = T' - T := rfl
    rw [hsub, hco, Valuation.map_neg, map_one, one_mul] at hb
    exact absurd (hb.trans_lt hlt) (lt_irrefl _)
  have hint : IsIntegral L T := TypeFourApproximation.isIntegral_sup_adjoin_exchange Cf hT'C hT'.1.isIntegral
  have hsep : IsSeparable L T := hSepCrit Cf E D ⟨T', hT'E⟩ ⟨T, hTE⟩ hC hCE hD0 hDs hint
  have hTL : T ∈ Desingularization.henselization w L := ⟨hsep, hclos T hTE⟩
  have h1 : Desingularization.henselization w F ⊆ Desingularization.henselization w L := by
    refine HenselizationField.henselization_subset_of_subset w L (fun x hx => ?_)
    have hFL : F ≤ HenselizationField.henselizationField w L :=
      sup_le (fun y hy => HenselizationField.self_subset_henselization w L ((le_sup_left : Cf ≤ L) hy))
        (adjoin_simple_le_iff.2 hTL)
    exact hFL hx
  have h2 : Desingularization.henselization w L ⊆ Desingularization.henselization w F := HenselizationField.henselization_subset_of_subset w F (fun x hx => hLE hx)
  exact Set.Subset.antisymm h2 h1

end Desingularization.LogResolution.Henselization

end CloseApproximation
