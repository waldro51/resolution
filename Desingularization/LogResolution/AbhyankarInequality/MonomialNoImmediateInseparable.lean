module

public import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions

@[expose] public section

section TermOfValue

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.TermSystemHenselization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eq_of_isTermSystem_of_valuation_sub_lt {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {u v : Ω}
    (hu : u ∈ T) (hv : v ∈ T) (h : w (u - v) < w v) : u = v := by
  obtain ⟨h1, h0, hmul, hinv, hk⟩ := hT
  have hv0 : v ≠ 0 := fun e => h0 (e ▸ hv)
  have hwv : w v ≠ 0 := (Valuation.ne_zero_iff w).2 hv0
  have huv : w u = w v := Valuation.map_eq_of_sub_lt w h
  have hc : u * v⁻¹ ∈ T := hmul _ hu _ (hinv _ hv)
  have hwc : w (u * v⁻¹) = 1 := by rw [map_mul, map_inv₀, huv, mul_inv_cancel₀ hwv]
  have hcκ := hk _ hc hwc
  by_contra hne
  have hne' : u * v⁻¹ - 1 ≠ 0 := by
    intro e; exact hne ((mul_inv_eq_one₀ hv0).1 (sub_eq_zero.1 e))
  have h2 := (h1 _ (sub_mem hcκ (one_mem κ)) hne').1
  have e2 : u * v⁻¹ - 1 = (u - v) * v⁻¹ := by field_simp
  rw [e2, map_mul, map_inv₀, mul_inv_eq_one₀ hwv] at h2
  exact lt_irrefl _ (h2 ▸ h)

theorem one_mem_of_isTermSystem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) : (1 : Ω) ∈ T :=
  (hT.1 1 (one_mem κ) one_ne_zero).2

theorem pow_mem_of_isTermSystem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {t : Ω}
    (ht : t ∈ T) (n : ℕ) : t ^ n ∈ T := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_of_isTermSystem hT
  | succ n ih => rw [pow_succ]; exact hT.2.2.1 _ ih _ ht

def IsZeroOrTermOfValue (w : Valuation Ω ℝ≥0) (T : Set Ω) (v : ℝ≥0) (a : Ω) : Prop := a = 0 ∨ (a ∈ T ∧ w a = v)

theorem isZeroOrTermOfValue_add {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {v : ℝ≥0} {a b : Ω}
    (ha : IsZeroOrTermOfValue w T v a) (hb : IsZeroOrTermOfValue w T v b) : IsZeroOrTermOfValue w T v (a + b) := by
  rcases ha with rfl | ⟨ha, hwa⟩
  · rw [zero_add]; exact hb
  rcases hb with rfl | ⟨hb, hwb⟩
  · rw [add_zero]; exact Or.inr ⟨ha, hwa⟩
  obtain ⟨h1, h0, hmul, hinv, hk⟩ := hT
  have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
  have hwb0 : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
  have hc : a * b⁻¹ ∈ κ := hk _ (hmul _ ha _ (hinv _ hb))
    (by rw [map_mul, map_inv₀, hwa, ← hwb, mul_inv_cancel₀ hwb0])
  have hab : a + b = (a * b⁻¹ + 1) * b := by field_simp
  by_cases hc1 : a * b⁻¹ + 1 = 0
  · left; rw [hab, hc1, zero_mul]
  · right
    obtain ⟨hw1, hT1⟩ := h1 _ (add_mem hc (one_mem κ)) hc1
    rw [hab]; exact ⟨hmul _ hT1 _ hb, by rw [map_mul, hw1, one_mul, hwb]⟩

section
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

theorem mem_henselization_of_pow_sub_self_mem (hH : HenselNewtonOneVariable k Ω w) {F : IntermediateField k Ω} {y θ₀ : Ω}
    (hθ₀ : θ₀ ∈ Desingularization.henselization w F) (hθ₁ : w θ₀ ≤ 1) (hyθ : w (y - θ₀) < 1) (ha : y ^ p - y ∈ Desingularization.henselization w F)
    (ha1 : w (y ^ p - y) ≤ 1) : y ∈ Desingularization.henselization w F := by
  set a := y ^ p - y with ha_def
  set G : Polynomial Ω := X ^ p - X - C a with hG
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcoef : ∀ i, G.coeff i ∈ Desingularization.henselization w F ∧ w (G.coeff i) ≤ 1 := by
    intro i
    have m1 : (1 : Ω) ∈ HenselizationField.henselizationField w F := (HenselizationField.henselizationField w F).one_mem
    have m0 : (0 : Ω) ∈ HenselizationField.henselizationField w F := (HenselizationField.henselizationField w F).zero_mem
    have ma : a ∈ HenselizationField.henselizationField w F := ha
    have e1 : (X ^ p : Polynomial Ω).coeff i ∈ HenselizationField.henselizationField w F ∧ w ((X ^ p : Polynomial Ω).coeff i) ≤ 1 := by
      rw [coeff_X_pow]; split_ifs <;> simp [m1, m0]
    have e2 : (X : Polynomial Ω).coeff i ∈ HenselizationField.henselizationField w F ∧ w ((X : Polynomial Ω).coeff i) ≤ 1 := by
      rw [coeff_X]; split_ifs <;> simp [m1, m0]
    have e3 : (C a).coeff i ∈ HenselizationField.henselizationField w F ∧ w ((C a).coeff i) ≤ 1 := by
      rw [coeff_C]; split_ifs
      · exact ⟨ma, ha1⟩
      · simp [m0]
    rw [hG, coeff_sub, coeff_sub]
    exact ⟨(HenselizationField.henselizationField w F).sub_mem ((HenselizationField.henselizationField w F).sub_mem e1.1 e2.1) e3.1,
      Valuation.map_sub_le w (Valuation.map_sub_le w e1.2 e2.2) e3.2⟩
  have hd : ∀ θ, (derivative G).eval θ = -1 := by
    intro θ; simp [hG, derivative_X_pow, CharP.cast_eq_zero]
  have hev : ∀ θ, G.eval θ = θ ^ p - θ - a := by intro θ; simp [hG]
  have hwd : ∀ θ, w ((derivative G).eval θ) = 1 := by intro θ; rw [hd, Valuation.map_neg, map_one]
  have hlt : w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 := by
    rw [hwd, one_pow, hev]
    have e : θ₀ ^ p - θ₀ - a = (θ₀ - y) ^ p - (θ₀ - y) := by rw [sub_pow_char, ha_def]; ring
    have h1 : w (θ₀ - y) < 1 := by rw [Valuation.map_sub_swap]; exact hyθ
    rw [e]
    refine Valuation.map_sub_lt w ?_ h1
    rw [map_pow]; exact pow_lt_one₀ zero_le h1 hp0
  obtain ⟨θ, hθ, hGθ, hθθ₀, -⟩ := hH.1 F G θ₀ hcoef hθ₀ hθ₁ hlt
  rw [hwd] at hθθ₀
  have hθ1 : w θ ≤ 1 := by
    have : θ = (θ - θ₀) + θ₀ := by ring
    rw [this]; exact Valuation.map_add_le w hθθ₀.le hθ₁
  have hGy : G.eval y = 0 := by rw [hev, ha_def]; ring
  have hyθ' : w (y - θ) < w ((derivative G).eval θ) := by
    rw [hwd]
    have : y - θ = (y - θ₀) - (θ - θ₀) := by ring
    rw [this]; exact Valuation.map_sub_lt w hyθ hθθ₀
  have := hH.2 G θ y (fun i => (hcoef i).2) hθ1 hGθ hGy hyθ'
  rw [this]; exact hθ

end
end Desingularization.LogResolution.Henselization.TermSystemHenselization

end TermOfValue

section ValueWeight

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.TermSystemHenselization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

theorem mem_henselization_of_valuation_pow_sub_self_le_one (hH : HenselNewtonOneVariable k Ω w) {F L : IntermediateField k Ω} {T : Set Ω}
    (hTSubHenselization : T ⊆ Desingularization.henselization w F) (hLead : HasLeadingTerms w T L) {y : Ω} (hy : y ∈ L)
    (ha : y ^ p - y ∈ Desingularization.henselization w F) (ha1 : w (y ^ p - y) ≤ 1) : y ∈ Desingularization.henselization w F := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases hy0 : y = 0
  · rw [hy0]; exact (HenselizationField.henselizationField w F).zero_mem
  obtain ⟨t, ht, hyt⟩ := hLead y hy hy0
  have hwy : w y ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hlt : w y < w (y ^ p) := by
      rw [map_pow]; exact lt_of_eq_of_lt (pow_one _).symm (pow_lt_pow_right₀ hgt hp1)
    have : w (y ^ p - y) = w (y ^ p) := by
      apply Valuation.map_eq_of_sub_lt
      rw [show y ^ p - y - y ^ p = -y by ring, Valuation.map_neg]; exact hlt
    rw [this, map_pow] at ha1
    exact absurd ha1 (not_le.2 (one_lt_pow₀ hgt hp0))
  have hwt : w t = w y := by
    apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap]; exact hyt
  exact mem_henselization_of_pow_sub_self_mem hH (hTSubHenselization ht) (hwt ▸ hwy) (lt_of_lt_of_le hyt hwy) ha ha1

noncomputable def valueWeight (δ : ℝ≥0 → ℕ) (v : ℝ≥0) : ℕ := if 1 < v then δ v + 1 else 0

theorem mem_henselization_of_sum_valueWeight_le (hH : HenselNewtonOneVariable k Ω w) {κ F L : IntermediateField k Ω} {T : Set Ω}
    (hT : IsTermSystem w κ T) (hTSubHenselization : T ⊆ Desingularization.henselization w F) (hEL : Desingularization.henselization w F ⊆ L) (hLead : HasLeadingTerms w T L)
    (δ : ℝ≥0 → ℕ) (hδ : ∀ t ∈ T, w t ≠ 1 → δ (w t) < δ (w t ^ p)) (n : ℕ) :
    ∀ y ∈ L, y ^ p - y ∈ Desingularization.henselization w F → ∀ (s : Finset ℝ≥0) (f : ℝ≥0 → Ω),
      (∀ v ∈ s, IsZeroOrTermOfValue w T v (f v)) → w (y ^ p - y - ∑ v ∈ s, f v) < 1 →
      ∑ v ∈ s, valueWeight δ v ≤ n → y ∈ Desingularization.henselization w F := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy ha s f hgood happ hμ
  classical
  by_cases hne : (s.filter (fun v => 1 < v ∧ f v ≠ 0)).Nonempty
  swap
  · have hall : ∀ v ∈ s, w (f v) ≤ 1 := by
      intro v hv
      rcases hgood v hv with h0 | ⟨hfT, hwv⟩
      · rw [h0, map_zero]; exact zero_le
      · rw [hwv]; by_contra hc; push Not at hc
        exact hne ⟨v, Finset.mem_filter.2 ⟨hv, hc, fun h => hT.2.1 (h ▸ hfT)⟩⟩
    have hs : w (∑ v ∈ s, f v) ≤ 1 := Valuation.map_sum_le w hall
    have h1 : w (y ^ p - y) ≤ 1 := by
      have e : y ^ p - y = (y ^ p - y - ∑ v ∈ s, f v) + ∑ v ∈ s, f v := by ring
      rw [e]; exact Valuation.map_add_le w happ.le hs
    exact mem_henselization_of_valuation_pow_sub_self_le_one hH hTSubHenselization hLead hy ha h1
  set s1 := s.filter (fun v => 1 < v ∧ f v ≠ 0) with hs1
  set m := s1.max' hne with hmdef
  have hm1 : m ∈ s1 := Finset.max'_mem _ _
  obtain ⟨hms, hm1', hfm0⟩ := Finset.mem_filter.1 hm1
  rcases hgood m hms with h | ⟨htT, hwt⟩
  · exact absurd h hfm0
  have hm0 : m ≠ 0 := ne_of_gt (lt_trans zero_lt_one hm1')
  have hrest : ∀ v ∈ s.erase m, w (f v) < m := by
    intro v hv
    obtain ⟨hvm, hvs⟩ := Finset.mem_erase.1 hv
    rcases hgood v hvs with h0 | ⟨hfT, hwv⟩
    · rw [h0, map_zero]; exact lt_trans zero_lt_one hm1'
    · rw [hwv]
      by_cases hv1 : 1 < v
      · have : v ∈ s1 := Finset.mem_filter.2 ⟨hvs, hv1, fun h => hT.2.1 (h ▸ hfT)⟩
        exact lt_of_le_of_ne (Finset.le_max' _ _ this) hvm
      · push Not at hv1; exact lt_of_le_of_lt hv1 hm1'
  have hsr : w (∑ v ∈ s.erase m, f v) < m := Valuation.map_sum_lt w hm0 hrest
  have hsum : ∑ v ∈ s, f v = f m + ∑ v ∈ s.erase m, f v := (Finset.add_sum_erase s f hms).symm
  have hpt1 : w (y ^ p - y - f m) < m := by
    have e : y ^ p - y - f m = (y ^ p - y - ∑ v ∈ s, f v) + ∑ v ∈ s.erase m, f v := by
      rw [hsum]; ring
    rw [e]; exact Valuation.map_add_lt w (happ.trans hm1') hsr
  have hpw : w (y ^ p - y) = m := by
    rw [← hwt]; exact Valuation.map_eq_of_sub_lt w (hwt.symm ▸ hpt1)
  have hy1 : 1 < w y := by
    by_contra hc; push Not at hc
    have : w (y ^ p - y) ≤ 1 :=
      Valuation.map_sub_le w (by rw [map_pow]; exact pow_le_one₀ zero_le hc) hc
    rw [hpw] at this; exact absurd hm1' (not_lt.2 this)
  have hyp : w y < w (y ^ p) := by
    rw [map_pow]; exact lt_of_eq_of_lt (pow_one _).symm (pow_lt_pow_right₀ hy1 hp1)
  have hwyp : w (y ^ p) = m := by
    rw [← hpw]; symm; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ p - y - y ^ p = -y by ring, Valuation.map_neg]; exact hyp
  have hym : w y < m := hwyp ▸ hyp
  have hypt : w (y ^ p - f m) < m := by
    have e : y ^ p - f m = (y ^ p - y - f m) + y := by ring
    rw [e]; exact Valuation.map_add_lt w hpt1 hym
  have hy0 : y ≠ 0 := by
    intro h; rw [h, map_zero] at hy1; exact absurd hy1 (not_lt.2 zero_le)
  obtain ⟨t', ht'T, hyt'⟩ := hLead y hy hy0
  have hwt' : w t' = w y := by
    apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap]; exact hyt'
  have hpt : t' ^ p = f m := by
    apply eq_of_isTermSystem_of_valuation_sub_lt hT (pow_mem_of_isTermSystem hT ht'T p) htT
    rw [hwt]
    have e : t' ^ p - f m = (y ^ p - f m) - (y - t') ^ p := by rw [sub_pow_char]; ring
    rw [e]; refine Valuation.map_sub_lt w hypt ?_
    rw [← hwyp, map_pow, map_pow]; exact pow_lt_pow_left₀ hyt' zero_le hp0
  have hap : w t' ^ p = m := by rw [← hwt, ← hpt, map_pow]
  have ha1 : 1 < w t' := hwt' ▸ hy1
  have ham : w t' < m := hwt' ▸ hym
  have hδa : δ (w t') < δ m := by
    have := hδ t' ht'T (ne_of_gt ha1); rwa [hap] at this
  set a := w t' with hadef
  set S₀ := (s.erase m).erase a with hS₀
  set b := (if a ∈ s then f a else 0) + t' with hb
  set f' : ℝ≥0 → Ω := fun v => if v = a then b else f v with hf'
  have haS₀ : a ∉ S₀ := by simp [hS₀]
  have hsum' : ∑ v ∈ insert a S₀, f' v = b + ∑ v ∈ S₀, f v := by
    rw [Finset.sum_insert haS₀]
    congr 1
    · simp [hf']
    · apply Finset.sum_congr rfl; intro v hv
      have : v ≠ a := Finset.ne_of_mem_erase hv
      simp [hf', this]
  have hsumE : ∑ v ∈ s.erase m, f v = (if a ∈ s then f a else 0) + ∑ v ∈ S₀, f v := by
    split_ifs with has
    · exact (Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨ne_of_lt ham, has⟩)).symm
    · rw [zero_add, hS₀, Finset.erase_eq_of_notMem (fun h => has (Finset.mem_of_mem_erase h))]
  have hμE : ∑ v ∈ s, valueWeight δ v = valueWeight δ m + ∑ v ∈ s.erase m, valueWeight δ v :=
    (Finset.add_sum_erase s _ hms).symm
  have hμ' : ∑ v ∈ insert a S₀, valueWeight δ v ≤ valueWeight δ a + ∑ v ∈ s.erase m, valueWeight δ v := by
    rw [Finset.sum_insert haS₀]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) _
  have hga : valueWeight δ a < valueWeight δ m := by
    simp only [valueWeight, if_pos ha1, if_pos hm1']; omega
  have hlt : ∑ v ∈ insert a S₀, valueWeight δ v < n := by omega
  have ht'E : t' ∈ Desingularization.henselization w F := hTSubHenselization ht'T
  have hyL : y - t' ∈ L := sub_mem hy (hEL ht'E)
  have hp1e : (y - t') ^ p - (y - t') = (y ^ p - y) - f m + t' := by rw [sub_pow_char, hpt]; ring
  have ha' : (y - t') ^ p - (y - t') ∈ Desingularization.henselization w F := by
    rw [hp1e]
    exact (HenselizationField.henselizationField w F).add_mem ((HenselizationField.henselizationField w F).sub_mem ha (hTSubHenselization htT)) ht'E
  have hgood' : ∀ v ∈ insert a S₀, IsZeroOrTermOfValue w T v (f' v) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simp only [hf', if_pos rfl]
      apply isZeroOrTermOfValue_add hT
      · split_ifs with has
        · exact hgood _ has
        · exact Or.inl rfl
      · exact Or.inr ⟨ht'T, rfl⟩
    · have hva : v ≠ a := Finset.ne_of_mem_erase hv
      simp only [hf', if_neg hva]
      exact hgood v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
  have happ' : w ((y - t') ^ p - (y - t') - ∑ v ∈ insert a S₀, f' v) < 1 := by
    rw [hsum', hp1e]
    have : y ^ p - y - f m + t' - (b + ∑ v ∈ S₀, f v) = y ^ p - y - ∑ v ∈ s, f v := by
      rw [hsum, hsumE, hb]; ring
    rw [this]; exact happ
  have := ih _ hlt (y - t') hyL ha' (insert a S₀) f' hgood' happ' le_rfl
  have e : y = (y - t') + t' := by ring
  rw [e]; exact (HenselizationField.henselizationField w F).add_mem this ht'E

end Desingularization.LogResolution.Henselization.TermSystemHenselization

end ValueWeight

section MonomialNoImmediateInseparable

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization

theorem noImmediateArtinSchreierExtension_of_termSumsDense {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (_hw : IsTrivialOn k Ω w)
    (hHensel1 : HenselNewtonOneVariable k Ω w) (hTermDense : TermSumsDense k Ω w) : NoImmediateArtinSchreierExtension k Ω w p := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  intro κ E L T δ hT hE _ hδ hEL hLead y hy hyE
  have hE' : ∀ a, a ∈ E ↔ a ∈ Desingularization.henselization w (adjoin k T) := fun a => Set.ext_iff.1 hE a
  obtain ⟨-, hdense⟩ := hTermDense κ E T hT hE
  obtain ⟨s₀, hs₀T, hdist, happ⟩ := hdense _ hyE 1 one_pos
  have hTSubHensel : T ⊆ Desingularization.henselization w (adjoin k T) := fun t ht =>
    HenselizationField.self_subset_henselization w _ (subset_adjoin k T ht)
  have hEL' : Desingularization.henselization w (adjoin k T) ⊆ L := fun a ha => hEL ((hE' a).2 ha)
  classical
  let f : ℝ≥0 → Ω := fun v => if h : ∃ u ∈ s₀, w u = v then h.choose else 0
  have hf : ∀ u ∈ s₀, f (w u) = u := by
    intro u hu
    have h : ∃ u' ∈ s₀, w u' = w u := ⟨u, hu, rfl⟩
    simp only [f, dif_pos h]
    exact hdist _ h.choose_spec.1 _ hu h.choose_spec.2
  have hsum : ∑ v ∈ s₀.image w, f v = ∑ u ∈ s₀, u := by
    rw [Finset.sum_image (by intro u hu u' hu' e; exact hdist u hu u' hu' e)]
    exact Finset.sum_congr rfl (fun u hu => hf u hu)
  have hgood : ∀ v ∈ s₀.image w, TermSystemHenselization.IsZeroOrTermOfValue w T v (f v) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [hf u hu]
    exact Or.inr ⟨hs₀T (Finset.mem_coe.2 hu), rfl⟩
  exact (hE' y).2 (TermSystemHenselization.mem_henselization_of_sum_valueWeight_le hHensel1 hT hTSubHensel hEL' hLead δ hδ _ y hy ((hE' _).1 hyE) _ f
    hgood (by rw [hsum]; exact happ) le_rfl)

end Desingularization.LogResolution.Henselization

end MonomialNoImmediateInseparable
