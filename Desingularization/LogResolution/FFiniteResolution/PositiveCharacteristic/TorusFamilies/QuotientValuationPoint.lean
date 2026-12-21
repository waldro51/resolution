module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SeminormPointLocalization

@[expose] public section

section SeminormVanishingIdeal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}

def vanishingIdeal (h : IsNonarchimedeanMulSeminorm R ν) : Ideal R where
  carrier := {f | ν f = 0}
  add_mem' {x y} hx hy := by
    show ν ((x : K) + y) = 0
    have hx' : ν x = 0 := hx
    have hy' : ν y = 0 := hy
    have e := h.add _ x.2 _ y.2
    rw [hx', hy', max_self] at e
    linarith [h.nonneg ((x : K) + y)]
  zero_mem' := by show ν ((0 : R) : K) = 0; simpa using h.zero
  smul_mem' c x hx := by
    show ν ((c : K) * x) = 0
    simp only [Set.mem_ofPred_eq] at hx
    rw [h.mul _ c.2 _ x.2, hx, mul_zero]

theorem isPrime_vanishingIdeal (h : IsNonarchimedeanMulSeminorm R ν) : (vanishingIdeal h).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
  · have hmem : (1 : R) ∈ vanishingIdeal h := ht ▸ Submodule.mem_top
    have h1 : ν ((1 : R) : K) = 0 := hmem
    rw [OneMemClass.coe_one, h.one] at h1
    exact one_ne_zero h1
  · have hm : ν ((x : K) * y) = 0 := hxy
    rw [h.mul _ x.2 _ y.2] at hm
    exact mul_eq_zero.1 hm

def ltOneIdeal (h : IsNonarchimedeanMulSeminorm R ν) : Ideal R where
  carrier := {f | ν f < 1}
  add_mem' {x y} hx hy := by
    show ν ((x : K) + y) < 1
    exact lt_of_le_of_lt (h.add _ x.2 _ y.2) (max_lt hx hy)
  zero_mem' := by show ν ((0 : R) : K) < 1; simp [h.zero]
  smul_mem' c x hx := by
    show ν ((c : K) * x) < 1
    simp only [Set.mem_ofPred_eq] at hx
    rw [h.mul _ c.2 _ x.2]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (h.nonneg _) (h.le_one _ c.2)) hx

theorem isPrime_ltOneIdeal (h : IsNonarchimedeanMulSeminorm R ν) : (ltOneIdeal h).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
  · have hmem : (1 : R) ∈ ltOneIdeal h := ht ▸ Submodule.mem_top
    have h1 : ν ((1 : R) : K) < 1 := hmem
    rw [OneMemClass.coe_one, h.one] at h1
    exact lt_irrefl _ h1
  · have hxy' : ν ((x : K) * y) < 1 := hxy
    rw [h.mul _ x.2 _ y.2] at hxy'
    by_contra hc
    push Not at hc
    have hx : ¬ ν x < 1 := hc.1
    have hy : ¬ ν y < 1 := hc.2
    push Not at hx hy
    nlinarith [h.nonneg x]

def IsFractionNonzeroDenom (R : Subalgebra k K) (ν : K → ℝ) (x : K) : Prop := ∃ a b : K, a ∈ R ∧ b ∈ R ∧ ν b ≠ 0 ∧ x = a / b

open Classical in
noncomputable def fractionValue (R : Subalgebra k K) (ν : K → ℝ) (x : K) : ℝ :=
  if h : IsFractionNonzeroDenom R ν x then ν h.choose / ν h.choose_spec.choose else 0

theorem div_apply_eq_of_div_eq (h : IsNonarchimedeanMulSeminorm R ν) {a b a' b' : K} (ha : a ∈ R) (hb : b ∈ R) (hb0 : ν b ≠ 0) (ha' : a' ∈ R)
    (hb' : b' ∈ R) (hb0' : ν b' ≠ 0) (he : a / b = a' / b') : ν a / ν b = ν a' / ν b' := by
  have nz : ∀ {c : K}, ν c ≠ 0 → c ≠ 0 := fun hc e => hc (by rw [e, h.zero])
  rw [div_eq_div_iff (nz hb0) (nz hb0')] at he
  have e3 : ν a * ν b' = ν a' * ν b := by rw [← h.mul _ ha _ hb', ← h.mul _ ha' _ hb, he]
  rw [div_eq_div_iff hb0 hb0']
  exact e3

theorem fractionValue_div (h : IsNonarchimedeanMulSeminorm R ν) {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hb0 : ν b ≠ 0) : fractionValue R ν (a / b) = ν a / ν b := by
  have hF : IsFractionNonzeroDenom R ν (a / b) := ⟨a, b, ha, hb, hb0, rfl⟩
  unfold fractionValue
  rw [dif_pos hF]
  obtain ⟨ha', hb', hb0', he⟩ := hF.choose_spec.choose_spec
  exact (div_apply_eq_of_div_eq h ha hb hb0 ha' hb' hb0' he).symm

theorem mem_localizationAt_vanishingIdeal_iff (h : IsNonarchimedeanMulSeminorm R ν) {x : K} : x ∈ localizationAt R (vanishingIdeal h) ↔ IsFractionNonzeroDenom R ν x := by
  rw [mem_localizationAt_iff (isPrime_vanishingIdeal h)]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, b, a.2, b.2, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, hb0, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints

end SeminormVanishingIdeal

section QuotientValuationPoint

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}

theorem ne_zero_of_apply_ne_zero (h : IsNonarchimedeanMulSeminorm R ν) {c : K} (hc : ν c ≠ 0) : c ≠ 0 := fun e => hc (by rw [e, h.zero])

theorem fractionValue_of_mem (h : IsNonarchimedeanMulSeminorm R ν) {f : K} (hf : f ∈ R) : fractionValue R ν f = ν f := by
  have := fractionValue_div h hf R.one_mem (by rw [h.one]; exact one_ne_zero)
  rwa [div_one, h.one, div_one] at this

theorem fractionValue_one (h : IsNonarchimedeanMulSeminorm R ν) : fractionValue R ν 1 = 1 := by rw [fractionValue_of_mem h R.one_mem, h.one]

theorem fractionValue_mul (h : IsNonarchimedeanMulSeminorm R ν) {x y : K} (hx : IsFractionNonzeroDenom R ν x) (hy : IsFractionNonzeroDenom R ν y) : fractionValue R ν (x * y) = fractionValue R ν x * fractionValue R ν y := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', rfl⟩ := hy
  have hbb : ν (b * b') ≠ 0 := by rw [h.mul _ hb _ hb']; exact mul_ne_zero hb0 hb0'
  rw [div_mul_div_comm, fractionValue_div h (R.mul_mem ha ha') (R.mul_mem hb hb') hbb, fractionValue_div h ha hb hb0, fractionValue_div h ha' hb' hb0',
    h.mul _ ha _ ha', h.mul _ hb _ hb', div_mul_div_comm]

theorem fractionValue_add_le (h : IsNonarchimedeanMulSeminorm R ν) {x y : K} (hx : IsFractionNonzeroDenom R ν x) (hy : IsFractionNonzeroDenom R ν y) :
    fractionValue R ν (x + y) ≤ max (fractionValue R ν x) (fractionValue R ν y) := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', rfl⟩ := hy
  have hbb : ν (b * b') ≠ 0 := by rw [h.mul _ hb _ hb']; exact mul_ne_zero hb0 hb0'
  have hpos : 0 < ν b * ν b' := mul_pos (lt_of_le_of_ne (h.nonneg b) (Ne.symm hb0))
    (lt_of_le_of_ne (h.nonneg b') (Ne.symm hb0'))
  rw [div_add_div _ _ (ne_zero_of_apply_ne_zero h hb0) (ne_zero_of_apply_ne_zero h hb0'),
    fractionValue_div h (R.add_mem (R.mul_mem ha hb') (R.mul_mem hb ha')) (R.mul_mem hb hb') hbb, fractionValue_div h ha hb hb0,
    fractionValue_div h ha' hb' hb0', h.mul _ hb _ hb']
  have key : ν (a * b' + b * a') ≤ max (ν a * ν b') (ν b * ν a') := by
    rw [← h.mul _ ha _ hb', ← h.mul _ hb _ ha']; exact h.add _ (R.mul_mem ha hb') _ (R.mul_mem hb ha')
  rcases le_total (ν a * ν b') (ν b * ν a') with hle | hle
  · calc ν (a * b' + b * a') / (ν b * ν b') ≤ (ν b * ν a') / (ν b * ν b') :=
          div_le_div_of_nonneg_right (key.trans (max_eq_right hle).le) hpos.le
      _ = ν a' / ν b' := by field_simp
      _ ≤ _ := le_max_right _ _
  · calc ν (a * b' + b * a') / (ν b * ν b') ≤ (ν a * ν b') / (ν b * ν b') :=
          div_le_div_of_nonneg_right (key.trans (max_eq_left hle).le) hpos.le
      _ = ν a / ν b := by field_simp
      _ ≤ _ := le_max_left _ _

noncomputable def quotientValuationPoint (h : IsNonarchimedeanMulSeminorm R ν) : SeminormPoint k K where
  R := localizationAt R (vanishingIdeal h)
  v := fractionValue R ν
  junk x hx := by unfold fractionValue; rw [dif_neg (fun hF => hx ((mem_localizationAt_vanishingIdeal_iff h).2 hF))]
  nonneg x := by
    unfold fractionValue; split_ifs
    · exact div_nonneg (h.nonneg _) (h.nonneg _)
    · exact le_refl _
  one := fractionValue_one h
  mul x hx y hy := fractionValue_mul h ((mem_localizationAt_vanishingIdeal_iff h).1 hx) ((mem_localizationAt_vanishingIdeal_iff h).1 hy)
  add x hx y hy := fractionValue_add_le h ((mem_localizationAt_vanishingIdeal_iff h).1 hx) ((mem_localizationAt_vanishingIdeal_iff h).1 hy)
  triv c := by rw [fractionValue_of_mem h (R.algebraMap_mem c)]; exact h.le_one _ (R.algebraMap_mem c)
  supp x hx := by
    obtain ⟨a, b, ha, hb, hb0, rfl⟩ := (mem_localizationAt_vanishingIdeal_iff h).1 hx
    rw [fractionValue_div h ha hb hb0, div_eq_zero_iff, or_iff_left hb0]
    constructor
    · rintro hna ⟨-, hx0, hxi⟩
      have e := fractionValue_mul h ((mem_localizationAt_vanishingIdeal_iff h).1 hx) ((mem_localizationAt_vanishingIdeal_iff h).1 hxi)
      rw [mul_inv_cancel₀ hx0, fractionValue_one h, fractionValue_div h ha hb hb0, hna, zero_div, zero_mul] at e
      exact one_ne_zero e
    · intro hn; by_contra hna; apply hn
      refine ⟨hx, div_ne_zero (ne_zero_of_apply_ne_zero h hna) (ne_zero_of_apply_ne_zero h hb0), ?_⟩
      rw [inv_div]; exact (mem_localizationAt_vanishingIdeal_iff h).2 ⟨b, a, hb, ha, hna, rfl⟩

theorem hasCenter_quotientValuationPoint (h : IsNonarchimedeanMulSeminorm R ν) : (quotientValuationPoint h).HasCenterOn (localizationAt R (ltOneIdeal h)) := by
  have sub : ∀ {x}, x ∈ localizationAt R (ltOneIdeal h) → ∃ a b, a ∈ R ∧ b ∈ R ∧ ν b = 1 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff (isPrime_ltOneIdeal h)).1 hx
    have : ¬ ν b < 1 := hb
    exact ⟨a, b, a.2, b.2, le_antisymm (h.le_one _ b.2) (not_lt.1 this), rfl⟩
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨a, b, ha, hb, hb1, rfl⟩ := sub hx
    exact (mem_localizationAt_vanishingIdeal_iff h).2 ⟨a, b, ha, hb, by rw [hb1]; exact one_ne_zero, rfl⟩
  · obtain ⟨a, b, ha, hb, hb1, rfl⟩ := sub hf
    have hb0 : ν b ≠ 0 := by rw [hb1]; exact one_ne_zero
    show fractionValue R ν (a / b) ≤ 1 ∧ (fractionValue R ν (a / b) < 1 ↔ ¬IsUnitIn (localizationAt R (ltOneIdeal h)) (a / b))
    rw [fractionValue_div h ha hb hb0, hb1, div_one]
    refine ⟨h.le_one _ ha, ⟨fun hlt hu => ?_, fun hn => ?_⟩⟩
    · obtain ⟨-, hx0, hxi⟩ := hu
      obtain ⟨a', b', ha', hb', hb1', he⟩ := sub hxi
      have hb0' : ν b' ≠ 0 := by rw [hb1']; exact one_ne_zero
      have e := fractionValue_mul h ⟨a, b, ha, hb, hb0, rfl⟩ ⟨a', b', ha', hb', hb0', he⟩
      rw [mul_inv_cancel₀ hx0, fractionValue_one h, fractionValue_div h ha hb hb0, he, fractionValue_div h ha' hb' hb0', hb1, hb1', div_one,
        div_one] at e
      nlinarith [h.nonneg a, h.le_one _ ha']
    · by_contra hge; apply hn
      have hna : ν a ≠ 0 := by intro e; rw [e] at hge; exact hge zero_lt_one
      refine ⟨hf, div_ne_zero (ne_zero_of_apply_ne_zero h hna) (ne_zero_of_apply_ne_zero h hb0), ?_⟩
      rw [inv_div]
      exact (mem_localizationAt_iff (isPrime_ltOneIdeal h)).2 ⟨⟨b, hb⟩, ⟨a, ha⟩, hge, rfl⟩

theorem exists_seminormPoint_of_isNonarchimedeanMulSeminorm : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}, IsNonarchimedeanMulSeminorm R ν →
    ∃ η : SeminormPoint k K, η.R ∈ spec R ∧ (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ spec R, η.HasCenterOn ξ ∧ ∀ f ∈ R, IsUnitIn ξ f ↔ ν f = 1 := by
  intro K _ _ R ν h
  have hc : (quotientValuationPoint h).HasCenterOn (localizationAt R (ltOneIdeal h)) := hasCenter_quotientValuationPoint h
  refine ⟨quotientValuationPoint h, ⟨vanishingIdeal h, isPrime_vanishingIdeal h, rfl⟩, fun f hf => fractionValue_of_mem h hf, localizationAt R (ltOneIdeal h), ⟨ltOneIdeal h, isPrime_ltOneIdeal h, rfl⟩,
    hc, fun f hf => ?_⟩
  rw [isUnitIn_iff_toFun_eq_one_of_hasCenter hc (le_localizationAt R _ hf)]
  show fractionValue R ν f = 1 ↔ ν f = 1
  rw [fractionValue_of_mem h hf]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints

end QuotientValuationPoint
