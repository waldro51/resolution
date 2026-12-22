module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions

@[expose] public section

section AdicApproximation

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma valuationClosure_subset_valuationClosure {X Y : Set Ω} (h : X ⊆ Y) : valuationClosure w X ⊆ valuationClosure w Y := fun a ha ε hε => by
  obtain ⟨x, hx, h'⟩ := ha ε hε
  exact ⟨x, h hx, h'⟩

lemma subset_valuationClosure (X : Set Ω) : X ⊆ valuationClosure w X := fun a ha ε hε =>
  ⟨a, ha, by rw [sub_self, map_zero]; exact hε⟩

lemma valuation_le_one_of_mem_valuationClosure {X : Set Ω} (hX : ∀ x ∈ X, w x ≤ 1) {a : Ω} (ha : a ∈ valuationClosure w X) : w a ≤ 1 := by
  obtain ⟨x, hx, h⟩ := ha 1 one_pos
  have : a = x + (a - x) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le (hX x hx) h.le)

lemma add_mem_valuationClosure_of_add_mem {X : Set Ω} (hX : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X) {a b : Ω} (ha : a ∈ valuationClosure w X)
    (hb : b ∈ valuationClosure w X) : a + b ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨x, hx, h1⟩ := ha ε hε
  obtain ⟨y, hy, h2⟩ := hb ε hε
  refine ⟨x + y, hX x hx y hy, ?_⟩
  have : a + b - (x + y) = (a - x) + (b - y) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)

lemma mul_mem_valuationClosure_of_mul_mem {X : Set Ω} (hX1 : ∀ x ∈ X, w x ≤ 1) (hX : ∀ x ∈ X, ∀ y ∈ X, x * y ∈ X) {a b : Ω}
    (ha : a ∈ valuationClosure w X) (hb : b ∈ valuationClosure w X) : a * b ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨x, hx, h1⟩ := ha ε hε
  obtain ⟨y, hy, h2⟩ := hb ε hε
  refine ⟨x * y, hX x hx y hy, ?_⟩
  have : a * b - x * y = a * (b - y) + (a - x) * y := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w a * w (b - y) ≤ 1 * w (b - y) := mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_valuationClosure w hX1 ha) (by positivity)
      _ < ε := by rw [one_mul]; exact h2
  · rw [map_mul]
    calc w (a - x) * w y ≤ w (a - x) * 1 := mul_le_mul_of_nonneg_left (hX1 y hy) (by positivity)
      _ < ε := by rw [mul_one]; exact h1

variable {κ : Subfield Ω}

lemma valuation_le_one_of_mem_centerLocalization {B : Subalgebra κ Ω} (hB : ∀ f ∈ B, w f ≤ 1) {f : Ω} (hf : f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) :
    w f ≤ 1 := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf
  rw [map_div₀, hw, div_one]
  exact hB g hg

lemma mem_centerLocalization {B : Subalgebra κ Ω} {f : Ω} (hf : f ∈ B) : f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B :=
  ⟨f, hf, 1, B.one_mem, map_one w, (div_one f).symm⟩

lemma inv_mem_centerLocalization_of_mem {B : Subalgebra κ Ω} {h : Ω} (hh : h ∈ B) (hw : w h = 1) :
    h⁻¹ ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B :=
  ⟨1, B.one_mem, h, hh, hw, (one_div h).symm⟩

lemma mul_mem_centerLocalization {B : Subalgebra κ Ω} {x y : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B)
    (hy : y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : x * y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g1, hg1, h1, hh1, hw1, rfl⟩ := hx
  obtain ⟨g2, hg2, h2, hh2, hw2, rfl⟩ := hy
  exact ⟨g1 * g2, B.mul_mem hg1 hg2, h1 * h2, B.mul_mem hh1 hh2, by rw [map_mul, hw1, hw2, one_mul],
    div_mul_div_comm _ _ _ _⟩

lemma add_mem_centerLocalization {B : Subalgebra κ Ω} {x y : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B)
    (hy : y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : x + y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g1, hg1, h1, hh1, hw1, rfl⟩ := hx
  obtain ⟨g2, hg2, h2, hh2, hw2, rfl⟩ := hy
  have n1 : h1 ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have n2 : h2 ≠ 0 := fun h => by rw [h, map_zero] at hw2; exact zero_ne_one hw2
  exact ⟨g1 * h2 + h1 * g2, B.add_mem (B.mul_mem hg1 hh2) (B.mul_mem hh1 hg2), h1 * h2, B.mul_mem hh1 hh2,
    by rw [map_mul, hw1, hw2, one_mul], div_add_div _ _ n1 n2⟩

lemma centerLocalization_mono {B B' : Subalgebra κ Ω} (h : B ≤ B') : Desingularization.LogResolution.LocalMonomialization.centerLocalization w B ⊆ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B' := by
  rintro f ⟨g, hg, k, hk, hw, rfl⟩
  exact ⟨g, h hg, k, h hk, hw, rfl⟩

end

def ExistsAffineModelAdicApproximation : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      (∀ i, (τ₁ i : Ω) ∈ A₁) → (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ ∈ A₂, 0 < w ζ → w ζ < 1 →
    ∃ A₂' : Subalgebra κ₂ Ω, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂' ∧ A₂ ≤ A₂' ∧
      (∀ a ∈ A₁, ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂', ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂'), a = c + ζ ^ n * d)

lemma exists_eq_mul_inv_add_pow_div_mul {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ₂ : Subfield Ω} (A' : Subalgebra κ₂ Ω)
    (hA1 : ∀ f ∈ A', w f ≤ 1) (ζ a : Ω) (hζ1 : w ζ < 1) (ha0 : a ≠ 0)
    (happ : ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A', ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'), a = c + ζ ^ n * d) :
    ∃ g' ∈ A', ∃ h ∈ A', w h = 1 ∧ ∃ n : ℕ, ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'), g' ≠ 0 ∧
      w (ζ ^ n / g') < 1 ∧ a = g' * (h⁻¹ + ζ ^ n / g' * d) ∧ w (ζ ^ n / g' * d) < 1 := by
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ((Valuation.pos_iff w).2 ha0) hζ1
  obtain ⟨c, ⟨g', hg', h, hh, hw, rfl⟩, d, hd, had⟩ := happ n
  have hd1 : w d ≤ 1 := valuation_le_one_of_mem_valuationClosure w (fun x hx => valuation_le_one_of_mem_centerLocalization w hA1 hx) hd
  have hsmall : w (ζ ^ n * d) < w a := by
    rw [map_mul, map_pow]
    calc w ζ ^ n * w d ≤ w ζ ^ n * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ < w a := by rw [mul_one]; exact hn
  have hc : w (g' / h) = w a := by
    have : g' / h = a - ζ ^ n * d := by rw [had]; ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ hsmall]
  have hg'w : w g' = w a := by rw [map_div₀, hw, div_one] at hc; exact hc
  have hg'0 : g' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg'w; exact ha0 ((Valuation.zero_iff w).1 hg'w.symm)
  have hh0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
  have he : w (ζ ^ n / g') < 1 := by
    rw [map_div₀, map_pow, hg'w]
    exact (div_lt_one ((Valuation.pos_iff w).2 ha0)).2 hn
  refine ⟨g', hg', h, hh, hw, n, d, hd, hg'0, he, ?_, ?_⟩
  · rw [had]; field_simp
  · rw [map_mul]
    calc w (ζ ^ n / g') * w d ≤ w (ζ ^ n / g') * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ < 1 := by rw [mul_one]; exact he

theorem adicApproxByCenterWithUnitFactors_of_adicApproxByCenter (hAffineModelAdicApprox : ExistsAffineModelAdicApproximation.{u} p) : ExistsAffineModelAdicApproximationWithUnitFactors.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1 Ψ hΨ
  classical
  obtain ⟨A', hA', hle, happ⟩ := hAffineModelAdicApprox Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ
    A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA ζ hζ hζ0 hζ1
  have hA'1 : ∀ f ∈ A', w f ≤ 1 := hA'.2.1
  have hA'L : ∀ f ∈ A', f ∈ L₂ := fun f hf => (hA'.2.2 f).2 ⟨f, hf, 1, A'.one_mem, (div_one f).symm⟩
  have key : ∀ a ∈ Ψ, ∃ g' ∈ A', ∃ h ∈ A', w h = 1 ∧ ∃ n : ℕ, ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'), g' ≠ 0 ∧
      w (ζ ^ n / g') < 1 ∧ a = g' * (h⁻¹ + ζ ^ n / g' * d) ∧ w (ζ ^ n / g' * d) < 1 :=
    fun a ha => exists_eq_mul_inv_add_pow_div_mul w A' hA'1 ζ a hζ1 (hΨ a ha).2 (happ a (hΨ a ha).1)
  choose! G hG H hH hHw Nn Dd hDd hG0 hE ha hEd using key
  let E : Finset Ω := Ψ.image (fun a => ζ ^ Nn a / G a)
  let T : Subalgebra κ₂ Ω :=
    { w.integer with algebraMap_mem' := fun c => hA'1 _ (A'.algebraMap_mem c) }
  have hET : (E : Set Ω) ⊆ T := by
    intro x hx
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (hE a ha').le
  have hEL : ∀ x ∈ (E : Set Ω), x ∈ L₂ := by
    intro x hx
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact L₂.div_mem (_root_.pow_mem (hA'L ζ (hle hζ)) (Nn a)) (hA'L _ (hG a ha'))
  let A'' : Subalgebra κ₂ Ω := A' ⊔ Algebra.adjoin κ₂ (E : Set Ω)
  have hA''1 : ∀ f ∈ A'', w f ≤ 1 := fun f hf =>
    (sup_le (show A' ≤ T from fun x hx => hA'1 x hx) (Algebra.adjoin_le hET) hf : f ∈ T)
  have hA''L : A'' ≤ L₂.toSubalgebra :=
    sup_le (fun x hx => hA'L x hx) (Algebra.adjoin_le fun x hx => hEL x hx)
  have hsub : A' ≤ A'' := le_sup_left
  have hEmem : ∀ a ∈ Ψ, ζ ^ Nn a / G a ∈ A'' := fun a ha' =>
    le_sup_right (α := Subalgebra κ₂ Ω) (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun a => ζ ^ Nn a / G a) ha')))
  have hcl1 : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', w x ≤ 1 := fun x hx => valuation_le_one_of_mem_centerLocalization w hA''1 hx
  have hcladd : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', ∀ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', x + y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'' :=
    fun x hx y hy => add_mem_centerLocalization w hx hy
  have hclmul : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', ∀ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', x * y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'' :=
    fun x hx y hy => mul_mem_centerLocalization w hx hy
  refine ⟨A'', ⟨hA'.1.sup (Subalgebra.fg_adjoin_finset E), hA''1, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩,
    hle.trans hsub, fun a ha n => ?_, fun a ha' => ?_⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hA'.2.2 f).1 hf
    exact ⟨g, hsub hg, h, hsub hh, rfl⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := hf
    exact L₂.div_mem (hA''L hg) (hA''L hh)
  · obtain ⟨c, hc', d, hd, rfl⟩ := happ a ha n
    exact ⟨c, centerLocalization_mono w hsub hc', d, valuationClosure_subset_valuationClosure w (centerLocalization_mono w hsub) hd, rfl⟩
  · refine ⟨G a, hsub (hG a ha'), (H a)⁻¹ + ζ ^ Nn a / G a * Dd a, ?_, ?_, ha a ha'⟩
    · refine add_mem_valuationClosure_of_add_mem w hcladd (subset_valuationClosure w _ (inv_mem_centerLocalization_of_mem w (hsub (hH a ha')) (hHw a ha'))) ?_
      exact mul_mem_valuationClosure_of_mul_mem w hcl1 hclmul (subset_valuationClosure w _ (mem_centerLocalization w (hEmem a ha')))
        (valuationClosure_subset_valuationClosure w (centerLocalization_mono w hsub) (hDd a ha'))
    · have h1 : w (H a)⁻¹ = 1 := by rw [map_inv₀, hHw a ha', inv_one]
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hEd a ha'), h1]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma valuation_mul_sub_mul_le {a b c d : Ω} {δ : ℝ≥0} (ha : w a ≤ 1) (hd : w d ≤ 1) (h1 : w (b - d) ≤ δ)
    (h2 : w (a - c) ≤ δ) : w (a * b - c * d) ≤ δ := by
  have : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [this]
  refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · calc w a * w (b - d) ≤ 1 * δ := mul_le_mul' ha h1
      _ = δ := one_mul _
  · calc w (a - c) * w d ≤ δ * 1 := mul_le_mul' h2 hd
      _ = δ := mul_one _

lemma valuation_pow_sub_pow_le {x y : Ω} {δ : ℝ≥0} (hx : w x ≤ 1) (hy : w y ≤ 1) (h : w (x - y) ≤ δ) (n : ℕ) :
    w (x ^ n - y ^ n) ≤ δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_le w (by rw [map_pow]; exact pow_le_one₀ (zero_le) hx) hy h ih

lemma valuation_prod_sub_prod_le {ι : Type} (s : Finset ι) (f g : ι → Ω) {δ : ℝ≥0} (hf : ∀ i, w (f i) ≤ 1)
    (hg : ∀ i, w (g i) ≤ 1) (h : ∀ i, w (f i - g i) ≤ δ) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine valuation_mul_sub_mul_le w (hf a) ?_ ih (h a)
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => (zero_le)) (fun i _ => hg i)

end

def RingHomCloseOfCloseOnPBasis : Prop :=
  ∀ (K Ω : Type u) [CommRing K] [CharP K p] [Field Ω] [CharP Ω p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → K), IsPBasis p t → ∀ (w : Valuation Ω ℝ≥0) (φ ψ : K →+* Ω) (ρ δ : ℝ≥0), ρ < 1 →
      (∀ g, w (φ g) ≤ 1) → (∀ g, w (ψ g) ≤ 1) → (∀ g, w (φ g - ψ g) ≤ ρ) →
      (∀ i, w (φ (t i) - ψ (t i)) ≤ δ) → ∀ g, w (φ g - ψ g) ≤ δ

theorem ringHomCloseOfCloseOnPBasis : RingHomCloseOfCloseOnPBasis.{u} p := by
  intro K Ω _ _ _ _ ι _ _ t ht w φ ψ ρ δ hρ hφ hψ hclose ht'
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbdd : BddAbove (Set.range fun g => w (φ g - ψ g)) := ⟨ρ, by rintro _ ⟨g, rfl⟩; exact hclose g⟩
  set ε := ⨆ g, w (φ g - ψ g) with hε
  have hle : ∀ g, w (φ g - ψ g) ≤ ε := fun g => le_ciSup hbdd g
  have hερ : ε ≤ ρ := ciSup_le' hclose
  have key : ∀ g, w (φ g - ψ g) ≤ max δ (ε ^ p) := by
    intro g
    obtain ⟨a, ha, -⟩ := ht g
    rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun I _ => ?_
    simp only [map_mul, map_pow, pMonomial, map_prod]
    have e : (∏ i, φ (t i) ^ (I i : ℕ)) * φ (a I) ^ p - (∏ i, ψ (t i) ^ (I i : ℕ)) * ψ (a I) ^ p =
        ((∏ i, φ (t i) ^ (I i : ℕ)) - ∏ i, ψ (t i) ^ (I i : ℕ)) * φ (a I) ^ p +
          (∏ i, ψ (t i) ^ (I i : ℕ)) * (φ (a I) - ψ (a I)) ^ p := by
      rw [sub_pow_char]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]
      calc w ((∏ i, φ (t i) ^ (I i : ℕ)) - ∏ i, ψ (t i) ^ (I i : ℕ)) * w (φ (a I) ^ p) ≤ δ * 1 := by
            refine mul_le_mul' ?_ ?_
            · exact valuation_prod_sub_prod_le w Finset.univ _ _ (fun i => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hφ _))
                (fun i => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hψ _))
                (fun i => valuation_pow_sub_pow_le w (hφ _) (hψ _) (ht' i) _)
            · rw [map_pow]; exact pow_le_one₀ (zero_le) (hφ _)
        _ = δ := mul_one _
    · rw [map_mul, map_pow]
      calc w (∏ i, ψ (t i) ^ (I i : ℕ)) * w (φ (a I) - ψ (a I)) ^ p ≤ 1 * ε ^ p := by
            refine mul_le_mul' ?_ (pow_le_pow_left₀ (zero_le) (hle _) _)
            rw [map_prod]
            exact Finset.prod_le_one₀ (fun _ _ => (zero_le)) (fun i _ => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hψ _))
        _ = ε ^ p := one_mul _
  have hεmax : ε ≤ max δ (ε ^ p) := ciSup_le' key
  have hεδ : ε ≤ δ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ε ≤ ε ^ p := by
      rcases le_max_iff.1 hεmax with h | h
      · exact absurd h (not_le.2 hlt)
      · exact h
    have hpos : 0 < ε := lt_of_le_of_lt (zero_le) hlt
    have hε1 : ε < 1 := lt_of_le_of_lt hερ hρ
    have : ε ^ p < ε := by
      calc ε ^ p ≤ ε ^ 2 := pow_le_pow_of_le_one (zero_le) hε1.le hp2
        _ < ε := by rw [sq]; exact mul_lt_of_lt_one_right hpos hε1
    exact absurd h1 (not_le.2 this)
  exact fun g => (hle g).trans hεδ

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}

def adicApproxSet (B : Subalgebra κ Ω) (ζ : Ω) : Set Ω :=
  {a | ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w B), a = c + ζ ^ n * d}

variable {B : Subalgebra κ Ω}

lemma neg_mem_centerLocalization {x : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : -x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx
  exact ⟨-g, B.neg_mem hg, h, hh, hw, (neg_div h g).symm⟩

lemma inv_mem_centerLocalization {x : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) (h1 : w x = 1) : x⁻¹ ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx
  rw [map_div₀, hw, div_one] at h1
  exact ⟨h, hh, g, hg, h1, by rw [inv_div]⟩

lemma zero_mem_centerLocalization : (0 : Ω) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  simpa using mem_centerLocalization w (B.zero_mem)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end AdicApproximation

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}

def adicSeriesSet (B : Subalgebra κ Ω) (ζ : Ω) : Set Ω :=
  {x | ∃ r : ℕ → Ω, (∀ k, r k ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) ∧
    ∀ N, w (x - ∑ k ∈ Finset.range N, ζ ^ k * r k) ≤ w ζ ^ N}

variable {B : Subalgebra κ Ω} {ζ : Ω}

lemma sum_pow_mul_mem_centerLocalization (hζ : ζ ∈ B) (r : ℕ → Ω) (hr : ∀ k, r k ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) (K : ℕ) :
    ∑ k ∈ Finset.range K, ζ ^ k * r k ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  induction K with
  | zero => simpa using zero_mem_centerLocalization w
  | succ K ih =>
    rw [Finset.sum_range_succ]
    exact add_mem_centerLocalization w ih (mul_mem_centerLocalization w (mem_centerLocalization w (B.pow_mem hζ K)) (hr K))

lemma sum_range_pow_mul_eq_of_telescoping (u v : ℕ → Ω) (hu0 : u 0 = 0) (hinc : ∀ K, u (K + 1) - u K = ζ ^ K * v K) (N : ℕ) :
    ∑ k ∈ Finset.range N, ζ ^ k * v k = u N := by
  induction N with
  | zero => simp [hu0]
  | succ N ih => rw [Finset.sum_range_succ, ih, ← hinc N]; ring

lemma mem_adicSeriesSet_of_telescoping_approx (x : Ω) (u v : ℕ → Ω) (hv : ∀ K, v K ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) (hu0 : u 0 = 0)
    (hinc : ∀ K, u (K + 1) - u K = ζ ^ K * v K) (hb : ∀ K, w (x - u K) ≤ w ζ ^ K) : x ∈ adicSeriesSet w B ζ :=
  ⟨v, hv, fun N => by rw [sum_range_pow_mul_eq_of_telescoping u v hu0 hinc N]; exact hb N⟩

lemma valuation_le_one_of_mem_adicSeriesSet {x : Ω} (hx : x ∈ adicSeriesSet w B ζ) : w x ≤ 1 := by
  obtain ⟨r, -, hb⟩ := hx
  simpa using hb 0

lemma mem_adicSeriesSet_of_mem_centerLocalization (hB : ∀ f ∈ B, w f ≤ 1) {c : Ω} (hc : c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : c ∈ adicSeriesSet w B ζ := by
  refine mem_adicSeriesSet_of_telescoping_approx w c (fun K => if K = 0 then 0 else c) (fun K => if K = 0 then c else 0)
    (fun K => by split_ifs; exact hc; exact zero_mem_centerLocalization w) (by simp) (fun K => ?_) (fun K => ?_)
  · rcases K with _ | K <;> simp
  · rcases K with _ | K
    · simpa using valuation_le_one_of_mem_centerLocalization w hB hc
    · simp

lemma add_mem_adicSeriesSet {x y : Ω} (hx : x ∈ adicSeriesSet w B ζ) (hy : y ∈ adicSeriesSet w B ζ) : x + y ∈ adicSeriesSet w B ζ := by
  obtain ⟨r, hr, hbr⟩ := hx
  obtain ⟨s, hs, hbs⟩ := hy
  refine ⟨fun k => r k + s k, fun k => add_mem_centerLocalization w (hr k) (hs k), fun N => ?_⟩
  have : x + y - ∑ k ∈ Finset.range N, ζ ^ k * (r k + s k) =
      (x - ∑ k ∈ Finset.range N, ζ ^ k * r k) + (y - ∑ k ∈ Finset.range N, ζ ^ k * s k) := by
    simp only [mul_add, Finset.sum_add_distrib]; ring
  rw [this]
  exact (w.map_add _ _).trans (max_le (hbr N) (hbs N))

lemma neg_mem_adicSeriesSet {x : Ω} (hx : x ∈ adicSeriesSet w B ζ) : -x ∈ adicSeriesSet w B ζ := by
  obtain ⟨r, hr, hbr⟩ := hx
  refine ⟨fun k => -r k, fun k => neg_mem_centerLocalization w (hr k), fun N => ?_⟩
  have : -x - ∑ k ∈ Finset.range N, ζ ^ k * (-r k) = -(x - ∑ k ∈ Finset.range N, ζ ^ k * r k) := by
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  rw [this, Valuation.map_neg]
  exact hbr N

lemma mul_mem_adicSeriesSet (hB : ∀ f ∈ B, w f ≤ 1) (hζ : ζ ∈ B) {x y : Ω} (hx : x ∈ adicSeriesSet w B ζ) (hy : y ∈ adicSeriesSet w B ζ) : x * y ∈ adicSeriesSet w B ζ := by
  have hx1 := valuation_le_one_of_mem_adicSeriesSet w hx
  obtain ⟨r, hr, hbr⟩ := hx
  obtain ⟨s, hs, hbs⟩ := hy
  set P : ℕ → Ω := fun K => ∑ k ∈ Finset.range K, ζ ^ k * r k with hP
  set Q : ℕ → Ω := fun K => ∑ k ∈ Finset.range K, ζ ^ k * s k with hQ
  refine mem_adicSeriesSet_of_telescoping_approx w (x * y) (fun K => P K * Q K) (fun K => r K * Q (K + 1) + P K * s K)
    (fun K => add_mem_centerLocalization w (mul_mem_centerLocalization w (hr K) (sum_pow_mul_mem_centerLocalization w hζ s hs _))
      (mul_mem_centerLocalization w (sum_pow_mul_mem_centerLocalization w hζ r hr _) (hs K))) (by simp [hP]) (fun K => ?_) (fun K => ?_)
  · simp only [hP, hQ, Finset.sum_range_succ]; ring
  · have e : x * y - P K * Q K = x * (y - Q K) + (x - P K) * Q K := by ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · calc w x * w (y - Q K) ≤ 1 * w ζ ^ K := mul_le_mul' hx1 (hbs K)
        _ = w ζ ^ K := one_mul _
    · calc w (x - P K) * w (Q K) ≤ w ζ ^ K * 1 :=
            mul_le_mul' (hbr K) (valuation_le_one_of_mem_centerLocalization w hB (sum_pow_mul_mem_centerLocalization w hζ s hs K))
        _ = w ζ ^ K := mul_one _

lemma exists_eq_add_pow_mul_of_mem_adicSeriesSet (hζ : ζ ∈ B) (hζ0 : 0 < w ζ) {x : Ω} (hx : x ∈ adicSeriesSet w B ζ) (M : ℕ) :
    ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, ∃ x' ∈ adicSeriesSet w B ζ, x = c + ζ ^ M * x' := by
  obtain ⟨r, hr, hbr⟩ := hx
  have hζM : ζ ^ M ≠ 0 := pow_ne_zero _ (fun h0 => by rw [h0, map_zero] at hζ0; exact lt_irrefl _ hζ0)
  have hwM : 0 < w (ζ ^ M) := by rw [map_pow]; exact pow_pos hζ0 M
  refine ⟨∑ k ∈ Finset.range M, ζ ^ k * r k, sum_pow_mul_mem_centerLocalization w hζ r hr M,
    (x - ∑ k ∈ Finset.range M, ζ ^ k * r k) / ζ ^ M, ⟨fun k => r (M + k), fun k => hr _, fun N => ?_⟩, ?_⟩
  · have e : (x - ∑ k ∈ Finset.range M, ζ ^ k * r k) / ζ ^ M - ∑ k ∈ Finset.range N, ζ ^ k * r (M + k) =
        (x - ∑ k ∈ Finset.range (M + N), ζ ^ k * r k) / ζ ^ M := by
      have hsplit : ∑ k ∈ Finset.range (M + N), ζ ^ k * r k =
          ∑ k ∈ Finset.range M, ζ ^ k * r k + ζ ^ M * ∑ k ∈ Finset.range N, ζ ^ k * r (M + k) := by
        rw [Finset.sum_range_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
      rw [eq_div_iff hζM, hsplit, sub_mul, div_mul_cancel₀ _ hζM]
      ring
    rw [e, map_div₀, div_le_iff₀ hwM, map_pow, ← pow_add, add_comm N M]
    exact hbr (M + N)
  · field_simp; ring

lemma mem_valuationClosure_of_mem_adicSeriesSet (hζ : ζ ∈ B) (hζ1 : w ζ < 1) {x : Ω} (hx : x ∈ adicSeriesSet w B ζ) : x ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) := by
  obtain ⟨r, hr, hbr⟩ := hx
  intro ε hε
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hζ1
  exact ⟨_, sum_pow_mul_mem_centerLocalization w hζ r hr N, lt_of_le_of_lt (hbr N) hN⟩

lemma mem_adicApproxSet_of_mem_adicSeriesSet (hζ : ζ ∈ B) (hζ0 : 0 < w ζ) (hζ1 : w ζ < 1) {x : Ω} (hx : x ∈ adicSeriesSet w B ζ) : x ∈ adicApproxSet w B ζ :=
  fun M => by
    obtain ⟨c, hc, x', hx', e⟩ := exists_eq_add_pow_mul_of_mem_adicSeriesSet w hζ hζ0 hx M
    exact ⟨c, hc, x', mem_valuationClosure_of_mem_adicSeriesSet w hζ hζ1 hx', e⟩

end


section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} {B : Subalgebra κ Ω} {ζ : Ω}

lemma sum_mem_centerLocalization {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) :
    ∑ i ∈ s, f i ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B :=
  Finset.sum_induction f (· ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) (fun _ _ ha hb => add_mem_centerLocalization w ha hb) (zero_mem_centerLocalization w) hf

lemma mem_adicSeriesSet_of_tendsto (hζ : ζ ∈ B) (z e : ℕ → Ω) (hz0 : z 0 ∈ adicSeriesSet w B ζ) (he : ∀ N, e N ∈ adicSeriesSet w B ζ)
    (hstep : ∀ N, z (N + 1) - z N = ζ ^ N * e N) (L : Ω) (hL : ∀ K, w (L - z K) ≤ w ζ ^ K) :
    L ∈ adicSeriesSet w B ζ := by
  obtain ⟨r0, hr0, hb0⟩ := hz0
  choose re hre hbe using he
  let S : ℕ → ℕ → Ω := fun N m => ∑ j ∈ Finset.range m, ζ ^ j * re N j
  let U : ℕ → Ω := fun K => ∑ k ∈ Finset.range K, ζ ^ k * r0 k + ∑ N ∈ Finset.range K, ζ ^ N * S N (K - N)
  let V : ℕ → Ω := fun K => r0 K + ∑ N ∈ Finset.range (K + 1), re N (K - N)
  refine mem_adicSeriesSet_of_telescoping_approx w L U V (fun K => add_mem_centerLocalization w (hr0 K) (sum_mem_centerLocalization w _ _ fun N _ => hre N _))
    (by simp [U]) (fun K => ?_) (fun K => ?_)
  · have h1 : ∀ N ∈ Finset.range K, ζ ^ N * S N (K + 1 - N) = ζ ^ N * S N (K - N) + ζ ^ K * re N (K - N) := by
      intro N hN
      have hNK : N < K := Finset.mem_range.1 hN
      have e1 : K + 1 - N = (K - N) + 1 := by omega
      simp only [S]
      rw [e1, Finset.sum_range_succ, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hNK.le]
    have h2 : K + 1 - K = 1 := by omega
    show (∑ k ∈ Finset.range (K + 1), ζ ^ k * r0 k + ∑ N ∈ Finset.range (K + 1), ζ ^ N * S N (K + 1 - N)) -
        (∑ k ∈ Finset.range K, ζ ^ k * r0 k + ∑ N ∈ Finset.range K, ζ ^ N * S N (K - N)) =
        ζ ^ K * (r0 K + ∑ N ∈ Finset.range (K + 1), re N (K - N))
    rw [Finset.sum_range_succ (fun k => ζ ^ k * r0 k), Finset.sum_range_succ (fun N => ζ ^ N * S N (K + 1 - N)),
      Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ (fun N => re N (K - N)), h2,
      Nat.sub_self, mul_add, mul_add, Finset.mul_sum]
    simp only [S, Finset.sum_range_one, pow_zero, one_mul]
    rw [Finset.mul_sum]
    ring
  · have hz : ∀ K, z K = z 0 + ∑ N ∈ Finset.range K, ζ ^ N * e N := by
      intro K
      have := sum_range_pow_mul_eq_of_telescoping (ζ := ζ) (fun K => z K - z 0) e (by simp) (fun K => by rw [← hstep K]; ring) K
      rw [this]; ring
    have e2 : L - U K = (L - z K) + (z 0 - ∑ k ∈ Finset.range K, ζ ^ k * r0 k) +
        ∑ N ∈ Finset.range K, ζ ^ N * (e N - S N (K - N)) := by
      simp only [U, hz K, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e2]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (hL K) (hb0 K))) ?_)
    refine Valuation.map_sum_le w fun N hN => ?_
    have hNK : N < K := Finset.mem_range.1 hN
    rw [map_mul, map_pow]
    calc w ζ ^ N * w (e N - S N (K - N)) ≤ w ζ ^ N * w ζ ^ (K - N) :=
          mul_le_mul_of_nonneg_left (hbe N (K - N)) (by positivity)
      _ = w ζ ^ K := by rw [← pow_add, Nat.add_sub_cancel' hNK.le]

def adicSeriesSubring (B : Subalgebra κ Ω) (hB : ∀ f ∈ B, w f ≤ 1) (ζ : Ω) (hζ : ζ ∈ B) : Subring Ω where
  carrier := adicSeriesSet w B ζ
  mul_mem' := fun ha hb => mul_mem_adicSeriesSet w hB hζ ha hb
  one_mem' := mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w B.one_mem)
  add_mem' := fun ha hb => add_mem_adicSeriesSet w ha hb
  zero_mem' := mem_adicSeriesSet_of_mem_centerLocalization w hB (zero_mem_centerLocalization w)
  neg_mem' := fun ha => neg_mem_adicSeriesSet w ha

variable (hB : ∀ f ∈ B, w f ≤ 1) (hζ : ζ ∈ B)

lemma sModEq_adicSeriesSubring_iff (x y : adicSeriesSubring w B hB ζ hζ) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {(⟨ζ, mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w hζ)⟩ : adicSeriesSubring w B hB ζ hζ)}) ^ n •
      (⊤ : Submodule (adicSeriesSubring w B hB ζ hζ) (adicSeriesSubring w B hB ζ hζ)))] ↔
      ∃ c ∈ adicSeriesSet w B ζ, (x : Ω) - y = ζ ^ n * c := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, a.2, by have h' := congrArg Subtype.val ha; push_cast at h'; rw [← h']; ring⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨⟨c, hc⟩, Subtype.ext (by push_cast; rw [e]; ring)⟩

lemma valuation_sub_le_of_tendsto {f : ℕ → Ω} {Z y : Ω} {b : ℝ≥0} (K : ℕ)
    (hZ : ∀ ε : ℝ≥0, 0 < ε → ∃ N0, ∀ n ≥ N0, w (f n - Z) < ε) (hb : ∀ n ≥ K, w (f n - y) ≤ b) :
    w (Z - y) ≤ b := by
  by_contra h
  rw [not_le] at h
  obtain ⟨N0, hN0⟩ := hZ (w (Z - y)) (lt_of_le_of_lt (zero_le) h)
  have h1 := hN0 (max N0 K) (le_max_left _ _)
  have h2 := hb (max N0 K) (le_max_right _ _)
  have : Z - y = (f (max N0 K) - y) - (f (max N0 K) - Z) := by ring
  have h3 : w (Z - y) < w (Z - y) := by
    calc w (Z - y) = w ((f (max N0 K) - y) - (f (max N0 K) - Z)) := by rw [← this]
      _ ≤ max (w (f (max N0 K) - y)) (w (f (max N0 K) - Z)) := Valuation.map_sub w _ _
      _ < w (Z - y) := max_lt (lt_of_le_of_lt h2 h) h1
  exact lt_irrefl _ h3

theorem isAdicComplete_adicSeriesSubring (hc : IsCompleteValuation w) (hζ0 : 0 < w ζ) (hζ1 : w ζ < 1) :
    IsAdicComplete (Ideal.span {(⟨ζ, mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w hζ)⟩ : adicSeriesSubring w B hB ζ hζ)})
      (adicSeriesSubring w B hB ζ hζ) := by
  have hζn0 : ∀ n : ℕ, ζ ^ n ≠ 0 := fun n =>
    pow_ne_zero _ (fun h0 => by rw [h0, map_zero] at hζ0; exact lt_irrefl _ hζ0)
  have hwn : ∀ n : ℕ, 0 < w (ζ ^ n) := fun n => by rw [map_pow]; exact pow_pos hζ0 n
  have H1 : IsHausdorff (Ideal.span {(⟨ζ, mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w hζ)⟩ : adicSeriesSubring w B hB ζ hζ)})
      (adicSeriesSubring w B hB ζ hζ) := ⟨fun x hx => ?_⟩
  swap
  · apply Subtype.ext
    by_contra hne
    have hx0 : 0 < w (x : Ω) := (Valuation.pos_iff w).2 hne
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hx0 hζ1
    obtain ⟨c, hc', e⟩ := (sModEq_adicSeriesSubring_iff w hB hζ x 0 n).1 (hx n)
    have : w (x : Ω) ≤ w ζ ^ n := by
      have e' : (x : Ω) = ζ ^ n * c := by simpa using e
      rw [e', map_mul, map_pow]
      calc w ζ ^ n * w c ≤ w ζ ^ n * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w hc') (by positivity)
        _ = w ζ ^ n := mul_one _
    exact absurd (lt_of_le_of_lt this hn) (lt_irrefl _)
  have H2 : IsPrecomplete (Ideal.span {(⟨ζ, mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w hζ)⟩ : adicSeriesSubring w B hB ζ hζ)})
      (adicSeriesSubring w B hB ζ hζ) := ⟨fun f hf => ?_⟩
  swap
  · have hcau : ∀ m n, m ≤ n → ∃ c ∈ adicSeriesSet w B ζ, ((f n : Ω) - f m) = ζ ^ m * c := by
      intro m n hmn
      obtain ⟨c, hc', e⟩ := (sModEq_adicSeriesSubring_iff w hB hζ _ _ m).1 (hf hmn)
      exact ⟨-c, neg_mem_adicSeriesSet w hc', by rw [show ((f n : Ω) - f m) = -((f m : Ω) - f n) by ring, e]; ring⟩
    have hsmall : ∀ m n, m ≤ n → w ((f n : Ω) - f m) ≤ w ζ ^ m := by
      intro m n hmn
      obtain ⟨c, hc', e⟩ := hcau m n hmn
      rw [e, map_mul, map_pow]
      calc w ζ ^ m * w c ≤ w ζ ^ m * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w hc') (by positivity)
        _ = w ζ ^ m := mul_one _
    obtain ⟨Z, hZ⟩ := hc (fun n => (f n : Ω)) (by
      intro ε hε
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hζ1
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · rw [← Valuation.map_neg, neg_sub]
        exact lt_of_le_of_lt ((hsmall m n h).trans (pow_le_pow_right_of_le_one' hζ1.le hm)) hN
      · exact lt_of_le_of_lt ((hsmall n m h).trans (pow_le_pow_right_of_le_one' hζ1.le hn)) hN)
    have hZb : ∀ K, w (Z - f K) ≤ w ζ ^ K := fun K => valuation_sub_le_of_tendsto w K hZ (fun n hn => hsmall K n hn)
    choose! E hE hEe using fun N => hcau N (N + 1) (Nat.le_succ N)
    have key : ∀ n, ((Z - f n) / ζ ^ n) ∈ adicSeriesSet w B ζ := by
      intro n
      refine mem_adicSeriesSet_of_tendsto w hζ (fun K => ((f (n + K) : Ω) - f n) / ζ ^ n) (fun K => E (n + K))
        (by simpa using mem_adicSeriesSet_of_mem_centerLocalization w hB (zero_mem_centerLocalization w)) (fun K => hE _) (fun K => ?_) _ (fun K => ?_)
      · have e := hEe (n + K)
        rw [show n + (K + 1) = n + K + 1 by omega, div_sub_div_same,
          show (f (n + K + 1) : Ω) - f n - ((f (n + K) : Ω) - f n) = (f (n + K + 1) : Ω) - f (n + K) by ring, e,
          pow_add, div_eq_iff (hζn0 n)]
        ring
      · rw [div_sub_div_same, show (Z - f n) - ((f (n + K) : Ω) - f n) = Z - f (n + K) by ring, map_div₀,
          div_le_iff₀ (hwn n), map_pow, ← pow_add, add_comm K n]
        exact hZb (n + K)
    have hZA : Z ∈ adicSeriesSet w B ζ := by
      have h0 := key 0
      rw [pow_zero, div_one] at h0
      have := add_mem_adicSeriesSet w h0 (f 0).2
      simpa using this
    refine ⟨⟨Z, hZA⟩, fun n => (sModEq_adicSeriesSubring_iff w hB hζ _ _ n).2 ⟨-((Z - f n) / ζ ^ n), neg_mem_adicSeriesSet w (key n), ?_⟩⟩
    simp only
    rw [mul_neg, mul_div_cancel₀ _ (hζn0 n)]
    ring
  exact {}

end

instance instCharPSubalgebra {κ Ω : Type u} [Field κ] [Field Ω] [Algebra κ Ω] (p : ℕ) [CharP Ω p] (A : Subalgebra κ Ω) :
    CharP A p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff Ω p n]
  constructor
  · intro h; have := congrArg Subtype.val h; simpa using this
  · intro h; exact Subtype.ext (by simpa using h)

def ExistsApproxRingHomToSeries : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      ∀ (hτ1 : ∀ i, (τ₁ i : Ω) ∈ A₁), (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ ∈ A₂, 0 < w ζ → w ζ < 1 →
    ∃ A₂' : Subalgebra κ₂ Ω, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂' ∧ A₂ ≤ A₂' ∧
      ∃ (Φ : A₁ →+* Ω) (j : A₁) (δ : ℝ≥0), (∀ a, Φ a ∈ adicSeriesSet w A₂' ζ) ∧
        (∀ i, Φ ⟨(τ₁ i : Ω), hτ1 i⟩ = (τ₁ i : Ω)) ∧
        (∀ a : A₁, ∃ b : (Fin N → Fin p) → A₁,
          j ^ p * a = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) I * b I ^ p) ∧
        (∀ a : A₁, w (Φ a - a) ≤ δ) ∧ δ ^ (p - 1) < w (Φ j) ^ p

theorem adicApproxByCenter_of_existsApproxRingHomToSeries (hU : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.RingHomEqOfValuationCloseConductor.{u} p) (hmap : ExistsApproxRingHomToSeries.{u} p) : ExistsAffineModelAdicApproximation.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1
  obtain ⟨A', hA', hle, Φ, j, δ, hΦ, hΦτ, hj, hδ, hδj⟩ := hmap Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ
    hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA ζ hζ hζ0 hζ1
  have hB : ∀ f ∈ A', w f ≤ 1 := hA'.2.1
  have heq : Φ = A₁.val.toRingHom :=
    hU A₁ Ω (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) j hj w Φ A₁.val.toRingHom δ
      (fun a => valuation_le_one_of_mem_adicSeriesSet w (hΦ a)) (fun a => hA₁.2.1 a a.2) (fun i => by simpa using hΦτ i)
      (fun a => by simpa using hδ a) hδj
  refine ⟨A', hA', hle, fun a ha n => ?_⟩
  have h1 : Φ ⟨a, ha⟩ = a := by rw [heq]; rfl
  have := mem_adicApproxSet_of_mem_adicSeriesSet w (hle hζ) hζ0 hζ1 (h1 ▸ hΦ ⟨a, ha⟩)
  exact this n

theorem adicApproxByCenterWithUnitFactors_of_existsApproxRingHomToSeries (hU : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.RingHomEqOfValuationCloseConductor.{u} p) (hmap : ExistsApproxRingHomToSeries.{u} p) : ExistsAffineModelAdicApproximationWithUnitFactors.{u} p :=
  adicApproxByCenterWithUnitFactors_of_adicApproxByCenter p (adicApproxByCenter_of_existsApproxRingHomToSeries p hU hmap)

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} {B : Subalgebra κ Ω} {ζ : Ω}

lemma adicSeriesSet_mono {B' : Subalgebra κ Ω} (h : B ≤ B') : adicSeriesSet w B ζ ⊆ adicSeriesSet w B' ζ := by
  rintro x ⟨r, hr, hb⟩
  exact ⟨r, fun k => centerLocalization_mono w h (hr k), hb⟩

lemma inv_mem_adicSeriesSet (hB : ∀ f ∈ B, w f ≤ 1) (hζ : ζ ∈ B) (hζ0 : 0 < w ζ) (hζ1 : w ζ < 1) {x : Ω}
    (hx : x ∈ adicSeriesSet w B ζ) (h1 : w x = 1) : x⁻¹ ∈ adicSeriesSet w B ζ := by
  obtain ⟨c, hc, x', hx', e⟩ := exists_eq_add_pow_mul_of_mem_adicSeriesSet w hζ hζ0 hx 1
  have hx'1 := valuation_le_one_of_mem_adicSeriesSet w hx'
  have hsm : w (ζ ^ 1 * x') < 1 := by
    rw [map_mul, pow_one]
    calc w ζ * w x' ≤ w ζ * 1 := mul_le_mul_of_nonneg_left hx'1 (by positivity)
      _ < 1 := by rw [mul_one]; exact hζ1
  have hcw : w c = 1 := by
    have : c = x - ζ ^ 1 * x' := by rw [e]; ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hsm), h1]
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, map_zero] at hcw; exact zero_ne_one hcw
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
  obtain ⟨y, hy⟩ : ∃ y, y = c⁻¹ * x' := ⟨_, rfl⟩
  have hyS : y ∈ adicSeriesSet w B ζ := hy ▸ mul_mem_adicSeriesSet w hB hζ (mem_adicSeriesSet_of_mem_centerLocalization w hB (inv_mem_centerLocalization w hc hcw)) hx'
  have hy1 : w y ≤ 1 := valuation_le_one_of_mem_adicSeriesSet w hyS
  have hxc : x = c * (1 + ζ * y) := by rw [e, hy]; field_simp
  have hu0 : 1 + ζ * y ≠ 0 := by intro h0; rw [h0, mul_zero] at hxc; exact hx0 hxc
  have hG : (1 + ζ * y)⁻¹ ∈ adicSeriesSet w B ζ := by
    refine mem_adicSeriesSet_of_tendsto w hζ (fun K => ∑ k ∈ Finset.range K, (-(ζ * y)) ^ k) (fun K => (-y) ^ K)
      (by simpa using mem_adicSeriesSet_of_mem_centerLocalization w hB (zero_mem_centerLocalization w))
      (fun K => ?_) (fun K => by rw [Finset.sum_range_succ]; try ring) _ (fun K => ?_)
    · induction K with
      | zero => simpa using mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w B.one_mem)
      | succ K ih => rw [pow_succ]; exact mul_mem_adicSeriesSet w hB hζ ih (neg_mem_adicSeriesSet w hyS)
    · have geom : (1 + ζ * y) * ∑ k ∈ Finset.range K, (-(ζ * y)) ^ k = 1 - (-(ζ * y)) ^ K := by
        have := geom_sum_mul (-(ζ * y)) K
        rw [mul_comm]; linear_combination -this
      have : (1 + ζ * y)⁻¹ - ∑ k ∈ Finset.range K, (-(ζ * y)) ^ k = (-(ζ * y)) ^ K * (1 + ζ * y)⁻¹ := by
        have hS : ∑ k ∈ Finset.range K, (-(ζ * y)) ^ k = (1 + ζ * y)⁻¹ * (1 - (-(ζ * y)) ^ K) := by
          rw [← geom, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        rw [hS]; ring
      have hw : w (1 + ζ * y) = 1 := by
        rw [add_comm, Valuation.map_add_eq_of_lt_right]
        · exact map_one w
        · rw [map_one, map_mul]
          calc w ζ * w y ≤ w ζ * 1 := mul_le_mul_of_nonneg_left hy1 (by positivity)
            _ < 1 := by rw [mul_one]; exact hζ1
      rw [this, map_mul, map_inv₀, hw, inv_one, mul_one, map_pow, Valuation.map_neg, map_mul, mul_pow]
      calc w ζ ^ K * w y ^ K ≤ w ζ ^ K * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (zero_le) hy1) (by positivity)
        _ = w ζ ^ K := mul_one _
  have : x⁻¹ = c⁻¹ * (1 + ζ * y)⁻¹ := by rw [hxc, mul_inv]
  rw [this]
  exact mul_mem_adicSeriesSet w hB hζ (mem_adicSeriesSet_of_mem_centerLocalization w hB (inv_mem_centerLocalization w hc hcw)) hG

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
