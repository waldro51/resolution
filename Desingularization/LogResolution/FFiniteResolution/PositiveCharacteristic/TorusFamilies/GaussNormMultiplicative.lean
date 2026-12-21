module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
public import Mathlib.Data.Finsupp.MonomialOrder

@[expose] public section

section NonarchimedeanSeminormSums

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {ν : K → ℝ}

lemma apply_neg_one (h : IsNonarchimedeanMulSeminorm R ν) : ν (-1) = 1 := by
  have hm := h.mul (-1) (R.neg_mem R.one_mem) (-1) (R.neg_mem R.one_mem)
  rw [neg_one_mul, neg_neg, h.one] at hm
  have h0 := h.nonneg (-1)
  have h2 : (ν (-1) - 1) * (ν (-1) + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

lemma apply_neg (h : IsNonarchimedeanMulSeminorm R ν) {x : K} (hx : x ∈ R) : ν (-x) = ν x := by
  have hm := h.mul (-1) (R.neg_mem R.one_mem) x hx
  rw [neg_one_mul] at hm
  rw [hm, apply_neg_one h, one_mul]

lemma apply_pow (h : IsNonarchimedeanMulSeminorm R ν) {x : K} (hx : x ∈ R) (n : ℕ) : ν (x ^ n) = ν x ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul _ (R.pow_mem hx n) _ hx, ih, pow_succ]

lemma apply_add_eq_of_lt (h : IsNonarchimedeanMulSeminorm R ν) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (hlt : ν y < ν x) : ν (x + y) = ν x := by
  apply le_antisymm
  · exact (h.add x hx y hy).trans (max_le le_rfl hlt.le)
  · have h1 := h.add (x + y) (R.add_mem hx hy) (-y) (R.neg_mem hy)
    rw [add_neg_cancel_right, apply_neg h hy] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hlt)

lemma sum_mem_and_apply_sum_le (h : IsNonarchimedeanMulSeminorm R ν) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (hR : ∀ i ∈ s, f i ∈ R) (hb : ∀ i ∈ s, ν (f i) ≤ t) : (∑ i ∈ s, f i) ∈ R ∧ ν (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih (fun i hi => hR i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have ha' := hR a (Finset.mem_insert_self a s)
    exact ⟨R.add_mem ha' h1, (h.add _ ha' _ h1).trans (max_le (hb a (Finset.mem_insert_self a s)) h2)⟩

lemma apply_sum_lt (h : IsNonarchimedeanMulSeminorm R ν) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 < t)
    (hR : ∀ i ∈ s, f i ∈ R) (hb : ∀ i ∈ s, ν (f i) < t) : ν (∑ i ∈ s, f i) < t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h2 := ih (fun i hi => hR i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 := (sum_mem_and_apply_sum_le h s f ht.le (fun i hi => hR i (Finset.mem_insert_of_mem hi))
      (fun i hi => (hb i (Finset.mem_insert_of_mem hi)).le)).1
    have ha' := hR a (Finset.mem_insert_self a s)
    exact lt_of_le_of_lt (h.add _ ha' _ h1) (max_lt (hb a (Finset.mem_insert_self a s)) h2)

lemma mem_and_apply_le_of_mem_spanIn (h : IsNonarchimedeanMulSeminorm R ν) {S : Set K} {t : ℝ} (hS : S ⊆ R) (ht : 0 ≤ t) (hb : ∀ s ∈ S, ν s ≤ t) :
    ∀ f ∈ spanIn R S, f ∈ R ∧ ν f ≤ t := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hb x hx⟩
  | zero => exact ⟨R.zero_mem, by rw [h.zero]; exact ht⟩
  | add x y _ _ hx hy => exact ⟨R.add_mem hx.1 hy.1, (h.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [h.mul _ a.2 _ hx.1]
    calc ν a * ν x ≤ 1 * t := mul_le_mul (h.le_one _ a.2) hx.2 (h.nonneg _) zero_le_one
      _ = t := one_mul t

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms

end NonarchimedeanSeminormSums

section GaussNormBounds

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {ν : K → ℝ}

lemma mem_and_apply_le_pow_of_mem_span_pow (h : IsNonarchimedeanMulSeminorm R ν) {S : Set K} {t : ℝ} (hS : S ⊆ R) (ht : 0 ≤ t) (hb : ∀ s ∈ S, ν s ≤ t) :
    ∀ i : ℕ, ∀ c ∈ ((Submodule.span R S) ^ i : Submodule R K), c ∈ R ∧ ν c ≤ t ^ i := by
  intro i
  induction i with
  | zero =>
    intro c hc
    rw [pow_zero, Submodule.mem_one] at hc
    obtain ⟨y, rfl⟩ := hc
    exact ⟨y.2, by simpa using h.le_one _ y.2⟩
  | succ i ih =>
    intro c hc
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on (C := fun c => c ∈ R ∧ ν c ≤ t ^ (i+1)) hc ?_ ?_
    · intro m hm n hn
      obtain ⟨h1, h2⟩ := mem_and_apply_le_of_mem_spanIn h hS ht hb m hm
      obtain ⟨h3, h4⟩ := ih n hn
      refine ⟨R.mul_mem h1 h3, ?_⟩
      rw [h.mul _ h1 _ h3, pow_succ']
      exact mul_le_mul h2 h4 (h.nonneg _) ht
    · intro x y hx hy
      exact ⟨R.add_mem hx.1 hy.1, (h.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩

lemma apply_le_of_mem_integralClosureIdeal (h : IsNonarchimedeanMulSeminorm R ν) {S : Set K} {t : ℝ} (hS : S ⊆ R) (ht : 0 ≤ t) (hb : ∀ s ∈ S, ν s ≤ t) :
    ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S, f ∈ R → ν f ≤ t := by
  rintro f ⟨n, c, hn, hc, he⟩ hf
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ν f := lt_of_le_of_lt ht hlt
  have hfn : 0 < ν (f ^ n) := by rw [apply_pow h hf]; exact pow_pos hpos n
  have hterm : ∀ i ∈ Finset.range n, c (n - i) * f ^ i ∈ R ∧ ν (c (n - i) * f ^ i) < ν (f ^ n) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2⟩ := mem_and_apply_le_pow_of_mem_span_pow h hS ht hb (n - i) (c (n - i)) (hc (n - i))
    refine ⟨R.mul_mem h1 (R.pow_mem hf i), ?_⟩
    rw [h.mul _ h1 _ (R.pow_mem hf i), apply_pow h hf, apply_pow h hf]
    have hlt2 : t ^ (n - i) < ν f ^ (n - i) := pow_lt_pow_left₀ hlt ht (by omega)
    calc ν (c (n - i)) * ν f ^ i ≤ t ^ (n - i) * ν f ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hpos.le _)
      _ < ν f ^ (n - i) * ν f ^ i := mul_lt_mul_of_pos_right hlt2 (pow_pos hpos _)
      _ = ν f ^ n := by rw [← pow_add]; congr 1; omega
  have hs := apply_sum_lt h (Finset.range n) (fun i => c (n - i) * f ^ i) hfn (fun i hi => (hterm i hi).1)
    (fun i hi => (hterm i hi).2)
  have hsR := (sum_mem_and_apply_sum_le h (Finset.range n) (fun i => c (n - i) * f ^ i) hfn.le (fun i hi => (hterm i hi).1)
    (fun i hi => (hterm i hi).2.le)).1
  have := apply_add_eq_of_lt h (R.pow_mem hf n) hsR hs
  rw [he, h.zero] at this
  linarith

theorem apply_le_of_mem_spanIn_or_integralClosureIdeal {S : Set K} {t : ℝ} (h : IsNonarchimedeanMulSeminorm R ν) (hS : S ⊆ R) (ht : 0 ≤ t)
    (hb : ∀ s ∈ S, ν s ≤ t) : (∀ f ∈ spanIn R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S, f ∈ R → ν f ≤ t :=
  ⟨fun f hf => (mem_and_apply_le_of_mem_spanIn h hS ht hb f hf).2, apply_le_of_mem_integralClosureIdeal h hS ht hb⟩

end

section
variable {σ : Type} {ν : K → ℝ}

lemma bddAbove_range_coeff {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) ≤ t) :
    BddAbove (Set.range fun d => ν (coeff d F)) :=
  ⟨t, by rintro _ ⟨d, rfl⟩; exact hb d⟩

lemma coeff_le_gaussNorm_of_forall_coeff_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) ≤ t) (d : σ →₀ ℕ) :
    ν (coeff d F) ≤ gaussNorm ν F := le_ciSup (bddAbove_range_coeff hb) d

lemma gaussNorm_le_of_forall_coeff_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) ≤ t) : gaussNorm ν F ≤ t := ciSup_le hb

theorem coeff_le_gaussNorm_and_le_one {R : Subalgebra k K} {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F := by
  have hb : ∀ d, ν (coeff d F) ≤ 1 := fun d => h.le_one _ (hF d)
  exact ⟨coeff_le_gaussNorm_of_forall_coeff_le hb, gaussNorm_le_of_forall_coeff_le hb, (h.nonneg _).trans (coeff_le_gaussNorm_of_forall_coeff_le hb 0)⟩

theorem gaussNorm_eq_of_isUnitMultiple {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : IsNonarchimedeanMulSeminorm R ν) (hm : m ∈ R)
    (hs : IsUnitMultiple R τ m) : gaussNorm ν (τ m) = ν m := by
  obtain ⟨u, hu, hu0, hτ⟩ := hs
  have hc : ∀ d, ν (coeff d (τ m)) = ν m * ν (coeff d u) := by
    intro d; rw [hτ, coeff_C_mul, h.mul _ hm _ (hu d)]
  have hb : ∀ d, ν (coeff d (τ m)) ≤ ν m := by
    intro d; rw [hc]; exact mul_le_of_le_one_right (h.nonneg _) (h.le_one _ (hu d))
  apply le_antisymm (gaussNorm_le_of_forall_coeff_le hb)
  have := coeff_le_gaussNorm_of_forall_coeff_le hb 0
  rwa [hc, coeff_zero_eq_constantCoeff_apply, hu0, h.one, mul_one] at this

theorem gaussNorm_le_iff_coeffSpan_le {R : Subalgebra k K} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ} (h : IsNonarchimedeanMulSeminorm R ν)
    (hk : Preserves τ R) (hI : I ⊆ R) (ht : 0 ≤ t) :
    ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t) := by
  have hc : coeffSet τ I ⊆ R := by
    rintro g ⟨f, hf, d, rfl⟩; exact hk f (hI hf) d
  constructor
  · intro hI' g hg
    refine (mem_and_apply_le_of_mem_spanIn h hc ht ?_ g hg).2
    rintro s ⟨f, hf, d, rfl⟩
    exact (coeff_le_gaussNorm_of_forall_coeff_le (fun d => h.le_one _ (hk f (hI hf) d)) d).trans (hI' f hf)
  · intro hD f hf
    exact gaussNorm_le_of_forall_coeff_le (fun d => hD _ (Submodule.subset_span ⟨f, hf, d, rfl⟩))

theorem gaussNorm_compExpansion {σ' : Type} {R : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K)
    (h : IsNonarchimedeanMulSeminorm R ν) (h1 : Preserves τ₁ R) (h2 : Preserves τ₂ R) (f : K) (hf : f ∈ R) :
    gaussNorm ν (compExpansion τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f) := by
  have hB : ∀ a b, ν (coeff a (τ₁ (coeff b (τ₂ f)))) ≤ 1 := fun a b => h.le_one _ (h1 _ (h2 f hf b) a)
  have hcoef : ∀ d, coeff d (compExpansion τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) := fun d => rfl
  have hL : ∀ d, ν (coeff d (compExpansion τ₁ τ₂ f)) ≤ 1 := fun d => by rw [hcoef]; exact hB _ _
  have hR : ∀ b, (fun g => gaussNorm ν (τ₁ g)) (coeff b (τ₂ f)) ≤ 1 := fun b => gaussNorm_le_of_forall_coeff_le (hB · b)
  apply le_antisymm
  · apply gaussNorm_le_of_forall_coeff_le
    intro d
    rw [hcoef]
    exact (coeff_le_gaussNorm_of_forall_coeff_le (hB · _) _).trans (coeff_le_gaussNorm_of_forall_coeff_le (ν := fun g => gaussNorm ν (τ₁ g)) hR _)
  · apply gaussNorm_le_of_forall_coeff_le
    intro b
    apply gaussNorm_le_of_forall_coeff_le
    intro a
    have := coeff_le_gaussNorm_of_forall_coeff_le hL (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
    rwa [hcoef, Equiv.apply_symm_apply] at this

end

theorem isNonarchimedeanMulSeminorm_toFun {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) : IsNonarchimedeanMulSeminorm R w.v where
  nonneg := w.nonneg
  zero := (w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl)
  one := w.one
  mul := fun x hx y hy => w.mul x (hw.1 hx) y (hw.1 hy)
  add := fun x hx y hy => w.add x (hw.1 hx) y (hw.1 hy)
  le_one := fun x hx => (hw.2 x hx).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms

end GaussNormBounds

section GaussNormAttained

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}

lemma exists_max_coeff {F : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    ∃ d₀, ∀ d, ν (coeff d F) ≤ ν (coeff d₀ F) := by
  classical
  let c : (σ →₀ ℕ) → R := fun d => ⟨coeff d F, hF d⟩
  have hfg : (Ideal.span (Set.range c)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have key : ∀ t : ℝ, 0 ≤ t → (∀ x ∈ s, ν (x : K) ≤ t) → ∀ d, ν (coeff d F) ≤ t := by
    intro t ht hx d
    have hd : c d ∈ Submodule.span R (s : Set R) := by
      rw [← hspan]; exact Submodule.subset_span ⟨d, rfl⟩
    change ν ((c d : R) : K) ≤ t
    suffices H : ∀ y ∈ Submodule.span R (s : Set R), ν ((y : R) : K) ≤ t from H _ hd
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx' => exact hx x hx'
    | zero => simp [h.zero, ht]
    | add x y _ _ hx1 hy1 =>
      rw [Subalgebra.coe_add]; exact (h.add _ x.2 _ y.2).trans (max_le hx1 hy1)
    | smul a x _ hx1 =>
      rw [smul_eq_mul, Subalgebra.coe_mul, h.mul _ a.2 _ x.2]
      calc ν a * ν x ≤ 1 * t := mul_le_mul (h.le_one _ a.2) hx1 (h.nonneg _) zero_le_one
        _ = t := one_mul t
  rcases s.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, fun d => ?_⟩
    exact (key 0 le_rfl (by simp [hE]) d).trans (h.nonneg _)
  · obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image (fun x : R => ν (x : K)) hne
    obtain ⟨d₀, hd₀⟩ := hs hx₀
    refine ⟨d₀, key _ (h.nonneg _) ?_⟩
    intro x hx
    have := hmax x hx
    rw [← hd₀] at this
    exact this

theorem exists_gaussNorm_eq_coeff {F : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    ∃ d, gaussNorm ν F = ν (coeff d F) := by
  obtain ⟨d₀, hd₀⟩ := exists_max_coeff hN h hF
  exact ⟨d₀, le_antisymm (gaussNorm_le_of_forall_coeff_le hd₀) (coeff_le_gaussNorm_of_forall_coeff_le hd₀ d₀)⟩

lemma exists_minimal_coeff_eq_gaussNorm (m : MonomialOrder σ) {F : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) : ∃ d₀, ν (coeff d₀ F) = gaussNorm ν F ∧ ∀ d, m.toSyn d < m.toSyn d₀ → ν (coeff d F) < gaussNorm ν F := by
  obtain ⟨d, hd⟩ := exists_gaussNorm_eq_coeff hN h hF
  have hwf : WellFounded (InvImage (· < ·) m.toSyn) := InvImage.wf _ wellFounded_lt
  obtain ⟨d₀, hd₀, hmin⟩ := hwf.has_min {d | ν (coeff d F) = gaussNorm ν F} ⟨d, hd.symm⟩
  refine ⟨d₀, hd₀, fun d' hd' => lt_of_le_of_ne ((coeff_le_gaussNorm_and_le_one h hF).1 d') ?_⟩
  intro heq
  exact hmin d' heq hd'

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms

end GaussNormAttained

section GaussNormMultiplicative

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}

lemma coeff_mul_mem_and_le_gaussNorm_mul {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) (d : σ →₀ ℕ) :
    coeff d (F * G) ∈ R ∧ ν (coeff d (F * G)) ≤ gaussNorm ν F * gaussNorm ν G := by
  classical
  rw [coeff_mul]
  have hF' := coeff_le_gaussNorm_and_le_one h hF
  have hG' := coeff_le_gaussNorm_and_le_one h hG
  refine sum_mem_and_apply_sum_le h _ _ (mul_nonneg hF'.2.2 hG'.2.2) (fun p _ => R.mul_mem (hF p.1) (hG p.2)) ?_
  intro p _
  rw [h.mul _ (hF p.1) _ (hG p.2)]
  exact mul_le_mul (hF'.1 _) (hG'.1 _) (h.nonneg _) hF'.2.2

lemma hasCoeffsIn_mul {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    HasCoeffsIn R (F * G) := fun d => (coeff_mul_mem_and_le_gaussNorm_mul h hF hG d).1

lemma gaussNorm_mul (m : MonomialOrder σ) {F G : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) : gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G := by
  classical
  have hF' := coeff_le_gaussNorm_and_le_one h hF
  have hG' := coeff_le_gaussNorm_and_le_one h hG
  have hup := coeff_mul_mem_and_le_gaussNorm_mul h hF hG
  apply le_antisymm (gaussNorm_le_of_forall_coeff_le fun d => (hup d).2)
  rcases hF'.2.2.eq_or_lt with h0 | hFpos
  · rw [← h0, zero_mul]
    exact (coeff_le_gaussNorm_and_le_one h (hasCoeffsIn_mul h hF hG)).2.2
  rcases hG'.2.2.eq_or_lt with h0 | hGpos
  · rw [← h0, mul_zero]
    exact (coeff_le_gaussNorm_and_le_one h (hasCoeffsIn_mul h hF hG)).2.2
  obtain ⟨d₀, hd₀, hd₀min⟩ := exists_minimal_coeff_eq_gaussNorm m hN h hF
  obtain ⟨e₀, he₀, he₀min⟩ := exists_minimal_coeff_eq_gaussNorm m hN h hG
  have hpos : 0 < gaussNorm ν F * gaussNorm ν G := mul_pos hFpos hGpos
  let f : (σ →₀ ℕ) × (σ →₀ ℕ) → K := fun p => coeff p.1 F * coeff p.2 G
  have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hrest : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀),
      f p ∈ R ∧ ν (f p) < gaussNorm ν F * gaussNorm ν G := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine ⟨R.mul_mem (hF p.1) (hG p.2), ?_⟩
    simp only [f]
    rw [h.mul _ (hF p.1) _ (hG p.2)]
    have hsyn : m.toSyn p.1 + m.toSyn p.2 = m.toSyn d₀ + m.toSyn e₀ := by
      rw [← map_add, ← map_add, hsum]
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn d₀) with hlt | heq | hgt
    · have h1 := hd₀min _ hlt
      calc ν (coeff p.1 F) * ν (coeff p.2 G) ≤ ν (coeff p.1 F) * gaussNorm ν G :=
            mul_le_mul_of_nonneg_left (hG'.1 _) (h.nonneg _)
        _ < gaussNorm ν F * gaussNorm ν G := mul_lt_mul_of_pos_right h1 hGpos
    · exfalso
      have h1 : p.1 = d₀ := m.toSyn.injective heq
      have h2 : m.toSyn p.2 = m.toSyn e₀ := by
        rw [heq] at hsyn
        exact add_left_cancel hsyn
      exact hne (Prod.ext h1 (m.toSyn.injective h2))
    · have hlt2 : m.toSyn p.2 < m.toSyn e₀ := by
        by_contra hc
        rw [not_lt] at hc
        have := add_lt_add_of_lt_of_le hgt hc
        rw [hsyn] at this
        exact lt_irrefl _ this
      have h1 := he₀min _ hlt2
      calc ν (coeff p.1 F) * ν (coeff p.2 G) ≤ gaussNorm ν F * ν (coeff p.2 G) :=
            mul_le_mul_of_nonneg_right (hF'.1 _) (h.nonneg _)
        _ < gaussNorm ν F * gaussNorm ν G := mul_lt_mul_of_pos_left h1 hFpos
  have hCoeffNormEqProd : ν (f (d₀, e₀)) = gaussNorm ν F * gaussNorm ν G := by
    simp only [f]
    rw [h.mul _ (hF d₀) _ (hG e₀), hd₀, he₀]
  have hsR := (sum_mem_and_apply_sum_le h _ f hpos.le (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2.le)).1
  have hslt := apply_sum_lt h _ f hpos (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2)
  have hc : coeff (d₀ + e₀) (F * G) = f (d₀, e₀) +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), f p := by
    rw [coeff_mul, Finset.add_sum_erase _ _ hmem]
  have := coeff_le_gaussNorm_of_forall_coeff_le (fun d => (hup d).2) (d₀ + e₀)
  rw [hc, apply_add_eq_of_lt h (R.mul_mem (hF d₀) (hG e₀)) hsR (hCoeffNormEqProd ▸ hslt), hCoeffNormEqProd] at this
  exact this

theorem gaussNorm_mul_and_gaussNorm_add_le [Finite σ] {F G : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G) := by
  refine ⟨?_, ?_⟩
  · let _ : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
    have : WellFoundedGT σ := Finite.to_wellFoundedGT
    exact gaussNorm_mul MonomialOrder.lex hN h hF hG
  · apply gaussNorm_le_of_forall_coeff_le
    intro d
    rw [map_add]
    exact (h.add _ (hF d) _ (hG d)).trans (max_le_max ((coeff_le_gaussNorm_and_le_one h hF).1 d) ((coeff_le_gaussNorm_and_le_one h hG).1 d))

theorem isNonarchimedeanMulSeminorm_gaussNorm_comp_of_preserves [Finite σ] (τ : PowerSeriesHom k K σ) (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν) (hk : Preserves τ R) :
    IsNonarchimedeanMulSeminorm R fun f => gaussNorm ν (τ f) where
  nonneg := fun x => Real.iSup_nonneg fun d => h.nonneg _
  zero := by
    simp only [map_zero]
    exact le_antisymm (gaussNorm_le_of_forall_coeff_le fun d => by simp [h.zero]) (by
      have := coeff_le_gaussNorm_of_forall_coeff_le (ν := ν) (F := (0 : MvPowerSeries σ K)) (t := 0) (fun d => by simp [h.zero]) 0
      simpa [h.zero] using this)
  one := by
    classical
    simp only [map_one]
    have hb : ∀ d, ν (coeff d (1 : MvPowerSeries σ K)) ≤ 1 := by
      intro d
      rw [coeff_one]
      split_ifs <;> simp [h.one, h.zero]
    refine le_antisymm (gaussNorm_le_of_forall_coeff_le hb) ?_
    have := coeff_le_gaussNorm_of_forall_coeff_le hb 0
    rwa [coeff_one, if_pos rfl, h.one] at this
  mul := fun x hx y hy => by
    simp only [map_mul]
    exact (gaussNorm_mul_and_gaussNorm_add_le hN h (hk x hx) (hk y hy)).1
  add := fun x hx y hy => by
    simp only [map_add]
    exact (gaussNorm_mul_and_gaussNorm_add_le hN h (hk x hx) (hk y hy)).2
  le_one := fun x hx => (coeff_le_gaussNorm_and_le_one h (hk x hx)).2.1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms

end GaussNormMultiplicative
