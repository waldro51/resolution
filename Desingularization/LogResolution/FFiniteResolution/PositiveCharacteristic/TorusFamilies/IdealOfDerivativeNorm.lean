module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

@[expose] public section

section LeadingMonomials

section LowDegreeSeriesCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {S T : Set K}
theorem subset_spanIn {x : K} (h : x ∈ S) : x ∈ spanIn R S := Submodule.subset_span h
theorem zero_mem_spanIn : (0 : K) ∈ spanIn R S := (Submodule.span R S).zero_mem
theorem add_mem_spanIn {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) : x + y ∈ spanIn R S :=
  (Submodule.span R S).add_mem hx hy
theorem sub_mem_spanIn {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) : x - y ∈ spanIn R S :=
  (Submodule.span R S).sub_mem hx hy
theorem mul_mem_spanIn_left {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) : r * x ∈ spanIn R S := by
  have h := (Submodule.span R S).smul_mem (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using h
theorem mul_mem_spanIn_right {r x : K} (hx : x ∈ spanIn R S) (hr : r ∈ R) : x * r ∈ spanIn R S := by
  rw [mul_comm]
  exact mul_mem_spanIn_left hr hx
theorem sum_mem_spanIn {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ spanIn R S) :
    ∑ i ∈ s, f i ∈ spanIn R S := (Submodule.span R S).sum_mem h
theorem spanIn_subset_of_subset_spanIn (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := fun _ hx =>
  (Submodule.span_le (p := Submodule.span R T)).mpr h hx
theorem spanIn_mono (h : S ⊆ T) : spanIn R S ⊆ spanIn R T := fun _ hx => Submodule.span_mono h hx
end

def lowDegreeSeriesCoeffs {σ : Type} (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {g | ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

theorem coeff_mul_mem_spanIn {σ : Type} {R : Subalgebra k K} {S : Set K} (F G : MvPowerSeries σ K) (d : σ →₀ ℕ)
    (hF : HasCoeffsIn (R : Set K) F) (hG : ∀ d' ≤ d, coeff d' G ∈ spanIn R S) : coeff d (F * G) ∈ spanIn R S := by
  classical
  rw [coeff_mul]
  refine sum_mem_spanIn _ _ (fun p hp => mul_mem_spanIn_left (hF _) (hG _ ?_))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  exact le_add_self

theorem coeff_mem_spanIn_of_mem_spanIn {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {f : K} (hf : f ∈ spanIn R T) :
    ∀ d, coeff d (τ f) ∈ spanIn R {g | ∃ t ∈ T, ∃ d' ≤ d, g = coeff d' (τ t)} := by
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d; exact subset_spanIn ⟨x, hx, d, le_rfl, rfl⟩
  | zero => intro d; simp only [map_zero]; exact zero_mem_spanIn
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact add_mem_spanIn (hx d) (hy d)
  | smul a x _ hx =>
    intro d
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    refine coeff_mul_mem_spanIn _ _ d (hR _ a.2) (fun d' hd' => ?_)
    exact spanIn_mono (by rintro g ⟨t, ht, d'', h1, h2⟩; exact ⟨t, ht, d'', h1.trans hd', h2⟩) (hx d')

theorem coeff_mem_spanIn_lowDegreeSeriesCoeffs {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {f : K} (hf : f ∈ spanIn R T) {n : ℕ}
    {d : σ →₀ ℕ} (hd : Finsupp.degree d ≤ n) : coeff d (τ f) ∈ spanIn R (lowDegreeSeriesCoeffs τ T n) :=
  spanIn_mono (by
    rintro g ⟨t, ht, d', h1, h2⟩
    exact ⟨t, ht, d', (Finsupp.degree_mono h1).trans hd, h2⟩) (coeff_mem_spanIn_of_mem_spanIn τ hR hf d)

theorem lowDegreeSeriesCoeffs_spanIn_subset {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {n : ℕ} :
    lowDegreeSeriesCoeffs τ (spanIn R T) n ⊆ spanIn R (lowDegreeSeriesCoeffs τ T n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩
  exact coeff_mem_spanIn_lowDegreeSeriesCoeffs τ hR hf hd

theorem degree_lt_of_le_of_ne {σ : Type} {a b : σ →₀ ℕ} (h : a ≤ b) (hne : a ≠ b) :
    Finsupp.degree a < Finsupp.degree b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [map_add]
  have hc : c ≠ 0 := by rintro rfl; simp at hne
  have : Finsupp.degree c ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  omega

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem (fun p _ => R.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_one {σ : Type} {R : Subalgebra k K} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  exacts [R.one_mem, R.zero_mem]

theorem hasCoeffsIn_pow {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (m : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ m ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end LowDegreeSeriesCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ σ' : Type}

noncomputable def fstExponent (e : (σ ⊕ σ') →₀ ℕ) : σ →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).1
noncomputable def sndExponent (e : (σ ⊕ σ') →₀ ℕ) : σ' →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).2

@[simp] theorem fstExponent_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ) : fstExponent e i = e (Sum.inl i) := rfl
@[simp] theorem sndExponent_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ') : sndExponent e i = e (Sum.inr i) := rfl
theorem fstExponent_add (e e' : (σ ⊕ σ') →₀ ℕ) : fstExponent (e + e') = fstExponent e + fstExponent e' := by ext; simp
theorem sndExponent_add (e e' : (σ ⊕ σ') →₀ ℕ) : sndExponent (e + e') = sndExponent e + sndExponent e' := by ext; simp
@[simp] theorem fstExponent_zero : fstExponent (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
@[simp] theorem sndExponent_zero : sndExponent (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
theorem eq_of_fstExponent_eq_of_sndExponent_eq {e e' : (σ ⊕ σ') →₀ ℕ} (h1 : fstExponent e = fstExponent e') (h2 : sndExponent e = sndExponent e') : e = e' :=
  Finsupp.sumFinsuppEquivProdFinsupp.injective (Prod.ext h1 h2)
theorem fstExponent_single_inl (i : σ) (m : ℕ) : fstExponent (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [fstExponent_apply, Finsupp.single_apply, Finsupp.single_apply]; simp
theorem sndExponent_single_inl (i : σ) (m : ℕ) : sndExponent (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem fstExponent_single_inr (i : σ') (m : ℕ) : fstExponent (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem sndExponent_single_inr (i : σ') (m : ℕ) : sndExponent (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [sndExponent_apply, Finsupp.single_apply, Finsupp.single_apply]; simp

open Classical in
def HasLeadingMonomial (H : MvPowerSeries (σ ⊕ σ') K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Prop :=
  (∀ e, coeff e H ≠ 0 → a ≤ fstExponent e ∧ Finsupp.degree b ≤ Finsupp.degree (sndExponent e)) ∧
  (∀ e, fstExponent e = a → coeff e H = if sndExponent e = b then 1 else 0)

theorem triangular_one : HasLeadingMonomial (1 : MvPowerSeries (σ ⊕ σ') K) 0 0 := by
  classical
  constructor
  · intro e _; exact ⟨zero_le, by simp⟩
  · intro e he
    rw [coeff_one]
    by_cases h : sndExponent e = 0
    · have : e = 0 := eq_of_fstExponent_eq_of_sndExponent_eq (by simp [he]) (by simp [h])
      simp [this]
    · have : e ≠ 0 := by rintro rfl; simp at h
      simp [this, h]

theorem HasLeadingMonomial.mul {H₁ H₂ : MvPowerSeries (σ ⊕ σ') K} {a₁ a₂ : σ →₀ ℕ} {b₁ b₂ : σ' →₀ ℕ}
    (h₁ : HasLeadingMonomial H₁ a₁ b₁) (h₂ : HasLeadingMonomial H₂ a₂ b₂) : HasLeadingMonomial (H₁ * H₂) (a₁ + a₂) (b₁ + b₂) := by
  classical
  constructor
  · intro e he
    rw [coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have q₁ := h₁.1 p.1 (left_ne_zero_of_mul hne)
    have q₂ := h₂.1 p.2 (right_ne_zero_of_mul hne)
    rw [← hpe, fstExponent_add, sndExponent_add, map_add, map_add]
    exact ⟨add_le_add q₁.1 q₂.1, add_le_add q₁.2 q₂.2⟩
  · intro e he
    let e₁ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₁, b₁)
    let e₂ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₂, b₂)
    have ha₁ : fstExponent e₁ = a₁ := by simp [fstExponent, e₁]
    have hb₁ : sndExponent e₁ = b₁ := by simp [sndExponent, e₁]
    have ha₂ : fstExponent e₂ = a₂ := by simp [fstExponent, e₂]
    have hb₂ : sndExponent e₂ = b₂ := by simp [sndExponent, e₂]
    have iff₁ : ∀ x, x = e₁ ↔ fstExponent x = a₁ ∧ sndExponent x = b₁ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₁, hb₁⟩, fun h => eq_of_fstExponent_eq_of_sndExponent_eq (h.1.trans ha₁.symm) (h.2.trans hb₁.symm)⟩
    have iff₂ : ∀ x, x = e₂ ↔ fstExponent x = a₂ ∧ sndExponent x = b₂ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₂, hb₂⟩, fun h => eq_of_fstExponent_eq_of_sndExponent_eq (h.1.trans ha₂.symm) (h.2.trans hb₂.symm)⟩
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeff p.1 H₁ * coeff p.2 H₂ =
        coeff p.1 (monomial e₁ (1 : K)) * coeff p.2 (monomial e₂ (1 : K)) := by
      intro p hp
      have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsum : fstExponent p.1 + fstExponent p.2 = a₁ + a₂ := by rw [← fstExponent_add, hpe, he]
      rw [coeff_monomial, coeff_monomial]
      by_cases h : fstExponent p.1 = a₁
      · have h' : fstExponent p.2 = a₂ := by rw [h] at hsum; exact add_left_cancel hsum
        rw [h₁.2 _ h, h₂.2 _ h']
        simp only [iff₁, iff₂, h, h', true_and]
      · have hn₁ : p.1 ≠ e₁ := fun h0 => h ((iff₁ _).mp h0).1
        by_cases hle : a₁ ≤ fstExponent p.1
        · have hn : ¬ a₂ ≤ fstExponent p.2 := by
            intro h2
            apply h
            apply le_antisymm _ hle
            have : fstExponent p.1 + a₂ ≤ a₁ + a₂ := by rw [← hsum]; exact add_le_add le_rfl h2
            exact le_of_add_le_add_right this
          have hz : coeff p.2 H₂ = 0 := by
            by_contra hz; exact hn (h₂.1 _ hz).1
          have hn₂ : p.2 ≠ e₂ := fun h0 => hn (((iff₂ _).mp h0).1 ▸ le_rfl)
          simp [hz, hn₂]
        · have hz : coeff p.1 H₁ = 0 := by
            by_contra hz; exact hle (h₁.1 _ hz).1
          simp [hz, hn₁]
    rw [coeff_mul, Finset.sum_congr rfl key, ← coeff_mul, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hb : sndExponent e = b₁ + b₂
    · have : e = e₁ + e₂ := eq_of_fstExponent_eq_of_sndExponent_eq (by rw [fstExponent_add, ha₁, ha₂, he]) (by rw [sndExponent_add, hb₁, hb₂, hb])
      simp [this, sndExponent_add, hb₁, hb₂]
    · have : e ≠ e₁ + e₂ := by
        rintro rfl; apply hb; rw [sndExponent_add, hb₁, hb₂]
      simp [this, hb]

theorem HasLeadingMonomial.pow {H : MvPowerSeries (σ ⊕ σ') K} {a : σ →₀ ℕ} {b : σ' →₀ ℕ} (h : HasLeadingMonomial H a b) (m : ℕ) :
    HasLeadingMonomial (H ^ m) (m • a) (m • b) := by
  induction m with
  | zero => simpa using (triangular_one (K := K))
  | succ m ih => rw [pow_succ, succ_nsmul, succ_nsmul]; exact ih.mul h
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end LeadingMonomials

section TriangularSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ σ' : Type}

theorem triangular_X_inl (i : σ) : HasLeadingMonomial (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K) (Finsupp.single i 1) 0 := by
  classical
  constructor
  · intro e he
    rw [coeff_X] at he
    split_ifs at he with h
    · subst h; rw [fstExponent_single_inl, sndExponent_single_inl]; exact ⟨le_rfl, by simp⟩
    · exact absurd rfl he
  · intro e he
    rw [coeff_X]
    by_cases h : sndExponent e = 0
    · have : e = Finsupp.single (Sum.inl i) 1 := eq_of_fstExponent_eq_of_sndExponent_eq (by rw [he, fstExponent_single_inl]) (by rw [h, sndExponent_single_inl])
      rw [if_pos this, if_pos h]
    · have : e ≠ Finsupp.single (Sum.inl i) 1 := by rintro rfl; exact h (sndExponent_single_inl _ _)
      rw [if_neg this, if_neg h]

theorem triangular_of_coeff_eq_X_inr (g : MvPowerSeries (σ ⊕ σ') K) (j : σ')
    (h1 : ∀ d, fstExponent d = 0 → coeff d g = coeff d (X (Sum.inr j)))
    (h2 : ∀ d, sndExponent d = 0 → coeff d g = 0) : HasLeadingMonomial g 0 (Finsupp.single j 1) := by
  classical
  constructor
  · intro e he
    refine ⟨zero_le, ?_⟩
    rw [Finsupp.degree_single]
    have : sndExponent e ≠ 0 := fun h => he (h2 e h)
    have : Finsupp.degree (sndExponent e) ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    omega
  · intro e he
    rw [h1 e he, coeff_X]
    by_cases h : sndExponent e = Finsupp.single j 1
    · rw [if_pos h, if_pos (eq_of_fstExponent_eq_of_sndExponent_eq (by rw [he, fstExponent_single_inr]) (by rw [h, sndExponent_single_inr]))]
    · rw [if_neg h, if_neg]; rintro rfl; exact h (sndExponent_single_inr _ _)

theorem hasLeadingMonomial_prod_pow (g : σ' → MvPowerSeries (σ ⊕ σ') K)
    (h1 : ∀ j d, fstExponent d = 0 → coeff d (g j) = coeff d (X (Sum.inr j)))
    (h2 : ∀ j d, sndExponent d = 0 → coeff d (g j) = 0) (d : (σ ⊕ σ') →₀ ℕ) :
    HasLeadingMonomial (d.prod fun s m => (Sum.elim (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K)) g s) ^ m)
      (fstExponent d) (sndExponent d) := by
  classical
  refine Finsupp.induction d ?_ ?_
  · rw [Finsupp.prod_zero_index, fstExponent_zero, sndExponent_zero]; exact triangular_one
  · intro s m d' _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s m => (Sum.elim (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K)) g s) ^ m) (pow_zero _), fstExponent_add, sndExponent_add]
    refine HasLeadingMonomial.mul ?_ ih
    cases s with
    | inl i =>
      have := (triangular_X_inl (K := K) (σ' := σ') i).pow m
      rw [fstExponent_single_inl, sndExponent_single_inl]; simpa [Finsupp.smul_single] using this
    | inr j =>
      have := (triangular_of_coeff_eq_X_inr (g j) j (h1 j) (h2 j)).pow m
      rw [fstExponent_single_inr, sndExponent_single_inr]; simpa [Finsupp.smul_single] using this

theorem coeff_mem_spanIn_of_coeff_subst_mem_spanIn [Finite σ] [Finite σ'] {R : Subalgebra k K} {S : Set K}
    (g : σ' → MvPowerSeries (σ ⊕ σ') K) (hgR : ∀ j, HasCoeffsIn (R : Set K) (g j))
    (h1 : ∀ j d, fstExponent d = 0 → coeff d (g j) = coeff d (X (Sum.inr j)))
    (h2 : ∀ j d, sndExponent d = 0 → coeff d (g j) = 0) (F : MvPowerSeries (σ ⊕ σ') K) (n : ℕ)
    (h : ∀ d, Finsupp.degree (sndExponent d) ≤ n →
      coeff d (subst (Sum.elim (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K)) g) F) ∈ spanIn R S) :
    ∀ d, Finsupp.degree (sndExponent d) ≤ n → coeff d F ∈ spanIn R S := by
  classical
  set c : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun i => X (Sum.inl i)) g with hc
  have hc0 : ∀ s, constantCoeff (c s) = 0 := by
    rintro (i | j)
    · simp [c]
    · simp only [c, Sum.elim_inr]; rw [← coeff_zero_eq_constantCoeff_apply]; exact h2 j 0 (by simp)
  have hS : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hcR : ∀ d : (σ ⊕ σ') →₀ ℕ, HasCoeffsIn (R : Set K) (d.prod fun s m => c s ^ m) := by
    intro d
    apply Finset.prod_induction _ (fun H => HasCoeffsIn (R : Set K) H) (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one
    intro s _
    apply hasCoeffsIn_pow
    rcases s with i | j
    · intro e; simp only [c, Sum.elim_inl]; rw [coeff_X]; split_ifs; exacts [R.one_mem, R.zero_mem]
    · exact hgR j
  suffices H : ∀ N e, Finsupp.degree (fstExponent e) = N → Finsupp.degree (sndExponent e) ≤ n → coeff e F ∈ spanIn R S from
    fun e he => H _ e rfl he
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro e hN hn
  have h0 := h e hn
  rw [coeff_subst hS] at h0
  have hfin : (Function.support fun d => coeff d F • coeff e (d.prod fun s m => c s ^ m)).Finite :=
    coeff_subst_finite hS F e
  rw [finsum_eq_sum_of_support_subset _ (s := insert e hfin.toFinset) (fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hx))),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)] at h0
  have he1 : coeff e (e.prod fun s m => c s ^ m) = 1 := by
    rw [(hasLeadingMonomial_prod_pow g h1 h2 e).2 e rfl, if_pos rfl]
  rw [he1, smul_eq_mul, mul_one] at h0
  have hrest : ∑ d ∈ (insert e hfin.toFinset).erase e,
      coeff d F • coeff e (d.prod fun s m => c s ^ m) ∈ spanIn R S := by
    refine sum_mem_spanIn _ _ (fun d hd => ?_)
    have hde : d ≠ e := Finset.ne_of_mem_erase hd
    by_cases hr : coeff e (d.prod fun s m => c s ^ m) = 0
    · rw [hr, smul_zero]; exact zero_mem_spanIn
    · have t := hasLeadingMonomial_prod_pow g h1 h2 d
      obtain ⟨hle, hdeg⟩ := t.1 e hr
      have hne : fstExponent d ≠ fstExponent e := by
        intro hpa
        have := t.2 e hpa.symm
        rw [this] at hr
        split_ifs at hr with hb
        · exact hde (eq_of_fstExponent_eq_of_sndExponent_eq hpa hb.symm)
        · exact hr rfl
      rw [smul_eq_mul]
      exact mul_mem_spanIn_right (ih _ (by rw [← hN]; exact degree_lt_of_le_of_ne hle hne) d rfl (hdeg.trans hn)) (hcR d e)
  have := sub_mem_spanIn h0 hrest
  simpa using this
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end TriangularSubstitution

section TaylorCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def taylorCoeffs (π : IdealSheaf k K) (R : Subalgebra k K) (I : Set K) (n : ℕ) : Set K :=
  {g | HasTaylorFamily π R fun _ τ => ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

def taylorCoeffIdeal (π J : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := fun R => spanIn R (taylorCoeffs π R (J R) n)

theorem fst_sumFinsuppEquivProdFinsupp_sumComm {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1 = sndExponent d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem snd_sumFinsuppEquivProdFinsupp_sumComm {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 = fstExponent d := by
  ext i
  simp [Finsupp.equivMapDomain_apply]

theorem hasCoeffsIn_spanIn_of_seriesCommute {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K)
    (τ₀ : K → MvPowerSeries σ' K) (hc : SeriesCommute R τ₁ τ₀) {I S : Set K} (hI : ∀ f ∈ I, HasCoeffsIn I (τ₁ f)) {n : ℕ}
    (hS : lowDegreeSeriesCoeffs τ₀ I n ⊆ spanIn R S) {f : K} (hf : f ∈ I) {β : σ' →₀ ℕ} (hβ : Finsupp.degree β ≤ n) :
    HasCoeffsIn (spanIn R S) (τ₁ (coeff β (τ₀ f))) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  have key := coeff_mem_spanIn_of_coeff_subst_mem_spanIn (R := R) (S := S) g (fun j => (hg1 j).1) (fun j d hd => (hg1 j).2 d hd) hg2
    (compExpansion τ₁ τ₀ f) n (by
      intro d hd
      rw [← hg3 f]
      show compExpansion τ₀ τ₁ f _ ∈ _
      unfold compExpansion
      rw [fst_sumFinsuppEquivProdFinsupp_sumComm, snd_sumFinsuppEquivProdFinsupp_sumComm]
      exact hS ⟨_, hI f hf (fstExponent d), sndExponent d, hd, rfl⟩)
  intro α
  have h := key (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (by simpa [sndExponent] using hβ)
  have e : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (compExpansion τ₁ τ₀ f)
      = coeff α (τ₁ (coeff β (τ₀ f))) := by
    show compExpansion τ₁ τ₀ f _ = _
    unfold compExpansion
    rw [Equiv.apply_symm_apply]
  rw [← e]
  exact h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end TaylorCoefficients

section DerivativeIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTaylorTranslation (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', hm', ht', hk'⟩ := (hTP K π R hpt c).1 1
  have : τ = τ' := (hTP K π R hpt c).2 τ τ' hm hm' (fun i => (ht.1 i).trans (ht'.1 i).symm)
    (fun i => (ht.2.1 i).trans (ht'.2.1 i).symm) (fun i => (ht.2.2 i).trans (ht'.2.2 i).symm)
  subst this
  exact hk' R.one_mem

theorem lowDegreeSeriesCoeffs_subset_spanIn_of_subst (hB : BallTranslationProperties k) {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {I : Set K} {n : ℕ}
    (τ : K → MvPowerSeries σ' K) (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K)
    (hnc : HasZeroConstantCoeffIn (R : Set K) cc) (h : ∀ f ∈ I, τ f = subst cc (τ' f)) : lowDegreeSeriesCoeffs τ I n ⊆ spanIn R (lowDegreeSeriesCoeffs τ' I n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩
  rw [h f hf]
  exact spanIn_mono (by rintro g ⟨d', hd', rfl⟩; exact ⟨f, hf, d', hd'.trans hd, rfl⟩) (hB.deg cc (τ' f) hnc d)

theorem isChartTaylor_of_isLogTaylorTranslation {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTaylorTranslation c 1 τ) : LogCharts.IsTaylorMap (k := k) c.e c.y c.W 1 τ := ⟨hm, ht.1, ht.2.1, ht.2.2⟩

theorem lowDegreeSeriesCoeffs_subset_taylorCoeffs {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hm : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTaylorTranslation c 1 τ) {I : Set K} {n : ℕ} : lowDegreeSeriesCoeffs τ I n ⊆ taylorCoeffs π R I n := fun _ hx => ⟨c, τ, hm, ht, hx⟩

theorem taylorCoeffs_subset_spanIn_lowDegreeSeriesCoeffs (hTC : LogCharts.TaylorMapsDifferByReparam k) (hB : BallTranslationProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTaylorTranslation c 1 τ) {I : Set K} {n : ℕ} :
    taylorCoeffs π R I n ⊆ spanIn R (lowDegreeSeriesCoeffs τ I n) := by
  rintro g ⟨c', τ', hm', ht', f, hf, d, hd, rfl⟩
  obtain ⟨cc, hcc, hsub⟩ := hTC K π R hpt hπ c' c τ' τ (isChartTaylor_of_isLogTaylorTranslation c' τ' hm' ht') (isChartTaylor_of_isLogTaylorTranslation c τ hm ht)
  exact lowDegreeSeriesCoeffs_subset_spanIn_of_subst hB τ' τ cc hcc.1 (fun f _ => hsub f) ⟨f, hf, d, hd, rfl⟩

theorem derivativeIdeal_eq_spanIn_lowDegreeSeriesCoeffs (hTC : LogCharts.TaylorMapsDifferByReparam k) (hB : BallTranslationProperties k) {π J : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (hm : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTaylorTranslation c 1 τ) {n : ℕ} :
    taylorCoeffIdeal π J n R = spanIn R (lowDegreeSeriesCoeffs τ (J R) n) :=
  Set.Subset.antisymm (spanIn_subset_of_subset_spanIn (taylorCoeffs_subset_spanIn_lowDegreeSeriesCoeffs hTC hB hpt hπ c τ hm ht)) (spanIn_mono (lowDegreeSeriesCoeffs_subset_taylorCoeffs c τ hm ht))

theorem taylorCoeffs_subset_of_subset (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) {I : Set K}
    (hI : I ⊆ R) {n : ℕ} : taylorCoeffs π R I n ⊆ R := by
  rintro g ⟨c, τ, hm, ht, f, hf, d, hd, rfl⟩
  exact hasCoeffsIn_of_isLogTaylorTranslation hTP hpt c τ hm ht f (hI hf) d

theorem isPreserved_spanIn_taylorCoeffs (hST : TaylorSubstitutionOfLogSubmersive k) (hK : PreservationProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (hπ : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) {I : Set K} {n : ℕ} (p : LocalPresentation k K) (hpR : Preserves p.τ R)
    (hpI : Preserves p.τ I) (hrad : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (p.τ f)) :
    Preserves p.τ (spanIn R (taylorCoeffs π R I n)) := by
  intro f hf
  refine hK.kspan p.τ hpR ?_ f hf
  rintro g ⟨c, τ, hm, ht, f, hfI, d, hd, rfl⟩
  have hc := (hST π R c τ hpt hπ hne hm ht ⟨Fin p.N, inferInstance, fun f => p.τ f⟩ p.τ (fun _ => rfl)
    p.id0 hpR hrad).2.1
  exact hasCoeffsIn_spanIn_of_seriesCommute p.τ τ hc hpI (fun x hx => subset_spanIn (lowDegreeSeriesCoeffs_subset_taylorCoeffs c τ hm ht hx)) hfI hd
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end DerivativeIdeal

section DerivativeIdealCoherence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem isCoherentIdeal_derivativeIdeal (hB : BallTranslationProperties k) (hK : PreservationProperties k) (hBase : SubalgebraSpecProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k)
    (hGC : LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k)
    (hTC : LogCharts.TaylorMapsDifferByReparam k) (hI : IdealSheafProperties k)
    {π J : IdealSheaf k K} {W V : BirationalSpace k K} (n : ℕ) (hVW : IsOpenIn V W) (hπW : IsCoherentIdeal W π) (hJW : IsCoherentIdeal W J)
    (hV : ∀ R ∈ V, π R ⊆ R ∧ IsLogRegular π R) : IsCoherentIdeal V (taylorCoeffIdeal π J n) := by
  apply hI.loc
  intro R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  obtain ⟨S, hSf, hSA, -, hSgen⟩ := hπW A₀ hA₀ (hA₀V.trans hVW.1)
  obtain ⟨C⟩ := (hV R hR).2
  obtain ⟨s, hsA, hsU, a₀, hlog⟩ := hGC K π A₀ R hA₀ hRA₀ ⟨S, hSf, hSA, hSgen⟩ C
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hAc, hspec⟩ := hBase.away_chart hA₀ hsA hs0
  set A := localizationAway A₀ s
  have hAV : spec A ⊆ V := by rw [hspec]; exact fun x hx => hA₀V hx.1
  have hRA : R ∈ spec A := by rw [hspec]; exact ⟨hRA₀, hsU⟩
  obtain ⟨SJ, hSJf, hSJA, ⟨f₀, hf₀, hf₀0⟩, hSJgen⟩ := hJW A hAc (hAV.trans hVW.1)
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorMapExistsUnique K π A C.r C.c C.d C.e C.Q C.y C.W a₀ hlog).1 1
  have hτA' : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f) := hτA A.one_mem
  refine ⟨A, lowDegreeSeriesCoeffs τ SJ n, hAc, hRA, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, hf, d, hd, rfl⟩; exact hτA' f (hSJA hf) d
  · intro R' hR'
    have hpt' : IsPoint R' := ⟨A, hAc, hR'⟩
    obtain ⟨hπ', ⟨C''⟩⟩ := hV R' (hAV hR')
    obtain ⟨C', φ, -, -, -, -, hrep⟩ := hCG K π A C.r C.c C.d C.e C.Q C.y C.W a₀ hlog R' hR'
    obtain ⟨τ', hτ'm, hτ't, -⟩ := (hTP K π R' hpt' C').1 1
    obtain ⟨cc, hcc, hsub⟩ := hrep τ τ' hτ (isChartTaylor_of_isLogTaylorTranslation C' τ' hτ'm hτ't)
    obtain ⟨hccN, e, hdet⟩ := hcc
    obtain ⟨cc', hcc'N, hinv⟩ := hPowerSeriesHomExtensionLaws.inv (R := R') cc e.symm hccN hdet
    have hsub' : ∀ f, τ' f = subst cc' (τ f) := fun f => by rw [hsub f, hinv]
    have hlocA : IsLocalizationOf A R' := (hBase.spec_iff.mp hR').2
    have hτR' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ f) :=
      hK.kloc τ hτ.1 (fun f hf => hτA' f hf) hlocA
    have hJR' : J R' = spanIn R' SJ := hSJgen R' hR'
    rw [derivativeIdeal_eq_spanIn_lowDegreeSeriesCoeffs hTC hB hpt' hπ' C' τ' hτ'm hτ't]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro x hx
      have h1 := lowDegreeSeriesCoeffs_subset_spanIn_of_subst hB (R := R') τ' τ cc' hcc'N (fun f _ => hsub' f) hx
      refine spanIn_subset_of_subset_spanIn ?_ h1
      rw [hJR']
      exact lowDegreeSeriesCoeffs_spanIn_subset τ hτR'
    · apply spanIn_subset_of_subset_spanIn
      intro x hx
      have h1 := lowDegreeSeriesCoeffs_subset_spanIn_of_subst hB (R := R') τ τ' cc hccN (fun f _ => hsub f) hx
      refine spanIn_mono ?_ h1
      rintro _ ⟨f, hf, d, hd, rfl⟩
      exact ⟨f, by rw [hJR']; exact subset_spanIn hf, d, hd, rfl⟩
  · exact ⟨f₀, ⟨f₀, hf₀, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hτ.1]⟩, hf₀0⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end DerivativeIdealCoherence

section DerivativeIdealNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (h : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hx

theorem idealNorm_derivativeIdeal_eq_sSup (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hGa : GaussNormProperties k) {π J : IdealSheaf k K} {W V : BirationalSpace k K} {n : ℕ}
    (w : SeminormPoint k K) (R : Subalgebra k K) (hRV : R ∈ V) (hVW : V ⊆ W) (hcen : w.HasCenterOn R)
    (huniq : ∀ R' ∈ W, w.HasCenterOn R' → R' = R) (hpt : ∀ R' ∈ V, IsPoint R') (hJ : ∀ R' ∈ V, J R' ⊆ R') :
    idealNorm V (taylorCoeffIdeal π J n) w = sSup {t | ∃ R', (R' ∈ W ∧ w.HasCenterOn R') ∧ HasTaylorFamily π R' fun _ τ =>
      ∃ f ∈ J R', ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} := by
  set s1 := {t | ∃ R', (R' ∈ W ∧ w.HasCenterOn R') ∧ HasTaylorFamily π R' fun _ τ =>
      ∃ f ∈ J R', ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} with hs1
  have hgT : taylorCoeffs π R (J R) n ⊆ R := taylorCoeffs_subset_of_subset hTP (hpt R hRV) (hJ R hRV)
  have hDR : ∀ R' ∈ V, taylorCoeffIdeal π J n R' ⊆ R' :=
    fun R' h => spanIn_subset_of_subset (taylorCoeffs_subset_of_subset hTP (hpt R' h) (hJ R' h))
  have hb1 : BddAbove s1 := by
    refine ⟨1, ?_⟩
    rintro t ⟨R', ⟨hR'W, hc'⟩, c, τ, hm, ht, f, hf, d, hd, rfl⟩
    obtain rfl := huniq R' hR'W hc'
    exact (hcen.2 _ (hasCoeffsIn_of_isLogTaylorTranslation hTP (hpt _ hRV) c τ hm ht f (hJ _ hRV hf) d)).1
  have hb2 : BddAbove {t | ∃ R' ∈ V, w.HasCenterOn R' ∧ ∃ f ∈ taylorCoeffIdeal π J n R', t = w.v f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R', hR'V, hc', f, hf, rfl⟩
    exact (hc'.2 f (hDR R' hR'V hf)).1
  unfold idealNorm
  apply le_antisymm
  · refine Real.sSup_le (fun t ht => ?_) (Real.sSup_nonneg (fun t ht => ?_))
    · obtain ⟨R', hR'V, hc', f, hf, rfl⟩ := ht
      obtain rfl := huniq R' (hVW hR'V) hc'
      refine (hGa.span_le (hGa.isNonarchimedeanMulSeminorm_of_hasCenter hcen) hgT (Real.sSup_nonneg ?_) ?_).1 f hf
      · rintro t ⟨R'', -, c, τ, hm, ht, f, hf, d, hd, rfl⟩
        exact w.nonneg _
      · rintro g ⟨c, τ, hm, ht, f', hf', d, hd, rfl⟩
        exact le_csSup hb1 ⟨R', ⟨hVW hR'V, hc'⟩, c, τ, hm, ht, f', hf', d, hd, rfl⟩
    · obtain ⟨R', -, c, τ, hm, ht, f, hf, d, hd, rfl⟩ := ht
      exact w.nonneg _
  · refine Real.sSup_le (fun t ht => ?_) (Real.sSup_nonneg (fun t ht => ?_))
    · obtain ⟨R', ⟨hR'W, hc'⟩, c, τ, hm, ht, f, hf, d, hd, rfl⟩ := ht
      obtain rfl := huniq R' hR'W hc'
      exact le_csSup hb2 ⟨R', hRV, hcen, _, subset_spanIn ⟨c, τ, hm, ht, f, hf, d, hd, rfl⟩, rfl⟩
    · obtain ⟨R', -, -, f, -, rfl⟩ := ht
      exact w.nonneg _

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals

end DerivativeIdealNorm

section IdealOfDerivativeNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsIdealOfDerivativeNorm (hBase : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hPt : ValuativePointProperties k)
    (hK : PreservationProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hB : BallTranslationProperties k) (hST : TaylorSubstitutionOfLogSubmersive k) (hGC : LogCharts.LogChartOnBasicOpen k)
    (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hTC : LogCharts.TaylorMapsDifferByReparam k)
    (hChF : ChainProperties k) (hStab : StabilityProperties k) (hGa : GaussNormProperties k) (hGO : GlobalPresentations.GoodLocusIsOpen k) (hEU : StrictStableIdealExtends k) :
    ExistsIdealOfDerivativeNorm k := by
  intro A s J n hs hJ hSJ
  have hXvar : IsNormalSeparatedVariety A.F.X := A.F.var
  have hMX : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hMW : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hWvar, hWinv, hWmod, hWπ, -, -⟩ := hM.var hMW
  have open_self : ∀ {W : BirationalSpace k A.K}, IsNormalSeparatedVariety W → IsOpenIn W W :=
    fun hW => ⟨subset_rfl, fun R hR => hVar.pt hW hR⟩
  have hXX := open_self hXvar
  have hWW := open_self hWvar
  set W := normalizedBlowup A.F.X s with hWdef
  set Gs : BirationalSpace k A.K := {R ∈ W | IsLogRegular (pullback A.F.X A.F.π) R} with hGsdef
  obtain ⟨hGW, -, -⟩ := hGO A.K A.j A.F W hMW
  by_cases hne : Gs.Nonempty
  swap
  · refine ⟨s, 0, hs, fun w _ hGd => ?_⟩
    obtain ⟨R, ⟨hRW, -⟩, hgood⟩ := hGd
    exact absurd ⟨R, hRW, hgood⟩ hne
  have hGvar : IsNormalSeparatedVariety Gs := hVar.openVar A.K Gs W hWvar hGW hne
  have hGG : IsOpenIn Gs Gs := ⟨subset_rfl, hGW.2⟩
  have hWX := hWmod.1
  obtain ⟨hJW, hJcos, -⟩ := hI.pull_idl (W' := W) hXvar hWW hWX hJ.1.1
  have hπW : IsCoherentIdeal W (pullback A.F.X A.F.π) := hWπ.1
  have hpt : ∀ R ∈ W, IsPoint R := fun R hR => by
    obtain ⟨B, hB, hRB, -⟩ := hVar.pt hWvar hR; exact ⟨B, hB, hRB⟩
  have hπR : ∀ R ∈ W, pullback A.F.X A.F.π R ⊆ R ∧ ∃ f ∈ pullback A.F.X A.F.π R, f ≠ 0 := by
    intro R hR
    obtain ⟨h1, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hWW hπW hR
    exact ⟨h1, f, by rw [hT]; exact subset_spanIn hfT, hf0⟩
  have hJR : ∀ R ∈ W, pullback A.F.X J R ⊆ R := fun R hR => (hI.at_pt hWW hJW hR).1
  set D := taylorCoeffIdeal (pullback A.F.X A.F.π) (pullback A.F.X J) n with hD
  have hDidl : IsCoherentIdeal Gs D := isCoherentIdeal_derivativeIdeal hB hK hBase hPowerSeriesHomExtensionLaws hGC hLogChartTaylorMapExistsUnique hCG hTP hTC hI n hGW hπW hJW
    (fun R hR => ⟨(hπR R hR.1).1, hR.2⟩)
  have hInvs : IsStable A.c A.F.X s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqvW : IsEquivariant A.c W := (hChF.isEquivariant_and_blowup_of_isStable A.c hXvar A.F.inv hInvs).2
  have hSJW : IsStrictlyStable A.c W (pullback A.F.X J) :=
    (hStab.pullI A.c hXvar A.F.inv hWvar hWinv hWX hEqvW).2 hSJ
  have hkeep : ∀ R ∈ Gs, ∀ p, IsMember A.c R p → Preserves p.τ (D R) := by
    intro R hR p hp
    have hpR := hEqvW R hR.1 p hp
    have hrad := (hChF.mono_eqv A.c hMX hXX A.F.inv R (hpt R hR.1) (hWX R hR.1) p hp hpR).1
    exact isPreserved_spanIn_taylorCoeffs hST hK (hpt R hR.1) (hπR R hR.1).1 (hπR R hR.1).2 p hpR (hSJW.2 R hR.1 p hp) hrad
  have hSInv : IsStrictlyStable A.c Gs D := ⟨hDidl, hkeep⟩
  have hcos : IsCosupportedIn Gs D A.boundaryIdeal := by
    intro R hR f hf
    have hπeq : pullback A.F.X (pullback A.F.X A.F.π) R = pullback A.F.X A.F.π R :=
      hI.pull_pull hXvar hXvar (fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩)
        (hBase.pt (hpt R hR.1)).1 (hWX R hR.1)
    have h1 := hJcos _ hJ.1.2.2 R hR.1 (by rw [hπeq]; exact hf)
    obtain ⟨C⟩ := hR.2
    obtain ⟨τ, hm, ht, -⟩ := (hTP A.K (pullback A.F.X A.F.π) R (hpt R hR.1) C).1 1
    have hsub : pullback A.F.X J R ⊆ D R := fun g hg =>
      subset_spanIn ⟨C, τ, hm, ht, g, hg, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hm]⟩
    exact ⟨h1.1, h1.2.imp fun m hm' => spanIn_subset_of_subset_spanIn (fun x hx => subset_spanIn (hsub hx)) hm'⟩
  obtain ⟨I, d, hIst, -, hIeq⟩ := hEU A s Gs D hs hGW hne hSInv hcos
  refine ⟨I, d, hIst, fun w hw hGd => ?_⟩
  obtain ⟨R, ⟨hRW, hcen⟩, hgood⟩ := hGd
  have hRG : R ∈ Gs := ⟨hRW, hgood⟩
  have hce : ∃ R' ∈ Gs, w.HasCenterOn R' := ⟨R, hRG, hcen⟩
  obtain ⟨hsG, -, -⟩ := hI.pull_idl (W' := Gs) hXvar hGG (fun R hR => hWX R hR.1) hs.1.1
  have hpowG : IsCoherentIdeal Gs (powIdeal (pullback A.F.X s) d) := (hI.ops hsG hsG).2.2.1 d
  have e1 : A.idealNorm I w = idealNorm Gs (pullback A.F.X I) w :=
    (hPt.norm_pull hXvar hGvar (fun R hR => hWX R hR.1) hIst.1.1 hce).symm
  have e2 : idealNorm Gs (pullback A.F.X I) w = idealNorm Gs (mulIdeal (powIdeal (pullback A.F.X s) d) D) w := by
    unfold idealNorm; congr 1; ext t
    constructor
    · rintro ⟨R', hR', hc', f, hf, rfl⟩
      exact ⟨R', hR', hc', f, by rw [← hIeq R' hR']; exact hf, rfl⟩
    · rintro ⟨R', hR', hc', f, hf, rfl⟩
      exact ⟨R', hR', hc', f, by rw [hIeq R' hR']; exact hf, rfl⟩
  have e3 := (hPt.norm_ops hGvar hpowG hDidl hce).1
  have e4 := (hPt.norm_ops hGvar hsG hsG hce).2.2.1 d
  have e5 : idealNorm Gs (pullback A.F.X s) w = A.idealNorm s w :=
    hPt.norm_pull hXvar hGvar (fun R hR => hWX R hR.1) hs.1.1 hce
  have e6 : idealNorm Gs D w = maxDerivNorm A.F s J n w := by
    rw [hD, idealNorm_derivativeIdeal_eq_sSup hTP hGa w R hRG (fun x hx => hx.1) hcen
      (fun R' hR' hc' => hPt.cen_uniq hWvar hR' hRW hc' hcen) (fun R' hR' => hpt R' hR'.1)
      (fun R' hR' => hJR R' hR'.1)]
    rfl
  rw [e1, e2, e3, e4, e5, e6]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end IdealOfDerivativeNorm
