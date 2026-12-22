module

public import Desingularization.LogResolution.ThickLocalUniformization.BallLiftDefs
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.Filtration
public import Desingularization.LogResolution.ThickLocalUniformization.UnitBallSubring

@[expose] public section

section MonomialIdeal

section AdaptedCoordinateDefs

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

def xMonomial {S : Type u} [CommRing S] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S) (α : Fin r → ℕ) : S :=
  ∏ i, t (Sum.inl i) ^ α i

def IsUnitBallPointMovingY {S F : Type u} [CommRing S] [NormedField F] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S) (P σ : S →+* F) : Prop :=
  (∀ f, ‖σ f‖ ≤ 1) ∧ (∃ δ : ℝ, δ < 1 ∧ ∀ f, ‖σ f - P f‖ ≤ δ) ∧ (∀ i, σ (t (Sum.inl i)) = P (t (Sum.inl i))) ∧
    ∀ l, σ (t (Sum.inr (Sum.inr l))) = P (t (Sum.inr (Sum.inr l)))

structure AdaptedCoordinatePoint (p : ℕ) {S F : Type u} [CommRing S] [NormedField F] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S)
    (P : S →+* F) : Prop where
  pb : IsPBasis p t
  le : ∀ f, ‖P f‖ ≤ 1
  max : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range fun i : Fin r ⊕ Fin c => t (Sum.map id Sum.inl i))
  x_lt : ∀ i, ‖P (t (Sum.inl i))‖ < 1
  y_lt : ∀ j, ‖P (t (Sum.inr (Sum.inl j)))‖ < 1
  x_ne : ∀ i, P (t (Sum.inl i)) ≠ 0
  indep : Function.Injective fun α : Fin r → ℕ => ‖P (xMonomial t α)‖
  onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ b : F, ‖b‖ = ρ

def MemSpanMonomialsBoundedOnBall (p : ℕ) [Fact p.Prime] : Prop := ∀ (S F : Type u) [CommRing S] [CharP S p] [IsNoetherianRing S] [IsLocalRing S]
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S)
  (P : S →+* F), AdaptedCoordinatePoint p t P → ∀ g : S, ∃ E : Finset (Fin r → ℕ), (g ≠ 0 → E.Nonempty) ∧
    g ∈ Ideal.span (xMonomial t '' (E : Set (Fin r → ℕ))) ∧
    ∀ α ∈ E, ∀ θ : ℝ, θ < 1 → ∃ σ, IsUnitBallPointMovingY t P σ ∧ θ * ‖P (xMonomial t α)‖ ≤ ‖σ g‖

def MonomialNormsBoundedOnBall (p : ℕ) [Fact p.Prime] : Prop := ∀ (S F : Type u) [CommRing S] [CharP S p] [IsNoetherianRing S] [IsLocalRing S]
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p] {r c s : ℕ} (t : Fin r ⊕ Fin c ⊕ Fin s → S)
  (P : S →+* F), AdaptedCoordinatePoint p t P → ∀ g : S, ∃ E : Finset (Fin r → ℕ),
    g ∈ Ideal.span (xMonomial t '' (E : Set (Fin r → ℕ))) ∧
    (∀ C : ℝ, (∀ σ, IsUnitBallPointMovingY t P σ → ‖σ g‖ ≤ C) → ∀ α ∈ E, ‖P (xMonomial t α)‖ ≤ C) ∧
    (g ≠ 0 → (∀ σ, IsUnitBallPointMovingY t P σ → ‖σ g‖ ≤ ‖P g‖) →
      ∃ α ∈ E, ‖P g‖ = ‖P (xMonomial t α)‖ ∧ ∀ β ∈ E, ‖P (xMonomial t β)‖ ≤ ‖P (xMonomial t α)‖)

end Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall

end AdaptedCoordinateDefs

section MonomialIdeal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall

theorem exists_radius_injective_mul_pow {A : Type} [Countable A] (v : A → ℝ) (hv : ∀ a, 0 < v a) (hi : Function.Injective v) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ < 1) : ∃ ρ, θ < ρ ∧ ρ < 1 ∧ Function.Injective fun q : A × ℕ => v q.1 * ρ ^ q.2 := by
  let B : A × A × ℕ → Set ℝ := fun q => {ρ | 0 < ρ ∧ v q.1 = v q.2.1 * ρ ^ (q.2.2 + 1)}
  have hB : ∀ q, (B q).Countable := fun q => Set.Subsingleton.countable fun a ha b hb => by
    have h : a ^ (q.2.2 + 1) = b ^ (q.2.2 + 1) := mul_left_cancel₀ (hv q.2.1).ne' (ha.2.symm.trans hb.2)
    exact (pow_left_inj₀ ha.1.le hb.1.le (Nat.succ_ne_zero _)).1 h
  have hU : (⋃ q, B q).Countable := Set.countable_iUnion hB
  have hI : ¬ (Set.Ioo θ 1).Countable := fun h => by
    have := Cardinal.le_aleph0_iff_set_countable.2 h
    rw [Cardinal.mk_Ioo_real h1] at this
    exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨ρ, hρ, hn⟩ : ∃ ρ ∈ Set.Ioo θ 1, ρ ∉ ⋃ q, B q := by
    by_contra h
    push Not at h
    exact hI (hU.mono h)
  have hρ0 : 0 < ρ := h0.trans_lt hρ.1
  have key : ∀ a b m n, m < n → v a * ρ ^ m ≠ v b * ρ ^ n := fun a b m n hmn h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    refine hn (Set.mem_iUnion.2 ⟨(a, b, d), hρ0, ?_⟩)
    apply mul_right_cancel₀ (pow_pos hρ0 m).ne'
    rw [h]; ring
  refine ⟨ρ, hρ.1, hρ.2, ?_⟩
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  simp only at h
  rcases lt_trichotomy m n with hl | rfl | hl
  · exact absurd h (key a b m n hl)
  · rw [hi (mul_right_cancel₀ (pow_pos hρ0 m).ne' h)]
  · exact absurd h.symm (key b a n m hl)

theorem exists_radii_injective_mul_prod_pow (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) : ∀ (c : ℕ) (A : Type) [Countable A] (v : A → ℝ), (∀ a, 0 < v a) →
    Function.Injective v → ∃ ρ : Fin c → ℝ, (∀ j, θ < ρ j ∧ ρ j < 1) ∧
      Function.Injective fun q : A × (Fin c → ℕ) => v q.1 * ∏ j, ρ j ^ q.2 j := by
  intro c
  induction c with
  | zero =>
    intro A _ v _ hi
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    rintro ⟨a, m⟩ ⟨b, n⟩ h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    rw [hi h, Subsingleton.elim m n]
  | succ c ih =>
    intro A _ v hv hi
    obtain ⟨ρ₀, ha, hb, hc⟩ := exists_radius_injective_mul_pow v hv hi θ h0 h1
    obtain ⟨ρ, hρ, hinj⟩ := ih (A × ℕ) (fun q => v q.1 * ρ₀ ^ q.2)
      (fun q => mul_pos (hv _) (pow_pos (h0.trans_lt ha) _)) hc
    refine ⟨Fin.cons ρ₀ ρ, fun j => Fin.cases ⟨ha, hb⟩ hρ j, ?_⟩
    rintro ⟨a, m⟩ ⟨b, n⟩ h
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
    have := @hinj ((a, m 0), Fin.tail m) ((b, n 0), Fin.tail n) (by
      simp only [Fin.tail]; rw [mul_assoc, mul_assoc]; exact h)
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    rw [h1, ← Fin.cons_self_tail m, ← Fin.cons_self_tail n, h2, h3]

section
variable {S : Type u} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → S)

def monomial (γ : ι → ℕ) : S := ∏ i, z i ^ γ i

def monomialIdeal (N : ℕ) : Ideal S := Ideal.span (Set.range fun γ : Finset.piAntidiag (Finset.univ : Finset ι) N => monomial z γ.1)

theorem monomial_mem_monomialIdeal {γ : ι → ℕ} {N : ℕ} (h : ∑ i, γ i = N) : monomial z γ ∈ monomialIdeal z N :=
  Ideal.subset_span ⟨⟨γ, by simpa using h⟩, rfl⟩

theorem monomialIdeal_le_span_pow (N : ℕ) : monomialIdeal z N ≤ Ideal.span (Set.range z) ^ N := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  have h : ∑ i, γ i = N := by simpa using hγ
  show monomial z γ ∈ Ideal.span (Set.range z) ^ N
  clear hγ
  rw [← h, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem mul_monomial_mem_monomialIdeal_succ {a : S} (ha : a ∈ Ideal.span (Set.range z)) {γ : ι → ℕ} {N : ℕ} (h : ∑ i, γ i = N) :
    a * monomial z γ ∈ monomialIdeal z (N + 1) := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
  rw [Finset.sum_mul]
  refine Ideal.sum_mem _ fun i _ => ?_
  have e : z i * monomial z γ = monomial z (γ + Pi.single i 1) := by
    simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    have e1 : ∏ j, z j ^ (Pi.single i 1 : ι → ℕ) j = z i := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    rw [e1, mul_comm]
  rw [mul_assoc, e]
  refine Ideal.mul_mem_left _ _ (monomial_mem_monomialIdeal z ?_)
  simp [Finset.sum_add_distrib, h]

def HasUnitExpansion (g : S) (N : ℕ) (T : Finset (ι → ℕ)) : Prop :=
  (∀ γ ∈ T, ∑ i, γ i < N) ∧ ∃ a : (ι → ℕ) → S, (∀ γ ∈ T, IsUnit (a γ)) ∧ g - ∑ γ ∈ T, a γ * monomial z γ ∈ monomialIdeal z N

theorem hasUnitExpansion_zero (g : S) : HasUnitExpansion z g 0 ∅ := by
  refine ⟨by simp, fun _ => 0, by simp, ?_⟩
  have : monomial z 0 ∈ monomialIdeal z 0 := monomial_mem_monomialIdeal z (by simp)
  simpa [monomial] using Ideal.mul_mem_left _ g this

theorem exists_superset_hasUnitExpansion_succ (hm : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range z)) {g : S} {N : ℕ} {T : Finset (ι → ℕ)}
    (h : HasUnitExpansion z g N T) : ∃ T', T ⊆ T' ∧ HasUnitExpansion z g (N + 1) T' := by
  classical
  obtain ⟨hT, a, ha, hg⟩ := h
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
  let A := Finset.piAntidiag (Finset.univ : Finset ι) N
  let b' : (ι → ℕ) → S := fun γ => if h : γ ∈ A then b ⟨γ, h⟩ else 0
  have hA : ∀ γ ∈ A, ∑ i, γ i = N := fun γ hγ => by simpa [A] using hγ
  have hb' : ∑ γ ∈ A, b' γ * monomial z γ = g - ∑ γ ∈ T, a γ * monomial z γ := by
    rw [← hb, ← Finset.sum_attach A]
    exact Finset.sum_congr rfl fun γ _ => by simp [b']
  let U := A.filter fun γ => IsUnit (b' γ)
  have hd : Disjoint T U := Finset.disjoint_left.2 fun γ h1 h2 =>
    absurd (hA γ (Finset.mem_filter.1 h2).1) (hT γ h1).ne
  refine ⟨T ∪ U, Finset.subset_union_left, fun γ hγ => ?_, fun γ => if γ ∈ T then a γ else b' γ, fun γ hγ => ?_, ?_⟩
  · rcases Finset.mem_union.1 hγ with h | h
    · exact (hT γ h).trans (Nat.lt_succ_self N)
    · rw [hA γ (Finset.mem_filter.1 h).1]; exact Nat.lt_succ_self N
  · by_cases h : γ ∈ T
    · simpa [h] using ha γ h
    · simpa [h] using (Finset.mem_filter.1 ((Finset.mem_union.1 hγ).resolve_left h)).2
  · have e1 : ∑ γ ∈ T, (if γ ∈ T then a γ else b' γ) * monomial z γ = ∑ γ ∈ T, a γ * monomial z γ :=
      Finset.sum_congr rfl fun γ h => by rw [if_pos h]
    have e2 : ∑ γ ∈ U, (if γ ∈ T then a γ else b' γ) * monomial z γ = ∑ γ ∈ U, b' γ * monomial z γ :=
      Finset.sum_congr rfl fun γ h => by rw [if_neg (Finset.disjoint_right.1 hd h)]
    simp only []
    rw [Finset.sum_union hd, e1, e2, ← sub_sub, ← hb',
      ← Finset.sum_filter_add_sum_filter_not A (fun γ => IsUnit (b' γ)), add_sub_cancel_left]
    refine Ideal.sum_mem _ fun γ hγ => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hγ
    exact mul_monomial_mem_monomialIdeal_succ z (hm _ h2) (hA γ h1)

theorem exists_superset_hasUnitExpansion_add (hm : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range z)) {g : S} {N : ℕ} {T : Finset (ι → ℕ)}
    (h : HasUnitExpansion z g N T) (n : ℕ) : ∃ T', T ⊆ T' ∧ HasUnitExpansion z g (N + n) T' := by
  induction n with
  | zero => exact ⟨T, subset_rfl, h⟩
  | succ n ih =>
    obtain ⟨T', h1, h2⟩ := ih
    obtain ⟨T'', h3, h4⟩ := exists_superset_hasUnitExpansion_succ z hm h2
    exact ⟨T'', h1.trans h3, h4⟩
end

theorem mem_of_forall_exists_sub_mem_pow {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (m I : Ideal S) (hm : m ≠ ⊤) (g : S)
    (h : ∀ N, ∃ a ∈ I, g - a ∈ m ^ N) : g ∈ I := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ I) m hm
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot S, ← hb, Submodule.mem_iInf]
  intro N
  obtain ⟨a, ha, hg⟩ := h N
  have e : Ideal.Quotient.mk I g = (g - a) • (1 : S ⧸ I) := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 ha, sub_zero]
  rw [e]
  exact Submodule.smul_mem_smul hg trivial

end Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall

end MonomialIdeal

end MonomialIdeal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall

section
variable {S F : Type u} [CommRing S] [NormedField F] [IsUltrametricDist F] {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → S)

omit [IsUltrametricDist F] in
theorem norm_map_eq_one_of_isUnit (σ : S →+* F) (h : ∀ f, ‖σ f‖ ≤ 1) {a : S} (ha : IsUnit a) : ‖σ a‖ = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have e : ‖σ a‖ * ‖σ b‖ = 1 := by rw [← norm_mul, ← map_mul, hb, map_one, norm_one]
  refine le_antisymm (h a) ?_
  calc (1 : ℝ) = ‖σ a‖ * ‖σ b‖ := e.symm
    _ ≤ ‖σ a‖ * 1 := mul_le_mul_of_nonneg_left (h b) (norm_nonneg _)
    _ = _ := mul_one _

theorem norm_map_le_of_mem_span (σ : S →+* F) (h : ∀ f, ‖σ f‖ ≤ 1) (T : Set S) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ f ∈ T, ‖σ f‖ ≤ C) :
    ∀ f ∈ Ideal.span T, ‖σ f‖ ≤ C := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simpa using hC
  | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_mul (h a) hx (norm_nonneg _) zero_le_one).trans (one_mul C).le

theorem norm_le_pow_of_mem_monomialIdeal (σ : S →+* F) (h : ∀ f, ‖σ f‖ ≤ 1) (δ : ℝ) (h0 : 0 ≤ δ) (hz : ∀ i, ‖σ (z i)‖ ≤ δ) (N : ℕ) :
    ∀ f ∈ monomialIdeal z N, ‖σ f‖ ≤ δ ^ N := by
  refine norm_map_le_of_mem_span σ h _ _ (pow_nonneg h0 N) ?_
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  have e : ∑ i, γ i = N := by simpa using hγ
  show ‖σ (monomial z γ)‖ ≤ δ ^ N
  clear hγ
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  simp only [monomial, map_prod, map_pow, norm_prod, norm_pow]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) _

theorem norm_monomial_le_of_hasUnitExpansion (hm : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range z)) (σ : S →+* F) (h : ∀ f, ‖σ f‖ ≤ 1) (δ : ℝ)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hz : ∀ i, ‖σ (z i)‖ ≤ δ) (hi : Function.Injective fun γ => ‖σ (monomial z γ)‖)
    {g : S} {N : ℕ} {T : Finset (ι → ℕ)} (he : HasUnitExpansion z g N T) {γ : ι → ℕ} (hγ : γ ∈ T) (hp : 0 < ‖σ (monomial z γ)‖) :
    ‖σ (monomial z γ)‖ ≤ ‖σ g‖ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp h1
  obtain ⟨T', hT, -, a, ha, hg⟩ := exists_superset_hasUnitExpansion_add z hm he n
  have hr : ‖σ (g - ∑ γ ∈ T', a γ * monomial z γ)‖ < ‖σ (monomial z γ)‖ := by
    refine (norm_le_pow_of_mem_monomialIdeal z σ h δ h0 hz _ _ hg).trans_lt (lt_of_le_of_lt ?_ hn)
    exact pow_le_pow_of_le_one h0 h1.le (Nat.le_add_left _ _)
  have hn' : ∀ β ∈ T', ‖σ (a β * monomial z β)‖ = ‖σ (monomial z β)‖ := fun β hβ => by
    rw [map_mul, norm_mul, norm_map_eq_one_of_isUnit σ h (ha β hβ), one_mul]
  have hs : ‖σ (monomial z γ)‖ ≤ ‖σ (∑ γ ∈ T', a γ * monomial z γ)‖ := by
    rw [map_sum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨γ, hT hγ⟩ (fun β hβ β' hβ' hne e => by
      rw [hn' β hβ, hn' β' hβ'] at e
      exact hne (hi e)), ← hn' γ (hT hγ)]
    exact Finset.le_sup' (fun β => ‖σ (a β * monomial z β)‖) (hT hγ)
  by_contra hlt
  push Not at hlt
  have e : σ (∑ γ ∈ T', a γ * monomial z γ) = σ g + -σ (g - ∑ γ ∈ T', a γ * monomial z γ) := by rw [map_sub]; ring
  have := IsUltrametricDist.norm_add_le_max (σ g) (-σ (g - ∑ γ ∈ T', a γ * monomial z γ))
  rw [← e, norm_neg] at this
  exact absurd (hs.trans this) (not_le.2 (max_lt hlt hr))
end

theorem memSpanMonomialsBoundedOnBall (p : ℕ) [Fact p.Prime] : MemSpanMonomialsBoundedOnBall.{u} p := by
  classical
  intro S F _ _ _ _ _ _ _ _ r c s t P D g
  set z : Fin r ⊕ Fin c → S := fun i => t (Sum.map id Sum.inl i) with hz
  have hsplit : ∀ γ : Fin r ⊕ Fin c → ℕ, monomial z γ =
      xMonomial t (fun i => γ (Sum.inl i)) * ∏ j, t (Sum.inr (Sum.inl j)) ^ γ (Sum.inr j) := fun γ => by
    simp [monomial, xMonomial, hz, Fintype.prod_sum_type]
  have hxpos : ∀ α, 0 < ‖P (xMonomial t α)‖ := fun α => by
    simp only [xMonomial, map_prod, map_pow, norm_prod, norm_pow]
    exact Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (D.x_ne i)) _
  have hzlt : ∀ i, ‖P (z i)‖ < 1 := by
    rintro (i | j)
    exacts [D.x_lt i, D.y_lt j]
  let E' : Set (Fin r → ℕ) := {α | ∀ θ : ℝ, θ < 1 → ∃ σ, IsUnitBallPointMovingY t P σ ∧ θ * ‖P (xMonomial t α)‖ ≤ ‖σ g‖}
  have key : ∀ N T, HasUnitExpansion z g N T → ∀ γ ∈ T, (fun i => γ (Sum.inl i)) ∈ E' := by
    intro N T he γ hγ θ hθ
    obtain ⟨θ₀, h00, h01, hθ₀⟩ : ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧ θ₀ < 1 ∧ θ ≤ θ₀ ^ (∑ j, γ (Sum.inr j)) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ (∑ j, γ (Sum.inr j))) 1 := (continuous_pow _).continuousAt
      have h1 : ∀ᶠ x in nhds (1 : ℝ), θ < x ^ (∑ j, γ (Sum.inr j)) := hc.eventually (lt_mem_nhds (by simpa using hθ))
      have h2 : ∀ᶠ x in nhds (1 : ℝ), 0 < x := lt_mem_nhds one_pos
      obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Iio 1))).exists
      exact ⟨x, hx2.le, hx3, hx1.le⟩
    obtain ⟨ρ, hρ, hinj⟩ := exists_radii_injective_mul_prod_pow θ₀ h00 h01 c (Fin r → ℕ) (fun α => ‖P (xMonomial t α)‖) hxpos D.indep
    choose b hb using fun j => D.onto (ρ j) (h00.trans (hρ j).1.le)
    obtain ⟨δ, hδ0, hδ1, hδz, hδρ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ (∀ i, ‖P (z i)‖ ≤ δ) ∧ ∀ j, ρ j ≤ δ := by
      let w : Option ((Fin r ⊕ Fin c) ⊕ Fin c) → ℝ := fun o => o.elim 0 (Sum.elim (fun i => ‖P (z i)‖) ρ)
      obtain ⟨o, ho⟩ := Finite.exists_max w
      refine ⟨w o, ho none, ?_, fun i => ho (some (Sum.inl i)), fun j => ho (some (Sum.inr j))⟩
      rcases o with _ | i | j
      exacts [zero_lt_one, hzlt i, (hρ j).2]
    obtain ⟨σ, hσt, hσ1, hσP⟩ := Desingularization.LogResolution.ThickLocalUniformization.DualDerivations.existsPointWithCoordinates p S F t D.pb P D.le
      (Sum.elim (fun i => P (t (Sum.inl i))) (Sum.elim b fun l => P (t (Sum.inr (Sum.inr l))))) δ hδ0 hδ1 (by
        rintro (i | j | l)
        · simpa using hδ0
        · rw [Sum.elim_inr, Sum.elim_inl, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb j).le.trans (hδρ j)) ?_)
          rw [norm_neg]; exact hδz (Sum.inr j)
        · simpa using hδ0)
    have hx : ∀ i, σ (t (Sum.inl i)) = P (t (Sum.inl i)) := fun i => hσt (Sum.inl i)
    have hy : ∀ j, ‖σ (t (Sum.inr (Sum.inl j)))‖ = ρ j := fun j => by rw [hσt]; exact hb j
    have hmon : ∀ γ : Fin r ⊕ Fin c → ℕ, ‖σ (monomial z γ)‖ =
        ‖P (xMonomial t fun i => γ (Sum.inl i))‖ * ∏ j, ρ j ^ γ (Sum.inr j) := fun γ => by
      rw [hsplit, map_mul, norm_mul]
      simp only [xMonomial, map_prod, map_pow, norm_prod, norm_pow, hx, hy]
    refine ⟨σ, ⟨hσ1, ⟨δ, hδ1, hσP⟩, hx, fun l => hσt (Sum.inr (Sum.inr l))⟩, ?_⟩
    refine le_trans ?_ (norm_monomial_le_of_hasUnitExpansion z D.max σ hσ1 δ hδ0 hδ1 ?_ ?_ he hγ ?_)
    · rw [hmon, mul_comm]
      refine mul_le_mul_of_nonneg_left (hθ₀.trans ?_) (norm_nonneg _)
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg h00 _) fun j _ => pow_le_pow_left₀ h00 (hρ j).1.le _
    · rintro (i | j)
      · exact (congrArg norm (hx i)).le.trans (hδz (Sum.inl i))
      · exact (hy j).le.trans (hδρ j)
    · intro γ₁ γ₂ h
      simp only [hmon] at h
      have := @hinj (fun i => γ₁ (Sum.inl i), fun j => γ₁ (Sum.inr j)) (fun i => γ₂ (Sum.inl i), fun j => γ₂ (Sum.inr j)) h
      simp only [Prod.mk.injEq] at this
      funext i
      rcases i with i | j
      exacts [congrFun this.1 i, congrFun this.2 j]
    · rw [hmon]
      exact mul_pos (hxpos _) (Finset.prod_pos fun j _ => pow_pos (h00.trans_lt (hρ j).1) _)
  have hm : Ideal.span (Set.range z) ≠ ⊤ := fun h => by
    obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin r ⊕ Fin c) => o.elim (0 : ℝ) fun i => ‖P (z i)‖
    have := norm_map_le_of_mem_span P D.le (Set.range z) _ (ho none) (by rintro _ ⟨i, rfl⟩; exact ho (some i)) 1 (h ▸ trivial)
    rw [map_one, norm_one] at this
    refine absurd this (not_le.2 ?_)
    rcases o with _ | i
    exacts [zero_lt_one, hzlt i]
  have hg : g ∈ Ideal.span (xMonomial t '' E') := by
    refine mem_of_forall_exists_sub_mem_pow _ _ hm g fun N => ?_
    obtain ⟨T, -, he⟩ := exists_superset_hasUnitExpansion_add z D.max (hasUnitExpansion_zero z g) N
    obtain ⟨a, -, ha⟩ := he.2
    refine ⟨_, Ideal.sum_mem _ fun γ hγ => ?_, by simpa using monomialIdeal_le_span_pow z _ ha⟩
    rw [hsplit]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, key _ T he γ hγ, rfl⟩))
  obtain ⟨U, hU, hgU⟩ := Submodule.mem_span_finite_of_mem_span hg
  obtain ⟨E, hE, rfl⟩ := Finset.subset_set_image_iff.1 hU
  refine ⟨E, fun h0 => ?_, by simpa using hgU, fun α hα => hE hα⟩
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact h0 (by simpa using hgU)

theorem monomialNormsBoundedOnBall (p : ℕ) [Fact p.Prime] : MonomialNormsBoundedOnBall.{u} p := by
  intro S F _ _ _ _ _ _ _ _ r c s t P D g
  obtain ⟨E, h1, h2, h3⟩ := memSpanMonomialsBoundedOnBall p S F t P D g
  have hb : ∀ C : ℝ, (∀ σ, IsUnitBallPointMovingY t P σ → ‖σ g‖ ≤ C) → ∀ α ∈ E, ‖P (xMonomial t α)‖ ≤ C := fun C hC α hα => by
    by_contra hlt
    push Not at hlt
    have hC0 : 0 ≤ C := by
      obtain ⟨σ, hσ, -⟩ := h3 α hα 0 zero_lt_one
      exact (norm_nonneg _).trans (hC σ hσ)
    have hp : 0 < ‖P (xMonomial t α)‖ := hC0.trans_lt hlt
    obtain ⟨θ, h1, h2⟩ := exists_between ((div_lt_one hp).2 hlt)
    obtain ⟨σ, hσ, h⟩ := h3 α hα θ h2
    exact absurd (h.trans (hC σ hσ)) (not_le.2 ((div_lt_iff₀ hp).1 h1))
  refine ⟨E, h2, hb, fun h0 hC => ?_⟩
  obtain ⟨α, hα, hmax⟩ := E.exists_max_image (fun β => ‖P (xMonomial t β)‖) (h1 h0)
  refine ⟨α, hα, le_antisymm ?_ (hb _ hC α hα), hmax⟩
  exact norm_map_le_of_mem_span P D.le _ _ (norm_nonneg _) (by rintro _ ⟨β, hβ, rfl⟩; exact hmax β hβ) g h2

end Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall
