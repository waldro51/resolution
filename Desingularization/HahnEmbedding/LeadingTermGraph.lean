module

public import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section

section SameLeadingTerm

open Polynomial

namespace Desingularization.AbsorbingWords.SphericallyCompleteRoots

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

def SameLeadingTerm (x y : F) : Prop := (x = 0 ∧ y = 0) ∨ ‖y - x‖ < ‖x‖

lemma norm_add_lt_of_lt {a b : F} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

lemma norm_add_le_of_le {a b : F} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma SameLeadingTerm.norm_eq {x y : F} (h : SameLeadingTerm x y) : ‖y‖ = ‖x‖ := by
  rcases h with ⟨rfl, rfl⟩ | h
  · rfl
  · apply le_antisymm
    · have := norm_add_le_of_le (a := y - x) (b := x) h.le le_rfl
      simpa using this
    · by_contra hc
      push Not at hc
      have h2 : ‖-(y - x)‖ < ‖x‖ := by rwa [norm_neg]
      have := norm_add_lt_of_lt h2 hc
      simp at this

lemma SameLeadingTerm.symm {x y : F} (h : SameLeadingTerm x y) : SameLeadingTerm y x := by
  have := h.norm_eq
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, rfl⟩
  · right; rwa [norm_sub_rev, this]

lemma SameLeadingTerm.norm_sub_lt {x y : F} (h : SameLeadingTerm x y) (hx : x ≠ 0) : ‖y - x‖ < ‖x‖ :=
  h.resolve_left fun h => hx h.1

lemma SameLeadingTerm.norm_sub_lt_of_norm_le {x y : F} (h : SameLeadingTerm x y) {r : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) : ‖y - x‖ < r := by
  rcases h with ⟨rfl, rfl⟩ | h
  · simpa using hr
  · exact h.trans_le hx

lemma SameLeadingTerm.mul {a a' b b' : F} (h : SameLeadingTerm a a') (k : SameLeadingTerm b b') : SameLeadingTerm (a * b) (a' * b') := by
  have e := h.norm_eq
  rcases h with ⟨rfl, rfl⟩ | h
  · left; simp
  rcases k with ⟨rfl, rfl⟩ | k
  · left; simp
  right
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  have hb : 0 < ‖b‖ := (norm_nonneg _).trans_lt k
  have : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
  rw [this]
  apply norm_add_lt_of_lt
  · rw [norm_mul, norm_mul, e]; exact mul_lt_mul_of_pos_left k ha
  · rw [norm_mul, norm_mul]; exact mul_lt_mul_of_pos_right h hb

lemma SameLeadingTerm.inv {a a' : F} (h : SameLeadingTerm a a') : SameLeadingTerm a⁻¹ a'⁻¹ := by
  have e := h.norm_eq
  rcases h with ⟨rfl, rfl⟩ | h
  · left; simp
  right
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  have h0 : a ≠ 0 := norm_pos_iff.mp ha
  have h1 : a' ≠ 0 := norm_pos_iff.mp (e ▸ ha)
  have : a'⁻¹ - a⁻¹ = (a - a') * a'⁻¹ * a⁻¹ := by field_simp
  rw [this, norm_mul, norm_mul, norm_inv, norm_inv, e, norm_sub_rev]
  have : ‖a' - a‖ * ‖a‖⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one ha]
  exact mul_lt_of_lt_one_left (inv_pos.mpr ha) this

lemma norm_sum_lt {ι : Type*} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_of_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma norm_coeff_mul_pow_le_norm_eval_prod (b : F) (s : Multiset F) (hs : ∀ t ∈ s, ‖b‖ ≤ ‖t - b‖) (k : ℕ) :
    ‖((s.map fun t => X - C t).prod).coeff k‖ * ‖b‖ ^ k ≤
      ‖((s.map fun t => X - C t).prod).eval b‖ := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp
    · simp [coeff_one]
  | cons t s ih =>
    have ih' := ih fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    have h1 := hs t (Multiset.mem_cons_self _ _)
    have h2 : ‖t‖ ≤ ‖t - b‖ := by
      have := norm_add_le_of_le (a := t - b) (b := b) le_rfl h1
      simpa using this
    rw [Multiset.map_cons, Multiset.prod_cons]
    set q := (s.map fun t => X - C t).prod
    rw [eval_mul, norm_mul, eval_sub, eval_X, eval_C, norm_sub_rev b t]
    rcases k with _ | k
    · have := ih' 0
      simp only [pow_zero, mul_one] at this ⊢
      rw [mul_coeff_zero, norm_mul]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_neg]
      gcongr
    · rw [← norm_pow, ← norm_mul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      have : (q.coeff k - t * q.coeff (k + 1)) * b ^ (k + 1) =
          b * (q.coeff k * b ^ k) + (-t) * (q.coeff (k + 1) * b ^ (k + 1)) := by ring
      rw [this]
      apply norm_add_le_of_le
      · rw [norm_mul, norm_mul, norm_pow]
        have := ih' k
        gcongr
      · rw [norm_mul, norm_mul, norm_pow, norm_neg]
        have := ih' (k + 1)
        gcongr

lemma exists_root_sameLeadingTerm_of_monic [IsAlgClosed F] (f f' : F[X]) (hm : f'.Monic) (h : ∀ i, SameLeadingTerm (f.coeff i) (f'.coeff i))
    (b : F) (hb : f.eval b = 0) : ∃ b', f'.eval b' = 0 ∧ SameLeadingTerm b b' := by
  by_cases h0 : b = 0
  · subst h0
    refine ⟨0, ?_, Or.inl ⟨rfl, rfl⟩⟩
    have := (h 0).norm_eq
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, hb] at this
    simpa using this
  by_contra hc
  push Not at hc
  have hc' : ∀ t, f'.eval t = 0 → ‖b‖ ≤ ‖t - b‖ := fun t ht => by
    by_contra hh
    exact hc t ht (Or.inr (not_le.mp hh))
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr h0
  have hne : 0 < ‖f'.eval b‖ := by
    rw [norm_pos_iff]; intro hh
    have := hc' b hh
    simp at this
    exact h0 this
  have hprod : (f'.roots.map fun t => X - C t).prod = f' :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have hco := norm_coeff_mul_pow_le_norm_eval_prod b f'.roots fun t ht => hc' t (isRoot_of_mem_roots ht)
  rw [hprod] at hco
  have e : f'.eval b = (f - f').eval b * (-1) := by simp [hb]
  have : ‖(f - f').eval b‖ < ‖f'.eval b‖ := by
    rw [eval_eq_sum, Polynomial.sum]
    refine norm_sum_lt _ _ hne fun i _ => ?_
    rw [coeff_sub, norm_mul, norm_pow]
    rcases (h i).symm with ⟨h1, h2⟩ | h1
    · simpa [h1, h2] using hne
    · exact (mul_lt_mul_of_pos_right h1 (pow_pos hb0 i)).trans_le (hco i)
  simp [hb] at this

end Desingularization.AbsorbingWords.SphericallyCompleteRoots

end SameLeadingTerm

section LeadingTermRoots

open Polynomial

namespace Desingularization.AbsorbingWords.SphericallyCompleteRoots

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {K : Type*} [Field K]
  (φ ψ : K →+* F)

lemma sameLeadingTerm_sub_of_norm_le (hP : ∀ x, SameLeadingTerm (φ x) (ψ x)) (b y : F) (c d : K) (h1 : ‖b - φ c‖ ≤ ‖b - φ d‖)
    (h2 : ‖y - ψ c - (b - φ c)‖ < ‖b - φ d‖) : SameLeadingTerm (b - φ d) (y - ψ d) := by
  right
  have h0 : 0 < ‖b - φ d‖ := (norm_nonneg _).trans_lt h2
  have : y - ψ d - (b - φ d) = (y - ψ c - (b - φ c)) + (ψ (c - d) - φ (c - d)) := by
    simp only [map_sub]; ring
  rw [this]
  refine norm_add_lt_of_lt h2 ((hP _).norm_sub_lt_of_norm_le h0 ?_)
  have : φ (c - d) = -(b - φ c) + (b - φ d) := by simp only [map_sub]; ring
  rw [this]
  exact norm_add_le_of_le (by rwa [norm_neg]) le_rfl

lemma exists_root_eval₂_sameLeadingTerm_sub [IsAlgClosed F] (hP : ∀ x, SameLeadingTerm (φ x) (ψ x)) (g : K[X]) (hg : g.Monic) (b : F)
    (hb : g.eval₂ φ b = 0) (hr : ∀ c, b - φ c ≠ 0) :
    ∃ y, g.eval₂ ψ y = 0 ∧ ∀ c, SameLeadingTerm (b - φ c) (y - ψ c) := by
  have h1 : ∀ c, ∃ y, g.eval₂ ψ y = 0 ∧ SameLeadingTerm (b - φ c) (y - ψ c) := by
    intro c
    obtain ⟨y, hy, hy'⟩ := exists_root_sameLeadingTerm_of_monic ((g.comp (X + C c)).map φ) ((g.comp (X + C c)).map ψ)
      ((hg.comp_X_add_C c).map ψ) (fun i => by simpa only [coeff_map] using hP _) (b - φ c)
      (by rw [eval_map, eval₂_comp]; simpa using hb)
    refine ⟨y + ψ c, ?_, by simpa using hy'⟩
    rw [eval_map, eval₂_comp] at hy
    simpa using hy
  by_contra hc
  push Not at hc
  choose! k hk using hc
  have hfin : {y | g.eval₂ ψ y = 0}.Finite := by
    have := (g.map ψ).finite_setOf_isRoot (hg.map ψ).ne_zero
    simpa [IsRoot, eval_map] using this
  have hne : {y | g.eval₂ ψ y = 0}.Nonempty := ⟨_, (h1 0).choose_spec.1⟩
  obtain ⟨t, -, ht⟩ := Set.exists_min_image _ (fun t => ‖b - φ (k t)‖) hfin hne
  obtain ⟨y, hy, hy'⟩ := h1 (k t)
  exact hk y hy (sameLeadingTerm_sub_of_norm_le φ ψ hP b y _ _ (ht y hy) ((hy'.norm_sub_lt (hr _)).trans_le (ht y hy)))

lemma exists_sameLeadingTerm_sub_of_sphericallyComplete (hS : SphericallyComplete F) (hP : ∀ x, SameLeadingTerm (φ x) (ψ x)) (b : F) (hr : ∀ c, b - φ c ≠ 0) :
    ∃ y, ∀ c, SameLeadingTerm (b - φ c) (y - ψ c) := by
  have hpos : ∀ c, 0 < ‖b - φ c‖ := fun c => norm_pos_iff.mpr (hr c)
  by_cases h : ∃ c, ∀ d, ‖b - φ c‖ ≤ ‖b - φ d‖
  · obtain ⟨c, hc⟩ := h
    exact ⟨ψ c + (b - φ c), fun d => sameLeadingTerm_sub_of_norm_le φ ψ hP b _ c d (hc d) (by simpa using hpos d)⟩
  push Not at h
  have key : ∀ c d, ‖b - φ c‖ ≤ ‖b - φ d‖ →
      (Metric.closedBall (ψ c + (b - φ c)) ‖b - φ c‖ ∩
        Metric.closedBall (ψ d + (b - φ d)) ‖b - φ d‖).Nonempty := by
    intro c d hcd
    refine ⟨ψ c + (b - φ c), Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
    have := (sameLeadingTerm_sub_of_norm_le φ ψ hP b (ψ c + (b - φ c)) c d hcd (by simpa using hpos d)).norm_sub_lt (hr d)
    rw [mem_closedBall_iff_norm, ← sub_sub]
    exact this.le
  obtain ⟨y, hy⟩ := hS (Set.range fun c => (ψ c + (b - φ c), ‖b - φ c‖)) (Set.range_nonempty _)
    (by
      rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
      rcases le_total ‖b - φ c‖ ‖b - φ d‖ with hcd | hcd
      · exact key c d hcd
      · rw [Set.inter_comm]; exact key d c hcd)
  refine ⟨y, fun d => ?_⟩
  obtain ⟨c, hc⟩ := h d
  refine sameLeadingTerm_sub_of_norm_le φ ψ hP b y c d hc.le (lt_of_le_of_lt ?_ hc)
  have := Set.mem_iInter₂.mp hy _ ⟨c, rfl⟩
  rwa [mem_closedBall_iff_norm, ← sub_sub] at this

lemma sameLeadingTerm_eval₂_of_forall_sub [IsAlgClosed F] (hP : ∀ x, SameLeadingTerm (φ x) (ψ x))
    (hmax : ∀ b y, (∀ p : K[X], SameLeadingTerm (p.eval₂ φ b) (p.eval₂ ψ y)) → ∃ c, φ c = b) (n : ℕ) :
    ∀ p : K[X], p.natDegree = n → ∀ b y, (∀ c, SameLeadingTerm (b - φ c) (y - ψ c)) →
      SameLeadingTerm (p.eval₂ φ b) (p.eval₂ ψ y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp b y hby
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_C_of_natDegree_eq_zero hp]
    simpa using hP _
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp; omega
  have hg : (p * C p.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hp0
  have hgd : (p * C p.leadingCoeff⁻¹).natDegree = n := by
    rw [natDegree_mul_leadingCoeff_inv _ hp0]; exact hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero φ p
    (natDegree_pos_iff_degree_pos.mp (hp ▸ hn)).ne'
  have hx' : (p * C p.leadingCoeff⁻¹).eval₂ φ x = 0 := by rw [eval₂_mul, hx, zero_mul]
  generalize p * C p.leadingCoeff⁻¹ = g at hg hgd hx'
  have : ∃ c, φ c = x := by
    by_contra hc
    push Not at hc
    obtain ⟨x', h1, h2⟩ := exists_root_eval₂_sameLeadingTerm_sub φ ψ hP g hg x hx' fun c h => hc c (sub_eq_zero.mp h).symm
    obtain ⟨c, h⟩ := hmax x x' fun q => by
      rw [← modByMonic_add_div q g, eval₂_add, eval₂_add, eval₂_mul, eval₂_mul, hx', h1,
        zero_mul, zero_mul, add_zero, add_zero]
      refine ih _ ?_ _ rfl _ _ h2
      rw [← hgd]
      apply natDegree_modByMonic_lt q hg
      rintro rfl
      simp at hgd; omega
    exact hc c h
  obtain ⟨c, rfl⟩ := this
  rw [eval₂_at_apply, map_eq_zero] at hx
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rw [eval₂_mul, eval₂_mul]
  refine SameLeadingTerm.mul (by simpa using hby c) (ih _ ?_ q rfl _ _ hby)
  rw [natDegree_mul (X_sub_C_ne_zero c) (right_ne_zero_of_mul hp0), natDegree_X_sub_C] at hp
  omega

lemma surjective_of_sphericallyComplete [IsAlgClosed F] (hS : SphericallyComplete F) (hP : ∀ x, SameLeadingTerm (φ x) (ψ x))
    (hmax : ∀ b y, (∀ p : K[X], SameLeadingTerm (p.eval₂ φ b) (p.eval₂ ψ y)) → ∃ c, φ c = b) :
    Function.Surjective φ := by
  intro b
  by_contra hc
  push Not at hc
  obtain ⟨y, hy⟩ := exists_sameLeadingTerm_sub_of_sphericallyComplete φ ψ hS hP b fun c h => hc c (sub_eq_zero.mp h).symm
  obtain ⟨c, h⟩ := hmax b y fun p => sameLeadingTerm_eval₂_of_forall_sub φ ψ hP hmax _ p rfl b y hy
  exact hc c h

end Desingularization.AbsorbingWords.SphericallyCompleteRoots

end LeadingTermRoots

section LeadingTermGraph

open Polynomial

namespace Desingularization.AbsorbingWords

namespace SphericallyCompleteRoots

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

def IsLeadingTermGraph (G : Subring (F × F)) : Prop := ∀ z ∈ G, SameLeadingTerm z.1 z.2

lemma exists_maximal_isLeadingTermGraph_ge (G₀ : Subring (F × F)) (h : IsLeadingTermGraph G₀) : ∃ G, G₀ ≤ G ∧ Maximal IsLeadingTermGraph G := by
  refine zorn_le_nonempty₀ {G | IsLeadingTermGraph G} (fun c hc hch G hG => ⟨sSup c, fun z hz => ?_,
    fun G hG => le_sSup hG⟩) G₀ h
  obtain ⟨H, hH, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨G, hG⟩ hch.directedOn).mp hz
  exact hc hH z hz

lemma mem_of_maximal_of_forall_sameLeadingTerm_eval₂ {G : Subring (F × F)} (hG : Maximal IsLeadingTermGraph G) (b y : F)
    (h : ∀ p : G[X], SameLeadingTerm (p.eval₂ ((RingHom.fst F F).comp G.subtype) b)
      (p.eval₂ ((RingHom.snd F F).comp G.subtype) y)) : (b, y) ∈ G := by
  have h1 : IsLeadingTermGraph (eval₂RingHom G.subtype (b, y)).range := by
    rintro _ ⟨p, rfl⟩
    have e1 := hom_eval₂ p G.subtype (RingHom.fst F F) (b, y)
    have e2 := hom_eval₂ p G.subtype (RingHom.snd F F) (b, y)
    have := h p
    simp only [RingHom.coe_fst, RingHom.coe_snd] at e1 e2
    rw [← e1, ← e2] at this
    exact this
  have h2 : G ≤ (eval₂RingHom G.subtype (b, y)).range := fun z hz => ⟨C ⟨z, hz⟩, by simp⟩
  exact hG.le_of_ge h1 h2 ⟨X, by simp⟩

def graphFractions (G : Subring (F × F)) : Subring (F × F) where
  carrier := {z | ∃ s ∈ G, s.1 ≠ 0 ∧ z * s ∈ G}
  mul_mem' := by
    rintro a b ⟨s, hs, h1, h2⟩ ⟨t, ht, h3, h4⟩
    exact ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, by
      rw [mul_mul_mul_comm]; exact mul_mem h2 h4⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by simpa using one_mem G⟩
  add_mem' := by
    rintro a b ⟨s, hs, h1, h2⟩ ⟨t, ht, h3, h4⟩
    refine ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, ?_⟩
    have : (a + b) * (s * t) = a * s * t + b * t * s := by ring
    rw [this]
    exact add_mem (mul_mem h2 ht) (mul_mem h4 hs)
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by simpa using zero_mem G⟩
  neg_mem' := by
    rintro a ⟨s, hs, h1, h2⟩
    exact ⟨s, hs, h1, by rw [neg_mul]; exact neg_mem h2⟩

lemma ne_zero_of_sameLeadingTerm {x y : F} (h : SameLeadingTerm x y) (hx : x ≠ 0) : y ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_eq, norm_ne_zero_iff]; exact hx

lemma isField_of_maximal {G : Subring (F × F)} (hG : Maximal IsLeadingTermGraph G) : IsField G := by
  have h1 : IsLeadingTermGraph (graphFractions G) := by
    rintro z ⟨s, hs, h1, h2⟩
    have h3 := hG.prop s hs
    have := (hG.prop _ h2).mul h3.inv
    simpa [mul_inv_cancel_right₀ h1, mul_inv_cancel_right₀ (ne_zero_of_sameLeadingTerm h3 h1)] using this
  have h2 : G ≤ graphFractions G := fun z hz => ⟨1, one_mem _, one_ne_zero, by simpa using hz⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨a, ha⟩ h0
  have h3 := hG.prop a ha
  have h4 : a.1 ≠ 0 := by
    intro h
    apply h0
    have := h3.norm_eq
    rw [h, norm_zero, norm_eq_zero] at this
    exact Subtype.ext (Prod.ext h this)
  have h5 : a * (a.1⁻¹, a.2⁻¹) = 1 :=
    Prod.ext (mul_inv_cancel₀ h4) (mul_inv_cancel₀ (ne_zero_of_sameLeadingTerm h3 h4))
  exact ⟨⟨(a.1⁻¹, a.2⁻¹), hG.le_of_ge h1 h2 ⟨a, ha, h4, by
    rw [mul_comm, h5]; exact one_mem G⟩⟩, Subtype.ext h5⟩

end SphericallyCompleteRoots

open Desingularization.AbsorbingWords.SphericallyCompleteRoots

universe u

theorem smallEmbeddingExtendsToRingEquiv : SmallEmbeddingExtendsToRingEquiv.{u} := by
  intro F _ _ _ hS L σ hσ
  obtain ⟨G, hle, hG⟩ := exists_maximal_isLeadingTermGraph_ge (L.subtype.prod σ).range (by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · left; simp [hx]
    · exact Or.inr (hσ x hx))
  letI : Field G := (isField_of_maximal hG).toField
  let φ : G →+* F := (RingHom.fst F F).comp G.subtype
  let ψ : G →+* F := (RingHom.snd F F).comp G.subtype
  have hP : ∀ x, SameLeadingTerm (φ x) (ψ x) := fun x => hG.prop x.1 x.2
  have h1 : Function.Surjective φ :=
    surjective_of_sphericallyComplete φ ψ hS hP fun b y h => ⟨⟨_, mem_of_maximal_of_forall_sameLeadingTerm_eval₂ hG b y h⟩, rfl⟩
  have h2 : Function.Surjective ψ :=
    surjective_of_sphericallyComplete ψ φ hS (fun x => (hP x).symm) fun b y h =>
      ⟨⟨_, mem_of_maximal_of_forall_sameLeadingTerm_eval₂ hG y b fun p => (h p).symm⟩, rfl⟩
  let e₁ := RingEquiv.ofBijective φ ⟨φ.injective, h1⟩
  let e₂ := RingEquiv.ofBijective ψ ⟨ψ.injective, h2⟩
  have key : ∀ x, (e₁.symm.trans e₂) (φ x) = ψ x := fun x => by
    change e₂ (e₁.symm (e₁ x)) = _
    rw [e₁.symm_apply_apply]; rfl
  refine ⟨e₁.symm.trans e₂, fun x hx => ?_, fun x => key ⟨_, hle ⟨x, rfl⟩⟩⟩
  obtain ⟨z, rfl⟩ := h1 x
  rw [key]
  exact (hP z).norm_sub_lt hx

end Desingularization.AbsorbingWords

end LeadingTermGraph
