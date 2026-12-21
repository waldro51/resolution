module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PolyhedralConeDuality
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Nonneg.Module
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

section DoubleDescription

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

abbrev NonnegRat := {c : ℚ // 0 ≤ c}

abbrev RatVector (r : ℕ) := Fin r → ℚ
abbrev LinearFunctional (r : ℕ) := (Fin r → ℚ) →ₗ[ℚ] ℚ

theorem sum_sum_smul_sub_smul_eq {ι κ M : Type*} [AddCommGroup M] [Module ℚ M] (A : Finset ι) (B : Finset κ)
    (a α : ι → ℚ) (b β : κ → ℚ) (u : ι → M) (w : κ → M) :
    ∑ p ∈ A, ∑ q ∈ B, (a p * b q) • (α p • w q - β q • u p)
      = (∑ p ∈ A, a p * α p) • ∑ q ∈ B, b q • w q - (∑ q ∈ B, b q * β q) • ∑ p ∈ A, a p • u p := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  · rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, smul_smul]; congr 1; ring

noncomputable def coordinateGenerators (r : ℕ) : Finset (RatVector r) := by
  classical exact (Finset.univ.image fun l : Fin r => (Pi.single l 1 : RatVector r)) ∪
    (Finset.univ.image fun l : Fin r => -(Pi.single l 1 : RatVector r))

theorem mem_span_coordinateGenerators (r : ℕ) (x : RatVector r) : x ∈ Submodule.span NonnegRat (coordinateGenerators r : Set (RatVector r)) := by
  classical
  have hx : x = ∑ l, x l • (Pi.single l 1 : RatVector r) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun l _ => ?_
  rcases le_total 0 (x l) with h | h
  · have hm : (Pi.single l 1 : RatVector r) ∈ (coordinateGenerators r : Set (RatVector r)) := by simp [coordinateGenerators]
    have := Submodule.smul_mem _ (⟨x l, h⟩ : NonnegRat) (Submodule.subset_span hm)
    simpa using this
  · have hm : -(Pi.single l 1 : RatVector r) ∈ (coordinateGenerators r : Set (RatVector r)) := by simp [coordinateGenerators]
    have := Submodule.smul_mem _ (⟨-x l, by linarith⟩ : NonnegRat) (Submodule.subset_span hm)
    simpa using this

theorem eq_zero_of_nonneg_coordinateGenerators (r : ℕ) (w : LinearFunctional r) (hw : ∀ g ∈ coordinateGenerators r, 0 ≤ w g) : w = 0 := by
  classical
  have h1 : ∀ l, w (Pi.single l 1) = 0 := by
    intro l
    have a := hw _ (by simp [coordinateGenerators] : (Pi.single l 1 : RatVector r) ∈ coordinateGenerators r)
    have b := hw _ (by simp [coordinateGenerators] : -(Pi.single l 1 : RatVector r) ∈ coordinateGenerators r)
    rw [map_neg] at b; linarith
  ext l
  simpa using h1 l

variable {r : ℕ}

theorem smul_mem_span_of_nonneg {s : Set (RatVector r)} {v : RatVector r} (hv : v ∈ s) {t : ℚ} (ht : 0 ≤ t) :
    t • v ∈ Submodule.span NonnegRat s :=
  Submodule.smul_mem _ (⟨t, ht⟩ : NonnegRat) (Submodule.subset_span hv)

def pairCombination (φ : LinearFunctional r) (pq : RatVector r × RatVector r) : RatVector r := φ pq.1 • pq.2 - φ pq.2 • pq.1

theorem pairCombination_apply (φ ψ : LinearFunctional r) (p q : RatVector r) : ψ (pairCombination φ (p, q)) = φ p * ψ q - φ q * ψ p := by
  simp [pairCombination, smul_eq_mul]

noncomputable def doubleDescriptionStep (φ : LinearFunctional r) (G : Finset (RatVector r)) : Finset (RatVector r) := by
  classical exact G.filter (fun g => 0 ≤ φ g) ∪
    ((G.filter fun g => 0 ≤ φ g) ×ˢ (G.filter fun g => ¬ 0 ≤ φ g)).image (pairCombination φ)

theorem mem_doubleDescriptionStep_of_mem_of_nonneg (φ : LinearFunctional r) {G : Finset (RatVector r)} {p : RatVector r} (hp : p ∈ G) (h : 0 ≤ φ p) :
    p ∈ doubleDescriptionStep φ G := by
  classical simp [doubleDescriptionStep, hp, h]

theorem pairCombination_mem_doubleDescriptionStep (φ : LinearFunctional r) {G : Finset (RatVector r)} {p q : RatVector r} (hp : p ∈ G) (h : 0 ≤ φ p)
    (hq : q ∈ G) (h' : ¬ 0 ≤ φ q) : pairCombination φ (p, q) ∈ doubleDescriptionStep φ G := by
  classical
  simp only [doubleDescriptionStep, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
  exact Or.inr ⟨(p, q), ⟨⟨hp, h⟩, ⟨hq, h'⟩⟩, rfl⟩

theorem of_mem_doubleDescriptionStep (φ : LinearFunctional r) {G : Finset (RatVector r)} {g : RatVector r} (hg : g ∈ doubleDescriptionStep φ G) :
    (g ∈ G ∧ 0 ≤ φ g) ∨ ∃ p ∈ G, ∃ q ∈ G, 0 ≤ φ p ∧ ¬ 0 ≤ φ q ∧ g = pairCombination φ (p, q) := by
  classical
  simp only [doubleDescriptionStep, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hg
  rcases hg with h | ⟨⟨p, q⟩, ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, q, hq, h1, h2, rfl⟩

theorem nonneg_of_mem_doubleDescriptionStep (φ : LinearFunctional r) (L : List (LinearFunctional r)) (G : Finset (RatVector r))
    (h : ∀ g ∈ G, ∀ ψ ∈ L, 0 ≤ ψ g) : ∀ g ∈ doubleDescriptionStep φ G, ∀ ψ ∈ φ :: L, 0 ≤ ψ g := by
  intro g hg ψ hψ
  rcases of_mem_doubleDescriptionStep φ hg with ⟨hgG, hφ⟩ | ⟨p, hp, q, hq, h1, h2, rfl⟩
  · rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hφ
    · exact h g hgG ψ hψ
  · rw [pairCombination_apply]
    have h2' : φ q < 0 := not_le.mp h2
    rcases List.mem_cons.mp hψ with rfl | hψ
    · linarith [mul_comm (ψ p) (ψ q)]
    · nlinarith [h q hq ψ hψ, h p hp ψ hψ]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

end DoubleDescription

section DoubleDescriptionSpan

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

variable {r : ℕ}

theorem mem_span_doubleDescriptionStep (φ : LinearFunctional r) (G : Finset (RatVector r)) (x : RatVector r)
    (hx : x ∈ Submodule.span NonnegRat (G : Set (RatVector r))) (hφx : 0 ≤ φ x) :
    x ∈ Submodule.span NonnegRat (doubleDescriptionStep φ G : Set (RatVector r)) := by
  classical
  obtain ⟨f, -, hfx⟩ := Submodule.mem_span_finset.mp hx
  set c : RatVector r → ℚ := fun g => (f g : ℚ) with hcdef
  have hc : ∀ g, 0 ≤ c g := fun g => (f g).2
  set A := G.filter (fun g => 0 ≤ φ g) with hA
  set B := G.filter (fun g => ¬ 0 ≤ φ g) with hB
  have hsplit : x = ∑ p ∈ A, c p • p + ∑ q ∈ B, c q • q := by
    rw [hA, hB, Finset.sum_filter_add_sum_filter_not, ← hfx]; rfl
  set P := ∑ p ∈ A, c p * φ p with hPdef
  set Q := ∑ q ∈ B, c q * φ q with hQdef
  have hφ : φ x = P + Q := by
    rw [hsplit, map_add, map_sum, map_sum]; simp [smul_eq_mul, P, Q]
  have hP : 0 ≤ P := Finset.sum_nonneg fun p hp =>
    mul_nonneg (hc p) (Finset.mem_filter.mp hp).2
  have hQ : Q ≤ 0 := Finset.sum_nonpos fun q hq => by
    have := (Finset.mem_filter.mp hq).2; have := hc q; nlinarith
  have memA : ∀ p ∈ A, p ∈ (doubleDescriptionStep φ G : Set (RatVector r)) := fun p hp =>
    mem_doubleDescriptionStep_of_mem_of_nonneg φ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have memAs : ∑ p ∈ A, c p • p ∈ Submodule.span NonnegRat (doubleDescriptionStep φ G : Set (RatVector r)) :=
    Submodule.sum_mem _ fun p hp => smul_mem_span_of_nonneg (memA p hp) (hc p)
  rcases hQ.lt_or_eq with hQ | hQ
  · have hP0 : 0 < P := by linarith
    set y := ∑ p ∈ A, ∑ q ∈ B, (c p / P * c q) • pairCombination φ (p, q) with hy
    set z := ∑ p ∈ A, (c p * (1 + Q / P)) • p with hz
    have hymem : y ∈ Submodule.span NonnegRat (doubleDescriptionStep φ G : Set (RatVector r)) :=
      Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun q hq =>
        smul_mem_span_of_nonneg (pairCombination_mem_doubleDescriptionStep φ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
          (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
          (mul_nonneg (div_nonneg (hc p) hP0.le) (hc q))
    have hzmem : z ∈ Submodule.span NonnegRat (doubleDescriptionStep φ G : Set (RatVector r)) := by
      refine Submodule.sum_mem _ fun p hp => smul_mem_span_of_nonneg (memA p hp) (mul_nonneg (hc p) ?_)
      have : 0 ≤ P + Q := hφ ▸ hφx
      have : -Q / P ≤ 1 := by rw [div_le_iff₀ hP0]; linarith
      rw [neg_div] at this; linarith
    have hy' : y = (∑ p ∈ A, c p / P * φ p) • ∑ q ∈ B, c q • q
        - (∑ q ∈ B, c q * φ q) • ∑ p ∈ A, (c p / P) • p := by
      rw [hy]; exact sum_sum_smul_sub_smul_eq A B (fun p => c p / P) (fun p => φ p) c (fun q => φ q) id id
    have h1 : ∑ p ∈ A, c p / P * φ p = 1 := by
      rw [show (∑ p ∈ A, c p / P * φ p) = P / P by
        rw [hPdef, Finset.sum_div]; exact Finset.sum_congr rfl fun p _ => by ring]
      exact div_self hP0.ne'
    have hxyz : x = y + z := by
      rw [hy', h1, one_smul, hsplit, ← hQdef, Finset.smul_sum, hz]
      have : ∑ p ∈ A, (c p * (1 + Q / P)) • p - ∑ p ∈ A, Q • (c p / P) • p
          = ∑ p ∈ A, c p • p := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, ← sub_smul]; congr 1; field_simp; ring
      rw [← this]; abel
    rw [hxyz]; exact Submodule.add_mem _ hymem hzmem
  · have hB0 : ∑ q ∈ B, c q • q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have h0 := (Finset.sum_eq_zero_iff_of_nonpos (fun q hq => by
        have := (Finset.mem_filter.mp hq).2; have := hc q; nlinarith)).mp hQ q hq
      have hq' := (Finset.mem_filter.mp hq).2
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h, zero_smul]
      · exact absurd (le_of_eq h.symm) hq'
    rw [hsplit, hB0, add_zero]; exact memAs

theorem mem_span_cons_of_nonneg_doubleDescriptionStep (φ : LinearFunctional r) (L : List (LinearFunctional r)) (G : Finset (RatVector r))
    (ih : ∀ w : LinearFunctional r, (∀ g ∈ G, 0 ≤ w g) → w ∈ Submodule.span NonnegRat {ψ | ψ ∈ L})
    (w : LinearFunctional r) (hw : ∀ g ∈ doubleDescriptionStep φ G, 0 ≤ w g) : w ∈ Submodule.span NonnegRat {ψ | ψ ∈ φ :: L} := by
  classical
  set B := G.filter (fun g => ¬ 0 ≤ φ g) with hB
  set t : ℚ := B.fold max 0 (fun q => w q / φ q) with ht
  have ht0 : 0 ≤ t := (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  have htq : ∀ q ∈ B, w q / φ q ≤ t := fun q hq =>
    (Finset.le_fold_max _).mpr (Or.inr ⟨q, hq, le_rfl⟩)
  have htp : ∀ p ∈ G, 0 < φ p → t ≤ w p / φ p := by
    intro p hp hφp
    refine (Finset.fold_max_le _).mpr ⟨div_nonneg (hw p (mem_doubleDescriptionStep_of_mem_of_nonneg φ hp hφp.le)) hφp.le, ?_⟩
    intro q hq
    have hqG := (Finset.mem_filter.mp hq).1
    have hq' : φ q < 0 := not_le.mp (Finset.mem_filter.mp hq).2
    have hc := hw _ (pairCombination_mem_doubleDescriptionStep φ hp hφp.le hqG (Finset.mem_filter.mp hq).2)
    rw [pairCombination_apply] at hc
    rw [div_le_iff_of_neg hq', div_mul_eq_mul_div, div_le_iff₀ hφp]
    linarith [mul_comm (φ p) (w q), mul_comm (φ q) (w p)]
  have hrest : w - t • φ ∈ Submodule.span NonnegRat {ψ | ψ ∈ L} := by
    refine ih _ fun g hg => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases h : 0 ≤ φ g
    · rcases h.lt_or_eq with h | h
      · have := htp g hg h; rw [le_div_iff₀ h] at this; exact this
      · rw [← h, mul_zero]; exact hw g (mem_doubleDescriptionStep_of_mem_of_nonneg φ hg h.le)
    · have := htq g (Finset.mem_filter.mpr ⟨hg, h⟩)
      rwa [div_le_iff_of_neg (not_le.mp h)] at this
  have hφmem : t • φ ∈ Submodule.span NonnegRat {ψ | ψ ∈ φ :: L} :=
    Submodule.smul_mem _ (⟨t, ht0⟩ : NonnegRat) (Submodule.subset_span (List.mem_cons_self ..))
  have hsub : Submodule.span NonnegRat {ψ | ψ ∈ L} ≤ Submodule.span NonnegRat {ψ | ψ ∈ φ :: L} :=
    Submodule.span_mono fun ψ hψ => List.mem_cons_of_mem _ hψ
  have : w = t • φ + (w - t • φ) := by abel
  rw [this]; exact Submodule.add_mem _ hφmem (hsub hrest)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

end DoubleDescriptionSpan

section MinkowskiWeyl

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

theorem exists_finset_generators_of_inequalities (r : ℕ) : ∀ L : List (LinearFunctional r), ∃ G : Finset (RatVector r),
    (∀ g ∈ G, ∀ ψ ∈ L, 0 ≤ ψ g) ∧
    (∀ x, (∀ ψ ∈ L, 0 ≤ ψ x) → x ∈ Submodule.span NonnegRat (G : Set (RatVector r))) ∧
    (∀ w : LinearFunctional r, (∀ g ∈ G, 0 ≤ w g) → w ∈ Submodule.span NonnegRat {ψ | ψ ∈ L}) := by
  intro L
  induction L with
  | nil =>
    refine ⟨coordinateGenerators r, fun g _ ψ hψ => absurd hψ (List.not_mem_nil), fun x _ => mem_span_coordinateGenerators r x,
      fun w hw => ?_⟩
    rw [eq_zero_of_nonneg_coordinateGenerators r w hw]
    exact Submodule.zero_mem _
  | cons φ L ih =>
    obtain ⟨G, ha, hb, hc⟩ := ih
    refine ⟨doubleDescriptionStep φ G, nonneg_of_mem_doubleDescriptionStep φ L G ha, fun x hx => ?_, mem_span_cons_of_nonneg_doubleDescriptionStep φ L G hc⟩
    exact mem_span_doubleDescriptionStep φ G x (hb x fun ψ hψ => hx ψ (List.mem_cons_of_mem _ hψ))
      (hx φ (List.mem_cons_self ..))

end DoubleDescription

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription in
theorem farkasLemma : FarkasLemma := by
  intro r m φ u hu
  obtain ⟨G, ha, -, hc⟩ := exists_finset_generators_of_inequalities r (List.ofFn φ)
  have hG : ∀ g ∈ G, 0 ≤ u g := fun g hg =>
    hu g fun i => ha g hg (φ i) ((List.mem_ofFn' φ _).mpr ⟨i, rfl⟩)
  have hmem := hc u hG
  have hset : {ψ | ψ ∈ List.ofFn φ} = Set.range φ := Set.ext fun ψ => List.mem_ofFn' φ ψ
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hcu⟩ := hmem
  exact ⟨fun i => (c i : ℚ), fun i => (c i).2, by rw [← hcu]; rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end MinkowskiWeyl
