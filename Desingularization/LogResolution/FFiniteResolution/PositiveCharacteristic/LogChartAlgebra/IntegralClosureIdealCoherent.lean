module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

section IntegralClosureIdealValuation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def toValuationSubring (O : Subalgebra k K) (h : IsValuationSubalgebra O) : ValuationSubring K := ValuationSubring.ofSubring O.toSubring h

theorem valuation_le_one_iff {O : Subalgebra k K} (h : IsValuationSubalgebra O) {x : K} : (toValuationSubring O h).valuation x ≤ 1 ↔ x ∈ O :=
  (toValuationSubring O h).valuation_le_one_iff x

theorem smul_eq_mul {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem valuation_lt_pow_of_mem_span_pow {O R : Subalgebra k K} (h : IsValuationSubalgebra O) (hRO : R ≤ O) {I : Set K} {f : K} (hf : f ≠ 0)
    (hI : ∀ x ∈ I, (toValuationSubring O h).valuation x < (toValuationSubring O h).valuation f) :
    ∀ j, 1 ≤ j → ∀ c ∈ (Submodule.span R I ^ j : Submodule R K), (toValuationSubring O h).valuation c < (toValuationSubring O h).valuation f ^ j := by
  set v := (toValuationSubring O h).valuation
  have vf : v f ≠ 0 := (Valuation.ne_zero_iff v).2 hf
  let B : ℕ → Submodule R K := fun j =>
    { carrier := {c | v c < v f ^ j}
      add_mem' := fun ha hb => v.map_add_lt ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]; exact zero_lt_iff.2 (pow_ne_zero _ vf)
      smul_mem' := fun r c hc => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hc ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((valuation_le_one_iff h).2 (hRO r.2))) hc }
  have hB1 : Submodule.span R I ≤ B 1 := span_le.2 fun x hx => by
    show v x < v f ^ 1
    rw [pow_one]; exact hI x hx
  have hBm : ∀ a b, B a * B b ≤ B (a + b) := fun a b => mul_le.2 fun x hx y hy => by
    show v (x * y) < v f ^ (a + b)
    have hx' : v x < v f ^ a := hx
    have hy' : v y < v f ^ b := hy
    rw [map_mul, pow_add]
    calc v x * v y ≤ v x * v f ^ b := by gcongr
      _ < v f ^ a * v f ^ b := mul_lt_mul_of_pos_right hx' (zero_lt_iff.2 (pow_ne_zero _ vf))
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro c hc; rw [pow_one] at hc; exact hB1 hc
  | succ n hn ih =>
    intro c hc
    rw [pow_succ] at hc
    exact hBm n 1 (mul_le_mul' (fun x hx => ih x hx) hB1 hc)

theorem ne_zero_and_valuation_lt_of_not_mem_spanIn {O : Subalgebra k K} (h : IsValuationSubalgebra O) {I : Set K} {f : K} (hn : f ∉ spanIn O I) :
    f ≠ 0 ∧ ∀ x ∈ I, (toValuationSubring O h).valuation x < (toValuationSubring O h).valuation f := by
  set v := (toValuationSubring O h).valuation
  have f0 : f ≠ 0 := fun e => hn (e ▸ (Submodule.span O I).zero_mem)
  refine ⟨f0, fun x hx => ?_⟩
  by_contra hle
  push Not at hle
  have vf : v f ≠ 0 := (Valuation.ne_zero_iff v).2 f0
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hle
    exact vf (le_antisymm hle zero_le)
  have vx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 x0
  have hO : f / x ∈ O := (valuation_le_one_iff h).1 (by rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 vx)).2 hle)
  apply hn
  have e : f = (⟨f / x, hO⟩ : O) • x := by rw [smul_eq_mul]; simp [div_mul_cancel₀ _ x0]
  rw [e]; exact (Submodule.span O I).smul_mem _ (subset_span hx)

theorem mem_spanIn_of_mem_integralClosureIdeal {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) {O : Subalgebra k K}
    (h : IsValuationSubalgebra O) (hRO : R ≤ O) : f ∈ spanIn O I := by
  by_contra hn
  obtain ⟨f0, hI⟩ := ne_zero_and_valuation_lt_of_not_mem_spanIn h hn
  set v := (toValuationSubring O h).valuation
  have vf : v f ≠ 0 := (Valuation.ne_zero_iff v).2 f0
  obtain ⟨n, c, hn0, hc, he⟩ := hf
  have hlt : v (f ^ n) < v f ^ n := by
    have e2 : f ^ n = - ∑ i ∈ Finset.range n, c (n - i) * f ^ i := eq_neg_of_add_eq_zero_left he
    rw [e2, Valuation.map_neg]
    refine v.map_sum_lt (pow_ne_zero _ vf) fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hb := valuation_lt_pow_of_mem_span_pow h hRO f0 hI (n - i) (by omega) (c (n - i)) (hc (n - i))
    rw [map_mul, map_pow]
    calc v (c (n - i)) * v f ^ i < v f ^ (n - i) * v f ^ i :=
          mul_lt_mul_of_pos_right hb (zero_lt_iff.2 (pow_ne_zero _ vf))
      _ = v f ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

end IntegralClosureIdealValuation

section AffineBlowup

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def spanQuotients (R : Subalgebra k K) (I : Set K) (f : K) : Submodule R K := Submodule.span R ((fun x => x / f) '' I)

def affineBlowupPositivePart (R : Subalgebra k K) (I : Set K) (f : K) : Submodule R K := ⨆ i : ℕ, spanQuotients R I f ^ (i + 1)

def affineBlowup (R : Subalgebra k K) (I : Set K) (f : K) : Subalgebra k K :=
  Algebra.adjoin k ((R : Set K) ∪ (fun x => x / f) '' I)

theorem pow_mul_mem_span_pow_of_mem_spanQuotients_pow {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ≠ 0) :
    ∀ m : ℕ, ∀ x ∈ spanQuotients R I f ^ m, f ^ m * x ∈ (Submodule.span R I ^ m : Submodule R K) := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    have h1 : spanQuotients R I f ≤ (Submodule.span R I).comap (LinearMap.mulLeft R f) :=
      Submodule.span_le.2 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        show f * (x / f) ∈ Submodule.span R I
        rw [mul_div_cancel₀ _ hf]; exact Submodule.subset_span hx
    have h2 : spanQuotients R I f ^ m * spanQuotients R I f ≤
        (Submodule.span R I ^ (m + 1)).comap (LinearMap.mulLeft R (f ^ (m + 1))) :=
      Submodule.mul_le.2 fun a ha b hb => by
        show f ^ (m + 1) * (a * b) ∈ (Submodule.span R I ^ (m + 1) : Submodule R K)
        have e : f ^ (m + 1) * (a * b) = (f ^ m * a) * (f * b) := by ring
        rw [e, pow_succ]
        exact Submodule.mul_mem_mul (ih a ha) (h1 hb)
    exact h2 hx

theorem spanQuotients_le_affineBlowupPositivePart (R : Subalgebra k K) (I : Set K) (f : K) : spanQuotients R I f ≤ affineBlowupPositivePart R I f := by
  have := le_iSup (fun i : ℕ => spanQuotients R I f ^ (i + 1)) 0
  unfold affineBlowupPositivePart; simpa using this

theorem affineBlowupPositivePart_mul_self_le (R : Subalgebra k K) (I : Set K) (f : K) : affineBlowupPositivePart R I f * affineBlowupPositivePart R I f ≤ affineBlowupPositivePart R I f := by
  unfold affineBlowupPositivePart
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [← pow_add]
  exact le_iSup_of_le (i + j + 1) (by rw [show i + 1 + (j + 1) = i + j + 1 + 1 by omega])

theorem one_sup_mul_sup_affineBlowupPositivePart_le (R : Subalgebra k K) (I : Set K) (f : K) {N : Submodule R K} (hN : N ≤ 1) :
    (1 ⊔ affineBlowupPositivePart R I f) * (N ⊔ affineBlowupPositivePart R I f) ≤ N ⊔ affineBlowupPositivePart R I f := by
  rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, one_mul, one_mul]
  refine sup_le le_rfl (sup_le ?_ ((affineBlowupPositivePart_mul_self_le R I f).trans le_sup_right))
  exact (mul_le_mul' le_rfl hN).trans (by rw [mul_one]; exact le_sup_right)

theorem mem_one_sup_affineBlowupPositivePart {R : Subalgebra k K} {I : Set K} {f : K} {y : K} (hy : y ∈ affineBlowup R I f) :
    y ∈ (1 ⊔ affineBlowupPositivePart R I f : Submodule R K) := by
  have h1 : ∀ x ∈ R, x ∈ (1 ⊔ affineBlowupPositivePart R I f : Submodule R K) := fun x hx =>
    Submodule.mem_sup_left (Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩)
  have TT' := one_sup_mul_sup_affineBlowupPositivePart_le R I f (N := 1) le_rfl
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact h1 x hx
    · exact Submodule.mem_sup_right (spanQuotients_le_affineBlowupPositivePart R I f (Submodule.subset_span hx))
  | algebraMap c => exact h1 _ (R.algebraMap_mem c)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact TT' (Submodule.mul_mem_mul hx hy)

def affineBlowupIdeal (R : Subalgebra k K) (I : Set K) (f : K) (N : Set K) : Ideal (affineBlowup R I f) :=
  Ideal.span {y : affineBlowup R I f | (y : K) ∈ (fun x => x / f) '' I ∪ N}

theorem mem_span_sup_affineBlowupPositivePart {R : Subalgebra k K} {I : Set K} {f : K} {N : Set K} (hN : N ⊆ (R : Set K)) {y : affineBlowup R I f}
    (hy : y ∈ affineBlowupIdeal R I f N) : (y : K) ∈ (Submodule.span R N ⊔ affineBlowupPositivePart R I f : Submodule R K) := by
  have hN1 : Submodule.span R N ≤ 1 :=
    Submodule.span_le.2 fun x hx => Submodule.mem_one.2 ⟨⟨x, hN hx⟩, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases (hx : (x : K) ∈ (fun x => x / f) '' I ∪ N) with hx | hx
    · exact Submodule.mem_sup_right (spanQuotients_le_affineBlowupPositivePart R I f (Submodule.subset_span hx))
    · exact Submodule.mem_sup_left (Submodule.subset_span hx)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    show (a : K) * (x : K) ∈ _
    exact one_sup_mul_sup_affineBlowupPositivePart_le R I f hN1 (Submodule.mul_mem_mul (mem_one_sup_affineBlowupPositivePart a.2) hx)

theorem exists_pow_mul_eq_sum_of_mem_positivePart {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ≠ 0) {q : K} (hq : q ∈ affineBlowupPositivePart R I f) :
    ∃ n : ℕ, ∃ c : ℕ → K, (∀ i, c i ∈ (Submodule.span R I ^ i : Submodule R K)) ∧
      f ^ n * q = ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
  have hP : ∃ n : ℕ, ∃ g : ℕ → K, (∀ i, g i ∈ spanQuotients R I f ^ (i + 1)) ∧ (∀ i, n ≤ i → g i = 0) ∧
      q = ∑ i ∈ Finset.range n, g i := by
    refine Submodule.iSup_induction (fun i : ℕ => spanQuotients R I f ^ (i + 1))
      (motive := fun q => ∃ n : ℕ, ∃ g : ℕ → K, (∀ i, g i ∈ spanQuotients R I f ^ (i + 1)) ∧ (∀ i, n ≤ i → g i = 0) ∧
        q = ∑ i ∈ Finset.range n, g i) hq ?_ ?_ ?_
    · intro m x hx
      refine ⟨m + 1, fun i => if i = m then x else 0, fun i => ?_, fun i hi => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · subst h; exact hx
        · exact Submodule.zero_mem _
      · dsimp only; rw [if_neg (by omega)]
      · simp
    · exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, fun _ _ => rfl, by simp⟩
    · rintro x y ⟨n1, g1, a1, b1, rfl⟩ ⟨n2, g2, a2, b2, rfl⟩
      refine ⟨max n1 n2, g1 + g2, fun i => Submodule.add_mem _ (a1 i) (a2 i), fun i hi => ?_, ?_⟩
      · simp [b1 i (by omega), b2 i (by omega)]
      · rw [Pi.add_def, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi =>
            b1 i (by simpa using hi)
        · exact Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi =>
            b2 i (by simpa using hi)
  obtain ⟨n, g, hg, -, rfl⟩ := hP
  refine ⟨n, fun j => if j = 0 then 0 else f ^ j * g (j - 1), fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact Submodule.zero_mem _
    · have h' := hg (j - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at h'
      exact pow_mul_mem_span_pow_of_mem_spanQuotients_pow hf j _ h'
  · rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    dsimp only
    rw [if_neg (by omega), show n - i - 1 = n - 1 - i by omega]
    rw [show f ^ n = f ^ (n - i) * f ^ i by rw [← pow_add, Nat.sub_add_cancel hi'.le]]
    ring

theorem zero_mem_integralClosureIdeal (R : Subalgebra k K) (I : Set K) : (0 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I :=
  ⟨1, fun _ => 0, one_pos, fun _ => Submodule.zero_mem _, by simp⟩

theorem affineBlowupIdeal_ne_top_of_not_mem {R : Subalgebra k K} {I : Set K} {f : K} {N : Set K} (hN : N ⊆ (R : Set K))
    (hu : ∀ e ∈ Submodule.span R N, IsUnitIn R (1 - e)) (hf : f ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) : affineBlowupIdeal R I f N ≠ ⊤ := by
  intro hJ
  have f0 : f ≠ 0 := fun e => hf (e ▸ zero_mem_integralClosureIdeal R I)
  have h1 := mem_span_sup_affineBlowupPositivePart hN (hJ ▸ Submodule.mem_top : (1 : affineBlowup R I f) ∈ affineBlowupIdeal R I f N)
  obtain ⟨e, he, q, hq, hsum⟩ := Submodule.mem_sup.1 h1
  have hsum' : e + q = 1 := by simpa using hsum
  have hU := hu e he
  have hqe : q = 1 - e := by linear_combination hsum'
  obtain ⟨n, c, hc, heq⟩ := exists_pow_mul_eq_sum_of_mem_positivePart f0 hq
  apply hf
  have u0 : (1 - e) ≠ 0 := hU.2.1
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty] at heq
      exact absurd (hqe ▸ heq) u0
    · exact h
  refine ⟨n, fun j => -((1 - e)⁻¹ * c j), n0, fun j => ?_, ?_⟩
  · have := Submodule.smul_mem _ (⟨(1 - e)⁻¹, hU.2.2⟩ : R) (hc j)
    exact Submodule.neg_mem _ this
  · have : ∑ i ∈ Finset.range n, -((1 - e)⁻¹ * c (n - i)) * f ^ i = -((1 - e)⁻¹ * (f ^ n * q)) := by
      rw [heq, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hqe, mul_comm (f ^ n), ← mul_assoc, inv_mul_cancel₀ u0, one_mul]
    ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

end AffineBlowup

section IntegralClosureIdealValuativeCriterion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_nonUnitsIn_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {y : A} (hy : y ∈ p) :
    (y : K) ∈ nonUnitsIn (localizationAt A p) := by
  refine ⟨le_localizationAt A p y.2, fun hU => ?_⟩
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hp).1 hU.2.2
  have b0 := coe_ne_zero_of_notMem hb
  have y0 := hU.2.1
  have hba : b = a * y := Subtype.ext (by
    show (b : K) = (a : K) * (y : K)
    rw [eq_div_iff b0] at e
    rw [← e, mul_comm, ← mul_assoc, mul_inv_cancel₀ y0, one_mul])
  exact hb (hba ▸ p.mul_mem_left a hy)

theorem valuation_lt_one_of_mem_nonUnitsIn {O : Subalgebra k K} (h : IsValuationSubalgebra O) {x : K} (hx : x ∈ nonUnitsIn O) :
    (toValuationSubring O h).valuation x < 1 := by
  rcases lt_or_eq_of_le ((valuation_le_one_iff h).2 hx.1) with h1 | h1
  · exact h1
  · exfalso
    apply hx.2
    have x0 : x ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hx.1, x0, (valuation_le_one_iff h).1 ?_⟩
    rw [map_inv₀, h1, inv_one]

theorem exists_isValuationSubalgebra_not_mem_spanIn (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I : Set K} {f : K} {N : Set K}
    (hN : N ⊆ (R : Set K)) (hu : ∀ e ∈ Submodule.span R N, IsUnitIn R (1 - e)) (hf : f ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) :
    ∃ O, IsValuationSubalgebra O ∧ R ≤ O ∧ (∀ x ∈ N, x ∈ nonUnitsIn O) ∧ f ∉ spanIn O I := by
  have f0 : f ≠ 0 := fun e => hf (e ▸ zero_mem_integralClosureIdeal R I)
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ (affineBlowupIdeal_ne_top_of_not_mem hN hu hf)
  have hMp := hM.isPrime
  have hP : localizationAt (affineBlowup R I f) M ∈ spec (affineBlowup R I f) := ⟨M, hMp, rfl⟩
  obtain ⟨O, hO, hdom⟩ := hB.val_ex ((hB.spec_iff.1 hP).1)
  have hCO : affineBlowup R I f ≤ O := (le_localizationAt _ M).trans hdom.1
  have hRC : R ≤ affineBlowup R I f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hgen : ∀ y : affineBlowup R I f, (y : K) ∈ (fun x => x / f) '' I ∪ N → (y : K) ∈ nonUnitsIn O := fun y hy =>
    hdom.2 (mem_nonUnitsIn_localizationAt hMp (hJM (Ideal.subset_span (show y ∈ {y : affineBlowup R I f | (y : K) ∈ _} from hy))))
  refine ⟨O, hO, hRC.trans hCO, fun x hx => hgen ⟨x, hRC (hN hx)⟩ (Or.inr hx), fun hfO => ?_⟩
  have hI : ∀ x ∈ I, (toValuationSubring O hO).valuation x < (toValuationSubring O hO).valuation f := by
    intro x hx
    have hxC : x / f ∈ affineBlowup R I f := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    have := valuation_lt_one_of_mem_nonUnitsIn hO (hgen ⟨x / f, hxC⟩ (Or.inl ⟨x, hx, rfl⟩))
    rw [map_div₀] at this
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 f0))).1 this
  have := valuation_lt_pow_of_mem_span_pow hO le_rfl f0 hI 1 le_rfl f (by rw [pow_one]; exact hfO)
  rw [pow_one] at this
  exact lt_irrefl _ this

theorem mem_integralClosureIdeal_iff_forall_valuation (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I : Set K} {f : K} :
    f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ spanIn O I := by
  refine ⟨fun hf O hO hRO => mem_spanIn_of_mem_integralClosureIdeal hf hO hRO, fun h => by_contra fun hf => ?_⟩
  have hu : ∀ e ∈ Submodule.span R (∅ : Set K), IsUnitIn R (1 - e) := by
    intro e he
    rw [Submodule.span_empty, Submodule.mem_bot] at he
    subst he
    rw [sub_zero]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  obtain ⟨O, hO, hRO, -, hn⟩ := exists_isValuationSubalgebra_not_mem_spanIn hB (Set.empty_subset _) hu hf
  exact hn (h O hO hRO)

theorem mem_integralClosureIdeal_iff_forall_dominates (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I : Set K} {f : K} (hR : IsLocalSubalgebra R) :
    f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → Dominates O R → f ∈ spanIn O I := by
  refine ⟨fun hf O hO hd => mem_spanIn_of_mem_integralClosureIdeal hf hO hd.1, fun h => by_contra fun hf => ?_⟩
  have hu : ∀ e ∈ Submodule.span R (nonUnitsIn R), IsUnitIn R (1 - e) := by
    intro e he
    have he' : e ∈ nonUnitsIn R := by rw [← hB.nonU_add hR]; exact he
    exact (hR e he'.1).resolve_left he'.2
  obtain ⟨O, hO, hRO, hN, hn⟩ := exists_isValuationSubalgebra_not_mem_spanIn hB (N := nonUnitsIn R) (fun x hx => hx.1) hu hf
  exact hn (h O hO ⟨hRO, hN⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

end IntegralClosureIdealValuativeCriterion

section IntegralClosureIdealOperations

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_of_mem_span_of_subset {R O : Subalgebra k K} (hRO : R ≤ O) {S : Set K} {P : Submodule O K} (h : S ⊆ P) :
    ∀ x ∈ Submodule.span R S, x ∈ P := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact P.zero_mem
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | smul r x _ hx => exact P.smul_mem (⟨r, hRO r.2⟩ : O) hx

theorem integralClosureIdeal_subset_spanIn {R O : Subalgebra k K} (hO : IsValuationSubalgebra O) (hRO : R ≤ O) (I : Set K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ⊆ spanIn O I := fun _ hf => mem_spanIn_of_mem_integralClosureIdeal hf hO hRO

theorem spanIn_integralClosureIdeal_eq_and_idem (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I : Set K} :
    spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ∧ spanIn R I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  have h3 : spanIn R I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := fun x hx =>
    (mem_integralClosureIdeal_iff_forall_valuation hB).2 fun O hO hRO => mem_of_mem_span_of_subset hRO Submodule.subset_span x hx
  refine ⟨Set.Subset.antisymm (fun x hx => (mem_integralClosureIdeal_iff_forall_valuation hB).2 fun O hO hRO =>
      mem_of_mem_span_of_subset hRO (integralClosureIdeal_subset_spanIn hO hRO I) x hx) (fun x hx => Submodule.subset_span hx), ?_, h3, ?_⟩
  · ext f
    rw [mem_integralClosureIdeal_iff_forall_valuation hB, mem_integralClosureIdeal_iff_forall_valuation hB]
    refine forall_congr' fun O => forall_congr' fun _ => forall_congr' fun hRO => ?_
    unfold spanIn
    rw [span_span_of_le hRO]
  · ext f
    rw [mem_integralClosureIdeal_iff_forall_valuation hB, mem_integralClosureIdeal_iff_forall_valuation hB]
    refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hRO => ?_
    have e : Submodule.span O (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) = Submodule.span O I :=
      le_antisymm (Submodule.span_le.2 (integralClosureIdeal_subset_spanIn hO hRO I))
        (Submodule.span_mono fun x hx => h3 (Submodule.subset_span hx))
    unfold spanIn
    rw [e]

theorem integralClosureIdeal_mono (hB : SubalgebraSpecProperties k) {R R' : Subalgebra k K} {I I' : Set K} (hR : R ≤ R') (hI : I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' I') :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' I' := fun f hf => (mem_integralClosureIdeal_iff_forall_valuation hB).2 fun O hO hRO =>
  Submodule.span_le.2 (fun x hx => integralClosureIdeal_subset_spanIn hO hRO I' (hI hx)) (mem_spanIn_of_mem_integralClosureIdeal hf hO (hR.trans hRO))

theorem mul_mem_integralClosureIdeal_mul (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I J : Set K} {f g : K} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I)
    (hg : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R J) :
    f * g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  refine (mem_integralClosureIdeal_iff_forall_valuation hB).2 fun O hO hRO => ?_
  have h := Submodule.mul_mem_mul (mem_spanIn_of_mem_integralClosureIdeal hf hO hRO) (mem_spanIn_of_mem_integralClosureIdeal hg hO hRO)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact Submodule.mul_mem_mul (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem span_span_pow_eq_span_pow {R O : Subalgebra k K} (hRO : R ≤ O) (I : Set K) (n : ℕ) :
    Submodule.span O ((Submodule.span R I ^ n : Submodule R K) : Set K) = Submodule.span O I ^ n := by
  rw [Submodule.span_pow, span_span_of_le hRO, Submodule.span_pow]

theorem pow_mem_integralClosureIdeal_pow_iff (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I : Set K} {f : K} {n : ℕ} (hn : 0 < n) :
    f ^ n ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  rw [mem_integralClosureIdeal_iff_forall_valuation hB, mem_integralClosureIdeal_iff_forall_valuation hB]
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hRO => ?_
  show f ^ n ∈ Submodule.span O _ ↔ f ∈ Submodule.span O I
  rw [span_span_pow_eq_span_pow hRO]
  refine ⟨fun h => by_contra fun hn' => ?_, fun h => Submodule.pow_mem_pow _ h n⟩
  obtain ⟨f0, hI⟩ := ne_zero_and_valuation_lt_of_not_mem_spanIn hO hn'
  have := valuation_lt_pow_of_mem_span_pow hO le_rfl f0 hI n hn _ h
  rw [map_pow] at this
  exact lt_irrefl _ this

theorem isValuationSubalgebra_top : IsValuationSubalgebra (⊤ : Subalgebra k K) := fun _ => Or.inl trivial

theorem integralClosureIdeal_singleton_of_isNormal (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {g : K} (hR : IsNormal R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {g} = spanIn R {g} := by
  refine Set.Subset.antisymm (fun f hf => ?_) (spanIn_integralClosureIdeal_eq_and_idem hB).2.2.1
  by_cases g0 : g = 0
  · subst g0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_spanIn_of_mem_integralClosureIdeal hf isValuationSubalgebra_top le_top)
    rw [smul_zero] at ha
    subst ha
    exact (Submodule.span R {(0 : K)}).zero_mem
  · have hint : IsIntegral R (f / g) := hB.normal_val.2 fun O hO hRO => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_spanIn_of_mem_integralClosureIdeal hf hO hRO)
      rw [← ha, smul_eq_mul, mul_div_cancel_right₀ _ g0]
      exact a.2
    have hfg := hR _ hint
    refine Submodule.mem_span_singleton.2 ⟨⟨f / g, hfg⟩, ?_⟩
    rw [smul_eq_mul]
    exact div_mul_cancel₀ f g0

theorem pow_le_self_of_le_one {R : Subalgebra k K} {P : Submodule R K} (h : P ≤ 1) :
    ∀ m : ℕ, 1 ≤ m → P ^ m ≤ P := by
  intro m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_succ']
  calc P * P ^ m ≤ P * 1 := mul_le_mul' le_rfl (pow_le_one' h m)
    _ = P := mul_one P

theorem integralClosureIdeal_subset_radicalIn (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} {I : Set K} (hR : IsNormal R) (hI : I ⊆ R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ⊆ radicalIn R I := by
  intro f hf
  have hfR : f ∈ R := hR _ (hB.normal_val.2 fun O hO hRO =>
    Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (fun x hx => hRO (hI hx)) f (mem_spanIn_of_mem_integralClosureIdeal hf hO hRO))
  refine ⟨hfR, ?_⟩
  obtain ⟨n, c, _, hc, he⟩ := hf
  refine ⟨n, ?_⟩
  have hle : Submodule.span R I ≤ 1 :=
    Submodule.span_le.2 fun x hx => Submodule.mem_one.2 ⟨⟨x, hI hx⟩, rfl⟩
  rw [eq_neg_of_add_eq_zero_left he]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hc' := pow_le_self_of_le_one hle (n - i) (by omega) (hc (n - i))
  have := Submodule.smul_mem _ (⟨f ^ i, pow_mem hfR i⟩ : R) hc'
  rw [smul_eq_mul, mul_comm] at this
  exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

end IntegralClosureIdealOperations

section IntegralClosureIdealCoherent

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_prod {R : Subalgebra k K} {s : Finset ℕ} {b : ℕ → K} (h : ∀ j ∈ s, IsUnitIn R (b j)) :
    IsUnitIn R (∏ j ∈ s, b j) := by
  refine ⟨Subalgebra.prod_mem R fun j hj => (h j hj).1,
    Finset.prod_ne_zero_iff.2 fun j hj => (h j hj).2.1, ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact Subalgebra.prod_mem R fun j hj => (h j hj).2.2

theorem integralClosureIdeal_eq_spanIn_of_isLocalizationOf (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} {I : Set K} (h : IsLocalizationOf A R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A I) := by
  refine Set.Subset.antisymm (fun f hf => ?_) ?_
  · obtain ⟨n, c, hn, hc, he⟩ := hf
    have hb : ∀ j, ∃ b ∈ A, IsUnitIn R b ∧ b * c j ∈ spanIn A (I ^ j) := fun j => by
      have h' : c j ∈ spanIn R (I ^ j) := by
        have := hc j; rw [Submodule.span_pow] at this; exact this
      exact (hB.span_loc h).1 h'
    choose b hbA hbU hbc using hb
    set B := ∏ j ∈ Finset.range (n + 1), b j with hBdef
    have hBA : B ∈ A := Subalgebra.prod_mem A fun j _ => hbA j
    have hBU : IsUnitIn R B := isUnitIn_prod fun j _ => hbU j
    have hcB : ∀ j, 1 ≤ j → j ≤ n → B ^ j * c j ∈ (Submodule.span A I ^ j : Submodule A K) := by
      intro j h1 h2
      have hj : j ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      have e : B ^ j * c j =
          (B ^ (j - 1) * ∏ l ∈ (Finset.range (n + 1)).erase j, b l) * (b j * c j) := by
        rw [show B ^ j = B ^ (j - 1) * B by rw [← pow_succ, Nat.sub_add_cancel h1]]
        rw [hBdef, ← Finset.mul_prod_erase _ b hj]
        ring
      rw [e, Submodule.span_pow]
      have hm : B ^ (j - 1) * ∏ l ∈ (Finset.range (n + 1)).erase j, b l ∈ A :=
        A.mul_mem (A.pow_mem hBA _) (Subalgebra.prod_mem A fun l _ => hbA l)
      exact Submodule.smul_mem _ (⟨_, hm⟩ : A) (hbc j)
    have hBf : B * f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A I := by
      refine ⟨n, fun j => if 1 ≤ j ∧ j ≤ n then B ^ j * c j else 0, hn, fun j => ?_, ?_⟩
      · dsimp only
        split_ifs with h0
        · exact hcB j h0.1 h0.2
        · exact Submodule.zero_mem _
      · have hs : ∑ i ∈ Finset.range n,
            (fun j => if 1 ≤ j ∧ j ≤ n then B ^ j * c j else 0) (n - i) * (B * f) ^ i
            = B ^ n * ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          dsimp only
          rw [if_pos ⟨by omega, by omega⟩, mul_pow]
          rw [show B ^ n = B ^ (n - i) * B ^ i by rw [← pow_add, Nat.sub_add_cancel hi'.le]]
          ring
        rw [hs, mul_pow, ← mul_add, he, mul_zero]
    have e : f = (⟨B⁻¹, hBU.2.2⟩ : R) • (B * f) := by
      rw [smul_eq_mul]; exact (inv_mul_cancel_left₀ hBU.2.1 f).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hBf)
  · intro x hx
    rw [← (spanIn_integralClosureIdeal_eq_and_idem hB (R := R) (I := I)).1]
    exact Submodule.span_mono (integralClosureIdeal_mono hB h.1 fun y hy =>
      (spanIn_integralClosureIdeal_eq_and_idem hB).2.2.1 (Submodule.subset_span hy)) hx

theorem isCoherentIdeal_integralClosureIdeal (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : IsCoherentIdeal W (integralClosureIdeal J) := by
  intro A hA hAW
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, hf0⟩, hJS⟩ := hJ A hA hAW
  have hN : IsNormal A := hA.2.2
  have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S ⊆ A := fun x hx => (integralClosureIdeal_subset_radicalIn hB hN hSA hx).1
  obtain ⟨T, hTS, hTf, hTe⟩ := hB.fin_span (hB.chart hA).1 hsub
  have hTe' : (Submodule.span A T : Set K) = Submodule.span A (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S) := hTe
  refine ⟨T, hTf, hTS.trans hsub, ?_, fun R hR => ?_⟩
  · by_contra hc
    push Not at hc
    have h0 : f0 ∈ spanIn A T := by
      rw [hTe, (spanIn_integralClosureIdeal_eq_and_idem hB).1]; exact (spanIn_integralClosureIdeal_eq_and_idem hB).2.2.1 (Submodule.subset_span hf0S)
    have h0' : f0 ∈ Submodule.span A T := h0
    rw [Submodule.span_eq_bot.2 hc] at h0'
    exact hf0 ((Submodule.mem_bot A).1 h0')
  · have hloc := (hB.spec_iff.1 hR).2
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) = spanIn R T
    rw [hJS R hR, (spanIn_integralClosureIdeal_eq_and_idem hB).2.1, integralClosureIdeal_eq_spanIn_of_isLocalizationOf hB hloc]
    unfold spanIn
    rw [← span_span_of_le hloc.1 (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S), ← span_span_of_le hloc.1 T, hTe']

theorem toFun_pow {w : SeminormPoint k K} {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow hx n, pow_succ]

theorem toFun_neg {w : SeminormPoint k K} {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have hm : (-1 : K) ∈ w.R := neg_mem (one_mem _)
  have h1 : w.v (-1) = 1 := by
    have e := w.mul (-1) hm (-1) hm
    rw [neg_one_mul, neg_neg, w.one] at e
    nlinarith [w.nonneg (-1)]
  rw [neg_eq_neg_one_mul, w.mul _ hm _ hx, h1, one_mul]

theorem toFun_sum_lt {w : SeminormPoint k K} {M : ℝ} (hM : 0 < M) (hv0 : w.v 0 = 0) {s : Finset ℕ} {F : ℕ → K}
    (h : ∀ i ∈ s, F i ∈ w.R ∧ w.v (F i) < M) : (∑ i ∈ s, F i) ∈ w.R ∧ w.v (∑ i ∈ s, F i) < M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [hv0, hM]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨add_mem h1.1 h2.1, lt_of_le_of_lt (w.add _ h1.1 _ h2.1) (max_lt h1.2 h2.2)⟩

theorem toFun_le_pow_of_mem_span_pow {R : Subalgebra k K} {w : SeminormPoint k K} (c : w.HasCenterOn R) {I : Set K} (hI : I ⊆ w.R) {t : ℝ}
    (ht : 0 ≤ t) (hv : ∀ g ∈ I, w.v g ≤ t) :
    ∀ j : ℕ, ∀ x ∈ (Submodule.span R I ^ j : Submodule R K), x ∈ w.R ∧ w.v x ≤ t ^ j := by
  have hv0 := toFun_zero c
  let B : ℕ → Submodule R K := fun j =>
    { carrier := {x | x ∈ w.R ∧ w.v x ≤ t ^ j}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, (w.add _ ha.1 _ hb.1).trans (max_le ha.2 hb.2)⟩
      zero_mem' := ⟨zero_mem _, by rw [hv0]; exact pow_nonneg ht j⟩
      smul_mem' := fun r x hx => by
        refine ⟨mul_mem (c.1 r.2) hx.1, ?_⟩
        show w.v ((r : K) * x) ≤ t ^ j
        rw [w.mul _ (c.1 r.2) _ hx.1]
        calc w.v r * w.v x ≤ 1 * w.v x := mul_le_mul_of_nonneg_right (c.2 _ r.2).1 (w.nonneg _)
          _ ≤ t ^ j := by rw [one_mul]; exact hx.2 }
  have h0 : (1 : Submodule R K) ≤ B 0 := fun x hx => by
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact ⟨c.1 r.2, by rw [pow_zero]; exact (c.2 _ r.2).1⟩
  have h1 : Submodule.span R I ≤ B 1 :=
    Submodule.span_le.2 fun x hx => ⟨hI hx, by rw [pow_one]; exact hv x hx⟩
  have hm : ∀ a b, B a * B b ≤ B (a + b) := fun a b => Submodule.mul_le.2 fun x hx y hy => by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    show w.v (x * y) ≤ t ^ (a + b)
    rw [w.mul _ hx.1 _ hy.1, pow_add]
    exact mul_le_mul hx.2 hy.2 (w.nonneg _) (pow_nonneg ht _)
  intro j
  induction j with
  | zero => intro x hx; rw [pow_zero] at hx; exact h0 hx
  | succ j ih =>
    intro x hx
    rw [pow_succ] at hx
    exact hm j 1 (mul_le_mul' (fun y hy => ih y hy) h1 hx)

theorem toFun_le_of_mem_integralClosureIdeal {R : Subalgebra k K} {I : Set K} {f : K} {w : SeminormPoint k K} {t : ℝ} (c : w.HasCenterOn R)
    (hI : I ⊆ w.R) (hf : f ∈ w.R) (hfi : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) (ht : 0 ≤ t) (hv : ∀ g ∈ I, w.v g ≤ t) :
    w.v f ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, cc, hn, hc, he⟩ := hfi
  have hv0 := toFun_zero c
  have hpos : 0 < w.v f := lt_of_le_of_lt ht hlt
  have hb := toFun_le_pow_of_mem_span_pow c hI ht hv
  have hsum := toFun_sum_lt (w := w) (M := w.v f ^ n) (pow_pos hpos n) hv0 (s := Finset.range n)
    (F := fun i => cc (n - i) * f ^ i) fun i hi => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨h1, h2⟩ := hb (n - i) _ (hc (n - i))
      refine ⟨mul_mem h1 (pow_mem hf i), ?_⟩
      rw [w.mul _ h1 _ (pow_mem hf i), toFun_pow hf i]
      calc w.v (cc (n - i)) * w.v f ^ i ≤ t ^ (n - i) * w.v f ^ i :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg (w.nonneg _) _)
        _ < w.v f ^ (n - i) * w.v f ^ i :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt ht (by omega)) (pow_pos hpos _)
        _ = w.v f ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have e2 : f ^ n = - ∑ i ∈ Finset.range n, cc (n - i) * f ^ i := eq_neg_of_add_eq_zero_left he
  have := hsum.2
  rw [← toFun_neg hsum.1, ← e2, toFun_pow hf] at this
  exact lt_irrefl _ this

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

end IntegralClosureIdealCoherent
