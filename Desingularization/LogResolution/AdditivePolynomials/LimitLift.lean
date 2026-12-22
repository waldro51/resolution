module

public import Desingularization.LogResolution.AdditivePolynomials.ValuedFieldEmbedding
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.PowerSeries.Restricted

@[expose] public section

section CoeffNormBound

open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffNormLe (c : ℝ) (f : PowerSeries P) : Prop := ∀ m, ‖PowerSeries.coeff m f‖ ≤ c

theorem CoeffNormLe.mono {c d : ℝ} {f : PowerSeries P} (h : CoeffNormLe c f) (hcd : c ≤ d) : CoeffNormLe d f :=
  fun m => (h m).trans hcd

theorem CoeffNormLe.nonneg {c : ℝ} {f : PowerSeries P} (h : CoeffNormLe c f) : 0 ≤ c := (norm_nonneg _).trans (h 0)

theorem coeffNormLe_zero {c : ℝ} (hc : 0 ≤ c) : CoeffNormLe c (0 : PowerSeries P) := fun m => by simpa using hc

theorem CoeffNormLe.add {c : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe c f) (hg : CoeffNormLe c g) : CoeffNormLe c (f + g) := fun m => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf m) (hg m))

theorem CoeffNormLe.neg {c : ℝ} {f : PowerSeries P} (hf : CoeffNormLe c f) : CoeffNormLe c (-f) := fun m => by
  rw [map_neg, norm_neg]; exact hf m

theorem CoeffNormLe.sub {c : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe c f) (hg : CoeffNormLe c g) : CoeffNormLe c (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem coeffNormLe_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, CoeffNormLe c (f i)) : CoeffNormLe c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_zero hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffNormLe.mul {a b : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe a f) (hg : CoeffNormLe b g) : CoeffNormLe (a * b) (f * g) := by
  intro m
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hf.nonneg hg.nonneg) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hf.nonneg

theorem coeffNormLe_one : CoeffNormLe 1 (1 : PowerSeries P) := fun m => by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

theorem coeffNormLe_C {a : P} {c : ℝ} (h : ‖a‖ ≤ c) : CoeffNormLe c (PowerSeries.C a) := fun m => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact h
  · simpa using (norm_nonneg a).trans h

theorem CoeffNormLe.pow {a : ℝ} {f : PowerSeries P} (hf : CoeffNormLe a f) (n : ℕ) : CoeffNormLe (a ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : PowerSeries P))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem CoeffNormLe.one_mul {a : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe 1 f) (hg : CoeffNormLe a g) : CoeffNormLe a (f * g) :=
  (hf.mul hg).mono (le_of_eq (_root_.one_mul a))

theorem CoeffNormLe.mul_one {a : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe a f) (hg : CoeffNormLe 1 g) : CoeffNormLe a (f * g) :=
  (hf.mul hg).mono (le_of_eq (_root_.mul_one a))

theorem coeffNormLe_one_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) (h : ∀ i ∈ s, CoeffNormLe 1 (f i)) :
    CoeffNormLe 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : PowerSeries P))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).one_mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffNormLe_mul_sub {δ : ℝ} {a b a' b' : PowerSeries P} (ha : CoeffNormLe 1 a) (hb' : CoeffNormLe 1 b')
    (h1 : CoeffNormLe δ (a - a')) (h2 : CoeffNormLe δ (b - b')) : CoeffNormLe δ (a * b - a' * b') := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  exact (ha.one_mul h2).add (h1.mul_one hb')

theorem coeffNormLe_prod_sub {ι : Type*} (s : Finset ι) (a b : ι → PowerSeries P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, CoeffNormLe 1 (a i)) (hb : ∀ i ∈ s, CoeffNormLe 1 (b i)) (h : ∀ i ∈ s, CoeffNormLe δ (a i - b i)) :
    CoeffNormLe δ (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_zero (P := P) hδ
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact coeffNormLe_mul_sub (ha x (Finset.mem_insert_self x s))
      (coeffNormLe_one_prod s b fun i hi => hb i (Finset.mem_insert_of_mem hi)) (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffNormLe_pow_sub {a b : PowerSeries P} {δ : ℝ} (hδ : 0 ≤ δ) (ha : CoeffNormLe 1 a) (hb : CoeffNormLe 1 b)
    (h : CoeffNormLe δ (a - b)) (n : ℕ) : CoeffNormLe δ (a ^ n - b ^ n) := by
  have := coeffNormLe_prod_sub (Finset.range n) (fun _ => a) (fun _ => b) hδ (fun _ _ => ha) (fun _ _ => hb)
    (fun _ _ => h)
  simpa using this

theorem eq_zero_of_coeffNormLe_pow_pow {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {p : ℕ} (hp : 1 < p) {f : PowerSeries P}
    (h : ∀ n, CoeffNormLe (ε ^ (p ^ n)) f) : f = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [map_zero]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) fun n => ?_)
  exact (h n m).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)

theorem eq_zero_of_norm_le_pow_pow {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {p : ℕ} (hp : 1 < p) {x : P}
    (h : ∀ n, ‖x‖ ≤ ε ^ (p ^ n)) : x = 0 := by
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) fun n => ?_)
  exact (h n).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def coeffSubring (N : Subfield P) : Subring (PowerSeries P) where
  carrier := {f | ∀ m, PowerSeries.coeff m f ∈ N}
  mul_mem' {f g} hf hg m := by
    rw [PowerSeries.coeff_mul]; exact sum_mem fun x _ => mul_mem (hf _) (hg _)
  one_mem' m := by
    rw [PowerSeries.coeff_one]; split_ifs
    · exact one_mem N
    · exact zero_mem N
  add_mem' {f g} hf hg m := by rw [map_add]; exact add_mem (hf m) (hg m)
  zero_mem' m := by rw [map_zero]; exact zero_mem N
  neg_mem' {f} hf m := by rw [map_neg]; exact neg_mem (hf m)

noncomputable def restrictedSubring (N : Subfield P) : Subring (PowerSeries P) := coeffSubring N ⊓ PowerSeries.IsRestricted.subring 1

theorem mem_restrictedSubring {N : Subfield P} {f : PowerSeries P} : f ∈ restrictedSubring N ↔
    (∀ m, PowerSeries.coeff m f ∈ N) ∧ Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0) := by
  rw [restrictedSubring, Subring.mem_inf]
  have h2 : f ∈ PowerSeries.IsRestricted.subring (R := P) 1 ↔ PowerSeries.IsRestricted 1 f := Iff.rfl
  rw [h2, PowerSeries.isRestricted_iff']
  simp only [one_pow, mul_one]
  exact Iff.rfl

theorem isRestrictedSeriesLE_iff {N : Subfield P} {c : ℝ} {f : PowerSeries P} : IsRestrictedSeriesLE N c f ↔ f ∈ restrictedSubring N ∧ CoeffNormLe c f := by
  unfold IsRestrictedSeriesLE CoeffNormLe; rw [mem_restrictedSubring]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun m => (h1 m).1, h2⟩, fun m => (h1 m).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun m => ⟨h1 m, h3 m⟩, h2⟩

theorem C_mem_restrictedSubring {N : Subfield P} {a : P} (ha : a ∈ N) : PowerSeries.C a ∈ restrictedSubring N := by
  rw [restrictedSubring, Subring.mem_inf]
  refine ⟨fun m => ?_, PowerSeries.isRestricted_C 1 a⟩
  rw [PowerSeries.coeff_C]; split_ifs
  · exact ha
  · exact zero_mem N

end

section
variable {P : Type u} [Field P]

instance instCharPPowerSeries (p : ℕ) [CharP P p] : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries P)).injective p

end

section
variable {R : Type*} [CommRing R] {s : ℕ}

def digitMonomial {q : ℕ} (x : Fin s → R) (I : Fin s → Fin q) : R := ∏ i, x i ^ (I i : ℕ)

theorem evalMonomial_eq_digitMonomial {K : Type u} [Field K] {q : ℕ} (x : Fin s → K) (I : Fin s → Fin q) : evalMonomial x I = digitMonomial x I := rfl

variable {p : ℕ}

def addDigit (hp : 1 < p) (I J : Fin s → Fin p) : Fin s → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ (by omega)⟩

theorem add_div_lt_of_fin (hp : 1 < p) (a b : Fin p) : ((a : ℕ) + b) / p < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have ha := a.isLt; have hb := b.isLt
  nlinarith

def addCarry (hp : 1 < p) (I J : Fin s → Fin p) : Fin s → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) / p, add_div_lt_of_fin hp _ _⟩

theorem digitMonomial_mul (hp : 1 < p) (x : Fin s → R) (I J : Fin s → Fin p) :
    digitMonomial x I * digitMonomial x J = digitMonomial x (addDigit hp I J) * digitMonomial x (addCarry hp I J) ^ p := by
  unfold digitMonomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [addDigit, addCarry]
  rw [← pow_mul, ← pow_add, ← pow_add, Nat.mod_add_div']

theorem digitMonomial_zero {q : ℕ} (hq : 0 < q) (x : Fin s → R) : digitMonomial x (fun _ => (⟨0, hq⟩ : Fin q)) = 1 := by
  simp [digitMonomial]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def coeffwiseLimit (f : ℕ → PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m => limUnder atTop fun n => PowerSeries.coeff m (f n)

variable {ε : ℝ} {p : ℕ}

theorem pow_pow_le_pow_pow_of_le (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {n k : ℕ} (hnk : n ≤ k) :
    ε ^ (p ^ k) ≤ ε ^ (p ^ n) :=
  pow_le_pow_of_le_one h0 h1.le (Nat.pow_le_pow_right (by omega) hnk)

theorem pow_pow_succ (p n : ℕ) : ε ^ (p ^ (n + 1)) = (ε ^ (p ^ n)) ^ p := by
  rw [← pow_mul, pow_succ]

theorem norm_coeff_sub_le_of_le (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (m n k : ℕ) (hnk : n ≤ k) :
    ‖PowerSeries.coeff m (f k) - PowerSeries.coeff m (f n)‖ ≤ ε ^ (p ^ n) := by
  induction k, hnk using Nat.le_induction with
  | base => simpa using pow_nonneg h0 _
  | succ k hk ih =>
    have e : PowerSeries.coeff m (f (k+1)) - PowerSeries.coeff m (f n) =
        PowerSeries.coeff m (f (k+1) - f k) + (PowerSeries.coeff m (f k) - PowerSeries.coeff m (f n)) := by
      rw [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hf k m).trans (pow_pow_le_pow_pow_of_le h0 h1 hp hk)) ih)

theorem tendsto_coeff_coeffwiseLimit (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (m : ℕ) :
    Tendsto (fun n => PowerSeries.coeff m (f n)) atTop (𝓝 (PowerSeries.coeff m (coeffwiseLimit f))) := by
  rw [coeffwiseLimit, PowerSeries.coeff_mk]
  have hc : CauchySeq fun n => PowerSeries.coeff m (f n) := by
    refine cauchySeq_of_le_geometric ε 1 h1 fun n => ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub, ← map_sub, one_mul]
    exact (hf n m).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem coeffNormLe_coeffwiseLimit_sub (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (n : ℕ) : CoeffNormLe (ε ^ (p ^ n)) (coeffwiseLimit f - f n) := by
  intro m
  rw [map_sub]
  refine le_of_tendsto (((tendsto_coeff_coeffwiseLimit h0 h1 hp hf m).sub_const (PowerSeries.coeff m (f n))).norm) ?_
  exact eventually_atTop.2 ⟨n, fun k hk => norm_coeff_sub_le_of_le h0 h1 hp hf m n k hk⟩

theorem coeffwiseLimit_mem_restrictedSubring (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {N : Subfield P} (hN : IsClosed (N : Set P))
    {f : ℕ → PowerSeries P} (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (hR : ∀ n, f n ∈ restrictedSubring N) :
    coeffwiseLimit f ∈ restrictedSubring N := by
  rw [mem_restrictedSubring]
  refine ⟨fun m => hN.mem_of_tendsto (tendsto_coeff_coeffwiseLimit h0 h1 hp hf m)
    (Eventually.of_forall fun n => (mem_restrictedSubring.1 (hR n)).1 m), ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη h1
  have hn' : ε ^ (p ^ n) < η :=
    lt_of_le_of_lt (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le) hn
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (mem_restrictedSubring.1 (hR n)).2 η hη
  refine ⟨M, fun m hm => ?_⟩
  have h2 := hM m hm
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2 ⊢
  have e : PowerSeries.coeff m (coeffwiseLimit f) =
      PowerSeries.coeff m (coeffwiseLimit f - f n) + PowerSeries.coeff m (f n) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (lt_of_le_of_lt (coeffNormLe_coeffwiseLimit_sub h0 h1 hp hf n m) hn') h2)

end
end Desingularization.LogResolution.AnalyticFrames.PBasisDigits

end CoeffNormBound

section ApproxLift

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure IsApproxLift (p : ℕ) (P₀ N : Subfield P) (A : Subring P) {s : ℕ} (z : Fin s → P)
    (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) (ε : ℝ) : Prop where
  scal : IsPerfectWithFullValueGroup p P₀
  h0A : P₀.toSubring ≤ A
  hAN : A ≤ N.toSubring
  hN : IsClosed (N : Set P)
  pb : IsOrthonormalPBasisOfRing p A z
  h1 : ε < 1
  h0 : 0 ≤ ε
  a : ∀ y ∈ A, ‖y‖ ≤ 1 → IsRestrictedSeriesLE N 1 (φ₁ y) ∧ ‖PowerSeries.coeff 0 (φ₁ y) - y‖ ≤ ε
  b : ∀ y ∈ A, ∀ y' ∈ A, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
      IsRestrictedSeriesLE N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ IsRestrictedSeriesLE N ε (φ₁ (y * y') - φ₁ y * φ₁ y')
  c : ∀ c ∈ P₀, ‖c‖ ≤ 1 → IsRestrictedSeriesLE N ε (φ₁ c - PowerSeries.C c)
  zs : ∀ i, IsRestrictedSeriesLE N 1 (zs i) ∧ PowerSeries.coeff 0 (zs i) = z i ∧ IsRestrictedSeriesLE N ε (φ₁ (z i) - zs i)

def InUnitBall (A : Subring P) (y : P) : Prop := y ∈ A ∧ ‖y‖ ≤ 1

theorem InUnitBall.add {A : Subring P} {y y' : P} (h : InUnitBall A y) (h' : InUnitBall A y') : InUnitBall A (y + y') :=
  ⟨A.add_mem h.1 h'.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 h'.2)⟩

theorem InUnitBall.mul {A : Subring P} {y y' : P} (h : InUnitBall A y) (h' : InUnitBall A y') : InUnitBall A (y * y') :=
  ⟨A.mul_mem h.1 h'.1, by rw [norm_mul]; exact mul_le_one₀ h.2 (norm_nonneg _) h'.2⟩

theorem InUnitBall.one {A : Subring P} : InUnitBall A 1 := ⟨A.one_mem, by simp⟩

theorem InUnitBall.zero {A : Subring P} : InUnitBall A 0 := ⟨A.zero_mem, by simp⟩

theorem InUnitBall.pow {A : Subring P} {y : P} (h : InUnitBall A y) (n : ℕ) : InUnitBall A (y ^ n) := by
  induction n with
  | zero => simpa using (InUnitBall.one : InUnitBall A 1)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem InUnitBall.prod {A : Subring P} {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, InUnitBall A (f i)) :
    InUnitBall A (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InUnitBall.one : InUnitBall A 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InUnitBall.sum {A : Subring P} {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, InUnitBall A (f i)) :
    InUnitBall A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InUnitBall.zero : InUnitBall A 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

noncomputable def pBasisCoeff (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (y : P) : (Fin s → Fin p) → P :=
  open Classical in
  if h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, evalMonomial z I * c I ^ p then h.choose else 0

section
variable {A : Subring P} {s : ℕ} {z : Fin s → P} (hR : IsOrthonormalPBasisOfRing p A z)
include hR

theorem pBasisCoeff_mem_and_eq_sum {y : P} (hy : y ∈ A) : (∀ I, pBasisCoeff p A z y I ∈ A) ∧ y = ∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p := by
  have h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, evalMonomial z I * c I ^ p := hR.2.1 y hy
  unfold pBasisCoeff; rw [dif_pos h]; exact h.choose_spec

theorem inUnitBall_evalMonomial (I : Fin s → Fin p) : InUnitBall A (evalMonomial z I) :=
  InUnitBall.prod _ _ fun i _ => (show InUnitBall A (z i) from ⟨(hR.1 i).1, (hR.1 i).2⟩).pow _

theorem inUnitBall_pBasisCoeff {y : P} (hy : InUnitBall A y) (I : Fin s → Fin p) (hp : p ≠ 0) : InUnitBall A (pBasisCoeff p A z y I) := by
  refine ⟨(pBasisCoeff_mem_and_eq_sum hR hy.1).1 I, ?_⟩
  have h := hR.2.2 (pBasisCoeff p A z y) (pBasisCoeff_mem_and_eq_sum hR hy.1).1 I
  rw [← (pBasisCoeff_mem_and_eq_sum hR hy.1).2] at h
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp).1 (h.trans hy.2)

variable [CharP P p] [Fact p.Prime]

theorem pBasisCoeff_eq_of_eq_sum {y : P} (hy : y ∈ A) {c : (Fin s → Fin p) → P} (hc : ∀ I, c I ∈ A)
    (hyc : y = ∑ I, evalMonomial z I * c I ^ p) : pBasisCoeff p A z y = c := by
  funext J
  have hd : ∀ I, c I - pBasisCoeff p A z y I ∈ A := fun I => A.sub_mem (hc I) ((pBasisCoeff_mem_and_eq_sum hR hy).1 I)
  have h := hR.2.2 (fun I => c I - pBasisCoeff p A z y I) hd J
  have e : ∑ I, evalMonomial z I * (c I - pBasisCoeff p A z y I) ^ p = 0 := by
    simp_rw [sub_pow_char, mul_sub]
    rw [Finset.sum_sub_distrib, ← hyc, ← (pBasisCoeff_mem_and_eq_sum hR hy).2, sub_self]
  rw [e, norm_zero] at h
  have h2 : ‖c J - pBasisCoeff p A z y J‖ ^ p = 0 := le_antisymm h (pow_nonneg (norm_nonneg _) _)
  rw [pow_eq_zero_iff (Fact.out : p.Prime).ne_zero, norm_eq_zero, sub_eq_zero] at h2
  exact h2.symm

theorem pBasisCoeff_add {y y' : P} (hy : y ∈ A) (hy' : y' ∈ A) :
    pBasisCoeff p A z (y + y') = fun I => pBasisCoeff p A z y I + pBasisCoeff p A z y' I := by
  refine pBasisCoeff_eq_of_eq_sum hR (A.add_mem hy hy') (fun I => A.add_mem ((pBasisCoeff_mem_and_eq_sum hR hy).1 I) ((pBasisCoeff_mem_and_eq_sum hR hy').1 I)) ?_
  simp_rw [add_pow_char, mul_add]
  rw [Finset.sum_add_distrib, ← (pBasisCoeff_mem_and_eq_sum hR hy).2, ← (pBasisCoeff_mem_and_eq_sum hR hy').2]

theorem pBasisCoeff_evalMonomial_mul_pow {x : P} (hx : x ∈ A) (K : Fin s → Fin p) :
    pBasisCoeff p A z (evalMonomial z K * x ^ p) = fun I => if I = K then x else 0 := by
  have hm : evalMonomial z K * x ^ p ∈ A := A.mul_mem (inUnitBall_evalMonomial hR K).1 (A.pow_mem hx _)
  refine pBasisCoeff_eq_of_eq_sum hR hm (fun I => by split_ifs; exacts [hx, A.zero_mem]) ?_
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp [apply_ite, zero_pow hp0]

end

end Desingularization.LogResolution.AnalyticFrames.PBasisDigits

end ApproxLift

section ApproxLiftSequence

open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure IsApproxHom (A : Subring P) (g : P → PowerSeries P) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bd : ∀ y, InUnitBall A y → CoeffNormLe 1 (g y)
  add : ∀ y y', InUnitBall A y → InUnitBall A y' → CoeffNormLe δ (g (y + y') - g y - g y')
  mul : ∀ y y', InUnitBall A y → InUnitBall A y' → CoeffNormLe δ (g (y * y') - g y * g y')
  one : CoeffNormLe δ (g 1 - 1)

section
variable {A : Subring P} {g : P → PowerSeries P} {δ : ℝ} (h : IsApproxHom A g δ)
include h

theorem IsApproxHom.coeffNormLe_map_zero : CoeffNormLe δ (g 0) := by
  have := h.add 0 0 InUnitBall.zero InUnitBall.zero
  rw [add_zero, sub_self, zero_sub] at this
  simpa using this.neg

theorem IsApproxHom.coeffNormLe_map_sum_sub_sum {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, InUnitBall A (t i)) :
    CoeffNormLe δ (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.coeffNormLe_map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : InUnitBall A (∑ i ∈ s, t i) := InUnitBall.sum s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have e : g (t a + ∑ i ∈ s, t i) - (g (t a) + ∑ i ∈ s, g (t i)) =
      (g (t a + ∑ i ∈ s, t i) - g (t a) - g (∑ i ∈ s, t i)) + (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.add _ _ (ht a (Finset.mem_insert_self a s)) hs).add
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))

theorem IsApproxHom.coeffNormLe_map_prod_sub_prod {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, InUnitBall A (t i)) :
    CoeffNormLe δ (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : InUnitBall A (∏ i ∈ s, t i) := InUnitBall.prod s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hta := ht a (Finset.mem_insert_self a s)
    have e : g (t a * ∏ i ∈ s, t i) - g (t a) * ∏ i ∈ s, g (t i) =
      (g (t a * ∏ i ∈ s, t i) - g (t a) * g (∏ i ∈ s, t i)) +
        g (t a) * (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.mul _ _ hta hs).add ((h.bd _ hta).one_mul (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))

theorem IsApproxHom.coeffNormLe_map_pow_sub_pow {y : P} (hy : InUnitBall A y) (n : ℕ) : CoeffNormLe δ (g (y ^ n) - g y ^ n) := by
  simpa using h.coeffNormLe_map_prod_sub_prod (Finset.range n) (fun _ => y) fun _ _ => hy

theorem IsApproxHom.coeffNormLe_map_evalMonomial_mul_pow_sub {s : ℕ} {z : Fin s → P} {zs : Fin s → PowerSeries P} (hz : ∀ i, InUnitBall A (z i))
    (hzs : ∀ i, CoeffNormLe 1 (zs i)) (hzz : ∀ i, CoeffNormLe δ (g (z i) - zs i)) (I : Fin s → Fin p) {c : P}
    (hc : InUnitBall A c) : CoeffNormLe δ (g (evalMonomial z I * c ^ p) - digitMonomial zs I * g c ^ p) := by
  have hm : InUnitBall A (evalMonomial z I) := InUnitBall.prod _ _ fun i _ => (hz i).pow _
  have e : g (evalMonomial z I * c ^ p) - digitMonomial zs I * g c ^ p =
      (g (evalMonomial z I * c ^ p) - g (evalMonomial z I) * g (c ^ p)) + (g (evalMonomial z I) * g (c ^ p) - digitMonomial zs I * g c ^ p) := by
    ring
  rw [e]
  refine (h.mul _ _ hm (hc.pow p)).add (coeffNormLe_mul_sub (h.bd _ hm) (by simpa using (h.bd c hc).pow p) ?_ (h.coeffNormLe_map_pow_sub_pow hc p))
  have e2 : g (evalMonomial z I) - digitMonomial zs I = (g (∏ i, z i ^ (I i : ℕ)) - ∏ i, g (z i ^ (I i : ℕ))) +
      (∏ i, g (z i ^ (I i : ℕ)) - ∏ i, zs i ^ (I i : ℕ)) := by
    rw [digitMonomial, evalMonomial]; ring
  rw [e2]
  refine (h.coeffNormLe_map_prod_sub_prod _ _ fun i _ => (hz i).pow _).add (coeffNormLe_prod_sub _ _ _ h.nonneg (fun i _ => h.bd _ ((hz i).pow _))
    (fun i _ => by simpa using (hzs i).pow (I i : ℕ)) fun i _ => ?_)
  have e3 : g (z i ^ (I i : ℕ)) - zs i ^ (I i : ℕ) = (g (z i ^ (I i : ℕ)) - g (z i) ^ (I i : ℕ)) +
      (g (z i) ^ (I i : ℕ) - zs i ^ (I i : ℕ)) := by ring
  rw [e3]
  exact (h.coeffNormLe_map_pow_sub_pow (hz i) _).add (coeffNormLe_pow_sub h.nonneg (h.bd _ (hz i)) (hzs i) (hzz i) _)

end

noncomputable def approxLift (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) : ℕ → P → PowerSeries P
  | 0, y => φ₁ y
  | n + 1, y => ∑ I : Fin s → Fin p, digitMonomial zs I * approxLift p A z zs φ₁ n (pBasisCoeff p A z y I) ^ p

theorem approxLift_zero (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : approxLift p A z zs φ₁ 0 y = φ₁ y := rfl

theorem approxLift_succ (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (n : ℕ) (y : P) : approxLift p A z zs φ₁ (n + 1) y =
      ∑ I : Fin s → Fin p, digitMonomial zs I * approxLift p A z zs φ₁ n (pBasisCoeff p A z y I) ^ p := rfl

theorem one_lt_prime [Fact p.Prime] : 1 < p := (Fact.out : p.Prime).one_lt

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.seriesBasis_mem_and_coeffNormLe_one (i : Fin s) : zs i ∈ restrictedSubring N ∧ CoeffNormLe 1 (zs i) := isRestrictedSeriesLE_iff.1 (H.zs i).1

theorem IsApproxLift.digitMonomial_mem_and_coeffNormLe_one (I : Fin s → Fin p) : digitMonomial zs I ∈ restrictedSubring N ∧ CoeffNormLe 1 (digitMonomial zs I) :=
  ⟨prod_mem fun i _ => pow_mem (H.seriesBasis_mem_and_coeffNormLe_one i).1 _, coeffNormLe_one_prod _ _ fun i _ => by simpa using (H.seriesBasis_mem_and_coeffNormLe_one i).2.pow (I i : ℕ)⟩

theorem IsApproxLift.inUnitBall_basis (i : Fin s) : InUnitBall A (z i) := ⟨(H.pb.1 i).1, (H.pb.1 i).2⟩

theorem IsApproxLift.isApproxHom : IsApproxHom A φ₁ ε where
  nonneg := H.h0
  bd y hy := (isRestrictedSeriesLE_iff.1 (H.a y hy.1 hy.2).1).2
  add y y' hy hy' := (isRestrictedSeriesLE_iff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).1).2
  mul y y' hy hy' := (isRestrictedSeriesLE_iff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).2).2
  one := by simpa using (isRestrictedSeriesLE_iff.1 (H.c 1 P₀.one_mem (by simp))).2

theorem IsApproxLift.inUnitBall_pBasisCoeff {y : P} (hy : InUnitBall A y) (I : Fin s → Fin p) : InUnitBall A (pBasisCoeff p A z y I) :=
  Desingularization.LogResolution.AnalyticFrames.PBasisDigits.inUnitBall_pBasisCoeff H.pb hy I (Fact.out : p.Prime).ne_zero

theorem IsApproxLift.approxLift_mem_and_coeffNormLe_one (n : ℕ) {y : P} (hy : InUnitBall A y) :
    approxLift p A z zs φ₁ n y ∈ restrictedSubring N ∧ CoeffNormLe 1 (approxLift p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero => exact isRestrictedSeriesLE_iff.1 (H.a y hy.1 hy.2).1
  | succ n ih =>
    rw [approxLift_succ]
    exact ⟨sum_mem fun I _ => mul_mem (H.digitMonomial_mem_and_coeffNormLe_one I).1 (pow_mem (ih (H.inUnitBall_pBasisCoeff hy I)).1 _),
      coeffNormLe_sum _ _ zero_le_one fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul (by simpa using (ih (H.inUnitBall_pBasisCoeff hy I)).2.pow p)⟩

theorem IsApproxLift.coeffNormLe_approxLift_succ_sub (n : ℕ) {y : P} (hy : InUnitBall A y) :
    CoeffNormLe (ε ^ (p ^ n)) (approxLift p A z zs φ₁ (n + 1) y - approxLift p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, pow_one, approxLift_succ, approxLift_zero]
    have hy2 : φ₁ y = φ₁ (∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p) := congrArg φ₁ (pBasisCoeff_mem_and_eq_sum H.pb hy.1).2
    have ht : ∀ I ∈ (Finset.univ : Finset (Fin s → Fin p)), InUnitBall A (evalMonomial z I * pBasisCoeff p A z y I ^ p) :=
      fun I _ => (inUnitBall_evalMonomial H.pb I).mul ((H.inUnitBall_pBasisCoeff hy I).pow p)
    rw [hy2]
    have e : ∑ I, digitMonomial zs I * approxLift p A z zs φ₁ 0 (pBasisCoeff p A z y I) ^ p - φ₁ (∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p) =
        -((φ₁ (∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p) - ∑ I, φ₁ (evalMonomial z I * pBasisCoeff p A z y I ^ p)) +
          ∑ I, (φ₁ (evalMonomial z I * pBasisCoeff p A z y I ^ p) - digitMonomial zs I * φ₁ (pBasisCoeff p A z y I) ^ p)) := by
      rw [Finset.sum_sub_distrib]; simp only [approxLift_zero]; ring
    rw [e]
    refine (H.isApproxHom.coeffNormLe_map_sum_sub_sum _ _ ht).add (coeffNormLe_sum _ _ H.h0 fun I _ => ?_) |>.neg
    exact H.isApproxHom.coeffNormLe_map_evalMonomial_mul_pow_sub H.inUnitBall_basis (fun i => (H.seriesBasis_mem_and_coeffNormLe_one i).2) (fun i => (isRestrictedSeriesLE_iff.1 (H.zs i).2.2).2) I (H.inUnitBall_pBasisCoeff hy I)
  | succ n ih =>
    rw [approxLift_succ, approxLift_succ (n := n), ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← sub_pow_char]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul ?_
    rw [pow_pow_succ]
    exact (ih (H.inUnitBall_pBasisCoeff hy I)).pow p

end
end Desingularization.LogResolution.AnalyticFrames.PBasisDigits

end ApproxLiftSequence

open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def limitLift (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : PowerSeries P := coeffwiseLimit fun n => approxLift p A z zs φ₁ n y

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.limitLift_mem_restrictedSubring {y : P} (hy : InUnitBall A y) : limitLift p A z zs φ₁ y ∈ restrictedSubring N :=
  coeffwiseLimit_mem_restrictedSubring H.h0 H.h1 (one_lt_prime (p := p)) H.hN (fun n => H.coeffNormLe_approxLift_succ_sub n hy) fun n => (H.approxLift_mem_and_coeffNormLe_one n hy).1

theorem IsApproxLift.coeffNormLe_limitLift_sub_approxLift (n : ℕ) {y : P} (hy : InUnitBall A y) :
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ y - approxLift p A z zs φ₁ n y) :=
  coeffNormLe_coeffwiseLimit_sub H.h0 H.h1 (one_lt_prime (p := p)) (fun n => H.coeffNormLe_approxLift_succ_sub n hy) n

theorem IsApproxLift.coeffNormLe_limitLift_sub_initialLift {y : P} (hy : InUnitBall A y) : CoeffNormLe ε (limitLift p A z zs φ₁ y - φ₁ y) := by
  simpa [approxLift_zero] using H.coeffNormLe_limitLift_sub_approxLift 0 hy

theorem IsApproxLift.coeffNormLe_one_limitLift {y : P} (hy : InUnitBall A y) : CoeffNormLe 1 (limitLift p A z zs φ₁ y) := by
  have e : limitLift p A z zs φ₁ y = (limitLift p A z zs φ₁ y - φ₁ y) + φ₁ y := by ring
  rw [e]
  exact ((H.coeffNormLe_limitLift_sub_initialLift hy).mono H.h1.le).add (H.isApproxHom.bd y hy)

theorem IsApproxLift.limitLift_eq_sum_digitMonomial_mul_pow {y : P} (hy : InUnitBall A y) :
    limitLift p A z zs φ₁ y = ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p := by
  refine sub_eq_zero.1 (eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => ?_)
  have e : limitLift p A z zs φ₁ y - ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p =
      (limitLift p A z zs φ₁ y - approxLift p A z zs φ₁ (n + 1) y) +
      ∑ I, digitMonomial zs I * (approxLift p A z zs φ₁ n (pBasisCoeff p A z y I) - limitLift p A z zs φ₁ (pBasisCoeff p A z y I)) ^ p := by
    rw [approxLift_succ]; simp_rw [sub_pow_char, mul_sub]; rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine ((H.coeffNormLe_limitLift_sub_approxLift (n + 1) hy).mono (pow_pow_le_pow_pow_of_le H.h0 H.h1 (one_lt_prime (p := p)) (Nat.le_succ n))).add
    (coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul ?_)
  have h := (H.coeffNormLe_limitLift_sub_approxLift n (H.inUnitBall_pBasisCoeff hy I)).neg
  rw [neg_sub] at h
  refine (h.pow p).mono ?_
  rw [← pow_pow_succ]; exact pow_pow_le_pow_pow_of_le H.h0 H.h1 (one_lt_prime (p := p)) (Nat.le_succ n)

theorem IsApproxLift.coeffNormLe_limitLift_add_sub (n : ℕ) : ∀ y y', InUnitBall A y → InUnitBall A y' →
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ (y + y') - limitLift p A z zs φ₁ y - limitLift p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : limitLift p A z zs φ₁ (y + y') - limitLift p A z zs φ₁ y - limitLift p A z zs φ₁ y' =
        (limitLift p A z zs φ₁ (y + y') - φ₁ (y + y')) - (limitLift p A z zs φ₁ y - φ₁ y) -
          (limitLift p A z zs φ₁ y' - φ₁ y') + (φ₁ (y + y') - φ₁ y - φ₁ y') := by ring
    rw [e]
    exact (((H.coeffNormLe_limitLift_sub_initialLift (hy.add hy')).sub (H.coeffNormLe_limitLift_sub_initialLift hy)).sub (H.coeffNormLe_limitLift_sub_initialLift hy')).add
      (H.isApproxHom.add y y' hy hy')
  | succ n ih =>
    intro y y' hy hy'
    rw [H.limitLift_eq_sum_digitMonomial_mul_pow (hy.add hy'), H.limitLift_eq_sum_digitMonomial_mul_pow hy, H.limitLift_eq_sum_digitMonomial_mul_pow hy', pBasisCoeff_add H.pb hy.1 hy'.1]
    have e : ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I + pBasisCoeff p A z y' I) ^ p -
        ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p -
        ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y' I) ^ p = ∑ I, digitMonomial zs I *
          (limitLift p A z zs φ₁ (pBasisCoeff p A z y I + pBasisCoeff p A z y' I) - limitLift p A z zs φ₁ (pBasisCoeff p A z y I) -
            limitLift p A z zs φ₁ (pBasisCoeff p A z y' I)) ^ p := by
      simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul ?_
    rw [pow_pow_succ]
    exact (ih _ _ (H.inUnitBall_pBasisCoeff hy I) (H.inUnitBall_pBasisCoeff hy' I)).pow p

theorem IsApproxLift.limitLift_add {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') :
    limitLift p A z zs φ₁ (y + y') = limitLift p A z zs φ₁ y + limitLift p A z zs φ₁ y' := by
  have := eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.coeffNormLe_limitLift_add_sub n y y' hy hy'
  rw [sub_sub, sub_eq_zero] at this; exact this

theorem IsApproxLift.limitLift_zero : limitLift p A z zs φ₁ 0 = 0 := by
  have := H.limitLift_add (InUnitBall.zero (A := A)) InUnitBall.zero
  rw [add_zero] at this
  simpa using this

theorem IsApproxLift.limitLift_sum {ι : Type*} (t : Finset ι) (f : ι → P) (hf : ∀ i ∈ t, InUnitBall A (f i)) :
    limitLift p A z zs φ₁ (∑ i ∈ t, f i) = ∑ i ∈ t, limitLift p A z zs φ₁ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.limitLift_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      H.limitLift_add (hf a (Finset.mem_insert_self a t))
        (InUnitBall.sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem IsApproxLift.limitLift_evalMonomial_mul_pow (K : Fin s → Fin p) {x : P} (hx : InUnitBall A x) :
    limitLift p A z zs φ₁ (evalMonomial z K * x ^ p) = digitMonomial zs K * limitLift p A z zs φ₁ x ^ p := by
  rw [H.limitLift_eq_sum_digitMonomial_mul_pow ((inUnitBall_evalMonomial H.pb K).mul (hx.pow p)), pBasisCoeff_evalMonomial_mul_pow H.pb hx.1 K]
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI
    simp only [if_neg hI, H.limitLift_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

theorem IsApproxLift.coeffNormLe_limitLift_sub_C (n : ℕ) : ∀ c ∈ P₀, ‖c‖ ≤ 1 →
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ c - PowerSeries.C c) := by
  induction n with
  | zero =>
    intro c hc hc1
    rw [pow_zero, pow_one]
    have hU : InUnitBall A c := ⟨H.h0A hc, hc1⟩
    have e : limitLift p A z zs φ₁ c - PowerSeries.C c =
        (limitLift p A z zs φ₁ c - φ₁ c) + (φ₁ c - PowerSeries.C c) := by ring
    rw [e]
    exact (H.coeffNormLe_limitLift_sub_initialLift hU).add (isRestrictedSeriesLE_iff.1 (H.c c hc hc1)).2
  | succ n ih =>
    intro c hc hc1
    obtain ⟨c', hc', hcc⟩ := H.scal.1 c hc
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hc'1 : ‖c'‖ ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg c') hp0, ← norm_pow, hcc]; exact hc1
    have hU' : InUnitBall A c' := ⟨H.h0A hc', hc'1⟩
    have e1 : c = evalMonomial z (fun _ => (⟨0, by omega⟩ : Fin p)) * c' ^ p := by
      rw [evalMonomial_eq_digitMonomial, digitMonomial_zero, one_mul, hcc]
    have e2 : limitLift p A z zs φ₁ c = limitLift p A z zs φ₁ c' ^ p := by
      rw [e1, H.limitLift_evalMonomial_mul_pow _ hU', digitMonomial_zero, one_mul]
    rw [e2, ← hcc, map_pow, ← sub_pow_char, pow_pow_succ]
    exact (ih c' hc' hc'1).pow p

theorem IsApproxLift.limitLift_eq_C {c : P} (hc : c ∈ P₀) (hc1 : ‖c‖ ≤ 1) : limitLift p A z zs φ₁ c = PowerSeries.C c :=
  sub_eq_zero.1 (eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.coeffNormLe_limitLift_sub_C n c hc hc1)

theorem IsApproxLift.limitLift_one : limitLift p A z zs φ₁ 1 = 1 := by
  rw [H.limitLift_eq_C P₀.one_mem (by simp), map_one]

theorem IsApproxLift.limitLift_evalMonomial (E : Fin s → Fin p) : limitLift p A z zs φ₁ (evalMonomial z E) = digitMonomial zs E := by
  have := H.limitLift_evalMonomial_mul_pow E (InUnitBall.one (A := A))
  rwa [one_pow, mul_one, H.limitLift_one, one_pow, mul_one] at this

end
