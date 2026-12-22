module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section MaxOfRange

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

def IsMaxOfRange (X : ℝ) (T : ℕ → ℝ) (N : ℕ) : Prop := (∀ n ≤ N, T n ≤ X) ∧ ∃ n ≤ N, X = T n

lemma IsMaxOfRange.apply_le {X : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) {n : ℕ} (hn : n ≤ N) : T n ≤ X :=
  h.1 n hn

lemma IsMaxOfRange.mul_le_iff {X Y c : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (hc : 0 ≤ c) :
    c * X ≤ Y ↔ ∀ n ≤ N, c * T n ≤ Y := by
  constructor
  · intro hX n hn
    exact (mul_le_mul_of_nonneg_left (h.1 n hn) hc).trans hX
  · intro hT
    obtain ⟨n, hn, rfl⟩ := h.2
    exact hT n hn

lemma IsMaxOfRange.congr {X : ℝ} {T T' : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (hT : ∀ n ≤ N, T n = T' n) :
    IsMaxOfRange X T' N := by
  refine ⟨fun n hn => (hT n hn) ▸ h.1 n hn, ?_⟩
  obtain ⟨n, hn, rfl⟩ := h.2
  exact ⟨n, hn, hT n hn⟩

lemma IsMaxOfRange.succ {X : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) :
    IsMaxOfRange (max X (T (N + 1))) T (N + 1) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rcases Nat.lt_or_ge n (N + 1) with h' | h'
    · exact (h.1 n (by omega)).trans (le_max_left _ _)
    · have : n = N + 1 := by omega
      subst this
      exact le_max_right _ _
  · rcases le_total X (T (N + 1)) with h' | h'
    · exact ⟨N + 1, le_rfl, max_eq_right h'⟩
    · obtain ⟨n, hn, hX⟩ := h.2
      exact ⟨n, by omega, by rw [max_eq_left h', hX]⟩

lemma IsMaxOfRange.zero (T : ℕ → ℝ) : IsMaxOfRange (T 0) T 0 :=
  ⟨fun n hn => by rw [Nat.le_zero.1 hn], 0, le_rfl, rfl⟩

lemma pow_mul_pow_mul_pow_le_pow_iff {r D Z : ℝ} {n M : ℕ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hZ : 0 < Z) (hn : 0 < n)
    (hnM : n ∣ M) (hM : 0 < M) :
    r ^ M * (D ^ (M / n) * Z ^ (M - M / n)) ≤ Z ^ M ↔ r ^ n * D ≤ Z := by
  obtain ⟨q, rfl⟩ := hnM
  have hq : 0 < q := Nat.pos_of_mul_pos_left hM
  have hdiv : n * q / n = q := Nat.mul_div_cancel_left q hn
  rw [hdiv]
  have hqn : q ≤ n * q := Nat.le_mul_of_pos_left q hn
  have hsplit : Z ^ (n * q) = Z ^ q * Z ^ (n * q - q) := by
    rw [← pow_add]
    congr 1
    omega
  have hl : r ^ (n * q) * (D ^ q * Z ^ (n * q - q)) = (r ^ n * D) ^ q * Z ^ (n * q - q) := by
    rw [mul_pow, ← pow_mul]
    ring
  have hZq : 0 < Z ^ (n * q - q) := by positivity
  rw [hl, hsplit, mul_le_mul_iff_of_pos_right hZq,
    pow_le_pow_iff_left₀ (by positivity) hZ.le (by omega)]

theorem pow_mul_le_pow_mul_pow_iff {D : ℕ → ℝ} {ν M : ℕ} {Z P nmb r : ℝ} (hD : ∀ n, 0 ≤ D n) (hZ : 0 < Z) (hP : 0 < P)
    (hM : 0 < M)
    (hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M)
    (hb : IsMaxOfRange nmb (fun n => P ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) ν) (hr : 0 ≤ r) :
    r ^ M * nmb ≤ P ^ M * Z ^ M ↔ r ≤ 1 ∧ ∀ n, 1 ≤ n → n ≤ ν → r ^ n * D n ≤ Z := by
  rw [hb.mul_le_iff (by positivity)]
  have hPM : 0 < P ^ M := by positivity
  have key : ∀ n, r ^ M * (P ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) ≤ P ^ M * Z ^ M ↔
      r ^ M * (D n ^ (M / n) * Z ^ (M - M / n)) ≤ Z ^ M := fun n => by
    rw [show r ^ M * (P ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) =
      P ^ M * (r ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) by ring,
      mul_le_mul_iff_of_pos_left hPM]
  simp only [key]
  have h0 : r ^ M * (D 0 ^ (M / 0) * Z ^ (M - M / 0)) ≤ Z ^ M ↔ r ≤ 1 := by
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [mul_le_iff_le_one_left (by positivity), pow_le_one_iff_of_nonneg hr (by omega)]
  constructor
  · intro h
    refine ⟨h0.1 (h 0 (Nat.zero_le _)), fun n h1 hn => ?_⟩
    exact (pow_mul_pow_mul_pow_le_pow_iff hr (hD n) hZ h1 (hdvd n h1 hn) hM).1 (h n hn)
  · rintro ⟨h1, h2⟩ n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h0.2 h1
    · exact (pow_mul_pow_mul_pow_le_pow_iff hr (hD n) hZ hpos (hdvd n hpos hn) hM).2 (h2 n hpos hn)

theorem sup_le_iff_pow_mul_le {D : ℕ → ℝ} {ν : ℕ} {Z supValue r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hle : ∀ n, D n * r ^ n ≤ supValue) (hex : ∃ n, D n * r ^ n = supValue) (hD0 : D 0 ≤ Z)
    (hD : ∀ n, 0 ≤ D n)
    (hν : ∀ n, D n ≤ D ν) : supValue ≤ Z ↔ ∀ n, 1 ≤ n → n ≤ ν → r ^ n * D n ≤ Z := by
  constructor
  · intro h n _ _
    rw [mul_comm]
    exact (hle n).trans h
  · intro h
    obtain ⟨n, hn⟩ := hex
    rw [← hn]
    have small : ∀ m, m ≤ ν → D m * r ^ m ≤ Z := fun m hm => by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simpa using hD0
      · rw [mul_comm]
        exact h m hpos hm
    rcases le_or_gt n ν with h' | h'
    · exact small n h'
    · refine le_trans ?_ (small ν le_rfl)
      exact mul_le_mul (hν n) (pow_le_pow_of_le_one hr0 hr1 h'.le) (by positivity) (hD ν)

theorem isMaxOfRange_mul_pow {D : ℕ → ℝ} {ν : ℕ} {maxValue t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hle : ∀ n, D n * t ^ n ≤ maxValue) (hex : ∃ n, D n * t ^ n = maxValue) (hD : ∀ n, 0 ≤ D n)
    (hν : ∀ n, D n ≤ D ν) : IsMaxOfRange maxValue (fun n => D n * t ^ n) ν := by
  refine ⟨fun n _ => hle n, ?_⟩
  obtain ⟨n, hn⟩ := hex
  rcases le_or_gt n ν with h' | h'
  · exact ⟨n, h', hn.symm⟩
  · refine ⟨ν, le_rfl, le_antisymm ?_ (hle ν)⟩
    rw [← hn]
    exact mul_le_mul (hν n) (pow_le_pow_of_le_one ht0 ht1 h'.le) (by positivity) (hD ν)

lemma IsMaxOfRange.unique {X Y : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (h' : IsMaxOfRange Y T N) : X = Y := by
  obtain ⟨n, hn, hX⟩ := h.2
  obtain ⟨m, hm, hY⟩ := h'.2
  exact le_antisymm (hX ▸ h'.1 n hn) (hY ▸ h.1 m hm)

lemma IsMaxOfRange.const_mul {X c : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (hc : 0 ≤ c) :
    IsMaxOfRange (c * X) (fun n => c * T n) N := by
  refine ⟨fun n hn => mul_le_mul_of_nonneg_left (h.1 n hn) hc, ?_⟩
  obtain ⟨n, hn, rfl⟩ := h.2
  exact ⟨n, hn, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

end MaxOfRange

section BallSupIntegralClosure

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R y : Subalgebra k K} (hw : w.HasCenterOn R)
    (hd : Dominates R y) : w.HasCenterOn y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

lemma isOpenIn_self {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  have hR' := hR
  rw [hXe] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXe]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

lemma idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {I J : IdealSheaf k A.K} (hI : A.IsStable I) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    A.idealNorm (mulIdeal I J) w = A.idealNorm I w * A.idealNorm J w ∧ A.idealNorm (addIdeal I J) w = max (A.idealNorm I w) (A.idealNorm J w) ∧
    (∀ n, A.idealNorm (powIdeal I n) w = A.idealNorm I w ^ n) ∧ A.idealNorm (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) w = A.idealNorm I w :=
  let h := L.valuation_point.norm_ops A.F.var hI.1.1 hJ.1.1 hw.2.2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma ballSup_eq_idealNorm_of_isDominatedAt (C : OrderCalculus k) {A : LocalizedFrame k} {s J : IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (hsee : A.IsDominatedAt s J w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ballSup A.F s J r w = A.idealNorm J w := by
  have N := C.num A.K A.j A.F s J hs.1 hJ.1 w hw
  have hG := N.1.1 hsee
  obtain ⟨_, _, _, _, _, hB0, _, hmono, _, _⟩ := N.2 hG.1
  apply le_antisymm
  · exact (hmono r 1 h0 h1 le_rfl).trans hG.2
  · show idealNorm A.F.X J w ≤ _
    rw [← hB0]
    exact hmono 0 r le_rfl h0 h1

lemma exists_point_idealNorm_eq_ballSup (C : OrderCalculus k) {A : LocalizedFrame k} {s : IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s w)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∃ η ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s η ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J →
      A.idealNorm J η = ballSup A.F s J r w ∧ ∀ r', 0 ≤ r' → r' ≤ 1 → ballSup A.F s J r' η = ballSup A.F s J (max r r') w := by
  obtain ⟨R, hR, hgood⟩ := hG
  obtain ⟨η, hη, R', hR', -, hg', -, -, hJ⟩ := C.ballPt A.K A.j A.F s A.pp hs.1 w hw R hR hgood r h0 h1
  exact ⟨η, hη, ⟨R', hR', hg'⟩, hJ⟩

lemma isStable_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {A : LocalizedFrame k} {W : IdealSheaf k A.K} (hW : A.IsStable W) : A.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) ∧ BallFamilies.IsStrictlyStable A.c A.space (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) := by
  have hInv : BallFamilies.IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hE : BallFamilies.IsEquivariant A.c A.space := (FC.chainProperties.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv hInv).1
  have hS := (FC.stability.icl_rad A.c A.F.var A.F.inv hE hInv).1
  have hI := ((FC.stability.sinv A.c A.F.var A.F.inv).1 hS).1
  have hQ := (L.model.qops (L.model.self A.F).1 (isOpenIn_self A.F.var) hW.1 hW.1).2.2.2.1
  exact ⟨⟨hQ, hI.2.2⟩, hS⟩

lemma ballSup_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (FC : FamilyHypotheses k) {A : LocalizedFrame k} {s W : IdealSheaf k A.K} (hs : A.IsStable s) (hW : A.IsStable W) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ballSup A.F s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) r w = ballSup A.F s W r w := by
  obtain ⟨η, hη, -, hJ⟩ := exists_point_idealNorm_eq_ballSup C hs hw hG h0 h1
  rw [← (hJ _ (isStable_integralClosureIdeal L FC hW).1.1).1, ← (hJ _ hW.1).1]
  exact (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hW hW hη).2.2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

end BallSupIntegralClosure

section RadicalIdeals

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

noncomputable section
section
variable {K : Type u} [Field K] [Algebra k K]

def rangeSum (t : ℕ → IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => t 0
  | n + 1 => addIdeal (rangeSum t n) (t (n + 1))

def sumTerm (D : ℕ → IdealSheaf k K) (e : ℕ → ℕ) (s g₁ g₂ : IdealSheaf k K) (ν n : ℕ) : IdealSheaf k K :=
  mulIdeal (mulIdeal (D n) (powIdeal s (e n))) (mulIdeal (powIdeal g₁ n) (powIdeal g₂ (ν - n)))

def denomTerm (D : ℕ → IdealSheaf k K) (e : ℕ → ℕ) (s g₂ c : IdealSheaf k K) (ν M n : ℕ) : IdealSheaf k K :=
  mulIdeal (powIdeal (mulIdeal (mulIdeal (D n) (powIdeal s (e n))) (powIdeal g₂ ν)) (M / n)) (powIdeal c (M - M / n))
end

structure RadicalHypotheses (A : LocalizedFrame k) (s W' g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : Prop where
  hs : A.IsStable s
  hW : A.IsStable W'
  h1 : A.IsStable g₁
  h2 : A.IsStable g₂
  hD : ∀ n, A.IsStable (D n)
  hDn : ∀ n, ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → A.idealNorm (D n) w = A.idealNorm s w ^ d n * maxDerivNorm A.F s W' n w
  hν : ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → maxDerivNorm A.F s W' ν w = ballSup A.F s W' 1 w

def partialDegreeSum (d : ℕ → ℕ) (ν : ℕ) : ℕ := ∑ n ∈ Finset.range (ν + 1), d n
def radicalSumIdeal {A : LocalizedFrame k} (s g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : IdealSheaf k A.K :=
  rangeSum (sumTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν) ν
def radicalPowIdeal {A : LocalizedFrame k} (s g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : IdealSheaf k A.K :=
  powIdeal (radicalSumIdeal s g₁ g₂ ν D d) ν.factorial
def radicalDenomIdeal {A : LocalizedFrame k} (s g₁ g₂ : IdealSheaf k A.K) (ν : ℕ) (D : ℕ → IdealSheaf k A.K) (d : ℕ → ℕ) : IdealSheaf k A.K :=
  rangeSum (denomTerm D (fun n => partialDegreeSum d ν - d n) s g₂ (radicalSumIdeal s g₁ g₂ ν D d) ν ν.factorial) ν
end

lemma isStable_rangeSum (C : OrderCalculus k) {A : LocalizedFrame k} {t : ℕ → IdealSheaf k A.K} (ht : ∀ n, A.IsStable (t n)) : ∀ N, A.IsStable (rangeSum t N)
  | 0 => ht 0
  | N + 1 => ((C.see.st A).2.2 _ _ (isStable_rangeSum C ht N) (ht (N + 1))).2.1

lemma isMaxOfRange_idealNorm_rangeSum (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {A : LocalizedFrame k} {t : ℕ → IdealSheaf k A.K} (ht : ∀ n, A.IsStable (t n)) {x : A.Point}
    (hx : x ∈ A.F.tube A.space) : ∀ N, IsMaxOfRange (A.idealNorm (rangeSum t N) x) (fun n => A.idealNorm (t n) x) N
  | 0 => IsMaxOfRange.zero _
  | N + 1 => by
    show IsMaxOfRange (A.idealNorm (addIdeal (rangeSum t N) (t (N + 1))) x) _ _
    rw [(idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_rangeSum C ht N) (ht (N + 1)) hx).2.1]
    exact (isMaxOfRange_idealNorm_rangeSum L C ht hx N).succ

section
variable {A : LocalizedFrame k} {s W' g₁ g₂ : IdealSheaf k A.K} {ν : ℕ} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}

lemma isStable_mulIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (mulIdeal a b) :=
  ((C.see.st A).2.2 _ _ ha hb).1
lemma isStable_powIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {a : IdealSheaf k A.K} (ha : A.IsStable a) (n : ℕ) : A.IsStable (powIdeal a n) :=
  ((C.see.st A).2.2 _ _ ha ha).2.2 n

lemma isStable_mulIdeal_powIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) (n : ℕ) : A.IsStable (mulIdeal (D n) (powIdeal s (partialDegreeSum d ν - d n))) :=
  isStable_mulIdeal C (S.hD n) (isStable_powIdeal C S.hs _)
lemma isStable_sumTerm (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) (n : ℕ) : A.IsStable (sumTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν n) :=
  isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_mulIdeal C (isStable_powIdeal C S.h1 _) (isStable_powIdeal C S.h2 _))
lemma isStable_radicalSumIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) : A.IsStable (radicalSumIdeal s g₁ g₂ ν D d) := isStable_rangeSum C (isStable_sumTerm C S) ν
lemma isStable_radicalPowIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) : A.IsStable (radicalPowIdeal s g₁ g₂ ν D d) := isStable_powIdeal C (isStable_radicalSumIdeal C S) _
lemma isStable_denomTerm (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) (n : ℕ) :
    A.IsStable (denomTerm D (fun n => partialDegreeSum d ν - d n) s g₂ (radicalSumIdeal s g₁ g₂ ν D d) ν ν.factorial n) :=
  isStable_mulIdeal C (isStable_powIdeal C (isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _)) _) (isStable_powIdeal C (isStable_radicalSumIdeal C S) _)
lemma isStable_radicalDenomIdeal (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) : A.IsStable (radicalDenomIdeal s g₁ g₂ ν D d) := isStable_rangeSum C (isStable_denomTerm C S) ν

lemma idealNorm_mulIdeal_powIdeal_eq_maxDerivNorm (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s x) {n : ℕ}
    (hn : n ≤ ν) : A.idealNorm (mulIdeal (D n) (powIdeal s (partialDegreeSum d ν - d n))) x = A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x := by
  have h := idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (S.hD n) (isStable_powIdeal C S.hs (partialDegreeSum d ν - d n)) hx
  have h' := idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.hs S.hs hx
  rw [h.1, h'.2.2.1, S.hDn n x hx hG]
  have hle : d n ≤ partialDegreeSum d ν := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have : partialDegreeSum d ν = d n + (partialDegreeSum d ν - d n) := by omega
  conv_rhs => rw [this, pow_add]
  ring

lemma idealNorm_nonneg (L : CommutativeAlgebraHypotheses k) {J : IdealSheaf k A.K} (hJ : A.IsStable J) {x : A.Point} (hx : x ∈ A.F.tube A.space) : 0 ≤ A.idealNorm J x :=
  (L.valuation_point.norm_ops A.F.var hJ.1.1 hJ.1.1 hx.2.2).2.2.2.2.1

lemma idealNorm_sumTerm (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) {n : ℕ} (hn : n ≤ ν) :
    A.idealNorm (sumTerm D (fun n => partialDegreeSum d ν - d n) s g₁ g₂ ν n) x =
      A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x * (A.idealNorm g₁ x ^ n * A.idealNorm g₂ x ^ (ν - n)) := by
  simp only [sumTerm]
  rw [(idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_mulIdeal_powIdeal C S n) (isStable_mulIdeal C (isStable_powIdeal C S.h1 n) (isStable_powIdeal C S.h2 _)) hx).1, idealNorm_mulIdeal_powIdeal_eq_maxDerivNorm L C S hx hG hn,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_powIdeal C S.h1 n) (isStable_powIdeal C S.h2 _) hx).1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.h1 S.h1 hx).2.2.1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.h2 S.h2 hx).2.2.1]

lemma maxDerivNorm_nonneg_and_ballSup_eq_sup (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s x) :
    (∀ n, 0 ≤ maxDerivNorm A.F s W' n x) ∧ (∀ n, maxDerivNorm A.F s W' n x ≤ maxDerivNorm A.F s W' ν x) ∧ 0 < maxDerivNorm A.F s W' 0 x ∧
    ∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxDerivNorm A.F s W' n x * r ^ n ≤ ballSup A.F s W' r x) ∧
      ∃ n, maxDerivNorm A.F s W' n x * r ^ n = ballSup A.F s W' r x := by
  have N := C.num A.K A.j A.F s W' S.hs.1 S.hW.1 x hx
  obtain ⟨hD0, hpos, hmon, hDB, _, _, hrmax, _, _, _⟩ := N.2 hG
  have h0 : 0 < maxDerivNorm A.F s W' 0 x := hD0 ▸ hpos
  refine ⟨fun n => h0.le.trans ?_, fun n => (S.hν x hx hG).symm ▸ hDB n, h0, hrmax⟩
  have := hmon (Nat.zero_le n); simpa using this

lemma idealNorm_radicalSumIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) (h2 : 0 < A.idealNorm g₂ x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) :
    A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) x = (A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) * ballSup A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x := by
  have hg1 : 0 ≤ A.idealNorm g₁ x := idealNorm_nonneg L S.h1 hx
  have hs0 : 0 ≤ A.idealNorm s x := idealNorm_nonneg L S.hs hx
  have ht0 : 0 ≤ A.idealNorm g₁ x / A.idealNorm g₂ x := div_nonneg hg1 h2.le
  have ht1 : A.idealNorm g₁ x / A.idealNorm g₂ x ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', -, hrmax⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hx hG
  have mx := (isMaxOfRange_mul_pow ht0 ht1 (hrmax _ ht0 ht1).1 (hrmax _ ht0 ht1).2 hDnn hν').const_mul
    (c := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h2.le _))
  refine ((isMaxOfRange_idealNorm_rangeSum L C (isStable_sumTerm C S) hx ν).congr fun n hn => ?_).unique mx
  beta_reduce
  rw [idealNorm_sumTerm L C S hx hG hn, div_pow]
  have : A.idealNorm g₂ x ^ ν = A.idealNorm g₂ x ^ n * A.idealNorm g₂ x ^ (ν - n) := by rw [← pow_add]; congr 1; omega
  rw [this]
  have : A.idealNorm g₂ x ^ n ≠ 0 := pow_ne_zero _ h2.ne'
  field_simp

lemma isMaxOfRange_idealNorm_radicalDenomIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) : IsMaxOfRange (A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x) (fun n => (A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x *
      A.idealNorm g₂ x ^ ν) ^ (ν.factorial / n) * A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) x ^ (ν.factorial - ν.factorial / n)) ν := by
  refine (isMaxOfRange_idealNorm_rangeSum L C (isStable_denomTerm C S) hx ν).congr fun n hn => ?_
  beta_reduce
  simp only [denomTerm]
  rw [(idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_powIdeal C (isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _)) _) (isStable_powIdeal C (isStable_radicalSumIdeal C S) _) hx).1,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_mulIdeal C (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _)) S.h2 hx).2.2.1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_radicalSumIdeal C S) S.h2 hx).2.2.1,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_mulIdeal_powIdeal C S n) (isStable_powIdeal C S.h2 _) hx).1, idealNorm_mulIdeal_powIdeal_eq_maxDerivNorm L C S hx hG hn, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L S.h2 S.h2 hx).2.2.1]

lemma idealNorm_radicalPowIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space) :
    A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x = A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) x ^ ν.factorial :=
  (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L (isStable_radicalSumIdeal C S) (isStable_radicalSumIdeal C S) hx).2.2.1 _

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

end RadicalIdeals

section BallSupRatio

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A : LocalizedFrame k} {s W' g₁ g₂ : IdealSheaf k A.K} {ν : ℕ} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}

lemma idealNorm_pos (C : OrderCalculus k) {J : IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) : 0 < A.idealNorm J x :=
  ((C.num A.K A.j A.F s J hs.1 hJ.1 x hx).2 hG).2.1

lemma isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) (h2 : 0 < A.idealNorm g₂ x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) :
    IsMaxOfRange (A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x) (fun n => (A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) ^ ν.factorial *
      (maxDerivNorm A.F s W' n x ^ (ν.factorial / n) * ballSup A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x ^
        (ν.factorial - ν.factorial / n))) ν := by
  refine (isMaxOfRange_idealNorm_radicalDenomIdeal L C S hx hG).congr fun n _ => ?_
  beta_reduce
  rw [idealNorm_radicalSumIdeal L C S hx hG h2 h12]
  set P := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν
  set M := ν.factorial
  have hP : A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x * A.idealNorm g₂ x ^ ν = P * maxDerivNorm A.F s W' n x := by ring
  have hM : M = M / n + (M - M / n) := by have := Nat.div_le_self M n; omega
  rw [hP, mul_pow, mul_pow]
  conv_rhs => rw [hM, pow_add]
  rw [← hM]; ring

lemma ballSup_le_ballSup_ratio_iff_le (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hab : Λ ^ ν.factorial * A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x = A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : ballSup A.F s W' r x ≤ ballSup A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x ↔ r ≤ Λ := by
  have h2 : 0 < A.idealNorm g₂ x := idealNorm_pos C S.hs S.h2 hx hG
  have hs0 : 0 < A.idealNorm s x := idealNorm_pos C S.hs S.hs hx hG
  set t := A.idealNorm g₁ x / A.idealNorm g₂ x
  have ht0 : 0 ≤ t := div_nonneg (idealNorm_nonneg L S.h1 hx) h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', hD0, hrmax⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hx hG
  set Z := ballSup A.F s W' t x
  have hZ : 0 < Z := by
    have := (hrmax t ht0 ht1).1 0
    simp only [pow_zero, mul_one] at this
    exact hD0.trans_le this
  set P := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν
  have hP : 0 < P := by positivity
  set M := ν.factorial
  have hMpos : 0 < M := Nat.factorial_pos ν
  have hb := isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup L C S hx hG h2 h12
  have ha : A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x = P ^ M * Z ^ M := by
    rw [idealNorm_radicalPowIdeal L C S hx, idealNorm_radicalSumIdeal L C S hx hG h2 h12, mul_pow]
  have hbpos : 0 < A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x := by
    refine lt_of_lt_of_le ?_ (hb.apply_le (Nat.zero_le ν))
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    positivity
  have hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M := fun n h1 hn => Nat.dvd_factorial h1 hn
  have hc := pow_mul_le_pow_mul_pow_iff (r := r) hDnn hZ hP hMpos hdvd hb hr0
  rw [← ha] at hc
  have e1 : r ≤ Λ ↔ r ^ M * A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x ≤ A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x := by
    rw [← hab, mul_le_mul_iff_of_pos_right hbpos, pow_le_pow_iff_left₀ hr0 hΛ hMpos.ne']
  rw [e1, hc, sup_le_iff_pow_mul_le hr0 hr1 (hrmax r hr0 hr1).1 (hrmax r hr0 hr1).2 ?_ hDnn hν']
  · exact ⟨fun h => ⟨hr1, h⟩, fun h => h.2⟩
  · have := (hrmax t ht0 ht1).1 0
    simpa using this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

end BallSupRatio

section BallSupAtRadius

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A : LocalizedFrame k} {s W' g₁ g₂ : IdealSheaf k A.K} {ν : ℕ} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}

lemma isDominatedAt_self (C : OrderCalculus k) (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s w) : A.IsDominatedAt s s w :=
  ((C.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 hG).1

theorem exists_point_ballSup_eq_at_radius (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s w) (hse1 : A.IsDominatedAt s g₁ w) (hse2 : A.IsDominatedAt s g₂ w) (h12 : A.idealNorm g₁ w ≤ A.idealNorm g₂ w) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hab : Λ ^ ν.factorial * A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w = A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w) :
    0 < Λ ∧ Λ ≤ 1 ∧ A.idealNorm g₁ w / A.idealNorm g₂ w ≤ Λ ∧
    ballSup A.F s W' Λ w = ballSup A.F s W' (A.idealNorm g₁ w / A.idealNorm g₂ w) w ∧
    ∃ η ∈ A.F.tube A.space, (∀ J, A.F.IsAdmissibleIdeal A.space J → A.idealNorm J η = ballSup A.F s J Λ w) ∧
      A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) η = A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) w ∧
      A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) η = A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w ∧
      A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) η ≤ A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w := by
  have h2 : 0 < A.idealNorm g₂ w := idealNorm_pos C S.hs S.h2 hw hG
  have hs0 : 0 < A.idealNorm s w := idealNorm_pos C S.hs S.hs hw hG
  set t := A.idealNorm g₁ w / A.idealNorm g₂ w with htdef
  have ht0 : 0 ≤ t := div_nonneg (idealNorm_nonneg L S.h1 hw) h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', hD0, hrmax⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hw hG
  set Z := ballSup A.F s W' t w with hZdef
  have hZ : 0 < Z := by
    have h0 := (hrmax t ht0 ht1).1 0
    simp only [pow_zero, mul_one] at h0
    exact hD0.trans_le h0
  set P := A.idealNorm s w ^ partialDegreeSum d ν * A.idealNorm g₂ w ^ ν with hPdef
  have hP : 0 < P := by positivity
  set M := ν.factorial with hMdef
  have hMpos : 0 < M := Nat.factorial_pos ν
  have hb := isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup L C S hw hG h2 h12
  have ha : A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w = P ^ M * Z ^ M := by
    rw [idealNorm_radicalPowIdeal L C S hw, idealNorm_radicalSumIdeal L C S hw hG h2 h12, mul_pow]
  have hapos : 0 < A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w := by rw [ha]; positivity
  have hab_le : A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w ≤ A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w := by
    refine le_of_eq_of_le ?_ (hb.apply_le (Nat.zero_le ν))
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    exact ha
  have hbpos : 0 < A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w := hapos.trans_le hab_le
  have hΛpos : 0 < Λ := by
    rcases hΛ.eq_or_lt with h | h
    · rw [← h, zero_pow hMpos.ne', zero_mul] at hab
      linarith
    · exact h
  have hΛ1 : Λ ≤ 1 := by
    have hM1 : Λ ^ M ≤ 1 := by
      by_contra hc
      have hlt := mul_lt_mul_of_pos_right (not_le.mp hc) hbpos
      linarith
    exact (pow_le_one_iff_of_nonneg hΛ hMpos.ne').1 hM1
  have htΛ : t ≤ Λ := (ballSup_le_ballSup_ratio_iff_le L C S hw hG h12 hΛ hab ht0 ht1).1 le_rfl
  have hmono := ((C.num A.K A.j A.F s W' S.hs.1 S.hW.1 w hw).2 hG).2.2.2.2.2.2.2.1
  have hBΛ : ballSup A.F s W' Λ w = Z :=
    le_antisymm ((ballSup_le_ballSup_ratio_iff_le L C S hw hG h12 hΛ hab hΛ hΛ1).2 le_rfl) (hmono t Λ ht0 htΛ hΛ1)
  refine ⟨hΛpos, hΛ1, htΛ, hBΛ, ?_⟩
  obtain ⟨η, hη, hGη, hJ⟩ := exists_point_idealNorm_eq_ballSup C S.hs hw hG hΛ hΛ1
  have hsη : A.idealNorm s η = A.idealNorm s w :=
    (hJ s S.hs.1).1.trans (ballSup_eq_idealNorm_of_isDominatedAt C S.hs S.hs hw (isDominatedAt_self C S.hs hw hG) hΛ hΛ1)
  have h1η : A.idealNorm g₁ η = A.idealNorm g₁ w := (hJ g₁ S.h1.1).1.trans (ballSup_eq_idealNorm_of_isDominatedAt C S.hs S.h1 hw hse1 hΛ hΛ1)
  have h2η : A.idealNorm g₂ η = A.idealNorm g₂ w := (hJ g₂ S.h2.1).1.trans (ballSup_eq_idealNorm_of_isDominatedAt C S.hs S.h2 hw hse2 hΛ hΛ1)
  have h2η' : 0 < A.idealNorm g₂ η := h2η ▸ h2
  have h12η : A.idealNorm g₁ η ≤ A.idealNorm g₂ η := h1η ▸ h2η ▸ h12
  have hZη : ballSup A.F s W' (A.idealNorm g₁ η / A.idealNorm g₂ η) η = Z := by
    rw [h1η, h2η, ← htdef, (hJ W' S.hW.1).2 t ht0 ht1, max_eq_left htΛ, hBΛ]
  have hcη : A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) η = A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) w := by
    rw [idealNorm_radicalSumIdeal L C S hη hGη h2η' h12η, idealNorm_radicalSumIdeal L C S hw hG h2 h12, hZη, hsη, h2η]
  refine ⟨η, hη, fun J hJ' => (hJ J hJ').1, hcη, by rw [idealNorm_radicalPowIdeal L C S hη, idealNorm_radicalPowIdeal L C S hw, hcη], ?_⟩
  have hbη := isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup L C S hη hGη h2η' h12η
  rw [hZη, hsη, h2η] at hbη
  obtain ⟨hDnnη, -, -, hrmaxη⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hη hGη
  have hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M := fun n h1 hn => Nat.dvd_factorial h1 hn
  have hc := (pow_mul_le_pow_mul_pow_iff (r := Λ) hDnnη hZ hP hMpos hdvd hbη hΛ).2 ⟨hΛ1, fun n _ _ => by
    have hn := (hrmaxη Λ hΛ hΛ1).1 n
    rw [(hJ W' S.hW.1).2 Λ hΛ hΛ1, max_self, hBΛ] at hn
    linarith [mul_comm (Λ ^ n) (maxDerivNorm A.F s W' n η)]⟩
  rw [← ha, ← hab] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

end BallSupAtRadius

section BallSupLogRefinement

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A : LocalizedFrame k}

theorem ballSup_eq_of_isLogRefinement (C : OrderCalculus k) {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') (hLR : IsLogRefinement A.F s s')
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {R y : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s') (hwR : w.HasCenterOn R)
    (hy : y ∈ normalizedBlowup A.space s) (hgy : IsLogRegular A.boundaryIdeal y) (hd : Dominates R y) :
    IsLogRegularAtCenter A.F s w ∧ IsLogRegular A.boundaryIdeal R ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w := by
  have hCy : IsCenterOnBlowup A.F s w y := ⟨hy, hasCenter_of_dominates hwR hd⟩
  have hCR : IsCenterOnBlowup A.F s' w R := ⟨hR, hwR⟩
  have hLogBlowupPoint := (hLR w hw y R hCy hCR).2 hgy
  obtain ⟨hgR, -, hJ⟩ := C.lb.good A.pp hs.1 hs'.1 hw hCy hCR hgy hLogBlowupPoint
  refine ⟨⟨y, hCy, hgy⟩, hgR, ?_⟩
  intro J hJ' r h0 h1
  exact (hJ J hJ').2 r h0 h1

theorem ballSup_mulIdeal_powIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (FC : FamilyHypotheses k) {s W g₂ : IdealSheaf k A.K} (hs : A.IsStable s) (hW : A.IsStable W)
    (h2 : A.IsStable g₂) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s w) (hse2 : A.IsDominatedAt s g₂ w) (E ν : ℕ) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ballSup A.F s (mulIdeal W (mulIdeal (powIdeal s E) (powIdeal g₂ ν))) r w =
      ballSup A.F s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) r w * (A.idealNorm s w ^ E * A.idealNorm g₂ w ^ ν) := by
  obtain ⟨η, hη, -, hJ⟩ := exists_point_idealNorm_eq_ballSup C hs hw hG h0 h1
  have hStablePow := isStable_powIdeal C hs E
  have hGν := isStable_powIdeal C h2 ν
  have hH : A.IsStable (mulIdeal W (mulIdeal (powIdeal s E) (powIdeal g₂ ν))) := isStable_mulIdeal C hW (isStable_mulIdeal C hStablePow hGν)
  rw [← (hJ _ hH.1).1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hW (isStable_mulIdeal C hStablePow hGν) hη).1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hStablePow hGν hη).1,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hs hs hη).2.2.1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L h2 h2 hη).2.2.1, (hJ W hW.1).1, (hJ s hs.1).1, (hJ g₂ h2.1).1,
    ballSup_eq_idealNorm_of_isDominatedAt C hs hs hw (isDominatedAt_self C hs hw hG) h0 h1, ballSup_eq_idealNorm_of_isDominatedAt C hs h2 hw hse2 h0 h1,
    ballSup_integralClosureIdeal L C FC hs hW hw hG h0 h1]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

end BallSupLogRefinement

section LambdaRadius

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsLambdaRadius (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) (DE : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsIdealOfDerivativeNorm k) :
    ExistsLambdaRadius k := by
  intro A s W g₁ g₂ hs hW h1 h2 hg
  obtain ⟨hW', hSI⟩ := isStable_integralClosureIdeal L FC hW
  obtain ⟨ν, hν⟩ := C.bound A.K A.j A.F s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) hs.1 hW'.1
  choose D d hD using fun n => DE A s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) n hs hW' hSI
  have S : RadicalHypotheses A s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) g₁ g₂ ν D d := ⟨hs, hW', h1, h2, fun n => (hD n).1, fun n => (hD n).2, hν⟩
  have hH := isStable_mulIdeal C hW (isStable_mulIdeal C (isStable_powIdeal C hs (partialDegreeSum d ν)) (isStable_powIdeal C h2 ν))
  refine ⟨radicalPowIdeal s g₁ g₂ ν D d, radicalDenomIdeal s g₁ g₂ ν D d, radicalSumIdeal s g₁ g₂ ν D d, ν.factorial, partialDegreeSum d ν, ν,
    partialDegreeSum d ν * ν.factorial, ν * ν.factorial, isStable_radicalPowIdeal C S, isStable_radicalDenomIdeal C S, isStable_radicalSumIdeal C S, Nat.factorial_pos ν,
    fun w hw hG => ?_, fun s' hs' hLR hPr => ?_⟩
  · obtain ⟨-, -, h12⟩ := hg w hw hG
    have h2p := idealNorm_pos C hs h2 hw hG
    have ht0 : 0 ≤ A.idealNorm g₁ w / A.idealNorm g₂ w := div_nonneg (idealNorm_nonneg L h1 hw) h2p.le
    have ht1 : A.idealNorm g₁ w / A.idealNorm g₂ w ≤ 1 := (div_le_one h2p).2 h12
    have hBW : ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s W r w = ballSup A.F s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) r w :=
      fun r h0 h1 => (ballSup_integralClosureIdeal L C FC hs hW hw hG h0 h1).symm
    refine ⟨?_, ?_, fun Λ hΛ hab r hr0 hr1 => ?_⟩
    · rw [idealNorm_radicalSumIdeal L C S hw hG h2p h12, hBW _ ht0 ht1]; ring
    · rw [idealNorm_radicalPowIdeal L C S hw, idealNorm_radicalSumIdeal L C S hw hG h2p h12, hBW _ ht0 ht1, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    · rw [hBW r hr0 hr1, hBW _ ht0 ht1]; exact ballSup_le_ballSup_ratio_iff_le L C S hw hG h12 hΛ hab hr0 hr1
  · set V₀ : BirationalSpace k A.K := {R ∈ normalizedBlowup A.space s | IsLogRegular (pullback A.F.X A.F.π) R} with hV₀
    have hop := C.cn.opens (F := A.F) hs.1 hs.1 hs.1 V₀ (List.mem_cons_self ..)
    have hop' := C.cn.opens (F := A.F) hs'.1 hs'.1 hs'.1 {R ∈ normalizedBlowup A.space s' | IsLogRegular (pullback A.F.X A.F.π) R}
      (List.mem_cons_self ..)
    have hpre := C.cn.pre (F := A.F) hs.1 hs'.1 hop.1 hop.2.1
    have hVeq : {R ∈ normalizedBlowup A.space s' | ∃ y ∈ normalizedBlowup A.space s, IsLogRegular A.boundaryIdeal y ∧ Dominates R y} =
        {R ∈ normalizedBlowup A.F.X s' | ∃ y ∈ V₀, Dominates R y} := by
      ext R; constructor
      · rintro ⟨hR, y, hy, hgy, hd⟩; exact ⟨hR, y, ⟨hy, hgy⟩, hd⟩
      · rintro ⟨hR, y, ⟨hy, hgy⟩, hd⟩; exact ⟨hR, y, hy, hgy, hd⟩
    have hmodel : A.F.IsNormalizedBlowup (normalizedBlowup A.space s') := ⟨s', hs'.1, rfl⟩
    have htube : A.F.tube (normalizedBlowup A.space s') = A.F.tube A.space := (L.model.var hmodel).2.2.2.2.1
    refine ⟨⟨hs', hH, isStable_radicalPowIdeal C S, isStable_radicalDenomIdeal C S, isStable_radicalSumIdeal C S⟩, Nat.factorial_pos ν, by rw [hVeq]; exact hpre.1,
      by rw [hVeq]; exact hpre.2, ⟨hop'.2.2.1, ⊤, hop.2.2.1, hop.2.2.2, le_rfl, subset_rfl⟩, ?_, ?_⟩
    · rintro R ⟨hR, y, hy, hgy, hd⟩
      obtain ⟨⟨w, hw, -, hwc⟩, -⟩ := L.model.surj hmodel hR
      exact (ballSup_eq_of_isLogRefinement C hs hs' hLR hw hR hwc hy hgy hd).2.1
    · rintro w ⟨hwR, hwπ, R, ⟨hR, y, hy, hgy, hd⟩, hwc⟩ Λ hΛ hab
      have hw : w ∈ A.F.tube A.space := htube ▸ ⟨hwR, hwπ, R, hR, hwc⟩
      obtain ⟨hG, -, hT⟩ := ballSup_eq_of_isLogRefinement C hs hs' hLR hw hR hwc hy hgy hd
      obtain ⟨hse1, hse2, h12⟩ := hg w hw hG
      obtain ⟨-, hΛ1, -, hBΛ, η, -, hJ, hcη, haη, hbη⟩ := exists_point_ballSup_eq_at_radius L C S hw hG hse1 hse2 h12 hΛ hab
      have h2p := idealNorm_pos C hs h2 hw hG
      refine ⟨hΛ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hT _ (isStable_radicalPowIdeal C S).1 Λ hΛ hΛ1, ← hJ _ (isStable_radicalPowIdeal C S).1, haη]
      · rw [hT _ (isStable_radicalDenomIdeal C S).1 Λ hΛ hΛ1, ← hJ _ (isStable_radicalDenomIdeal C S).1]; exact hbη
      · rw [hT _ (isStable_radicalSumIdeal C S).1 Λ hΛ hΛ1, ← hJ _ (isStable_radicalSumIdeal C S).1, hcη]
      · rw [hT _ hH.1 Λ hΛ hΛ1, pow_zero, mul_one, ballSup_mulIdeal_powIdeal L C FC hs hW h2 hw hG hse2 _ _ hΛ hΛ1, hBΛ,
          idealNorm_radicalSumIdeal L C S hw hG h2p h12]; ring
      · intro r hr hr1
        have hr0 : 0 ≤ r := hΛ.trans hr.le
        rw [hT _ hH.1 Λ hΛ hΛ1, hT _ hH.1 r hr0 hr1, ballSup_mulIdeal_powIdeal L C FC hs hW h2 hw hG hse2 _ _ hΛ hΛ1,
          ballSup_mulIdeal_powIdeal L C FC hs hW h2 hw hG hse2 _ _ hr0 hr1]
        have hPpos : 0 < A.idealNorm s w ^ partialDegreeSum d ν * A.idealNorm g₂ w ^ ν := by
          have := idealNorm_pos C hs hs hw hG; positivity
        refine mul_lt_mul_of_pos_right ?_ hPpos
        rw [hBΛ]
        exact lt_of_not_ge fun h => absurd ((ballSup_le_ballSup_ratio_iff_le L C S hw hG h12 hΛ hab hr0 hr1).1 h) (not_le.2 hr)
      · intro hΛeq
        have see : ∀ J, A.IsStable J → A.idealNorm J η ≤ A.idealNorm J w → A.IsDominatedAt s J w := fun J hJs hle =>
          (C.num A.K A.j A.F s J hs.1 hJs.1 w hw).1.2 ⟨hG, calc
            ballSup A.F s J 1 w = ballSup A.F s J Λ w := by rw [hΛeq]
            _ = A.idealNorm J η := (hJ J hJs.1).symm
            _ ≤ A.idealNorm J w := hle⟩
        have sa := see _ (isStable_radicalPowIdeal C S) haη.le
        have sb := see _ (isStable_radicalDenomIdeal C S) hbη
        have sc := see _ (isStable_radicalSumIdeal C S) hcη.le
        have ops : ∀ a b : IdealSheaf k A.K, A.IsStable a → A.IsStable b → (A.IsDominatedAt s (mulIdeal a b) w ↔ A.IsDominatedAt s a w ∧ A.IsDominatedAt s b w) :=
          fun a b ha hb => (C.see.ops A s a b hs.1 ha.1 hb.1 w hw).1
        have sbc := (ops _ _ (isStable_radicalDenomIdeal C S) (isStable_radicalSumIdeal C S)).2 ⟨sb, sc⟩
        have sabc := (ops _ _ (isStable_radicalPowIdeal C S) (isStable_mulIdeal C (isStable_radicalDenomIdeal C S) (isStable_radicalSumIdeal C S))).2 ⟨sa, sbc⟩
        have hsee := (ops _ _ (isStable_mulIdeal C (isStable_radicalPowIdeal C S) (isStable_mulIdeal C (isStable_radicalDenomIdeal C S) (isStable_radicalSumIdeal C S))) h2).2 ⟨sabc, hse2⟩
        obtain ⟨R', hCR', hpr⟩ := hPr w hw hsee
        have pm : ∀ a b : IdealSheaf k A.K, A.IsStable a → A.IsStable b → (IsPrincipalAt (pullback A.F.X (mulIdeal a b)) R' ↔
            IsPrincipalAt (pullback A.F.X a) R' ∧ IsPrincipalAt (pullback A.F.X b) R') :=
          fun a b ha hb => C.cn.pr_mul (F := A.F) hs'.1 ha.1 hb.1 hCR'.1
        obtain ⟨habc, -⟩ := (pm _ _ (isStable_mulIdeal C (isStable_radicalPowIdeal C S) (isStable_mulIdeal C (isStable_radicalDenomIdeal C S) (isStable_radicalSumIdeal C S))) h2).1 hpr
        obtain ⟨pa, pbc⟩ := (pm _ _ (isStable_radicalPowIdeal C S) (isStable_mulIdeal C (isStable_radicalDenomIdeal C S) (isStable_radicalSumIdeal C S))).1 habc
        obtain ⟨pb, pc⟩ := (pm _ _ (isStable_radicalDenomIdeal C S) (isStable_radicalSumIdeal C S)).1 pbc
        exact ⟨⟨R', hCR', pa⟩, ⟨R', hCR', pb⟩, ⟨R', hCR', pc⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LambdaRadius
