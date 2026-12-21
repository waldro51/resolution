import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadicalIdeals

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
