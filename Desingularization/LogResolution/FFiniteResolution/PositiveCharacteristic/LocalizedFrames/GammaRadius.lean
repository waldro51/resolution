module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RadiusOfCoeffBound

@[expose] public section

section GammaRadiusBasic

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (h : IsNormalSeparatedVariety X) : IsOpenIn X X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := h
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  refine ⟨B, hch B hB, hRB, ?_⟩
  rw [hX]
  exact Set.subset_biUnion_of_mem hB

theorem isStable_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) :
    A.IsStable (BirationalSubalgebras.integralClosureIdeal I) ∧ BallFamilies.IsStrictlyStable A.c A.space (BirationalSubalgebras.integralClosureIdeal I) := by
  have hInv : BallFamilies.IsStable A.c A.space I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hE := (FC.chainProperties.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv hInv).1
  have hS := (FC.stability.icl_rad A.c A.F.var A.F.inv hE hInv).1
  have hS' := ((FC.stability.sinv A.c A.F.var A.F.inv).1 hS).1
  have hQ := (L.model.qops (L.model.self A.F).1 (isOpenIn_self A.F.var) hI.1 hI.1).2.2.2.1
  exact ⟨⟨hQ, hS'.2.2⟩, hS⟩

section
variable (C : OrderCalculus k) (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point}
  (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w)
include C hs hJ hw hg

theorem ballSup_one_pos : 0 < ballSup A.F s J 1 w := by
  obtain ⟨hD0, hpos, -, hDle, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have := hDle 0
  rw [hD0] at this
  linarith

theorem maxDerivNorm_pos (n : ℕ) : 0 < maxDerivNorm A.F s J n w := by
  obtain ⟨hD0, hpos, hmono, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have : maxDerivNorm A.F s J 0 w ≤ maxDerivNorm A.F s J n w := hmono (Nat.zero_le n)
  rw [hD0] at this
  linarith

theorem maxDerivNorm_div_ballSup_mem_Icc : ∀ n, 0 ≤ maxDerivNorm A.F s J n w / ballSup A.F s J 1 w ∧ maxDerivNorm A.F s J n w / ballSup A.F s J 1 w ≤ 1 := by
  intro n
  have hB := ballSup_one_pos C A hs hJ hw hg
  have hD := maxDerivNorm_pos C A hs hJ hw hg n
  obtain ⟨-, -, -, hDle, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  exact ⟨div_nonneg hD.le hB.le, (div_le_one hB).2 (hDle n)⟩

theorem maxDerivNorm_eq_ballSup_one_iff (ν : ℕ) : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w ↔
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s J 1 w * r ^ ν ≤ ballSup A.F s J r w := by
  have hB := ballSup_one_pos C A hs hJ hw hg
  have hDp := maxDerivNorm_pos C A hs hJ hw hg
  obtain ⟨hD0, hpos, hmono, hDle, hB1, hBs0, hball, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  constructor
  · intro h r h0 h1
    rw [← h]
    exact (hball r h0 h1).1 ν
  · intro h
    by_contra hne
    have hlt : maxDerivNorm A.F s J ν w < ballSup A.F s J 1 w := lt_of_le_of_ne (hDle ν) hne
    have ht : Filter.Tendsto (fun r : ℝ => ballSup A.F s J 1 w * r ^ ν) (nhdsWithin 1 (Set.Iio 1))
        (nhds (ballSup A.F s J 1 w * 1 ^ ν)) :=
      ((continuous_const.mul (continuous_pow ν)).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at ht
    have hev1 := ht.eventually (lt_mem_nhds hlt)
    have hev2 : ∀ᶠ r in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
    have hev3 : ∀ᶠ r in nhdsWithin (1:ℝ) (Set.Iio 1), r < 1 := self_mem_nhdsWithin
    obtain ⟨r, hr, hr0, hr1⟩ := (hev1.and (hev2.and hev3)).exists
    obtain ⟨n, hn⟩ := (hball r hr0.le hr1.le).2
    have key := h r hr0.le hr1.le
    rw [← hn] at key
    rcases le_or_gt n ν with hnν | hnν
    · have h1 : maxDerivNorm A.F s J n w * r ^ n ≤ maxDerivNorm A.F s J n w :=
        mul_le_of_le_one_right (hDp n).le (pow_le_one₀ hr0.le hr1.le)
      have h2 : maxDerivNorm A.F s J n w ≤ maxDerivNorm A.F s J ν w := hmono hnν
      linarith
    · have h1 : maxDerivNorm A.F s J n w * r ^ n ≤ ballSup A.F s J 1 w * r ^ n :=
        mul_le_mul_of_nonneg_right (hDle n) (pow_nonneg hr0.le n)
      have h2 : r ^ n ≤ r ^ (ν + 1) := pow_le_pow_of_le_one hr0.le hr1.le hnν
      have h3 : ballSup A.F s J 1 w * r ^ (ν + 1) < ballSup A.F s J 1 w * r ^ ν := by
        rw [pow_succ, ← mul_assoc]
        exact mul_lt_of_lt_one_right (mul_pos hB (pow_pos hr0 ν)) hr1
      nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]

theorem gaussNorm_div_ballSup_eq (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    CubeVariables.GaussNormRadii.gaussNorm (fun n => maxDerivNorm A.F s J n w / ballSup A.F s J 1 w) r = ballSup A.F s J r w / ballSup A.F s J 1 w := by
  have hB := ballSup_one_pos C A hs hJ hw hg
  obtain ⟨-, -, -, -, -, -, hball, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have hcc := maxDerivNorm_div_ballSup_mem_Icc C A hs hJ hw hg
  unfold CubeVariables.GaussNormRadii.gaussNorm
  apply le_antisymm
  · apply ciSup_le
    intro n
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hball r h0 h1).1 n) hB.le
  · obtain ⟨n, hn⟩ := (hball r h0 h1).2
    refine le_trans (le_of_eq ?_) (le_ciSup (CubeVariables.GaussNormRadii.RadiusEstimates.bddAbove_range_mul_pow hcc h0 h1) n)
    rw [div_mul_eq_mul_div, hn]
end

section
variable (C : OrderCalculus k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {w : A.Point}
  (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w)
include C hs hw hg

theorem gammaRadius_spec {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) (ν : ℕ) (hν : 1 ≤ ν)
    (hord : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w) :
    0 < gammaRadius A s J ν w ∧ gammaRadius A s J ν w ≤ 1 ∧ ballSup A.F s J (gammaRadius A s J ν w) w = gammaRadius A s J ν w ^ ν * ballSup A.F s J 1 w ∧
    (∃ n < ν, maxDerivNorm A.F s J n w * gammaRadius A s J ν w ^ n = ballSup A.F s J 1 w * gammaRadius A s J ν w ^ ν) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → (ballSup A.F s J r w ≤ ballSup A.F s J 1 w * r ^ ν ↔ gammaRadius A s J ν w ≤ r) := by
  have hB := ballSup_one_pos C A hs hJ hw hg
  set c : ℕ → ℝ := fun n => maxDerivNorm A.F s J n w / ballSup A.F s J 1 w with hcdef
  have h := CubeVariables.GaussNormRadii.thresholdRadiusProperties c ν hν (maxDerivNorm_div_ballSup_mem_Icc C A hs hJ hw hg) (div_pos (maxDerivNorm_pos C A hs hJ hw hg 0) hB)
    ⟨ν, le_rfl, by simp only [c, hord]; exact div_self hB.ne'⟩
  change 0 < gammaRadius A s J ν w ∧ gammaRadius A s J ν w ≤ 1 ∧ CubeVariables.GaussNormRadii.gaussNorm c (gammaRadius A s J ν w) = gammaRadius A s J ν w ^ ν ∧
    (∃ n < ν, c n * gammaRadius A s J ν w ^ n = gammaRadius A s J ν w ^ ν) ∧ (gammaRadius A s J ν w < 1 → c ν = 1) ∧
    ∀ r, 0 < r → r ≤ 1 → (CubeVariables.GaussNormRadii.gaussNorm c r ≤ r ^ ν ↔ gammaRadius A s J ν w ≤ r) at h
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [gaussNorm_div_ballSup_eq C A hs hJ hw hg _ h1.le h2, div_eq_iff hB.ne'] at h3
    exact h3
  · obtain ⟨n, hn, he⟩ := h4
    refine ⟨n, hn, ?_⟩
    simp only [c] at he
    rw [div_mul_eq_mul_div, div_eq_iff hB.ne'] at he
    rw [he, mul_comm]
  · intro r hr0 hr1
    rw [← h6 r hr0 hr1, gaussNorm_div_ballSup_eq C A hs hJ hw hg r hr0.le hr1, div_le_iff₀ hB, mul_comm (r ^ ν)]

theorem maxDerivNorm_eq_ballSup_congr {J J' : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) (hJ' : A.F.IsAdmissibleIdeal A.space J')
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s J r w = ballSup A.F s J' r w) (ν : ℕ) :
    maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w ↔ maxDerivNorm A.F s J' ν w = ballSup A.F s J' 1 w := by
  rw [maxDerivNorm_eq_ballSup_one_iff C A hs hJ hw hg, maxDerivNorm_eq_ballSup_one_iff C A hs hJ' hw hg]
  refine forall_congr' fun r => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  rw [hB r h0 h1, hB 1 zero_le_one le_rfl]

theorem gammaRadius_eq_of_ballSup_eq_of_maxDerivNorm_eq {J J' : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) (hJ' : A.F.IsAdmissibleIdeal A.space J')
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s J r w = ballSup A.F s J' r w) (ν : ℕ) (hν : 1 ≤ ν)
    (hord : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w) :
    gammaRadius A s J ν w = gammaRadius A s J' ν w := by
  have hord' := (maxDerivNorm_eq_ballSup_congr C A hs hw hg hJ hJ' hB ν).1 hord
  obtain ⟨a1, a2, -, -, a5⟩ := gammaRadius_spec C A hs hw hg hJ ν hν hord
  obtain ⟨b1, b2, -, -, b5⟩ := gammaRadius_spec C A hs hw hg hJ' ν hν hord'
  apply le_antisymm
  · refine (a5 _ b1 b2).1 ?_
    rw [hB _ b1.le b2, hB 1 zero_le_one le_rfl]
    exact (b5 _ b1 b2).2 le_rfl
  · refine (b5 _ a1 a2).1 ?_
    rw [← hB _ a1.le a2, ← hB 1 zero_le_one le_rfl]
    exact (a5 _ a1 a2).2 le_rfl

theorem ballSup_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) {I : IdealSheaf k A.K} (hI : A.F.IsAdmissibleIdeal A.space I) (hI' : A.F.IsAdmissibleIdeal A.space (BirationalSubalgebras.integralClosureIdeal I))
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ballSup A.F s (BirationalSubalgebras.integralClosureIdeal I) r w = ballSup A.F s I r w := by
  obtain ⟨R, hR, hgood⟩ := hg
  obtain ⟨η, hη, R', -, -, -, -, -, hJ⟩ := C.ballPt _ _ _ s A.pp hs w hw R hR hgood r h0 h1
  rw [← (hJ _ hI').1, ← (hJ _ hI).1]
  obtain ⟨-, -, R0, hR0, hc0⟩ := hη
  exact (L.valuation_point.norm_ops A.F.var hI.1 hI.1 ⟨R0, hR0, hc0⟩).2.2.2.1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius

end GammaRadiusBasic

section GammaRadiusSupremum

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rpow_one_div_pow_factorial {ν n : ℕ} (hn : n < ν) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))) ^ ν.factorial = x ^ (ν.factorial / (ν - n)) := by
  have hm : 0 < ν - n := Nat.sub_pos_of_lt hn
  have hdvd : (ν - n) ∣ ν.factorial := Nat.dvd_factorial hm (Nat.sub_le ν n)
  have hM : ν.factorial = (ν - n) * (ν.factorial / (ν - n)) := (Nat.mul_div_cancel' hdvd).symm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x]
  congr 1
  conv_lhs => rw [hM]
  have : ((ν - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem exists_eq_sSup_and_le_sSup {ν : ℕ} (hν : 1 ≤ ν) (y : ℕ → ℝ) :
    (∃ n < ν, sSup {t | ∃ n < ν, t = y n} = y n) ∧ ∀ n < ν, y n ≤ sSup {t | ∃ n < ν, t = y n} := by
  have hS : {t | ∃ n < ν, t = y n} = y '' Set.Iio ν := by
    ext t; constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  have hfin : (y '' Set.Iio ν).Finite := (Set.finite_Iio ν).image y
  have hne : (y '' Set.Iio ν).Nonempty := ⟨y 0, 0, (show 0 < ν by omega), rfl⟩
  rw [hS]
  refine ⟨?_, fun n hn => le_csSup hfin.bddAbove ⟨n, hn, rfl⟩⟩
  obtain ⟨n, hn, he⟩ := hne.csSup_mem hfin
  exact ⟨n, hn, he.symm⟩

theorem pow_div_eq_sSup_rpow_pow_factorial {ν : ℕ} (hν : 1 ≤ ν) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) {n₀ : ℕ} (hn₀ : n₀ < ν)
    (hmax : ∀ n < ν, x n ^ (ν.factorial / (ν - n)) ≤ x n₀ ^ (ν.factorial / (ν - n₀))) :
    x n₀ ^ (ν.factorial / (ν - n₀)) =
      sSup {t | ∃ n < ν, t = x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))} ^ ν.factorial := by
  set y : ℕ → ℝ := fun n => x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ)) with hy
  have hy0 : ∀ n, 0 ≤ y n := fun n => Real.rpow_nonneg (hx n) _
  obtain ⟨⟨n₁, hn₁, h1⟩, h2⟩ := exists_eq_sSup_and_le_sSup hν y
  change x n₀ ^ (ν.factorial / (ν - n₀)) = sSup {t | ∃ n < ν, t = y n} ^ ν.factorial
  rw [h1]
  have hM : ν.factorial ≠ 0 := Nat.factorial_ne_zero ν
  have e0 : y n₀ ^ ν.factorial = x n₀ ^ (ν.factorial / (ν - n₀)) := rpow_one_div_pow_factorial hn₀ (hx n₀)
  have e1 : y n₁ ^ ν.factorial = x n₁ ^ (ν.factorial / (ν - n₁)) := rpow_one_div_pow_factorial hn₁ (hx n₁)
  have hle : y n₀ ≤ y n₁ := h1 ▸ h2 n₀ hn₀
  have hge : y n₁ ≤ y n₀ := by
    rw [← pow_le_pow_iff_left₀ (hy0 n₁) (hy0 n₀) hM, e0, e1]; exact hmax n₁ hn₁
  rw [← e0, le_antisymm hle hge]

theorem sSup_rpow_one_div_le_one {ν : ℕ} (hν : 1 ≤ ν) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1) :
    sSup {t | ∃ n < ν, t = x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))} ≤ 1 := by
  obtain ⟨⟨n₁, -, h1⟩, -⟩ := exists_eq_sSup_and_le_sSup hν (fun n => x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ)))
  rw [h1]
  exact Real.rpow_le_one (hx n₁).1 (hx n₁).2 (by positivity)

theorem sSup_rpow_one_div_nonneg {ν : ℕ} (hν : 1 ≤ ν) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) :
    0 ≤ sSup {t | ∃ n < ν, t = x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ))} := by
  obtain ⟨⟨n₁, -, h1⟩, -⟩ := exists_eq_sSup_and_le_sSup hν (fun n => x n ^ ((1:ℝ) / ((ν - n : ℕ) : ℝ)))
  rw [h1]; exact Real.rpow_nonneg (hx n₁) _

theorem exists_point_idealNorm_eq_ballSup (C : OrderCalculus k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ η ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s η ∧ A.idealNorm s η = A.idealNorm s w ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J →
      A.idealNorm J η = ballSup A.F s J r w ∧ ∀ r', 0 ≤ r' → r' ≤ 1 → ballSup A.F s J r' η = ballSup A.F s J (max r r') w := by
  obtain ⟨R, hR, hgood⟩ := hg
  obtain ⟨η, hη, R', hCn', -, hgood', -, -, hJ⟩ := C.ballPt _ _ _ s A.pp hs w hw R hR hgood r h0 h1
  refine ⟨η, hη, ⟨R', hCn', hgood'⟩, ?_, hJ⟩
  show idealNorm A.F.X s η = idealNorm A.F.X s w
  rw [(hJ s hs).1]
  obtain ⟨-, -, -, -, -, hBs0, -, hBmono, -⟩ := (C.num _ _ _ s s hs hs w hw).2 ⟨R, hR, hgood⟩
  have hsee : A.IsDominatedAt s s w := ((C.see.ops A s s s hs hs hs w hw).2.2.2.2.2 ⟨R, hR, hgood⟩).1
  have hle := ((C.num _ _ _ s s hs hs w hw).1.1 hsee).2
  refine le_antisymm (le_trans (hBmono r 1 h0 h1 le_rfl) hle) ?_
  rw [← hBs0]; exact hBmono 0 r le_rfl h0 h1

section
variable {K : Type u} [Field K] [Algebra k K]
def succPow (c : IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => c
  | m + 1 => mulIdeal (succPow c m) c
def rangeSum (T : ℕ → IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => T 0
  | m + 1 => addIdeal (rangeSum T m) (T (m + 1))
end

theorem isStable_succPow (C : OrderCalculus k) (A : LocalizedFrame k) {c : IdealSheaf k A.K} (hc : A.IsStable c) : ∀ m, A.IsStable (succPow c m)
  | 0 => hc
  | m + 1 => ((C.see.st A).2.2 _ _ (isStable_succPow C A hc m) hc).1

theorem isStable_rangeSum (C : OrderCalculus k) (A : LocalizedFrame k) {T : ℕ → IdealSheaf k A.K} (hT : ∀ n, A.IsStable (T n)) : ∀ m, A.IsStable (rangeSum T m)
  | 0 => hT 0
  | m + 1 => ((C.see.st A).2.2 _ _ (isStable_rangeSum C A hT m) (hT (m + 1))).2.1

theorem idealNorm_succPow (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (A : LocalizedFrame k) {c : IdealSheaf k A.K} (hc : A.IsStable c) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : ∀ m, A.idealNorm (succPow c m) w = A.idealNorm c w ^ (m + 1)
  | 0 => by simp [succPow]
  | m + 1 => by
    have ih := idealNorm_succPow L C A hc hw m
    simp only [LocalizedFrame.idealNorm] at ih ⊢
    show idealNorm A.F.X (mulIdeal (succPow c m) c) w = _
    rw [(L.valuation_point.norm_ops A.F.var (isStable_succPow C A hc m).1.1 hc.1.1 hw.2.2).1, ih, ← pow_succ]

theorem isGreatest_idealNorm_rangeSum (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (A : LocalizedFrame k) {T : ℕ → IdealSheaf k A.K} (hT : ∀ n, A.IsStable (T n)) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : ∀ m, (∀ n ≤ m, A.idealNorm (T n) w ≤ A.idealNorm (rangeSum T m) w) ∧
      ∃ n ≤ m, A.idealNorm (rangeSum T m) w = A.idealNorm (T n) w
  | 0 => ⟨fun n hn => by rw [Nat.le_zero.1 hn]; rfl, ⟨0, le_rfl, rfl⟩⟩
  | m + 1 => by
    have e : A.idealNorm (rangeSum T (m + 1)) w = max (A.idealNorm (rangeSum T m) w) (A.idealNorm (T (m + 1)) w) :=
      (L.valuation_point.norm_ops A.F.var (isStable_rangeSum C A hT m).1.1 (hT (m + 1)).1.1 hw.2.2).2.1
    obtain ⟨ih1, n, hn, ih2⟩ := isGreatest_idealNorm_rangeSum L C A hT hw m
    rw [e]
    refine ⟨fun n' hn' => ?_, ?_⟩
    · rcases Nat.lt_or_ge n' (m + 1) with h | h
      · exact le_trans (ih1 n' (Nat.lt_succ_iff.1 h)) (le_max_left _ _)
      · rw [le_antisymm hn' h]; exact le_max_right _ _
    · rcases le_total (A.idealNorm (rangeSum T m) w) (A.idealNorm (T (m + 1)) w) with h | h
      · exact ⟨m + 1, le_rfl, max_eq_right h⟩
      · exact ⟨n, Nat.le_succ_of_le hn, (max_eq_left h).trans ih2⟩

theorem isPrincipalAt_pullback_succPow (C : OrderCalculus k) (A : LocalizedFrame k) {t c : IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) (hc : A.IsStable c) {R : Subalgebra k A.K}
    (hR : R ∈ normalizedBlowup A.space t) (hp : IsPrincipalAt (pullback A.space c) R) : ∀ m, IsPrincipalAt (pullback A.space (succPow c m)) R
  | 0 => hp
  | m + 1 => (C.cn.pr_mul ht (isStable_succPow C A hc m).1 hc.1 hR).2 ⟨isPrincipalAt_pullback_succPow C A ht hc hR hp m, hp⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius

end GammaRadiusSupremum

section GammaRadiusIdeals

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem mul_pow_mul_pow_sub_eq_pow_mul_pow {S B x : ℝ} {q M : ℕ} (hq : q ≤ M) :
    (S * (x * B)) ^ q * (S * B) ^ (M - q) = (S * B) ^ M * x ^ q := by
  conv_rhs => rw [← Nat.sub_add_cancel hq, pow_add]
  rw [mul_pow, mul_pow, mul_pow S B q]; ring

theorem exists_isStable_ideals_idealNorm_gammaRadius (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (FC : FamilyHypotheses k) (DE : BallFamilies.ExistsIdealOfDerivativeNorm k) (A : LocalizedFrame k) {s I p : IdealSheaf k A.K} {ν : ℕ}
    (hs : A.IsStable s) (hI : A.IsStable I) (hp : A.IsStable p) (hν : 1 ≤ ν) :
    ∃ (a b c E D : IdealSheaf k A.K) (d : ℕ), A.IsStable a ∧ A.IsStable b ∧ A.IsStable c ∧ A.IsStable E ∧ A.IsStable D ∧ 0 < d ∧
    (∀ t : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space t → ∀ R ∈ normalizedBlowup A.space t, IsPrincipalAt (pullback A.space E) R →
      IsPrincipalAt (pullback A.space p) R ∧ IsPrincipalAt (pullback A.space b) R ∧ IsPrincipalAt (pullback A.space c) R ∧ IsPrincipalAt (pullback A.space s) R ∧
      IsPrincipalAt (pullback A.space (addIdeal D c)) R) ∧
    (∀ w ∈ A.F.tube A.space, A.IsDominatedAt s p w → A.IsDominatedAt s c w → A.IsDominatedAt s D w → A.IsDominatedAt s E w) ∧
    ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w →
      A.idealNorm c w = A.idealNorm s w ^ d * ballSup A.F s I 1 w ∧ A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s (BirationalSubalgebras.integralClosureIdeal I) ν w ∧
      A.idealNorm b w = A.idealNorm c w ^ ν.factorial ∧ A.idealNorm a w = A.idealNorm b w * gammaRadius A s (BirationalSubalgebras.integralClosureIdeal I) ν w ^ ν.factorial ∧
      A.idealNorm a w ≤ A.idealNorm b w ∧ A.IsDominatedAt s c w ∧
      (maxDerivNorm A.F s (BirationalSubalgebras.integralClosureIdeal I) ν w = ballSup A.F s (BirationalSubalgebras.integralClosureIdeal I) 1 w → A.IsDominatedAt s D w) := by
  obtain ⟨hI', hSI⟩ := isStable_integralClosureIdeal L FC A hI
  set I' := BirationalSubalgebras.integralClosureIdeal I with hI'def
  obtain ⟨ν₀, hν₀⟩ := C.bound _ _ _ s I' hs.1 hI'.1
  have hD := fun n => DE A s I' n hs hI' hSI
  choose D₀ e hD₀ using hD
  set N := max ν ν₀ with hN
  set d := (Finset.range (N + 1)).sup e + 1 with hd
  have hed : ∀ n ≤ N, e n ≤ d := fun n hn =>
    le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) (Nat.le_succ _)
  have hst := C.see.st A
  set Dm : ℕ → IdealSheaf k A.K := fun n => mulIdeal (D₀ n) (powIdeal s (d - e n)) with hDm
  have hDmst : ∀ n, A.IsStable (Dm n) := fun n => (hst.2.2 _ _ (hD₀ n).1 ((hst.2.2 s s hs hs).2.2 _)).1
  have hDmnm : ∀ n ≤ N, ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w →
      A.idealNorm (Dm n) w = A.idealNorm s w ^ d * maxDerivNorm A.F s I' n w := by
    intro n hn w hw hg
    have h0 := (hD₀ n).2 w hw hg
    simp only [LocalizedFrame.idealNorm] at h0 ⊢
    show idealNorm A.F.X (mulIdeal (D₀ n) (powIdeal s (d - e n))) w = _
    have hpowQ := ((hst.2.2 s s hs hs).2.2 (d - e n)).1.1
    rw [(L.valuation_point.norm_ops A.F.var (hD₀ n).1.1.1 hpowQ hw.2.2).1, (L.valuation_point.norm_ops A.F.var hs.1.1 hs.1.1 hw.2.2).2.2.1, h0]
    conv_rhs => rw [← Nat.add_sub_cancel' (hed n hn), pow_add]
    ring
  set M := ν.factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos ν
  set c := Dm ν₀ with hc
  set D := Dm ν with hDdef
  set T : ℕ → IdealSheaf k A.K := fun n => mulIdeal (powIdeal (Dm n) (M / (ν - n))) (powIdeal c (M - M / (ν - n))) with hT
  have hTst : ∀ n, A.IsStable (T n) := fun n =>
    (hst.2.2 _ _ ((hst.2.2 _ _ (hDmst n) (hDmst n)).2.2 _) ((hst.2.2 _ _ (hDmst ν₀) (hDmst ν₀)).2.2 _)).1
  set b := succPow c (M - 1) with hb
  set a := rangeSum T (ν - 1) with ha
  set E := mulIdeal (mulIdeal (mulIdeal (mulIdeal p c) D) s) (addIdeal D c) with hE
  have hcst : A.IsStable c := hDmst ν₀
  have hDst : A.IsStable D := hDmst ν
  have hbst : A.IsStable b := isStable_succPow C A hcst _
  have hast : A.IsStable a := isStable_rangeSum C A hTst _
  have hm := fun x y (hx : A.IsStable x) (hy : A.IsStable y) => (hst.2.2 x y hx hy).1
  have hadd : A.IsStable (addIdeal D c) := (hst.2.2 D c hDst hcst).2.1
  have hEst : A.IsStable E := hm _ _ (hm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs) hadd
  refine ⟨a, b, c, E, D, d, hast, hbst, hcst, hEst, hDst, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro t ht R hR hER
    have pm := fun x y (hx : A.IsStable x) (hy : A.IsStable y) => C.cn.pr_mul ht hx.1 hy.1 hR
    obtain ⟨h4, h5⟩ := (pm _ _ (hm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs) hadd).1 hER
    obtain ⟨h3, hsR⟩ := (pm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs).1 h4
    obtain ⟨h2, -⟩ := (pm _ _ (hm _ _ hp hcst) hDst).1 h3
    obtain ⟨hpR, hcR⟩ := (pm _ _ hp hcst).1 h2
    exact ⟨hpR, isPrincipalAt_pullback_succPow C A ht hcst hR hcR _, hcR, hsR, h5⟩
  · intro w hw hsp hsc hsD
    have hg : IsLogRegularAtCenter A.F s w := (C.see.ops A s p p hs.1 hp.1 hp.1 w hw).2.2.2.2.1 hsp
    have hss : A.IsDominatedAt s s w := ((C.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 hg).1
    have ops := fun x y (hx : A.IsStable x) (hy : A.IsStable y) => C.see.ops A s x y hs.1 hx.1 hy.1 w hw
    refine (ops _ _ (hm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs) hadd).1.2 ⟨?_, (ops D c hDst hcst).2.1 hsD hsc⟩
    refine (ops _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs).1.2 ⟨?_, hss⟩
    refine (ops _ _ (hm _ _ hp hcst) hDst).1.2 ⟨?_, hsD⟩
    exact (ops _ _ hp hcst).1.2 ⟨hsp, hsc⟩
  · intro w hw hg
    have hB' := ballSup_one_pos C A hs.1 hI'.1 hw hg
    have hspos : 0 < A.idealNorm s w := ((C.num _ _ _ s s hs.1 hs.1 w hw).2 hg).2.1
    have hS : 0 < A.idealNorm s w ^ d := pow_pos hspos d
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => ballSup_integralClosureIdeal C A hs.1 hw hg L hI.1 hI'.1 r h0 h1
    have hcn : A.idealNorm c w = A.idealNorm s w ^ d * ballSup A.F s I' 1 w :=
      (hDmnm ν₀ (le_max_right _ _) w hw hg).trans (by rw [hν₀ w hw hg])
    have hcn' : A.idealNorm c w = A.idealNorm s w ^ d * ballSup A.F s I 1 w := by rw [hcn, hBicl 1 zero_le_one le_rfl]
    have hDn : A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s I' ν w := hDmnm ν (le_max_left _ _) w hw hg
    have hbn : A.idealNorm b w = A.idealNorm c w ^ M := by rw [hb, idealNorm_succPow L C A hcst hw, Nat.sub_add_cancel hMpos]
    have hcpos : 0 < A.idealNorm c w := by rw [hcn]; exact mul_pos hS hB'
    have hbpos : 0 < A.idealNorm b w := by rw [hbn]; exact pow_pos hcpos M
    set x : ℕ → ℝ := fun n => maxDerivNorm A.F s I' n w / ballSup A.F s I' 1 w with hx
    have hxc : ∀ n, 0 ≤ x n ∧ x n ≤ 1 := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius.maxDerivNorm_div_ballSup_mem_Icc C A hs.1 hI'.1 hw hg
    have hTn : ∀ n < ν, A.idealNorm (T n) w = A.idealNorm b w * x n ^ (M / (ν - n)) := by
      intro n hn
      have hq : M / (ν - n) ≤ M := Nat.div_le_self _ _
      show idealNorm A.F.X (mulIdeal (powIdeal (Dm n) (M / (ν - n))) (powIdeal c (M - M / (ν - n)))) w = _
      have hp1 := ((hst.2.2 _ _ (hDmst n) (hDmst n)).2.2 (M / (ν - n))).1.1
      have hp2 := ((hst.2.2 _ _ hcst hcst).2.2 (M - M / (ν - n))).1.1
      rw [(L.valuation_point.norm_ops A.F.var hp1 hp2 hw.2.2).1,
        (L.valuation_point.norm_ops A.F.var (hDmst n).1.1 (hDmst n).1.1 hw.2.2).2.2.1,
        (L.valuation_point.norm_ops A.F.var hcst.1.1 hcst.1.1 hw.2.2).2.2.1]
      have e1 : idealNorm A.F.X (Dm n) w = A.idealNorm s w ^ d * (x n * ballSup A.F s I' 1 w) := by
        rw [show x n * ballSup A.F s I' 1 w = maxDerivNorm A.F s I' n w by simp only [hx]; rw [div_mul_cancel₀ _ hB'.ne']]
        exact hDmnm n (le_trans hn.le (le_max_left _ _)) w hw hg
      have e2 : idealNorm A.F.X c w = A.idealNorm s w ^ d * ballSup A.F s I' 1 w := hcn
      have e3 : A.idealNorm b w = (A.idealNorm s w ^ d * ballSup A.F s I' 1 w) ^ M := by rw [hbn, hcn]
      rw [e1, e2, e3]; exact mul_pow_mul_pow_sub_eq_pow_mul_pow hq
    obtain ⟨hall, n₀, hn₀, heq⟩ := isGreatest_idealNorm_rangeSum L C A hTst hw (ν - 1)
    have hn₀' : n₀ < ν := by omega
    have hmax : ∀ n < ν, x n ^ (M / (ν - n)) ≤ x n₀ ^ (M / (ν - n₀)) := by
      intro n hn
      have h := hall n (by omega)
      rw [heq, hTn n hn, hTn n₀ hn₀'] at h
      exact le_of_mul_le_mul_left h hbpos
    have hgam := pow_div_eq_sSup_rpow_pow_factorial hν x (fun n => (hxc n).1) hn₀' hmax
    have han : A.idealNorm a w = A.idealNorm b w * gammaRadius A s I' ν w ^ M := by
      rw [ha, heq, hTn n₀ hn₀', hgam]; rfl
    have hg1 : gammaRadius A s I' ν w ≤ 1 := sSup_rpow_one_div_le_one hν x hxc
    have hg0 : 0 ≤ gammaRadius A s I' ν w := sSup_rpow_one_div_nonneg hν x (fun n => (hxc n).1)
    refine ⟨hcn', hDn, hbn, han, ?_, ?_, ?_⟩
    · rw [han]; exact mul_le_of_le_one_right hbpos.le (pow_le_one₀ hg0 hg1)
    · refine ((C.num _ _ _ s c hs.1 hcst.1 w hw).1).2 ⟨hg, ?_⟩
      obtain ⟨η, hη, hgη, hsη, hJη⟩ := exists_point_idealNorm_eq_ballSup C A hs.1 hw hg 1 zero_le_one le_rfl
      rw [← (hJη c hcst.1).1]
      have h1 := hDmnm ν₀ (le_max_right _ _) η hη hgη
      rw [hν₀ η hη hgη, (hJη I' hI'.1).2 1 zero_le_one le_rfl, max_self, hsη, ← hcn] at h1
      exact h1.le
    · intro hord
      refine ((C.num _ _ _ s D hs.1 hDst.1 w hw).1).2 ⟨hg, ?_⟩
      obtain ⟨η, hη, hgη, hsη, hJη⟩ := exists_point_idealNorm_eq_ballSup C A hs.1 hw hg 1 zero_le_one le_rfl
      rw [← (hJη D hDst.1).1]
      have h1 := hDmnm ν (le_max_left _ _) η hη hgη
      have h2 := ((C.num _ _ _ s I' hs.1 hI'.1 η hη).2 hgη).2.2.2.1 ν
      rw [(hJη I' hI'.1).2 1 zero_le_one le_rfl, max_self, ← hord] at h2
      exact calc A.idealNorm D η = A.idealNorm s η ^ d * maxDerivNorm A.F s I' ν η := h1
        _ ≤ A.idealNorm s w ^ d * maxDerivNorm A.F s I' ν w := by
          rw [hsη]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hspos.le d)
        _ = A.idealNorm D w := hDn.symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius

end GammaRadiusIdeals

section TubeMonotonicity

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {S y : Subalgebra k K}
    (hc : w.HasCenterOn S) (hd : Dominates S y) : w.HasCenterOn y := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

theorem tube_mono {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) {V W : BirationalSpace k K}
    (h : V ⊆ W) : F.tube V ⊆ F.tube W :=
  fun _ ⟨h1, h2, R, hR, hc⟩ => ⟨h1, h2, R, h hR, hc⟩

theorem gammaRadius_congr (A : LocalizedFrame k) {s s' J : IdealSheaf k A.K} {w : A.Point} (ν : ℕ)
    (hD : ∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) (hB : ballSup A.F s' J 1 w = ballSup A.F s J 1 w) :
    gammaRadius A s' J ν w = gammaRadius A s J ν w := by
  unfold gammaRadius
  simp only [hD, hB]

theorem tube_normalizedBlowup (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {t : IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) :
    A.F.tube (normalizedBlowup A.space t) = A.F.tube A.space :=
  (L.model.var (L.model.isModel_normalizedBlowup (L.model.self A.F).1 ht)).2.2.2.2.1

theorem dominates_top_top {K : Type u} [Field K] [Algebra k K] :
    Dominates (⊤ : Subalgebra k K) ⊤ :=
  ⟨le_rfl, fun _ h => h⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius

end TubeMonotonicity

section GammaRadius

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsGammaRadius_of_existsIdealOfDerivativeNorm (L : CommutativeAlgebraHypotheses k) (_Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) (DE : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsIdealOfDerivativeNorm k) :
    ExistsGammaRadius k := by
  intro A s I p ν hs hI hp hν
  obtain ⟨a, b, c, E, D, d, hast, hbst, hcst, hEst, hDst, hd, hPr, hSeeE, hN⟩ := exists_isStable_ideals_idealNorm_gammaRadius L C FC DE A hs hI hp hν
  obtain ⟨hI', -⟩ := isStable_integralClosureIdeal L FC A hI
  set I' := BirationalSubalgebras.integralClosureIdeal I with hI'def
  set M := ν.factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos ν
  refine ⟨a, b, c, E, d, hEst, ?_⟩
  intro s' hs' hLR hEpr
  have hst := C.see.st A
  have hpowst : A.IsStable (powIdeal s d) := (hst.2.2 s s hs hs).2.2 d
  have hHst : A.IsStable (mulIdeal I (powIdeal s d)) := (hst.2.2 _ _ hI hpowst).1
  set V0 : BirationalSpace k A.K := {R ∈ normalizedBlowup A.space s | IsLogRegular (pullback A.F.X A.F.π) R} with hV0
  set V : BirationalSpace k A.K := {R ∈ normalizedBlowup A.space s' | IsLogRegular (pullback A.F.X A.F.π) R} ∩
    {R ∈ normalizedBlowup A.space s' | ∃ y ∈ V0, Dominates R y} ∩ {R ∈ normalizedBlowup A.space s' | IsPrincipalAt (pullback A.space E) R} ∩
    {R ∈ normalizedBlowup A.space s' | pullback A.space c R ⊆ pullback A.space D R} with hV
  have hO0 := C.cn.opens hs.1 hEst.1 hEst.1 _ (List.mem_cons_self ..)
  have hO1 := C.cn.opens hs'.1 hEst.1 hEst.1 _ (List.mem_cons_self ..)
  have hO2 := C.cn.opens hs'.1 hEst.1 hEst.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hO3 := C.cn.opens hs'.1 hDst.1 hcst.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hOp := C.cn.pre hs.1 hs'.1 hO0.1 hO0.2.1
  have hI12 := (C.cn.inter hs'.1 hO1.1 hO1.2.1 hOp.1 hOp.2).1
  have hI123 := (C.cn.inter hs'.1 hI12.1 hI12.2 hO2.1 hO2.2.1).1
  have hVo := (C.cn.inter hs'.1 hI123.1 hI123.2 hO3.1 hO3.2.1).1
  have hVtop : ⊤ ∈ V := ⟨⟨⟨hO1.2.2, ⟨hO1.2.2.1, ⊤, hO0.2.2, dominates_top_top⟩⟩, hO2.2.2⟩, hO3.2.2⟩
  have hVX : A.F.tube V ⊆ A.F.tube A.space := by
    rw [← tube_normalizedBlowup L A hs'.1]; exact tube_mono A.F (fun R hR => hR.1.1.1.1)
  have key : ∀ w ∈ A.F.tube V, ∃ S y, S ∈ V ∧ w.HasCenterOn S ∧ y ∈ V0 ∧ Dominates S y ∧ IsCenterOnBlowup A.F s w y ∧
      IsCenterOnBlowup A.F s' w S ∧ IsLogRegularAtCenter A.F s w ∧ w ∈ A.F.tube A.space ∧ (∀ J, A.F.IsAdmissibleIdeal A.space J → (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w) ∧
      maxDerivNorm A.F s I' ν w = ballSup A.F s I' 1 w ∧ maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w := by
    intro w hwV
    have hwX := hVX hwV
    obtain ⟨-, -, S, hSV, hcS⟩ := hwV
    obtain ⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩ := hSV
    obtain ⟨y, hy, hdom⟩ := hS2.2
    have hCy : IsCenterOnBlowup A.F s w y := ⟨hy.1, hasCenter_of_dominates hcS hdom⟩
    have hg : IsLogRegularAtCenter A.F s w := ⟨y, hCy, hy.2⟩
    have hCS : IsCenterOnBlowup A.F s' w S := ⟨hS1.1, hcS⟩
    have hlb := C.lb.good A.pp hs.1 hs'.1 hwX hCy hCS hy.2 ((hLR w hwX y S hCy hCS).2 hy.2)
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => ballSup_integralClosureIdeal C A hs.1 hwX hg L hI.1 hI'.1 r h0 h1
    obtain ⟨hcn, hDn, -⟩ := hN w hwX hg
    have hPadd := (hPr s' hs'.1 S hS1.1 hS3.2).2.2.2.2
    have hle : A.idealNorm c w ≤ A.idealNorm D w :=
      (C.cn.level hs'.1 hDst.1 hcst.1 hS1.1 hPadd ⟨hwX.1, hwX.2.1, S, rfl, hcS⟩).1 hS4.2
    rw [hcn, hDn] at hle
    have hspos : 0 < A.idealNorm s w ^ d := pow_pos ((C.num _ _ _ s s hs.1 hs.1 w hwX).2 hg).2.1 d
    have hle2 := le_of_mul_le_mul_left hle hspos
    have hDle := ((C.num _ _ _ s I' hs.1 hI'.1 w hwX).2 hg).2.2.2.1 ν
    have hord' : maxDerivNorm A.F s I' ν w = ballSup A.F s I' 1 w := by
      rw [hBicl 1 zero_le_one le_rfl] at hDle ⊢; exact le_antisymm hDle hle2
    have hord := (maxDerivNorm_eq_ballSup_congr C A hs.1 hwX hg hI.1 hI'.1 (fun r h0 h1 => (hBicl r h0 h1).symm) ν).2 hord'
    exact ⟨S, y, ⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩, hcS, hy, hdom, hCy, hCS, hg, hwX, hlb.2.2, hord', hord⟩
  have mulf : ∀ w ∈ A.F.tube A.space, ∀ y, IsCenterOnBlowup A.F s w y → IsLogRegular (pullback A.F.X A.F.π) y →
      (∀ n, maxDerivNorm A.F s (mulIdeal I (powIdeal s d)) n w = maxDerivNorm A.F s I n w * A.idealNorm s w ^ d) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s (mulIdeal I (powIdeal s d)) r w = ballSup A.F s I r w * A.idealNorm s w ^ d := by
    intro w hw y hCy hgy
    have hy' : y ∈ normalizedBlowup A.space (powIdeal s d) := by rw [L.nbl2.pow A.F.var hs.1.1 hd]; exact hCy.1
    have hPrAt : IsPrincipalAtCenter A.F s (powIdeal s d) w := ⟨y, hCy, (L.normalizedBlowup.var A.F.var hpowst.1.1).2.2.1 y hy'⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, hmul⟩ := (C.num _ _ _ s I hs.1 hI.1 w hw).2 ⟨y, hCy, hgy⟩
    have h := hmul (powIdeal s d) A.pp hpowst.1 hPrAt
    have hn : idealNorm A.F.X (powIdeal s d) w = A.idealNorm s w ^ d := (L.valuation_point.norm_ops A.F.var hs.1.1 hs.1.1 hw.2.2).2.2.1 d
    rw [hn] at h; exact h
  refine ⟨V, ⟨⟨hs', hHst, hast, hbst, hcst⟩, hMpos, hVo.1, hVo.2, hVtop, fun y hy => hy.1.1.1.2, ?_⟩, ?_, ?_, ?_⟩
  · intro w hwV Λ hΛ0 hΛ
    obtain ⟨S, y, hSV, hcS, hy, hdom, hCy, hCS, hg, hwX, hlb, hord', hord⟩ := key w hwV
    obtain ⟨hcn, hDn, hbn, han, hab, -, -⟩ := hN w hwX hg
    have gI := gammaRadius_spec C A hs.1 hwX hg hI.1 ν hν hord
    have gI' := gammaRadius_spec C A hs.1 hwX hg hI'.1 ν hν hord'
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => ballSup_integralClosureIdeal C A hs.1 hwX hg L hI.1 hI'.1 r h0 h1
    have hGeq : gammaRadius A s I ν w = gammaRadius A s I' ν w :=
      gammaRadius_eq_of_ballSup_eq_of_maxDerivNorm_eq C A hs.1 hwX hg hI.1 hI'.1 (fun r h0 h1 => (hBicl r h0 h1).symm) ν hν hord
    have hspos : 0 < A.idealNorm s w := ((C.num _ _ _ s s hs.1 hs.1 w hwX).2 hg).2.1
    have hB1 := ballSup_one_pos C A hs.1 hI.1 hwX hg
    have hcpos : 0 < A.idealNorm c w := by rw [hcn]; positivity
    have hbpos : 0 < A.idealNorm b w := by rw [hbn]; positivity
    have hΛeq : Λ = gammaRadius A s I' ν w := by
      have h2 : Λ ^ M = gammaRadius A s I' ν w ^ M := by
        rw [han] at hΛ; exact mul_right_cancel₀ hbpos.ne' (hΛ.trans (mul_comm _ _))
      exact (pow_left_inj₀ hΛ0 gI'.1.le (Nat.factorial_ne_zero ν)).1 h2
    have hΛeq' : Λ = gammaRadius A s I ν w := hΛeq.trans hGeq.symm
    have hΛpos : 0 < Λ := hΛeq ▸ gI'.1
    have hΛ1 : Λ ≤ 1 := hΛeq ▸ gI'.2.1
    obtain ⟨η, hη, hgη, hsη, hJη⟩ := exists_point_idealNorm_eq_ballSup C A hs.1 hwX hg Λ hΛ0 hΛ1
    obtain ⟨hcnη, -, hbnη, hanη, -⟩ := hN η hη hgη
    have hcη : A.idealNorm c η = A.idealNorm c w := by
      rw [hcnη, hcn, hsη, (hJη I hI.1).2 1 zero_le_one le_rfl, max_eq_right hΛ1]
    have hbη : A.idealNorm b η = A.idealNorm b w := by rw [hbnη, hbn, hcη]
    have hordη : maxDerivNorm A.F s I' ν η = ballSup A.F s I' 1 η := by
      refine (maxDerivNorm_eq_ballSup_one_iff C A hs.1 hI'.1 hη hgη ν).2 (fun r h0 h1 => ?_)
      rw [(hJη I' hI'.1).2 1 zero_le_one le_rfl, (hJη I' hI'.1).2 r h0 h1, max_eq_right hΛ1]
      have h2 := (maxDerivNorm_eq_ballSup_one_iff C A hs.1 hI'.1 hwX hg ν).1 hord' (max Λ r) (le_trans hΛ0 (le_max_left _ _))
        (max_le hΛ1 h1)
      have h3 : r ^ ν ≤ (max Λ r) ^ ν := pow_le_pow_left₀ h0 (le_max_right _ _) ν
      exact le_trans (mul_le_mul_of_nonneg_left h3 (ballSup_one_pos C A hs.1 hI'.1 hwX hg).le) h2
    have gη := gammaRadius_spec C A hs.1 hη hgη hI'.1 ν hν hordη
    have hΓη : gammaRadius A s I' ν η ≤ Λ := by
      refine (gη.2.2.2.2 Λ hΛpos hΛ1).1 ?_
      rw [(hJη I' hI'.1).2 Λ hΛ0 hΛ1, max_self, (hJη I' hI'.1).2 1 zero_le_one le_rfl, max_eq_right hΛ1]
      rw [hΛeq, gI'.2.2.1]; exact le_of_eq (mul_comm _ _)
    have hmw := mulf w hwX y hCy hy.2
    refine ⟨hΛ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hlb a hast.1).2 Λ hΛ0 hΛ1, ← (hJη a hast.1).1]
      show A.idealNorm a η ≤ A.idealNorm a w
      rw [hanη, hbη, han]
      refine mul_le_mul_of_nonneg_left ?_ hbpos.le
      rw [← hΛeq]; exact pow_le_pow_left₀ gη.1.le hΓη M
    · rw [(hlb b hbst.1).2 Λ hΛ0 hΛ1, ← (hJη b hbst.1).1]; exact hbη.le
    · rw [(hlb c hcst.1).2 Λ hΛ0 hΛ1, ← (hJη c hcst.1).1]; exact hcη.le
    · rw [(hlb _ hHst.1).2 Λ hΛ0 hΛ1, hmw.2 Λ hΛ0 hΛ1, hcn, hΛeq', gI.2.2.1]; ring
    · intro r hr hr1
      have hr0 : 0 ≤ r := hΛ0.trans hr.le
      rw [(hlb _ hHst.1).2 Λ hΛ0 hΛ1, (hlb _ hHst.1).2 r hr0 hr1, hmw.2 Λ hΛ0 hΛ1, hmw.2 r hr0 hr1]
      refine mul_lt_mul_of_pos_right ?_ (pow_pos hspos d)
      rw [hΛeq', gI.2.2.1]
      have h2 := (maxDerivNorm_eq_ballSup_one_iff C A hs.1 hI.1 hwX hg ν).1 hord r hr0 hr1
      have h3 : gammaRadius A s I ν w ^ ν < r ^ ν := pow_lt_pow_left₀ (hΛeq' ▸ hr) gI.1.le (by omega)
      nlinarith
    · intro h1
      obtain ⟨-, hbS, hcS', -, -⟩ := hPr s' hs'.1 S hSV.1.1.1.1 hSV.1.2.2
      refine ⟨⟨S, hCS, ?_⟩, ⟨S, hCS, hbS⟩, ⟨S, hCS, hcS'⟩⟩
      have hle : ∀ w' ∈ A.F.tube {S}, idealNorm A.F.X a w' ≤ idealNorm A.F.X b w' := by
        intro w' hw'
        have hw'V : w' ∈ A.F.tube V := tube_mono A.F (Set.singleton_subset_iff.2 hSV) hw'
        obtain ⟨-, -, S', hS', hcS''⟩ := hw'
        rw [Set.mem_singleton_iff.1 hS'] at hcS''
        exact (hN w' (hVX hw'V) ⟨y, ⟨hy.1, hasCenter_of_dominates hcS'' hdom⟩, hy.2⟩).2.2.2.2.1
      have heq := C.cn.pr_of_le hs'.1 hast.1 hbst.1 hSV.1.1.1.1 hbS hle ⟨hwX.1, hwX.2.1, S, rfl, hcS⟩
        (show A.idealNorm a w = A.idealNorm b w by rw [← hΛ, h1, one_pow, one_mul])
      obtain ⟨g, hgb⟩ := hbS
      exact ⟨g, heq.trans hgb⟩
  · intro y hy
    have h := hPr s' hs'.1 y hy.1.1.1.1 hy.1.2.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro w hwX hsp hordI
    have hg : IsLogRegularAtCenter A.F s w := (C.see.ops A s p p hs.1 hp.1 hp.1 w hwX).2.2.2.2.1 hsp
    obtain ⟨R, hR, hgoodR⟩ := hg
    obtain ⟨S, hS, huniq⟩ := C.cn.ex hs'.1 hwX
    have hLRw := hLR w hwX R S hR hS
    have hlb := C.lb.good A.pp hs.1 hs'.1 hwX hR hS hgoodR (hLRw.2 hgoodR)
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => ballSup_integralClosureIdeal C A hs.1 hwX ⟨R, hR, hgoodR⟩ L hI.1 hI'.1 r h0 h1
    have hord' := (maxDerivNorm_eq_ballSup_congr C A hs.1 hwX ⟨R, hR, hgoodR⟩ hI.1 hI'.1
      (fun r h0 h1 => (hBicl r h0 h1).symm) ν).1 hordI
    obtain ⟨hcn, hDn, -, -, -, hsc, hsD⟩ := hN w hwX ⟨R, hR, hgoodR⟩
    obtain ⟨S', hS', hPS'⟩ := hEpr w hwX (hSeeE w hwX hsp hsc (hsD hord'))
    have hSS : S' = S := huniq S' hS'
    rw [hSS] at hPS'
    have hPadd := (hPr s' hs'.1 S hS.1 hPS').2.2.2.2
    have hle : A.idealNorm c w ≤ A.idealNorm D w := by
      rw [hcn, hDn, hord', hBicl 1 zero_le_one le_rfl]
    have hinc := (C.cn.level hs'.1 hDst.1 hcst.1 hS.1 hPadd ⟨hwX.1, hwX.2.1, S, rfl, hS.2⟩).2 hle
    have hSV : S ∈ V := ⟨⟨⟨⟨hS.1, hlb.1⟩, ⟨hS.1, R, ⟨hR.1, hgoodR⟩, hLRw.1⟩⟩, ⟨hS.1, hPS'⟩⟩, ⟨hS.1, hinc⟩⟩
    exact ⟨hwX.1, hwX.2.1, S, hSV, hS.2⟩
  · intro w hwV
    obtain ⟨S, y, hSV, hcS, hy, hdom, hCy, hCS, hg, hwX, hlb, hord', hord⟩ := key w hwV
    obtain ⟨hcn, hDn, hbn, han, hab, -, -⟩ := hN w hwX hg
    have gI := gammaRadius_spec C A hs.1 hwX hg hI.1 ν hν hord
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => ballSup_integralClosureIdeal C A hs.1 hwX hg L hI.1 hI'.1 r h0 h1
    have hGeq : gammaRadius A s I ν w = gammaRadius A s I' ν w :=
      gammaRadius_eq_of_ballSup_eq_of_maxDerivNorm_eq C A hs.1 hwX hg hI.1 hI'.1 (fun r h0 h1 => (hBicl r h0 h1).symm) ν hν hord
    have hGs' : gammaRadius A s' I ν w = gammaRadius A s I ν w :=
      gammaRadius_congr A ν (fun n => (hlb I hI.1).1 n) ((hlb I hI.1).2 1 zero_le_one le_rfl)
    have hmw := mulf w hwX y hCy hy.2
    refine ⟨hGs' ▸ gI.1, by rw [hGs', hGeq, han, mul_comm], ?_, ?_⟩
    · intro hsee
      obtain ⟨hgs', hle⟩ := (C.num _ _ _ s' I hs'.1 hI.1 w hwX).1.1 hsee
      refine le_antisymm (hGs' ▸ gI.2.1) ?_
      have hD0 := ((C.num _ _ _ s' I hs'.1 hI.1 w hwX).2 hgs').1
      have hB' := ballSup_one_pos C A hs'.1 hI.1 hwX hgs'
      have hx1 : 1 ≤ maxDerivNorm A.F s' I 0 w / ballSup A.F s' I 1 w := by
        rw [hD0, le_div_iff₀ hB', one_mul]; exact hle
      refine le_trans ?_ ((exists_eq_sSup_and_le_sSup hν (fun n => (maxDerivNorm A.F s' I n w / ballSup A.F s' I 1 w) ^
        ((1:ℝ) / ((ν - n : ℕ) : ℝ)))).2 0 (by omega))
      exact Real.one_le_rpow hx1 (by positivity)
    · obtain ⟨n, hn, he⟩ := gI.2.2.2.1
      refine ⟨n, hn, ?_⟩
      rw [hGs', (hlb _ hHst.1).1 n, hmw.1 n, hcn]
      linear_combination (A.idealNorm s w ^ d) * he

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end GammaRadius
