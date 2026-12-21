module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialsAtLogBlowupPoint

@[expose] public section

section LogTaylorTranslation

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem mem_tube_and_hasCenter_of_mem_tube_singleton (A : LocalizedFrame k) {W : IdealSheaf k A.K} {x : Subalgebra k A.K} (hx : x ∈ normalizedBlowup A.space W) {w : A.Point}
    (hw : w ∈ A.F.tube {x}) : w ∈ A.F.tube A.space ∧ w.HasCenterOn x := by
  obtain ⟨hwR, hw1, R, hR, hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR
  subst hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hx
  exact ⟨⟨hwR, hw1, R₀, hR₀, hasCenter_of_dominates hc hd⟩, hc⟩

theorem forall_coeff_le_idealNorm_iff_ballSup_le (hC : OrderCalculus k) (A : LocalizedFrame k) {t W : IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {y : Subalgebra k A.K} (hy : IsCenterOnBlowup A.F t w y) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsConstantCoeffSection τ) (hT : IsLogTaylorTranslation c 1 τ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ((∀ f ∈ pullback A.space W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
      ballSup A.F t W r w ≤ A.idealNorm W w) := by
  have hTay := (hC.taylor A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  constructor
  · intro h
    obtain ⟨f, hf, d, hfd⟩ := hTay.2
    rw [← hfd]
    exact h f hf d
  · intro h f hf d
    exact (hTay.1 f hf d).trans h

theorem exists_isLogTaylorTranslation (hL : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {y : Subalgebra k K}
    (hy : IsPoint y) (c : LogCoordinates y (π y)) :
    ∃ τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ ∧ IsLogTaylorTranslation c 1 τ := by
  obtain ⟨τ, h0, hT, -⟩ := (hL.taylorPt K π y hy c).1 1
  exact ⟨τ, h0, hT⟩

theorem apply_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {x : Subalgebra k K} (hc : w.HasCenterOn x) {u : K}
    (hu : IsUnitIn x u) : w.v u = 1 := by
  have h1 := (hc.2 u hu.1).1
  by_contra hne
  exact ((hc.2 u hu.1).2.1 (lt_of_le_of_ne h1 hne)) hu

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end LogTaylorTranslation

section RescaleFamily

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem coeff_rescaleFamily (v : K) (τ : K → MvPowerSeries σ K) (f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleFamily (fun _ => v) τ f) = v ^ Finsupp.degree d * coeff d (τ f) := by
  simp only [rescaleFamily, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem apply_pow {w : SeminormPoint k K} {f : K} (hf : f ∈ w.R) (n : ℕ) : w.v (f ^ n) = w.v f ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hf n) f hf, ih, pow_succ]

theorem false_of_lt_of_pow_mul_eq {V r C M : ℝ} {n : ℕ} (hV : 0 ≤ V) (hr : V < r) (hn : n ≠ 0) (hC : 0 ≤ C)
    (h1 : V ^ n * C = M) (h2 : C * r ^ n ≤ M) (hM : 0 < M) : False := by
  have hlt : V ^ n < r ^ n := pow_lt_pow_left₀ hr hV hn
  have hC0 : 0 < C := by
    rcases hC.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1; linarith
  nlinarith

theorem apply_pos_of_isUnitIn {w : SeminormPoint k K} {f : K} (hf : IsUnitIn w.R f) : 0 < w.v f := by
  rcases (w.nonneg f).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp f hf.1).1 h.symm) (not_not.2 hf)

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a / b) :=
  ⟨by rw [div_eq_mul_inv]; exact mul_mem ha.1 hb.2.2, div_ne_zero ha.2.1 hb.2.1,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem hb.1 ha.2.2⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end RescaleFamily

section BallInUnitBall

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem apply_le_and_isBallInUnitBall_iff_of_monomials (hL : CommutativeAlgebraHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : PowerSeriesMapProperties k)
    (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnBlowup A.F W w x) (hy : IsCenterOnBlowup A.F t w y) (hxy : Dominates x y) (hτ : IsConstantCoeffSection τ)
    (hT : IsLogTaylorTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m₁ m₂ : A.K) (hm₁ : m₁ ∈ monomials A.boundaryIdeal x)
    (hm₂ : m₂ ∈ monomials A.boundaryIdeal x) (hvx : m₁ / m₂ ∈ x) (hK : Preserves (rescaleFamily (fun _ => m₁ / m₂) τ) x)
    (hVis : ∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧
      MovesVisibly x M (rescaleFamily (fun _ => m₁ / m₂) τ)) :
    w.v m₁ ≤ w.v m₂ ∧ (IsBallInUnitBall A.boundaryIdeal τ x w r ↔ r * w.v m₂ ≤ w.v m₁) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -⟩ := exists_normalizedBlowupChart_of_isCenterOnModel hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hπy : A.boundaryIdeal y = spanIn y {p} := pullback_boundaryIdeal_eq_span_of_dominates hL hR₁ hp hyloc hd
  have hπyR : A.boundaryIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_span hGaussBoundRules hcy (hasCoeffsIn_span_apply_generator hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have hmx := fun {m : A.K} => mem_monomials_pullback_iff hL hR₁ hp hxloc hdx (m := m)
  have hU : ∀ m ∈ monomials A.boundaryIdeal x, IsUnitIn w.R m := fun m hm => isUnitIn_of_mem_radicalIn hcx.1 hpU (hmx.1 hm).2.2 (hcx.1 hm.1)
  set v := m₁ / m₂ with hv
  have hvU : IsUnitIn w.R v := isUnitIn_div (hU _ hm₁) (hU _ hm₂)
  have h12 : w.v m₁ = w.v v * w.v m₂ := by
    rw [← w.mul v hvU.1 m₂ (hcx.1 hm₂.1), hv, div_mul_cancel₀ _ hm₂.2.1]
  have hv1 : w.v v ≤ 1 := apply_le_one_of_hasCenter hcx hvx
  have hm2pos : 0 < w.v m₂ := apply_pos_of_isUnitIn (hU _ hm₂)
  have hv0 : 0 ≤ w.v v := w.nonneg v
  have key : IsBallInUnitBall A.boundaryIdeal τ x w r ↔ r ≤ w.v v := by
    constructor
    · intro hB
      by_contra hlt
      replace hlt := not_le.1 hlt
      obtain ⟨M, hM, d, hd0, hcase⟩ := hVis
      have hn : Finsupp.degree d ≠ 0 := by
        intro h0; exact hd0 ((Finsupp.degree_eq_zero_iff d).1 h0)
      rcases hcase with ⟨f, hf, hfu⟩ | ⟨m, hmM, hmu⟩
      · have hBf := hB.1 f hf
        have hcR : coeff d (τ f) ∈ w.R := hBf.1 d
        have hbd := hBf.2 d
        rw [hGaussBoundRules.rp_const] at hbd
        rw [coeff_rescaleFamily] at hfu
        have h1 := apply_eq_one_of_isUnitIn hcx hfu
        rw [w.mul _ (pow_mem hvU.1 _) _ hcR, apply_pow hvU.1] at h1
        exact false_of_lt_of_pow_mul_eq hv0 hlt hn (w.nonneg _) h1 hbd one_pos
      · obtain ⟨a, ha, b, hb, rfl⟩ := hM m hmM
        have haU := hU a ha
        have hbU := hU b hb
        have hBa := hB.2 a ha
        have hBb := hB.2 b hb
        have hinv : τ b⁻¹ = (τ b)⁻¹ := by
          rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ b]; exact hbU.2.1), ← map_mul,
            inv_mul_cancel₀ hbU.2.1, map_one]
        have hBbi : IsBoundedOnPolydisc w (fun _ => r) (τ b)⁻¹ (w.v b)⁻¹ := by
          have := hGaussBoundRules.inv hρ (by rw [hτ b]; exact hbU) (by rw [hτ b]; exact hBb)
          rwa [hτ b] at this
        have hBm : IsBoundedOnPolydisc w (fun _ => r) (τ (a / b)) (w.v a * (w.v b)⁻¹) := by
          rw [div_eq_mul_inv, map_mul, hinv]; exact hGaussBoundRules.mul hρ hBa hBbi
        have hmU : IsUnitIn w.R (a / b) := isUnitIn_div haU hbU
        have hwm : w.v (a / b) * w.v b = w.v a := by
          rw [← w.mul _ hmU.1 _ hbU.1, div_mul_cancel₀ _ hbU.2.1]
        have hbpos := apply_pos_of_isUnitIn hbU
        have hmv : w.v a * (w.v b)⁻¹ = w.v (a / b) := by
          rw [← hwm]; field_simp
        have hcR : coeff d (τ (a / b)) ∈ w.R := hBm.1 d
        have hbd := hBm.2 d
        rw [hGaussBoundRules.rp_const, hmv] at hbd
        rw [coeff_rescaleFamily] at hmu
        have h1 := apply_eq_one_of_isUnitIn hcx hmu
        have hmul := w.mul _ (hcx.1 hmu.1) _ hmU.1
        rw [h1, one_mul, div_mul_cancel₀ _ hmU.2.1, w.mul _ (pow_mem hvU.1 _) _ hcR, apply_pow hvU.1] at hmul
        exact false_of_lt_of_pow_mul_eq hv0 hlt hn (w.nonneg _) hmul hbd (apply_pos_of_isUnitIn hmU)
    · intro hr
      have hall : ∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 := by
        intro f hf
        have h1 : IsBoundedOnPolydisc w (fun _ => (1 : ℝ)) (rescale (fun _ => v) (τ f)) 1 :=
          hGaussBoundRules.keeps hcx (fun _ => ⟨zero_le_one, le_rfl⟩) (hK f hf)
        have h2 := (hGaussBoundRules.scl_iff (fun _ => hvU)).1 h1
        exact hGaussBoundRules.mono h2 (fun _ => ⟨hr0, by simpa using hr⟩) le_rfl
      exact ⟨hall, fun m hm => hBU.mono τ hρ hτ hcx.1 hall hpx hpU hpBd hm.1 (hmx.1 hm).2.2⟩
  refine ⟨by rw [h12]; nlinarith, key.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h12]; exact mul_le_mul_of_nonneg_right h hm2pos.le
  · rw [h12] at h; exact le_of_mul_le_mul_right h hm2pos

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end BallInUnitBall

section BallRadius

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasBallRadius_iff_exists_monomials (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) : ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W →
    z ∈ A.F.tube A.space →
    (A.HasBallRadius t W z ↔ ∃ x y, IsCenterOnBlowup A.F W z x ∧ IsCenterOnBlowup A.F t z y ∧ IsLogRegular A.boundaryIdeal x ∧ IsLogRegular A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁)) := by
  intro A t W z ht hW _
  constructor
  · rintro ⟨x, hxn, hzx, hgx, y, hyn, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, hP⟩
    refine ⟨x, y, ⟨hxn, hzx⟩, ⟨hyn, hasCenter_of_dominates hzx hxy⟩, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN,
      fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hxn hw
    obtain ⟨hP1, hP2⟩ := hP w hw
    refine ⟨hP1, fun r hr0 hr1 => ?_⟩
    have key := forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX ⟨hyn, hasCenter_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1
    exact key.symm.trans (hP2 r hr0 hr1)
  · rintro ⟨x, y, hx, hy, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN, hB⟩
    obtain ⟨τ, hτ, hT⟩ := exists_isLogTaylorTranslation hL (isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
    refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hx.1 hw
    refine ⟨(hB w hw).1, fun r hr0 hr1 => ?_⟩
    have key := forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX ⟨hy.1, hasCenter_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1
    exact key.trans ((hB w hw).2 r hr0 hr1)

theorem hasBallRadius_of_isLogBlowupPoint (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) : ∀ (A : LocalizedFrame k) (t t' W : IdealSheaf k A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.space t →
    A.F.IsAdmissibleIdeal A.space t' → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space → IsCenterOnBlowup A.F t z y → IsCenterOnBlowup A.F t' z y' → IsLogRegular A.boundaryIdeal y →
    IsLogBlowupPoint A.boundaryIdeal y y' → A.HasBallRadius t' W z → A.HasBallRadius t W z := by
  intro A t t' W z y y' ht ht' hW _ hy hy' hgy hLogBlowupPoint hR
  obtain ⟨x, hxn, hzx, hgx, y'', hyn'', hxy'', m₁, hm₁, m₂, hm₂, N, hN, c'', τ'', hτ'', hT'', hP⟩ := hR
  have hyeq : y'' = y' :=
    hL.valuation_point.cen_uniq (hL.normalizedBlowup.var A.F.var ht'.1).1 hyn'' hy'.1 (hasCenter_of_dominates hzx hxy'') hy'.2
  subst hyeq
  obtain ⟨c⟩ := hgy
  obtain ⟨τ, hτ, hT⟩ := exists_isLogTaylorTranslation hL (isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
  refine ⟨x, hxn, hzx, hgx, y, hy.1, dominates_trans hxy'' hLogBlowupPoint.1, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT,
    fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hxn hw
  obtain ⟨hP1, hP2⟩ := hP w hw
  have hwy' : IsCenterOnBlowup A.F t' w y'' := ⟨hyn'', hasCenter_of_dominates hwx hxy''⟩
  have hwy : IsCenterOnBlowup A.F t w y := ⟨hy.1, hasCenter_of_dominates hwx (dominates_trans hxy'' hLogBlowupPoint.1)⟩
  refine ⟨hP1, fun r hr0 hr1 => ?_⟩
  have hBs := ((hC.lb.good A.pp ht ht' hwX hwy hwy' ⟨c⟩ hLogBlowupPoint).2.2 W hW).2 r hr0 hr1
  rw [forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX hwy c τ hτ hT hr0 hr1, ← hBs,
    ← forall_coeff_le_idealNorm_iff_ballSup_le hC A ht' hW hwX hwy' c'' τ'' hτ'' hT'' hr0 hr1]
  exact hP2 r hr0 hr1

theorem hasBallRadius_of_movesVisibly (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : PowerSeriesMapProperties k) :
    ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnBlowup A.F W z x → IsCenterOnBlowup A.F t z y → IsLogRegular A.boundaryIdeal x → Dominates x y → IsConstantCoeffSection τ → IsLogTaylorTranslation c 1 τ → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → Preserves (rescaleFamily (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleFamily (fun _ => m₁ / m₂) τ)) →
    A.HasBallRadius t W z := by
  intro A t W z x y c τ m₁ m₂ ht hW _ hx hy hgx hxy hτ hT hm₁ hm₂ hvx hK hVis
  refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, 1, one_pos, c, τ, hτ, hT, fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hx.1 hw
  have hwy : IsCenterOnBlowup A.F t w y := ⟨hy.1, hasCenter_of_dominates hwx hxy⟩
  have h0 := apply_le_and_isBallInUnitBall_iff_of_monomials hL hGaussBoundRules hBU hSA A t W w x y c τ 0 ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT le_rfl
    zero_le_one m₁ m₂ hm₁ hm₂ hvx hK hVis
  refine ⟨h0.1, fun r hr0 hr1 => ?_⟩
  rw [forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX hwy c τ hτ hT hr0 hr1,
    ballSup_le_idealNorm_iff_isBallInUnitBall hL hC hGaussBoundRules hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1, pow_one]
  exact (apply_le_and_isBallInUnitBall_iff_of_monomials hL hGaussBoundRules hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1
    m₁ m₂ hm₁ hm₂ hvx hK hVis).2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallRadius

end BallRadius
