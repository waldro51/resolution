import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BlowupChartMonomials

section AdjoinQuotients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

def adjoinQuotientsBy (R₀ : Subalgebra k K) (T : Set K) (j : K) : Subalgebra k K :=
  Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' T)

theorem normalizedBlowupChart_eq_normalization (R₀ : Subalgebra k K) (T : Set K) (j : K) : normalizedBlowupChart R₀ T j = GlobalPresentations.normalization (adjoinQuotientsBy R₀ T j) := rfl

theorem le_adjoinQuotientsBy (R₀ : Subalgebra k K) (T : Set K) (j : K) : R₀ ≤ adjoinQuotientsBy R₀ T j := fun _ h =>
  Algebra.subset_adjoin (Or.inl h)

theorem div_mem_adjoinQuotientsBy {R₀ : Subalgebra k K} {T : Set K} {j t : K} (ht : t ∈ T) : t / j ∈ adjoinQuotientsBy R₀ T j :=
  Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)

theorem hasCoeffsIn_mul {σ : Type} {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_pow {σ : Type} {S : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) (n : ℕ) :
    HasCoeffsIn (S : Set K) (F ^ n) := by
  induction n with
  | zero =>
    classical
    intro d
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

theorem hasCoeffsIn_mono {σ : Type} {S S' : Subalgebra k K} (h : S ≤ S') {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (S : Set K) F) : HasCoeffsIn (S' : Set K) F := fun d => h (hF d)

theorem mvPowerSeries_C_ne_zero {σ : Type} {a : K} (ha : a ≠ 0) : (MvPowerSeries.C (σ := σ) a : MvPowerSeries σ K) ≠ 0 := by
  intro h
  apply ha
  have := congrArg MvPowerSeries.constantCoeff h
  simpa using this

theorem exists_unit_and_hasCoeffsIn_adjoinQuotientsBy (hSA : PowerSeriesMapProperties k) (hK : PreservationProperties k) {σ : Type} (τ : PowerSeriesHom k K σ) {R₀ : Subalgebra k K} {T : Set K} {j : K}
    (hj : j ∈ T) (hj0 : j ≠ 0) (hR₀ : Preserves τ (R₀ : Set K)) (hT : Preserves τ (spanIn R₀ T)) (hmove : IsConstantCoeffSection τ) :
    ∃ U : MvPowerSeries σ K, HasCoeffsIn (adjoinQuotientsBy R₀ T j : Set K) U ∧ HasCoeffsIn (adjoinQuotientsBy R₀ T j : Set K) U⁻¹ ∧ U * U⁻¹ = 1 ∧
      τ j = U * C j ∧ ∀ f ∈ adjoinQuotientsBy R₀ T j, HasCoeffsIn (adjoinQuotientsBy R₀ T j : Set K) (τ f) := by
  set B := adjoinQuotientsBy R₀ T j with hBdef
  have hdiv : ∀ t ∈ spanIn R₀ T, HasCoeffsIn (B : Set K) (τ t * C j⁻¹) := by
    intro t ht d
    rw [MvPowerSeries.coeff_mul_C, ← div_eq_mul_inv]
    exact div_mem_adjoin_of_mem_spanIn j (hT t ht d)
  set U := τ j * C j⁻¹ with hU
  have hUc : HasCoeffsIn (B : Set K) U := hdiv j (subset_spanIn hj)
  have hU0 : MvPowerSeries.constantCoeff U = 1 := by
    rw [hU, map_mul, hmove j, MvPowerSeries.constantCoeff_C, mul_inv_cancel₀ hj0]
  obtain ⟨hUi, hUU⟩ := hSA.coefIn_inv (R := B) hUc (by rw [hU0]; exact isUnitIn_one B)
  have hτj : τ j = U * C j := by
    rw [hU, mul_assoc, ← map_mul, inv_mul_cancel₀ hj0, map_one, mul_one]
  have hτinv : τ j⁻¹ = C j⁻¹ * U⁻¹ := by
    have h1 : τ j⁻¹ * τ j = 1 := by rw [← map_mul, inv_mul_cancel₀ hj0, map_one]
    calc τ j⁻¹ = τ j⁻¹ * (τ j * (C j⁻¹ * U⁻¹)) := by
          rw [hτj]
          have : U * C j * (C j⁻¹ * U⁻¹) = (U * U⁻¹) * C (j * j⁻¹) := by rw [map_mul]; ring
          rw [this, hUU, mul_inv_cancel₀ hj0, map_one, mul_one, mul_one]
      _ = C j⁻¹ * U⁻¹ := by rw [← mul_assoc, h1, one_mul]
  refine ⟨U, hUc, hUi, hUU, hτj, ?_⟩
  apply hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ
  rintro f (hf | ⟨t, ht, rfl⟩)
  · exact hasCoeffsIn_mono (le_adjoinQuotientsBy R₀ T j) (hR₀ f hf)
  · show HasCoeffsIn (B : Set K) (τ (t / j))
    rw [div_eq_mul_inv, map_mul, hτinv, ← mul_assoc]
    exact hasCoeffsIn_mul (hdiv t (subset_spanIn ht)) hUi

theorem hasCoeffsIn_of_mem_normalizedBlowupChart (hSA : PowerSeriesMapProperties k) (hK : PreservationProperties k) {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {R₀ z : Subalgebra k K}
    {T : Set K} {j : K} (hj : j ∈ T) (hj0 : j ≠ 0) (hjR : j ∈ R₀) (hR₀ : Preserves τ (R₀ : Set K))
    (hT : Preserves τ (spanIn R₀ T)) (hmove : IsConstantCoeffSection τ) (hzN : IsNoetherianRing z) (hzn : IsNormal z)
    (hBz : adjoinQuotientsBy R₀ T j ≤ z) (haway : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ m : ℕ, j ^ m * g ∈ R₀) :
    ∀ g ∈ normalizedBlowupChart R₀ T j, HasCoeffsIn (z : Set K) (τ g) := by
  obtain ⟨U, hUc, hUi, hUU, hτj, hB⟩ := exists_unit_and_hasCoeffsIn_adjoinQuotientsBy hSA hK τ hj hj0 hR₀ hT hmove
  intro g hg
  have hint : IsIntegral (adjoinQuotientsBy R₀ T j) g := isIntegral_of_mem_normalization hg
  obtain ⟨M, hM⟩ := exists_pow_mul_pow_mem_of_isIntegral (le_adjoinQuotientsBy R₀ T j) hint
    (fun n => haway _ (Subalgebra.pow_mem _ hg n)) hjR
  refine hK.cic hzN hzn (D := C (j ^ M)) (mvPowerSeries_C_ne_zero (pow_ne_zero M hj0)) fun n => ?_
  have heq : C (j ^ M) * τ g ^ n = U⁻¹ ^ M * τ (j ^ M * g ^ n) := by
    simp only [map_mul, map_pow]
    rw [hτj]
    have : U⁻¹ ^ M * ((U * C j) ^ M * τ g ^ n) = (U * U⁻¹) ^ M * (C j ^ M * τ g ^ n) := by ring
    rw [this, hUU, one_pow, one_mul]
  rw [heq]
  exact hasCoeffsIn_mono hBz (hasCoeffsIn_mul (hasCoeffsIn_pow hUi M) (hB _ (hM n)))

theorem preserves_of_isLocalizationOf (hSA : PowerSeriesMapProperties k) {σ : Type} (τ : PowerSeriesHom k K σ) {s z : Subalgebra k K} (hmove : IsConstantCoeffSection τ)
    (hsz : IsLocalizationOf s z) (hs : ∀ g ∈ s, HasCoeffsIn (z : Set K) (τ g)) : Preserves τ (z : Set K) := by
  intro f hf
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hsz.2 f hf
  have hτc : HasCoeffsIn (z : Set K) (τ c) := hs c hc
  obtain ⟨hi, hii⟩ := hSA.coefIn_inv (R := z) hτc (by rw [hmove c]; exact hcu)
  have : τ (a / c) = τ a * (τ c)⁻¹ := by
    calc τ (a / c) = τ (a / c) * (τ c * (τ c)⁻¹) := by rw [hii, mul_one]
      _ = τ (a / c * c) * (τ c)⁻¹ := by rw [map_mul, mul_assoc]
      _ = τ a * (τ c)⁻¹ := by rw [div_mul_cancel₀ _ hcu.2.1]
  rw [this]
  exact hasCoeffsIn_mul (hs a ha) hi

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end AdjoinQuotients

section BlowupChartCenter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

def subalgebraNormLeOne (w : SeminormPoint k K) : Subalgebra k K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨w.R.mul_mem ha.1 hb.1, by
    rw [w.mul _ ha.1 _ hb.1]; exact mul_le_one₀ ha.2 (w.nonneg b) hb.2⟩
  add_mem' := fun {a b} ha hb => ⟨w.R.add_mem ha.1 hb.1, (w.add _ ha.1 _ hb.1).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem exists_mem_spec_normalizedBlowupChart_hasCenter (hB : SubalgebraSpecProperties k) (hPt : ValuativePointProperties k) {η : SeminormPoint k K} {R₀ : Subalgebra k K} {T : Set K} {j : K}
    (hR₀n : IsNormal R₀) (hcen : η.HasCenterOn R₀) (hTR : T ⊆ R₀) (hjR : j ∈ R₀) (hju : IsUnitIn η.R j)
    (hjmax : ∀ t ∈ T, η.v t ≤ η.v j) :
    ∃ z ∈ spec (normalizedBlowupChart R₀ T j), η.HasCenterOn z := by
  have hj0 : j ≠ 0 := hju.2.1
  have hRη : R₀ ≤ η.R := hcen.1
  have haway : localizationAway R₀ j ≤ η.R := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hRη hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hju.2.2)
  have hsη : normalizedBlowupChart R₀ T j ≤ η.R := (normalizedBlowupChart_le_localizationAway hB hR₀n hTR hjR hj0).trans haway
  have hBV : adjoinQuotientsBy R₀ T j ≤ subalgebraNormLeOne η := Algebra.adjoin_le (by
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact ⟨hRη hx, (hcen.2 x hx).1⟩
    · have htR : t ∈ η.R := hRη (hTR ht)
      have htj : t / j ∈ η.R := by rw [div_eq_mul_inv]; exact η.R.mul_mem htR hju.2.2
      refine ⟨htj, ?_⟩
      show η.v (t / j) ≤ 1
      have hvj : 0 < η.v j := apply_pos_of_isUnitIn hju
      have h2 : η.v (t / j) * η.v j = η.v t := by
        rw [← η.mul _ htj _ hju.1, div_mul_cancel₀ _ hj0]
      have := hjmax t ht
      nlinarith)
  refine hPt.cen_ex hsη fun f hf => ?_
  exact apply_le_one_of_isIntegral η (fun b hb => hBV hb) (hsη hf) (isIntegral_of_mem_normalization hf)

theorem adjoinQuotientsBy_mono {A R : Subalgebra k K} (h : A ≤ R) (T : Set K) (j : K) : adjoinQuotientsBy A T j ≤ adjoinQuotientsBy R T j :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ h)

theorem exists_isUnitIn_mul_mem_adjoinQuotientsBy {A₁ R₀ : Subalgebra k K} (hloc : IsLocalizationOf A₁ R₀) (T : Set K) (j : K) :
    ∀ c ∈ adjoinQuotientsBy R₀ T j, ∃ H, (H ∈ A₁ ∧ IsUnitIn R₀ H) ∧ H * c ∈ adjoinQuotientsBy A₁ T j := by
  intro c hc
  have hA : ∀ H ∈ A₁, H ∈ adjoinQuotientsBy A₁ T j := fun H h => Algebra.subset_adjoin (Or.inl h)
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨t, ht, rfl⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 x hx
      refine ⟨b, ⟨hb, hbu⟩, ?_⟩
      rw [mul_div_cancel₀ _ hbu.2.1]; exact hA a ha
    · exact ⟨1, ⟨A₁.one_mem, isUnitIn_one R₀⟩, by rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)⟩
  | algebraMap r => exact ⟨1, ⟨A₁.one_mem, isUnitIn_one R₀⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨H₁, ⟨h1A, h1u⟩, h1⟩ := hx
    obtain ⟨H₂, ⟨h2A, h2u⟩, h2⟩ := hy
    refine ⟨H₁ * H₂, ⟨A₁.mul_mem h1A h2A, isUnitIn_mul h1u h2u⟩, ?_⟩
    have e : H₁ * H₂ * (x + y) = H₂ * (H₁ * x) + H₁ * (H₂ * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hA _ h2A) h1) (Subalgebra.mul_mem _ (hA _ h1A) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨H₁, ⟨h1A, h1u⟩, h1⟩ := hx
    obtain ⟨H₂, ⟨h2A, h2u⟩, h2⟩ := hy
    refine ⟨H₁ * H₂, ⟨A₁.mul_mem h1A h2A, isUnitIn_mul h1u h2u⟩, ?_⟩
    have e : H₁ * H₂ * (x * y) = (H₁ * x) * (H₂ * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ h1 h2

theorem isPoint_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {R₀ z : Subalgebra k K} {T : Set K} {j : K}
    (hR₀ : IsPoint R₀) (hT : T.Finite) (hTR : T ⊆ R₀) (hz : z ∈ spec (normalizedBlowupChart R₀ T j)) : IsPoint z := by
  obtain ⟨A₀, hA₀, hR₀A₀⟩ := hR₀
  obtain ⟨f, hfA, hfu, -⟩ := hB.spread hR₀A₀ hT hTR
  have hA₁ : GlobalPresentations.IsAffineChart (localizationAway A₀ f) := (hB.away_chart hA₀ hfA hfu.2.1).1
  have hA₀R : A₀ ≤ R₀ := ((hB.spec_iff).1 hR₀A₀).2.1
  have hA₁R : localizationAway A₀ f ≤ R₀ := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hA₀R hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hfu.2.2)
  have hA₀A₁ : A₀ ≤ localizationAway A₀ f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hloc : IsLocalizationOf (localizationAway A₀ f) R₀ := ((hB.spec_iff).1 (hB.mid hR₀A₀ hA₀A₁ hA₁R)).2
  set A₁ := localizationAway A₀ f
  have hchart : GlobalPresentations.IsAffineChart (normalizedBlowupChart A₁ T j) := (hN.blc_chart hA₁ hT).1
  have hzs := (hB.spec_iff).1 hz
  have hsz : normalizedBlowupChart R₀ T j ≤ z := hzs.2.1
  have hle : normalizedBlowupChart A₁ T j ≤ z := (normalization_mono (adjoinQuotientsBy_mono hA₁R T j)).trans hsz
  have hR₀z : R₀ ≤ z := (le_normalization _).trans' (le_adjoinQuotientsBy R₀ T j) |>.trans hsz
  have hmul : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ H, (H ∈ A₁ ∧ IsUnitIn R₀ H) ∧ H * g ∈ normalizedBlowupChart A₁ T j := by
    intro g hg
    obtain ⟨H, hH, hint⟩ := exists_isIntegral_mul_of_mul_mem (P := fun H => H ∈ A₁ ∧ IsUnitIn R₀ H) ⟨A₁.one_mem, isUnitIn_one R₀⟩
      (fun a b ha hb => ⟨A₁.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩)
      (fun a ha => Algebra.subset_adjoin (Or.inl ha.1)) (exists_isUnitIn_mul_mem_adjoinQuotientsBy hloc T j)
      (isIntegral_of_mem_normalization hg)
    exact ⟨H, hH, mem_normalization_of_isIntegral hint⟩
  refine ⟨normalizedBlowupChart A₁ T j, hchart, (hB.spec_iff).2 ⟨hzs.1, hle, fun x hx => ?_⟩⟩
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hzs.2.2 x hx
  obtain ⟨Ha, ⟨haA, hau⟩, ha'⟩ := hmul a ha
  obtain ⟨Hc, ⟨hcA, hcu'⟩, hc'⟩ := hmul c hc
  have hAb : A₁ ≤ normalizedBlowupChart A₁ T j := (le_normalization _).trans' (le_adjoinQuotientsBy A₁ T j)
  refine ⟨Ha * a * Hc, (normalizedBlowupChart A₁ T j).mul_mem ha' (hAb hcA), Hc * c * Ha, (normalizedBlowupChart A₁ T j).mul_mem hc' (hAb haA),
    isUnitIn_mul (isUnitIn_mul (isUnitIn_mono hR₀z hcu') hcu) (isUnitIn_mono hR₀z hau), ?_⟩
  have h1 := hau.2.1
  have h2 := hcu'.2.1
  have h3 := hcu.2.1
  field_simp

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BlowupChartCenter

section BlowupChartLocalRing

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem gaussNorm_eq_gaussNorm_toFun {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v F := rfl

theorem apply_eq_gaussNorm_expansion_of_le (hB : SubalgebraSpecProperties k) (hG : GaussNormProperties k) {η η₁ : SeminormPoint k K} {R₀ z : Subalgebra k K} {φ : LocalPresentation k K}
    (hR₀ : IsPoint R₀) (hR₀z : R₀ ≤ z) (hzN : IsNoetherianRing z) (hcz : η.HasCenterOn z) (hη₁ : η₁.R = ⊤)
    (hkeep : Preserves φ.τ (z : Set K)) (hform : ∀ f ∈ R₀, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f)) :
    ∀ f ∈ z, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f) := by
  intro f hf
  have hSN := hG.isNonarchimedeanMulSeminorm_of_hasCenter hcz
  obtain ⟨a, ha, c, hc, hc0, rfl⟩ := (hB.pt hR₀).2.2.1 f
  have hmul := (hG.gs_mul (σ := Fin φ.N) hzN hSN (hkeep _ hf) (hkeep c (hR₀z hc))).1
  rw [← map_mul, div_mul_cancel₀ _ hc0] at hmul
  have h1 : η₁.v a = η₁.v (a / c) * η₁.v c := by
    rw [← apply_mul_of_support_eq_top hη₁, div_mul_cancel₀ _ hc0]
  have h2 := hform a ha
  have h3 := hform c hc
  rw [gaussNorm_eq_gaussNorm_toFun] at h2 h3 ⊢
  have hne : η₁.v c ≠ 0 := apply_ne_zero_of_support_eq_top hη₁ hc0
  rw [h2, hmul, ← h3] at h1
  exact (mul_right_cancel₀ hne h1).symm

theorem normalizedBlowupChart_le_localRing (hB : SubalgebraSpecProperties k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {R₀ : Subalgebra k K} {T : Set K} {b j : K}
    (hR₀C : R₀ ≤ C.R) (hTb : ∀ t ∈ T, t / b ∈ C.R) (hjb : IsUnitIn C.R (j / b)) (hb0 : b ≠ 0) :
    normalizedBlowupChart R₀ T j ≤ C.R := by
  have hj0 : j ≠ 0 := fun h => hjb.2.1 (by rw [h, zero_div])
  refine normalization_le_of_isNormal (Algebra.adjoin_le ?_) (hB.pt C.pt).2.1
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact hR₀C hx
  · have : t / j = t / b * (j / b)⁻¹ := by field_simp
    show t / j ∈ C.R
    rw [this]; exact C.R.mul_mem (hTb t ht) hjb.2.2

theorem le_localRing_of_isLocalizationOf (hG : GaussNormProperties k) {η η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {s z : Subalgebra k K} {φ : LocalPresentation k K}
    (hsz : IsLocalizationOf s z) (hsC : s ≤ C.R) (hcz : η.HasCenterOn z) (hkeep : Preserves φ.τ (z : Set K))
    (hformz : ∀ f ∈ z, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f)) : z ≤ C.R := by
  intro f hf
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hsz.2 f hf
  have hSN := hG.isNonarchimedeanMulSeminorm_of_hasCenter hcz
  have hv1 : η.v c = 1 := by
    have h1 := (hcz.2 c hcu.1).1
    have h2 := (hcz.2 c hcu.1).2
    by_contra hne
    exact (h2.1 (lt_of_le_of_ne h1 hne)) hcu
  have hge : η.v c ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ c) := by
    have := (hG.le_gaussNorm hSN (hkeep c hcu.1)).1 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, φ.id0] at this
    exact this
  have hcC : c ∈ C.R := hsC hc
  have hle := (C.cen.2 c hcC).1
  have heq : η₁.v c = 1 := by rw [hformz c hcu.1] at hle ⊢; linarith
  have hu : IsUnitIn C.R c := by
    by_contra hn
    have := (C.cen.2 c hcC).2.2 hn
    linarith
  rw [div_eq_mul_inv]
  exact C.R.mul_mem (hsC ha) hu.2.2

theorem isLocalizationOf_localRing (hB : SubalgebraSpecProperties k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {A : Subalgebra k K} {G : Finset K}
    {s : Subalgebra k K} {u : K} (hCA : C.R ∈ spec A) (hGA : Algebra.adjoin k (G : Set K) = A)
    (hgen : ∀ g ∈ G, g * u ∈ s) (hus : u ∈ s) (huu : IsUnitIn C.R u) (hsC : s ≤ C.R) : IsLocalizationOf s C.R := by
  have hclaim : ∀ y ∈ A, ∃ m : ℕ, u ^ m * y ∈ s := by
    intro y hy
    rw [← hGA] at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, by rw [pow_one, mul_comm]; exact hgen x (Finset.mem_coe.1 hx)⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact s.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨m₁, h1⟩ := hx
      obtain ⟨m₂, h2⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : u ^ (m₁ + m₂) * (x + y) = u ^ m₂ * (u ^ m₁ * x) + u ^ m₁ * (u ^ m₂ * y) := by ring
      rw [this]
      exact s.add_mem (s.mul_mem (s.pow_mem hus _) h1) (s.mul_mem (s.pow_mem hus _) h2)
    | mul x y _ _ hx hy =>
      obtain ⟨m₁, h1⟩ := hx
      obtain ⟨m₂, h2⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : u ^ (m₁ + m₂) * (x * y) = (u ^ m₁ * x) * (u ^ m₂ * y) := by ring
      rw [this]
      exact s.mul_mem h1 h2
  refine ⟨hsC, fun f hf => ?_⟩
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := ((hB.spec_iff).1 hCA).2.2 f hf
  obtain ⟨m₁, h1⟩ := hclaim a ha
  obtain ⟨m₂, h2⟩ := hclaim c hc
  have hu0 : u ≠ 0 := huu.2.1
  refine ⟨u ^ m₂ * (u ^ m₁ * a), s.mul_mem (s.pow_mem hus _) h1, u ^ m₁ * (u ^ m₂ * c),
    s.mul_mem (s.pow_mem hus _) h2, ?_, ?_⟩
  · rw [← mul_assoc, ← pow_add]; exact isUnitIn_mul (isUnitIn_pow huu _) hcu
  · have hc0 := hcu.2.1
    field_simp

theorem localRing_mem_spec (hB : SubalgebraSpecProperties k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {s z : Subalgebra k K} (hsz : s ≤ z)
    (hzC : z ≤ C.R) (hsC : IsLocalizationOf s C.R) : C.R ∈ spec z := by
  refine (hB.spec_iff).2 ⟨(hB.pt C.pt).1, hzC, fun f hf => ?_⟩
  obtain ⟨a, ha, c, hc, hu, e⟩ := hsC.2 f hf
  exact ⟨a, hsz ha, c, hsz hc, hu, e⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BlowupChartLocalRing

section BoundaryPermutation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod_cast {r r' : ℕ} (e : Fin r → Kˣ) (x : Fin r' → K) (h : r = r')
    (he : ∀ i, (e i : K) = x (Fin.cast h i)) (a : Fin r → ℤ) :
    LogCharts.laurentMonomial e a = ∏ i, x i ^ a (Fin.cast h.symm i) := by
  subst h
  simp only [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, he, Fin.cast_eq_self]

theorem eq_zero_of_isUnitIn_prod_pow (hMonomialUnitExponentEqZero : LogCharts.MonomialUnitExponentEqZero k) {R : Subalgebra k K} (hR : IsPoint R) {π : IdealSheaf k K} (Lc : LogCoordinates R (π R))
    {r' : ℕ} (x : Fin r' → K) (h : Lc.r = r') (he : ∀ i, (Lc.e i : K) = x (Fin.cast h i)) :
    ∀ a : Fin r' → ℤ, IsUnitIn R (∏ i, x i ^ a i) → a = 0 := by
  intro a ha
  have h1 : LogCharts.laurentMonomial Lc.e (fun i => a (Fin.cast h i)) = ∏ i, x i ^ a i := by
    rw [laurentMonomial_eq_prod_cast Lc.e x h he]; simp
  have := hMonomialUnitExponentEqZero K π R hR Lc (fun i => a (Fin.cast h i)) (by rw [h1]; exact ha)
  funext i
  have := congrFun this (Fin.cast h.symm i)
  simpa using this

theorem exists_isUnitIn_div_prod_pow_of_mem_monomials (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) {R : Subalgebra k K} (hR : IsPoint R) {π : IdealSheaf k K}
    (Lc : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ Lc.Q ↔ ∀ i, 0 ≤ a i)
    {r' : ℕ} (x : Fin r' → K) (h : Lc.r = r') (he : ∀ i, (Lc.e i : K) = x (Fin.cast h i)) :
    ∀ m ∈ monomials π R, ∃ a : Fin r' → ℕ, IsUnitIn R (m / ∏ i, x i ^ a i) := by
  intro m hm
  obtain ⟨a, haQ, hu⟩ := hMonomialDivEqUnitMulMonomial K π R hR Lc m hm
  have hnn := (hQ a).1 haQ
  refine ⟨fun i => (a (Fin.cast h.symm i)).toNat, ?_⟩
  rw [laurentMonomial_eq_prod_cast Lc.e x h he] at hu
  convert hu using 3 with i
  rw [← zpow_natCast, Int.toNat_of_nonneg (hnn _)]

theorem exists_injective_of_sum_mul_eq_ite {n m : ℕ} (a : Fin n → Fin m → ℕ) (b : Fin m → Fin n → ℕ)
    (hab : ∀ i j, ∑ l, a i l * b l j = if i = j then 1 else 0) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i j, b (f i) j = if i = j then 1 else 0 := by
  have hex : ∀ i, ∃ l, a i l * b l i ≠ 0 := by
    intro i
    have h := hab i i
    rw [if_pos rfl] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
    exact ⟨l, hl⟩
  choose f hf using hex
  have hb : ∀ i j, b (f i) j = if i = j then 1 else 0 := by
    intro i j
    have ha0 : a i (f i) ≠ 0 := left_ne_zero_of_mul (hf i)
    split_ifs with hij
    · subst hij
      have hle : a i (f i) * b (f i) i ≤ ∑ l, a i l * b l i :=
        Finset.single_le_sum (f := fun l => a i l * b l i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      rw [hab i i, if_pos rfl] at hle
      have : a i (f i) * b (f i) i = 1 := by have := hf i; omega
      exact Nat.eq_one_of_mul_eq_one_left this
    · have h0 := hab i j
      rw [if_neg hij] at h0
      have := (Finset.sum_eq_zero_iff.1 h0) (f i) (Finset.mem_univ _)
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact absurd h ha0
      · exact h
  refine ⟨f, fun i i' he => ?_, hb⟩
  have h1 := hb i i
  have h2 := hb i' i
  rw [he, h2, if_pos rfl] at h1
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h1
  exact zero_ne_one h1

def permuteBoundary {η : SeminormPoint k K} (C : LogRegularLocalRing η) (e : Fin C.r ≃ Fin C.r) : LogRegularLocalRing η where
  r := C.r
  c := C.c
  d := C.d
  R := C.R
  x := C.x ∘ e
  y := C.y
  W := C.W
  pt := C.pt
  cen := C.cen
  x_ne := fun i => C.x_ne (e i)
  maxl := by rw [EquivLike.range_comp]; exact C.maxl
  res := C.res
  dim := C.dim

theorem permuteBoundary_isMonomial_iff {η : SeminormPoint k K} (C : LogRegularLocalRing η) (e : Fin C.r ≃ Fin C.r) (f : K) :
    (permuteBoundary C e).IsMonomial f ↔ C.IsMonomial f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (e.symm i), ?_⟩
    have : ∏ i, (permuteBoundary C e).x i ^ a i = ∏ i, C.x i ^ a (e.symm i) := by
      simp only [permuteBoundary, Function.comp]
      rw [← Equiv.prod_comp e (fun i => C.x i ^ a (e.symm i))]
      simp
      rfl
    rw [this] at ha; exact ha
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (e i), ?_⟩
    have : ∏ i, (permuteBoundary C e).x i ^ a (e i) = ∏ i, C.x i ^ a i := by
      simp only [permuteBoundary, Function.comp]
      exact Equiv.prod_comp e (fun i => C.x i ^ a i)
    show IsUnitIn C.R (f / ∏ i, (permuteBoundary C e).x i ^ a (e i))
    rw [this]; exact ha

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BoundaryPermutation

section MonomialUnitRatios

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ne_zero_of_isUnitIn_div {R : Subalgebra k K} {a b : K} (h : IsUnitIn R (a / b)) : b ≠ 0 := by
  rintro rfl
  exact h.2.1 (div_zero a)

theorem prod_pow_ite_eq_self {n : ℕ} (x : Fin n → K) (i : Fin n) :
    ∏ j, x j ^ (if i = j then 1 else 0 : ℕ) = x i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj), pow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem exists_perm_isUnitIn_div {ξ z : Subalgebra k K} (hzξ : z ≤ ξ) {n m : ℕ} (x : Fin n → K) (x'' : Fin m → K)
    (hnm : m = n) (hxne : ∀ i, x i ≠ 0)
    (hexp : ∀ a : Fin n → ℤ, IsUnitIn ξ (∏ i, x i ^ a i) → a = 0)
    (hb : ∀ l, ∃ b : Fin n → ℕ, IsUnitIn ξ (x'' l / ∏ j, x j ^ b j))
    (ha : ∀ i, ∃ m' : K, IsUnitIn ξ (x i / m') ∧ ∃ a : Fin m → ℕ, IsUnitIn z (m' / ∏ l, x'' l ^ a l)) :
    ∃ σ : Fin m ≃ Fin m, ∀ i, IsUnitIn ξ (x'' (σ i) / x (Fin.cast hnm i)) := by
  choose b hb using hb
  choose m' hm' a ha using ha
  have hc : ∀ i j, ∑ l, a i l * b l j = if i = j then 1 else 0 := by
    intro i
    set M' := ∏ l, x'' l ^ a i l with hM'
    set Y := ∏ j, x j ^ (∑ l, a i l * b l j) with hY
    have hY' : Y = ∏ l, (∏ j, x j ^ b l j) ^ a i l := by
      rw [hY]
      simp only [← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have h1 : IsUnitIn ξ (M' / Y) := by
      rw [hY', hM', ← Finset.prod_div_distrib]
      exact isUnitIn_prod _ _ fun l _ => by rw [← div_pow]; exact isUnitIn_pow (hb l) _
    have hm'0 : m' i ≠ 0 := ne_zero_of_isUnitIn_div (hm' i)
    have hM'0 : M' ≠ 0 := ne_zero_of_isUnitIn_div (ha i)
    have h2 : IsUnitIn ξ (x i / Y) := isUnitIn_div_trans (isUnitIn_div_trans (hm' i) (isUnitIn_mono hzξ (ha i)) hm'0) h1 hM'0
    have h3 : x i / Y = ∏ j, x j ^ (((if i = j then 1 else 0 : ℕ) : ℤ) - ((∑ l, a i l * b l j : ℕ) : ℤ)) := by
      simp only [zpow_sub₀ (hxne _), zpow_natCast]
      rw [Finset.prod_div_distrib, prod_pow_ite_eq_self x i]
    rw [h3] at h2
    have h4 := hexp _ h2
    intro j
    have := congrFun h4 j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this.symm
  obtain ⟨f, hf, hfb⟩ := exists_injective_of_sum_mul_eq_ite a b hc
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hnm]⟩
  refine ⟨(finCongr hnm).trans (Equiv.ofBijective f hbij), fun i => ?_⟩
  simp only [Equiv.trans_apply, finCongr_apply, Equiv.ofBijective_apply]
  have := hb (f (Fin.cast hnm i))
  simp only [hfb] at this
  rwa [prod_pow_ite_eq_self] at this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end MonomialUnitRatios
