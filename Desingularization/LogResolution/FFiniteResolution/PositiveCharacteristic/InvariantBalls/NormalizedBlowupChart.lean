import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialUnitRatios

section BlowupChartMonomialMembership

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_of_mul_mem {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ) {x : K} (hx : x ∈ z) (hxn : ¬ IsUnitIn ξ x)
    (hprime : ∀ f ∈ z, ∀ g ∈ z, f * g / x ∈ z → f / x ∈ z ∨ g / x ∈ z) (hx0 : x ≠ 0)
    {h : K} (hh : h ∈ ξ) (hxh : x * h ∈ z) : h ∈ z := by
  obtain ⟨g, hg, s, hs, hsu, rfl⟩ := hzξ.2 h hh
  have hs0 := hsu.2.1
  have heq : x * (g / s) * s / x = g := by field_simp
  rcases hprime _ hxh s hs (by rw [heq]; exact hg) with h1 | h1
  · have : x * (g / s) / x = g / s := by field_simp
    rwa [this] at h1
  · exfalso
    apply hxn
    have hmul : x * (s / x) = s := by field_simp
    exact isUnitIn_of_mul_left (hzξ.1 hx) (hzξ.1 h1) (by rw [hmul]; exact hsu)

theorem mem_of_pow_mul_mem {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ) {x : K} (hx : x ∈ z) (hxn : ¬ IsUnitIn ξ x)
    (hprime : ∀ f ∈ z, ∀ g ∈ z, f * g / x ∈ z → f / x ∈ z ∨ g / x ∈ z) (hx0 : x ≠ 0) (n : ℕ) :
    ∀ h ∈ ξ, x ^ n * h ∈ z → h ∈ z := by
  induction n with
  | zero => intro h _ hh; simpa using hh
  | succ n ih =>
    intro h hh hxh
    have h1 : x ^ n * h ∈ ξ := ξ.mul_mem (ξ.pow_mem (hzξ.1 hx) n) hh
    have h2 : x * (x ^ n * h) ∈ z := by rw [← mul_assoc, ← pow_succ']; exact hxh
    exact ih h hh (mem_of_mul_mem hzξ hx hxn hprime hx0 h1 h2)

theorem mem_of_prod_pow_mul_mem {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ) {ι : Type*} (s : Finset ι) (x : ι → K)
    (c : ι → ℕ) (hx : ∀ l, x l ∈ z) (hxn : ∀ l, ¬ IsUnitIn ξ (x l))
    (hprime : ∀ l, ∀ f ∈ z, ∀ g ∈ z, f * g / x l ∈ z → f / x l ∈ z ∨ g / x l ∈ z) (hx0 : ∀ l, x l ≠ 0) :
    ∀ h ∈ ξ, (∏ l ∈ s, x l ^ c l) * h ∈ z → h ∈ z := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h _ hh; simpa using hh
  | @insert a s ha ih =>
    intro h hh hxh
    rw [Finset.prod_insert ha, mul_assoc] at hxh
    have h1 : (∏ l ∈ s, x l ^ c l) * h ∈ ξ :=
      ξ.mul_mem (ξ.prod_mem fun l _ => ξ.pow_mem (hzξ.1 (hx l)) _) hh
    exact ih h hh (mem_of_pow_mul_mem hzξ (hx a) (hxn a) (hprime a) (hx0 a) (c a) _ h1 hxh)

theorem mem_radicalIn_unit_mul_pow {z : Subalgebra k K} {p j u : K} (hpj : p ∈ radicalIn z {j}) (hu : IsUnitIn z u) (m : ℕ) :
    p ∈ radicalIn z {u * j ^ m} := by
  obtain ⟨hp, N, r, hr, hN⟩ := mem_radicalIn_singleton_iff.1 hpj
  refine mem_radicalIn_singleton_iff.2 ⟨hp, N * m, r ^ m * u⁻¹, z.mul_mem (z.pow_mem hr m) hu.2.2, ?_⟩
  have hu0 := hu.2.1
  rw [pow_mul, hN, mul_pow]
  field_simp

theorem exists_monomial_mul_mem_of_normalizedBlowupChart (hB : SubalgebraSpecProperties k) {R₀ z : Subalgebra k K} {T : Set K} {j p : K} (hR₀n : IsNormal R₀) (hTR : T ⊆ R₀)
    (hjR : j ∈ R₀) (hj0 : j ≠ 0) (hsz : IsLocalizationOf (normalizedBlowupChart R₀ T j) z) (hpz : p ∈ z) (hpj : p ∈ radicalIn z {j}) :
    ∀ f ∈ z, ∃ b ∈ R₀, b ∈ monomials (principalIdeal p) z ∧ f * b ∈ R₀ := by
  intro f hf
  have haway := normalizedBlowupChart_le_localizationAway hB hR₀n hTR hjR hj0
  have hR₀z : R₀ ≤ z := ((le_normalization _).trans' (le_adjoinQuotientsBy R₀ T j)).trans hsz.1
  obtain ⟨g, hg, s, hs, hsu, rfl⟩ := hsz.2 f hf
  obtain ⟨n, hn⟩ := (hB.mem_away hjR hj0).1 (haway hg)
  obtain ⟨n', hn'⟩ := (hB.mem_away hjR hj0).1 (haway hs)
  have hs0 := hsu.2.1
  refine ⟨j ^ n' * s * j ^ n, R₀.mul_mem hn' (R₀.pow_mem hjR n), ?_, ?_⟩
  · rw [mem_monomials_principalIdeal_iff hpz]
    refine ⟨hR₀z (R₀.mul_mem hn' (R₀.pow_mem hjR n)), by simp [hs0, hj0], ?_⟩
    have : j ^ n' * s * j ^ n = s * j ^ (n + n') := by ring
    rw [this]; exact mem_radicalIn_unit_mul_pow hpj hsu _
  · have : g / s * (j ^ n' * s * j ^ n) = j ^ n * g * j ^ n' := by field_simp
    rw [this]; exact R₀.mul_mem hn (R₀.pow_mem hjR n')

theorem hasCoeffsIn_radicalIn_of_mem_spanIn (hSA : PowerSeriesMapProperties k) {σ : Type} (τ : PowerSeriesHom k K σ) {R₀ z : Subalgebra k K} {p : K} (hR₀z : R₀ ≤ z)
    (hpz : p ∈ z) (hkz : Preserves τ (z : Set K)) (hsc : IsUnitMultiple (R₀ : Set K) τ p) :
    ∀ f ∈ spanIn z {p}, HasCoeffsIn (radicalIn z (spanIn z {p})) (τ f) := by
  classical
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf
  obtain ⟨u, hu, -, hτp⟩ := hsc
  have hprod : τ (r * p) = (τ r * u) * C p := by rw [map_mul, hτp]; ring
  have hC : HasCoeffsIn (spanIn z {p}) (C p : MvPowerSeries σ K) := by
    intro d
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact mem_spanIn_singleton_iff.2 ⟨1, z.one_mem, by ring⟩
    · exact mem_spanIn_singleton_iff.2 ⟨0, z.zero_mem, by ring⟩
  have h1 : HasCoeffsIn (spanIn z {p}) (τ (r * p)) := by
    rw [hprod]
    exact hSA.coefIn_mul (hasCoeffsIn_mul (hkz r hr) (hasCoeffsIn_mono hR₀z hu)) hC
  intro d
  have hd := h1 d
  have hspan : spanIn z (spanIn z {p}) = spanIn z {p} := by unfold spanIn; rw [Submodule.span_eq]
  exact ⟨spanIn_subset_of_subset (Set.singleton_subset_iff.2 hpz) hd, 1, by rw [pow_one, hspan]; exact hd⟩

theorem radicalIn_spanIn_eq_of_mem_radicalIn {R : Subalgebra k K} {p q : K} (hpq : p ∈ radicalIn R {q}) (hqp : q ∈ radicalIn R {p}) :
    radicalIn R (spanIn R {p}) = radicalIn R {q} := by
  rw [radicalIn_spanIn]
  ext f
  exact ⟨fun h => mem_radicalIn_singleton_trans h hpq, fun h => mem_radicalIn_singleton_trans h hqp⟩

theorem isMonomial_iff_mem_monomials (hR : RegularChartLogCoord k) {η : SeminormPoint k K} (C0 : LogRegularLocalRing η) {p : K} (hp : p ∈ C0.R)
    (hrad : radicalIn C0.R (spanIn C0.R {p}) = radicalIn C0.R {∏ i, C0.x i}) :
    ∀ m ∈ C0.R, C0.IsMonomial m ↔ m ∈ monomials (principalIdeal p) C0.R := by
  intro m hm
  have hq : ∏ i, C0.x i ∈ C0.R := C0.R.prod_mem fun i _ => ((hR.mon C0).1 i).1
  obtain ⟨h1, h2⟩ := mem_radicalIn_singleton_of_radicalIn_spanIn_eq hp hq hrad
  rw [(hR.mon C0).2.1 m hm, mem_monomials_principalIdeal_congr hp hq h1 h2]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BlowupChartMonomialMembership

section BlowupChartInterpolation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem preserves_setOf_div_mem (hR : RegularChartLogCoord k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {R₀ : Subalgebra k K} {b : K} (hbM : C.IsMonomial b)
    (hb0 : b ≠ 0) {σ : Type} (τ : PowerSeriesHom k K σ) (hmv : IsConstantCoeffSection τ) (hR₀ : Preserves τ (R₀ : Set K)) (hC : C.PreservesRingAndMonomials τ) :
    Preserves τ {f | f ∈ R₀ ∧ f / b ∈ C.R} := by
  intro f hf d
  refine ⟨hR₀ f hf.1 d, ?_⟩
  obtain ⟨u, hu, -, hτb⟩ := (hR.mon C).2.2.2.2 τ hmv hC b hbM
  have h1 : τ f = MvPowerSeries.C b * (u * τ (f / b)) := by
    rw [← mul_assoc, ← hτb, ← map_mul, mul_div_cancel₀ _ hb0]
  rw [h1, MvPowerSeries.coeff_C_mul, mul_div_cancel_left₀ _ hb0]
  exact hasCoeffsIn_mul (S := C.R) hu (hC.1 _ hf.2) d

theorem exists_normalizedBlowupChart_between (hB : SubalgebraSpecProperties k) (hPt : ValuativePointProperties k) (hG : GaussNormProperties k) (hK : PreservationProperties k) (hSA : PowerSeriesMapProperties k) (hN : NormalizedBlowupProperties k)
    (hR : RegularChartLogCoord k) {η η₁ : SeminormPoint k K} {R₀ : Subalgebra k K} {P : List (LocalPresentation k K)} {φ : LocalPresentation k K} (C : LogRegularLocalRing η₁)
    {p : K} (h1 : IsPoint R₀) (h2 : η.HasCenterOn R₀) (h3 : IsUnitIn η.R p) (h5 : φ ∈ P)
    (h6 : ∀ q ∈ P, Preserves q.τ (R₀ : Set K) ∧ IsUnitMultiple (R₀ : Set K) q.τ p ∧ C.PreservesRingAndMonomials q.τ) (h7 : η₁.R = ⊤)
    (h8 : ∀ f ∈ R₀, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f)) (h9 : C.HasMonomialDenominators R₀) (h10 : p ∈ R₀)
    (h12 : p / ∏ i, C.x i ∈ C.R) :
    ∃ (T : Set K) (j : K) (z : Subalgebra k K), T.Finite ∧ T ⊆ R₀ ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, p ^ n ∈ T) ∧
      (∀ q ∈ P, Preserves q.τ (spanIn R₀ T)) ∧ z ∈ spec (normalizedBlowupChart R₀ T j) ∧ η.HasCenterOn z ∧ IsPoint z ∧
      (∀ q ∈ P, Preserves q.τ (z : Set K)) ∧ C.R ∈ spec z ∧ IsGenericTranslate φ.τ z C.R ∧ R₀ ≤ z ∧ z ≤ C.R ∧
      p ∈ radicalIn z {j} ∧ (∀ f ∈ z, ∃ b ∈ R₀, b ∈ monomials (principalIdeal p) z ∧ f * b ∈ R₀) := by
  obtain ⟨A, G, b, hA, hCA, hGA, hbR, hbM, hGb⟩ := exists_isAffineChart_isMonomial_mul_mem hB hR C h9
  have hb0 : b ≠ 0 := ((hR.mon C).2.2.2.1 b b hbM hbM).2.2
  obtain ⟨N, hpN⟩ := exists_pow_div_mem_localRing_of_isMonomial hR C hbM h12
  set I : Set K := {f | f ∈ R₀ ∧ f / b ∈ C.R} with hIdef
  have hspanI : spanIn R₀ I = I := spanIn_setOf_div_mem_eq h9.1 b
  have hIdealSubsetRing : I ⊆ R₀ := fun f hf => hf.1
  have hnoeth : IsNoetherianRing R₀ := (hB.pt h1).2.2.2.1
  obtain ⟨T₀, hT₀I, hT₀fin, hT₀span⟩ := hB.fin_span hnoeth hIdealSubsetRing
  set T : Set K := insert (p ^ N) T₀ with hTdef
  have hpNI : p ^ N ∈ I := ⟨R₀.pow_mem h10 N, hpN⟩
  have hTSubIdeal : T ⊆ I := Set.insert_subset hpNI hT₀I
  have hspanT : spanIn R₀ T = I := by
    apply Set.Subset.antisymm
    · rw [← hspanI]; exact Submodule.span_mono hTSubIdeal
    · rw [← hspanI, ← hT₀span]; exact Submodule.span_mono (Set.subset_insert _ _)
  have hTfin : T.Finite := hT₀fin.insert _
  have hTR : T ⊆ R₀ := hTSubIdeal.trans hIdealSubsetRing
  obtain ⟨j, hjT, hjmax⟩ := Set.exists_max_image T η.v hTfin ⟨_, Set.mem_insert _ _⟩
  have hvpN : 0 < η.v (p ^ N) := by rw [apply_pow η h3.1]; exact pow_pos (apply_pos_of_isUnitIn h3) N
  have hvj : 0 < η.v j := lt_of_lt_of_le hvpN (hjmax _ (Set.mem_insert _ _))
  have hjR : j ∈ R₀ := hTR hjT
  have hju : IsUnitIn η.R j := isUnitIn_of_apply_ne_zero (h2.1 hjR) hvj.ne'
  have hj0 : j ≠ 0 := hju.2.1
  have hkeepT : ∀ q ∈ P, Preserves q.τ (spanIn R₀ T) := fun q hq => by
    rw [hspanT]; exact preserves_setOf_div_mem hR C hbM hb0 q.τ q.id0 (h6 q hq).1 (h6 q hq).2.2
  have hbI : b ∈ I := ⟨hbR, by rw [div_self hb0]; exact C.R.one_mem⟩
  obtain ⟨hjbu, -⟩ := isUnitIn_div_and_gaussNorm_eq hG h2 h7 C.cen h8 hTR hjT hjmax (hkeepT φ h5) (by rw [hspanT]; exact hbI) hb0
    (fun f hf => by rw [hspanT] at hf; exact hf.2)
  have hR₀n : IsNormal R₀ := (hB.pt h1).2.1
  obtain ⟨z, hzs, hcz⟩ := exists_mem_spec_normalizedBlowupChart_hasCenter hB hPt hR₀n h2 hTR hjR hju hjmax
  have hzpt : IsPoint z := isPoint_of_mem_spec_normalizedBlowupChart hB hN h1 hTfin hTR hzs
  have hzN : IsNoetherianRing z := (hB.pt hzpt).2.2.2.1
  have hzn : IsNormal z := (hB.pt hzpt).2.1
  have hsz : IsLocalizationOf (normalizedBlowupChart R₀ T j) z := ((hB.spec_iff).1 hzs).2
  have hBz : adjoinQuotientsBy R₀ T j ≤ z := (le_normalization _).trans hsz.1
  have hR₀z : R₀ ≤ z := (le_adjoinQuotientsBy _ _ _).trans hBz
  have haway : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ m : ℕ, j ^ m * g ∈ R₀ := fun g hg =>
    (hB.mem_away hjR hj0).1 (normalizedBlowupChart_le_localizationAway hB hR₀n hTR hjR hj0 hg)
  have hkz : ∀ q ∈ P, Preserves q.τ (z : Set K) := fun q hq =>
    preserves_of_isLocalizationOf hSA q.τ q.id0 hsz
      (hasCoeffsIn_of_mem_normalizedBlowupChart hSA hK q.τ hjT hj0 hjR (h6 q hq).1 (hkeepT q hq) q.id0 hzN hzn hBz haway)
  have hformz := apply_eq_gaussNorm_expansion_of_le hB hG h1 hR₀z hzN hcz h7 (hkz φ h5) h8
  have hsC : normalizedBlowupChart R₀ T j ≤ C.R := normalizedBlowupChart_le_localRing hB C h9.1 (fun t ht => (hTSubIdeal ht).2) hjbu hb0
  have hzC : z ≤ C.R := le_localRing_of_isLocalizationOf hG C hsz hsC hcz (hkz φ h5) hformz
  have hAC : A ≤ C.R := ((hB.spec_iff).1 hCA).2.1
  have hdivs : ∀ c ∈ I, c / j ∈ normalizedBlowupChart R₀ T j := fun c hc =>
    le_normalization _ (div_mem_adjoin_of_mem_spanIn (T := T) j (by rw [hspanT]; exact hc))
  have hlocC : IsLocalizationOf (normalizedBlowupChart R₀ T j) C.R := by
    refine isLocalizationOf_localRing hB C hCA hGA (u := b / j) (fun g hg => ?_) (hdivs b hbI) ?_ hsC
    · rw [← mul_div_assoc]
      refine hdivs _ ⟨hGb g hg, ?_⟩
      rw [mul_div_cancel_right₀ _ hb0]
      exact hAC (by rw [← hGA]; exact Algebra.subset_adjoin (Finset.mem_coe.2 hg))
    · rw [← inv_div]; exact isUnitIn_inv hjbu
  have hCz := localRing_mem_spec hB C hsz.1 hzC hlocC
  have hgen : IsGenericTranslate φ.τ z C.R := hG.gen φ.τ hzN (hkz φ h5) hcz C.cen hCz hformz
  have hpj : p ∈ radicalIn z {j} := by
    refine mem_radicalIn_singleton_iff.2 ⟨hR₀z h10, N, p ^ N / j, hBz (div_mem_adjoinQuotientsBy (Set.mem_insert _ _)), ?_⟩
    rw [div_mul_cancel₀ _ hj0]
  have hden := exists_monomial_mul_mem_of_normalizedBlowupChart hB hR₀n hTR hjR hj0 hsz (hR₀z h10) hpj
  exact ⟨T, j, z, hTfin, hTR, hjT, hj0, ⟨N, Set.mem_insert _ _⟩, hkeepT, hzs, hcz, hzpt, hkz, hCz, hgen,
    hR₀z, hzC, hpj, hden⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BlowupChartInterpolation

section NormalizedBlowupChart

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
universe u

namespace ChartFromBlowup
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isMonomial_logCoord {η : SeminormPoint k K} (C0 : LogRegularLocalRing η) (l : Fin C0.r) : C0.IsMonomial (C0.x l) := by
  refine ⟨fun i => if l = i then 1 else 0, ?_⟩
  have : ∏ i, C0.x i ^ (if l = i then (1 : ℤ) else 0) = C0.x l := by
    rw [Finset.prod_eq_single l]
    · simp
    · intro j _ hj; rw [if_neg (Ne.symm hj), zpow_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [this, div_self (C0.x_ne l)]
  exact isUnitIn_one _

end ChartFromBlowup

variable (k : Type u) [Field k]

theorem chartFromBlowup_of_regularChartLogCoord (hB : SubalgebraSpecProperties k) (hPt : ValuativePointProperties k) (hG : GaussNormProperties k) (hK : PreservationProperties k) (hSA : PowerSeriesMapProperties k) (hN : NormalizedBlowupProperties k)
    (hR : RegularChartLogCoord k) (hGD : GoodnessDescendsFromGenericTranslate k) (hMonomialDivisorEqUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialUnitExponentEqZero : LogCharts.MonomialUnitExponentEqZero k) : ChartFromBlowup k := by
  intro K _ _ η η₁ R₀ P φ C p h1 h2 h3 _h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨T, j, z, hTfin, hTR, hjT, hj0, hpT, hkeepT, hzs, hcz, hzpt, hkz, hCz, hgen, hR₀z, hzC, hpj, hden⟩ :=
    exists_normalizedBlowupChart_between hB hPt hG hK hSA hN hR C h1 h2 h3 h5 h6 h7 h8 h9 h10 h12
  have hpz : p ∈ z := hR₀z h10
  have hp0 : p ≠ 0 := ((hR.mon C).2.2.2.1 p p h11 h11).2.2
  have hpC : p ∈ C.R := h9.1 h10
  have hP0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
  have hpq : p ∈ radicalIn C.R {∏ i, C.x i} :=
    mem_radicalIn_singleton_iff.2 ⟨hpC, 1, p / ∏ i, C.x i, h12, by rw [pow_one, div_mul_cancel₀ _ hP0]⟩
  obtain ⟨N', hN'⟩ := exists_pow_div_mem_localRing_of_isMonomial hR C h11 (p := ∏ i, C.x i) (by rw [div_self hP0]; exact C.R.one_mem)
  have hqp : ∏ i, C.x i ∈ radicalIn C.R {p} :=
    mem_radicalIn_singleton_iff.2 ⟨C.R.prod_mem fun i _ => ((hR.mon C).1 i).1, N', _, hN', by rw [div_mul_cancel₀ _ hp0]⟩
  have hradC := radicalIn_spanIn_eq_of_mem_radicalIn hpq hqp
  obtain ⟨L, hr, -, -, hLQ, hLe, -, -⟩ := hR.toLog C (spanIn C.R {p}) hradC
  have hpiz : principalIdeal p z ⊆ z := spanIn_subset_of_subset (Set.singleton_subset_iff.2 hpz)
  have hne : ∃ f ∈ principalIdeal p z, f ≠ 0 := ⟨p, mem_spanIn_singleton_iff.2 ⟨1, z.one_mem, (one_mul p).symm⟩, hp0⟩
  have hxi : principalIdeal p C.R = spanIn C.R (principalIdeal p z) := by
    show spanIn C.R {p} = spanIn C.R (spanIn z {p})
    apply Set.Subset.antisymm
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (mem_spanIn_singleton_iff.2 ⟨1, z.one_mem, (one_mul p).symm⟩))
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨r, hr', rfl⟩ := mem_spanIn_singleton_iff.1 hx
      exact mem_spanIn_singleton_iff.2 ⟨r, hzC hr', rfl⟩
  have hcoef : ∀ f ∈ principalIdeal p z, HasCoeffsIn (radicalIn z (principalIdeal p z)) (φ.τ f) :=
    hasCoeffsIn_radicalIn_of_mem_spanIn hSA φ.τ hR₀z hpz (hkz φ h5) (h6 φ h5).2.1
  obtain ⟨hGD1, hGD2, -, hGD4⟩ := hGD φ.τ z C.R (principalIdeal p) φ.id0 hzpt (hkz φ h5) hgen hpiz hne hxi hcoef
  obtain ⟨c', hc'r, hc'Q⟩ := hGD4 L
  have hQ' : ∀ a, a ∈ c'.Q ↔ ∀ i, 0 ≤ a i := by
    intro a
    rw [hc'Q a, hLQ]
    constructor
    · intro h i; have := h (Fin.cast hc'r i); simpa using this
    · intro h i; exact h _
  obtain ⟨C'', hr'', -, -, hC''R, hrad'', hc'e, -, -⟩ := hR.ofLog c' hzpt hcz hQ'
  have hmonz : ∀ m ∈ z, C''.IsMonomial m ↔ m ∈ monomials (principalIdeal p) z := by
    have := isMonomial_iff_mem_monomials hR C'' (p := p) (by rw [hC''R]; exact hpz) (by rw [hC''R]; exact hrad'')
    rw [hC''R] at this; exact this
  have hmonC : ∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials (principalIdeal p) C.R := isMonomial_iff_mem_monomials hR C hpC hradC
  have hexpC := eq_zero_of_isUnitIn_prod_pow hMonomialUnitExponentEqZero C.pt (π := principalIdeal p) L C.x hr hLe
  have hformC := exists_isUnitIn_div_prod_pow_of_mem_monomials hMonomialDivisorEqUnitMul C.pt (π := principalIdeal p) L hLQ C.x hr hLe
  have hformz := exists_isUnitIn_div_prod_pow_of_mem_monomials hMonomialDivisorEqUnitMul hzpt (π := principalIdeal p) c' hQ' C''.x hr'' hc'e
  have hx''z : ∀ l, C''.x l ∈ z := fun l => hC''R ▸ ((hR.mon C'').1 l).1
  have hx''nz : ∀ l, ¬ IsUnitIn z (C''.x l) := fun l => hC''R ▸ ((hR.mon C'').1 l).2
  have hx''mono : ∀ l, C''.x l ∈ monomials (principalIdeal p) z := fun l => (hmonz _ (hx''z l)).1 (ChartFromBlowup.isMonomial_logCoord C'' l)
  have hx''nu : ∀ l, ¬ IsUnitIn C.R (C''.x l) := fun l h => hx''nz l ((hGD2 _ (hx''mono l)).2.1 h)
  have hprime'' : ∀ l, ∀ f ∈ z, ∀ g ∈ z, f * g / C''.x l ∈ z → f / C''.x l ∈ z ∨ g / C''.x l ∈ z := by
    have := (hR.mon C'').2.2.1
    rw [hC''R] at this; exact this
  have hnm : C''.r = C.r := hr''.symm.trans (hc'r.trans hr)
  obtain ⟨σ, hσ⟩ := exists_perm_isUnitIn_div hzC C.x C''.x hnm C.x_ne hexpC
    (fun l => hformC _ (hGD2 _ (hx''mono l)).1)
    (fun i => by
      obtain ⟨m', hm'z, hu, -⟩ := hGD1 _ ((hmonC _ ((hR.mon C).1 i).1).1 (ChartFromBlowup.isMonomial_logCoord C i))
      exact ⟨m', hu, hformz m' hm'z⟩)
  have hlocz : IsLocalizationOf z C.R := ((hB.spec_iff).1 hCz).2
  refine ⟨T, normalizedBlowupChart R₀ T j, z, j, permuteBoundary C'' σ, hTfin, hTR, hjT, hj0, hpT, hkeepT, rfl, hzs, hC''R, hCz, hgen,
    ?_, ?_, ⟨hnm, hσ⟩, ?_, ?_⟩
  · intro q hq
    show Preserves q.τ (C''.R : Set K) ∧ ∀ i, IsUnitMultiple (C''.R : Set K) q.τ (C''.x (σ i))
    rw [hC''R]
    refine ⟨hkz q hq, fun i => ?_⟩
    have hm := hx''mono (σ i)
    refine hK.kmono q.τ q.id0 hzpt (hkz q hq) hpiz hne (hasCoeffsIn_radicalIn_of_mem_spanIn hSA q.τ hR₀z hpz (hkz q hq) (h6 q hq).2.1)
      (hx''z _) (C''.x_ne _) ?_
    exact (spanIn_singleton_subset_radicalIn_iff hpz).2 ((mem_monomials_principalIdeal_iff hpz).1 hm).2.2
  · show R₀ ≤ C''.R ∧ ∀ f ∈ C''.R, ∃ b ∈ R₀, (permuteBoundary C'' σ).IsMonomial b ∧ f * b ∈ R₀
    rw [hC''R]
    refine ⟨hR₀z, fun f hf => ?_⟩
    obtain ⟨b, hbR, hbm, hfb⟩ := hden f hf
    exact ⟨b, hbR, (permuteBoundary_isMonomial_iff C'' σ b).2 ((hmonz b (hR₀z hbR)).2 hbm), hfb⟩
  · intro f hf n hpf
    obtain ⟨c, hcu⟩ := hformz p ((mem_monomials_principalIdeal_iff hpz).2 ⟨hpz, hp0, self_mem_radicalIn_singleton hpz⟩)
    set Pm := ∏ l, C''.x l ^ c l with hPm
    have hPm0 : Pm ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (C''.x_ne l)
    have h1 : (∏ l, C''.x l ^ (c l * n)) * f = ((p / Pm)⁻¹) ^ n * (p ^ n * f) := by
      simp only [pow_mul, Finset.prod_pow]
      rw [← hPm, inv_div, div_pow]
      field_simp
    refine mem_of_prod_pow_mul_mem hlocz Finset.univ C''.x (fun l => c l * n) hx''z hx''nu hprime'' C''.x_ne f hf ?_
    rw [h1]
    exact z.mul_mem (z.pow_mem (isUnitIn_inv hcu).1 n) hpf
  · intro m hm
    rw [permuteBoundary_isMonomial_iff]
    exact (hmonz m hm).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end NormalizedBlowupChart
