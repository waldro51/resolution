module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormCoefficients

@[expose] public section

section RescaleCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def rescaleFactor {ρ : ℕ} (μ ν : Fin ρ → K) (D : ℕ) (α : Fin ρ →₀ ℕ) : K :=
  ∏ i, μ i ^ α i * ν i ^ (D - α i)

noncomputable def rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) :
    MvPolynomial (Fin ρ) K :=
  ∑ α ∈ q.support, MvPolynomial.monomial α (q.coeff α * (rescaleFactor μ ν D α)⁻¹)

theorem coeff_rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) (β : Fin ρ →₀ ℕ) :
    (rescaleCoeffs q μ ν D).coeff β = q.coeff β * (rescaleFactor μ ν D β)⁻¹ := by
  classical
  unfold rescaleCoeffs
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]

theorem support_rescaleCoeffs_subset {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) :
    (rescaleCoeffs q μ ν D).support ⊆ q.support := by
  intro β hβ
  rw [MvPolynomial.mem_support_iff, coeff_rescaleCoeffs] at hβ
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hβ (by rw [h, zero_mul])

theorem rescaleFactor_ne_zero {ρ : ℕ} {μ ν : Fin ρ → K} (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) (D : ℕ) (α : Fin ρ →₀ ℕ) :
    rescaleFactor μ ν D α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hμ i)) (pow_ne_zero _ (hν i))

theorem homogenizedSum_rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K)
    {μ ν : Fin ρ → K} (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) :
    homogenizedSum (rescaleCoeffs q μ ν D) D (fun i => C (μ i) * F i) (fun i => C (ν i) * G i) = homogenizedSum q D F G := by
  unfold homogenizedSum
  have hterm : ∀ α, C ((rescaleCoeffs q μ ν D).coeff α) * ∏ i, (C (μ i) * F i) ^ α i * (C (ν i) * G i) ^ (D - α i)
      = (C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i) : MvPowerSeries σ K) := by
    intro α
    have h1 : (∏ i, (C (μ i) * F i) ^ α i * (C (ν i) * G i) ^ (D - α i) : MvPowerSeries σ K)
        = C (rescaleFactor μ ν D α) * ∏ i, F i ^ α i * G i ^ (D - α i) := by
      unfold rescaleFactor
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, mul_pow, map_mul, map_pow, map_pow]
      ring
    rw [h1, coeff_rescaleCoeffs, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (rescaleFactor_ne_zero hμ hν D α), mul_one]
  simp_rw [hterm]
  refine Finset.sum_subset (support_rescaleCoeffs_subset q μ ν D) fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff, coeff_rescaleCoeffs] at hα
  have : q.coeff α = 0 := by
    rcases mul_eq_zero.1 hα with h | h
    · exact h
    · exact absurd h (inv_ne_zero (rescaleFactor_ne_zero hμ hν D α))
  rw [this, map_zero, zero_mul]

theorem hasUnitCoeff_of_gaussNorm_eq_one (hG : BallFamilies.GaussNormProperties k) {z : Subalgebra k K} (hN : IsNoetherianRing z) {w : SeminormPoint k K}
    (hwz : w.HasCenterOn z) {X : MvPowerSeries σ K} (hX : HasCoeffsIn (z : Set K) X) (h1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w X = 1) :
    HasUnitCoeff z X := by
  obtain ⟨d, hd⟩ := hG.attain hN (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz) hX
  refine ⟨d, ?_⟩
  have hv : w.v (coeff d X) = 1 := by rw [← hd]; exact h1
  by_contra hn
  have := (hwz.2 _ (hX d)).2.2 hn
  linarith

theorem gaussNorm_eq_one_of_constantCoeff_eq_one (hG : BallFamilies.GaussNormProperties k) {z : Subalgebra k K} {w : SeminormPoint k K} (hwz : w.HasCenterOn z)
    {s : MvPowerSeries σ K} (hs : HasCoeffsIn (z : Set K) s) (h0 : constantCoeff s = 1) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w s = 1 := by
  have h := hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz) hs
  have h2 := h.1 0
  rw [coeff_zero_eq_constantCoeff_apply, h0, w.one] at h2
  exact le_antisymm h.2.1 h2

theorem gaussNorm_mul_of_C_mul_hasCoeffsIn (hG : BallFamilies.GaussNormProperties k) [Finite σ] {z : Subalgebra k K} (hN : IsNoetherianRing z)
    {w : SeminormPoint k K} (hwz : w.HasCenterOn z) {M : K} (hM : IsUnitIn w.R M) {X Y : MvPowerSeries σ K}
    (hMX : HasCoeffsIn (z : Set K) (C M * X)) (hY : HasCoeffsIn (z : Set K) Y) (hX : HasCoeffsIn (w.R : Set K) X) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (Y * X) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Y * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w X := by
  have hm := (hG.gs_mul hN (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz) hY hMX).1
  have hzw : z ≤ w.R := hwz.1
  have hYw : HasCoeffsIn (w.R : Set K) Y := hasCoeffsIn_mono hzw hY
  have e1 : Y * (C M * X) = C M * (Y * X) := by ring
  rw [e1] at hm
  change Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C M * (Y * X)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Y * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C M * X) at hm
  rw [gaussNorm_C_mul hM.1 (hasCoeffsIn_mul hYw hX), gaussNorm_C_mul hM.1 hX] at hm
  have hv := toFun_ne_zero_of_isUnitIn hM
  have : w.v M * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (Y * X) = w.v M * (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Y * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w X) := by rw [hm]; ring
  exact mul_left_cancel₀ hv this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients

end RescaleCoefficients

section MonomialTimesUnit

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_monomials_mul_unit_eq {π : IdealSheaf k K} {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ)
    (hmono : ∀ n ∈ monomials π ξ, ∃ m ∈ monomials π z, IsUnitIn ξ (n / m)) {n : K} (hn : n ∈ monomials π ξ) :
    ∃ m u1 u2 : K, m ∈ monomials π z ∧ u1 ∈ z ∧ u2 ∈ z ∧ IsUnitIn ξ u1 ∧ IsUnitIn ξ u2 ∧ n * u2 = m * u1 := by
  obtain ⟨m, hm, hu⟩ := hmono n hn
  obtain ⟨u1, h1, u2, h2, hu2, he⟩ := hzξ.2 (n / m) hu.1
  have hm0 : m ≠ 0 := hm.2.1
  have hu20 : u2 ≠ 0 := hu2.2.1
  have hcross : n * u2 = u1 * m := (div_eq_div_iff hm0 hu20).1 he
  have hu1 : u1 = n / m * u2 := by
    rw [he]
    field_simp
  refine ⟨m, u1, u2, hm, h1, h2, ?_, hu2, ?_⟩
  · rw [hu1]
    exact isUnitIn_mul hu hu2
  · rw [hcross]
    ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients

end MonomialTimesUnit

section LeadingCoefficientRatios

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem exists_ratiosAlgIndependent_of_leadingCoeffs (hG : BallFamilies.GaussNormProperties k) {π : IdealSheaf k K} {z ξ : Subalgebra k K} (hN : IsNoetherianRing z)
    {w η : SeminormPoint k K} (hwz : w.HasCenterOn z) (hηξ : η.HasCenterOn ξ) (hzξ : IsLocalizationOf z ξ)
    [Finite σ] (τ : PowerSeriesHom k K σ) (hkeep : Preserves τ z) (hηv : ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f))
    (hmono : ∀ n ∈ monomials π ξ, ∃ m ∈ monomials π z, IsUnitIn ξ (n / m)) (hsc : ∀ m ∈ monomials π z, IsUnitMultiple z τ m)
    {ρ : ℕ} (n d a b : Fin ρ → K)
    (hcond : ∀ i, n i ∈ z ∧ d i ∈ z ∧ n i ∈ monomials π ξ ∧ d i ∈ monomials π ξ ∧ IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧
      w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i))
    (hind : LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * τ (n i)) (fun i => C (b i)⁻¹ * τ (d i))) :
    ∃ (N U N' U' : Fin ρ → K), (∀ i, N i ∈ monomials π z ∧ N' i ∈ monomials π z ∧ U i ∈ z ∧ U' i ∈ z ∧
      HasUnitCoeff z (τ (U i)) ∧ HasUnitCoeff z (τ (U' i))) ∧
      RatiosAlgIndependent z (fun i => C (N i)⁻¹ * τ (N i * U i)) (fun i => C (N' i)⁻¹ * τ (N' i * U' i)) := by
  choose m u1 u2 hm hu1 hu2 hu1ξ hu2ξ hne using fun i => exists_monomials_mul_unit_eq hzξ hmono (hcond i).2.2.1
  choose m' u3 u4 hm' hu3 hu4 hu3ξ hu4ξ hde using fun i => exists_monomials_mul_unit_eq hzξ hmono (hcond i).2.2.2.1
  have hzw : z ≤ w.R := hwz.1
  have hξη : ξ ≤ η.R := hηξ.1
  have hzη : z ≤ η.R := hzξ.1.trans hξη
  have hSN := hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz
  obtain ⟨h, hh⟩ : ∃ h : Fin ρ → K, ∀ i, h i = u2 i * u4 i := ⟨_, fun _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin ρ → K, ∀ i, U i = u1 i * u4 i := ⟨_, fun _ => rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Fin ρ → K, ∀ i, U' i = u3 i * u2 i := ⟨_, fun _ => rfl⟩
  have hhz : ∀ i, h i ∈ z := fun i => by rw [hh]; exact z.mul_mem (hu2 i) (hu4 i)
  have hUz : ∀ i, U i ∈ z := fun i => by rw [hU]; exact z.mul_mem (hu1 i) (hu4 i)
  have hU'z : ∀ i, U' i ∈ z := fun i => by rw [hU']; exact z.mul_mem (hu3 i) (hu2 i)
  have hhξ : ∀ i, IsUnitIn ξ (h i) := fun i => by rw [hh]; exact isUnitIn_mul (hu2ξ i) (hu4ξ i)
  have hUξ : ∀ i, IsUnitIn ξ (U i) := fun i => by rw [hU]; exact isUnitIn_mul (hu1ξ i) (hu4ξ i)
  have hU'ξ : ∀ i, IsUnitIn ξ (U' i) := fun i => by rw [hU']; exact isUnitIn_mul (hu3ξ i) (hu2ξ i)
  have key1 : ∀ i, n i * h i = m i * U i := fun i => by
    rw [hh, hU]; linear_combination u4 i * hne i
  have key2 : ∀ i, d i * h i = m' i * U' i := fun i => by
    rw [hh, hU']; linear_combination u2 i * hde i
  have hmz : ∀ i, m i ∈ z := fun i => (hm i).1
  have hm'z : ∀ i, m' i ∈ z := fun i => (hm' i).1
  have hm0 : ∀ i, m i ≠ 0 := fun i => (hm i).2.1
  have hm'0 : ∀ i, m' i ≠ 0 := fun i => (hm' i).2.1
  have ha0 : ∀ i, a i ≠ 0 := fun i => (hcond i).2.2.2.2.1.2.1
  have hb0 : ∀ i, b i ≠ 0 := fun i => (hcond i).2.2.2.2.2.1.2.1
  choose s hs hs0 hτm using fun i => hsc (m i) (hm i)
  choose s' hs' hs'0 hτm' using fun i => hsc (m' i) (hm' i)
  have gτ : ∀ x ∈ z, IsUnitIn ξ x → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ x) = 1 := fun x hx hxu => by
    rw [← hηv x hx]; exact toFun_eq_one_of_isUnitIn hηξ hxu
  have hvm : ∀ i, η.v (m i) = w.v (m i) := fun i => by
    rw [hηv _ (hmz i)]; exact hG.scales hSN (hmz i) (hsc _ (hm i))
  have hvm' : ∀ i, η.v (m' i) = w.v (m' i) := fun i => by
    rw [hηv _ (hm'z i)]; exact hG.scales hSN (hm'z i) (hsc _ (hm' i))
  have hva : ∀ i, w.v (a i) = w.v (m i) := fun i => by
    have e1 := η.mul _ (hzη (hcond i).1) _ (hzη (hhz i))
    have e2 := η.mul _ (hzη (hmz i)) _ (hzη (hUz i))
    rw [key1, e2, toFun_eq_one_of_isUnitIn hηξ (hhξ i), toFun_eq_one_of_isUnitIn hηξ (hUξ i), mul_one, mul_one] at e1
    rw [(hcond i).2.2.2.2.2.2.1, ← e1, hvm]
  have hvb : ∀ i, w.v (b i) = w.v (m' i) := fun i => by
    have e1 := η.mul _ (hzη (hcond i).2.1) _ (hzη (hhz i))
    have e2 := η.mul _ (hzη (hm'z i)) _ (hzη (hU'z i))
    rw [key2, e2, toFun_eq_one_of_isUnitIn hηξ (hhξ i), toFun_eq_one_of_isUnitIn hηξ (hU'ξ i), mul_one, mul_one] at e1
    rw [(hcond i).2.2.2.2.2.2.2, ← e1, hvm']
  have hmU : ∀ i, IsUnitIn w.R (m i) := fun i =>
    isUnitIn_of_toFun_ne_zero (hzw (hmz i)) (by rw [← hva]; exact toFun_ne_zero_of_isUnitIn (hcond i).2.2.2.2.1)
  have hm'U : ∀ i, IsUnitIn w.R (m' i) := fun i =>
    isUnitIn_of_toFun_ne_zero (hzw (hm'z i)) (by rw [← hvb]; exact toFun_ne_zero_of_isUnitIn (hcond i).2.2.2.2.2.1)
  obtain ⟨E, hE⟩ : ∃ E : Fin ρ → MvPowerSeries σ K, ∀ i, E i = C (m i)⁻¹ * τ (n i) := ⟨_, fun _ => rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Fin ρ → MvPowerSeries σ K, ∀ i, E' i = C (m' i)⁻¹ * τ (d i) :=
    ⟨_, fun _ => rfl⟩
  have hF' : (fun i => C (m i)⁻¹ * τ (m i * U i)) = fun i => τ (h i) * E i := funext fun i => by
    rw [← key1, map_mul, hE]; ring
  have hG' : (fun i => C (m' i)⁻¹ * τ (m' i * U' i)) = fun i => τ (h i) * E' i := funext fun i => by
    rw [← key2, map_mul, hE']; ring
  have hF's : ∀ i, C (m i)⁻¹ * τ (m i * U i) = s i * τ (U i) := fun i => by
    rw [map_mul, hτm i, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm0 i), map_one, one_mul]
  have hG's : ∀ i, C (m' i)⁻¹ * τ (m' i * U' i) = s' i * τ (U' i) := fun i => by
    rw [map_mul, hτm' i, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm'0 i), map_one, one_mul]
  have cF' : ∀ i, HasCoeffsIn (z : Set K) (C (m i)⁻¹ * τ (m i * U i)) := fun i => by
    rw [hF's]; exact hasCoeffsIn_mul (hs i) (hkeep _ (hUz i))
  have cG' : ∀ i, HasCoeffsIn (z : Set K) (C (m' i)⁻¹ * τ (m' i * U' i)) := fun i => by
    rw [hG's]; exact hasCoeffsIn_mul (hs' i) (hkeep _ (hU'z i))
  refine ⟨m, U, m', U', fun i => ⟨hm i, hm' i, hUz i, hU'z i,
    hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz (hkeep _ (hUz i)) (gτ _ (hUz i) (hUξ i)),
    hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz (hkeep _ (hU'z i)) (gτ _ (hU'z i) (hU'ξ i))⟩,
    ⟨fun i => ⟨cF' i, cG' i, ?_⟩, ?_⟩⟩
  · apply hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz (cG' i)
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C (m' i)⁻¹ * τ (m' i * U' i)) = 1
    rw [hG's, show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (s' i * τ (U' i)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (s' i) * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ (U' i)) from
      (hG.gs_mul hN hSN (hs' i) (hkeep _ (hU'z i))).1, gaussNorm_eq_one_of_constantCoeff_eq_one hG hwz (hs' i) (hs'0 i),
      gτ _ (hU'z i) (hU'ξ i), one_mul]
  · intro D q hqz ⟨α₀, hα₀⟩ hdeg
    have hsupp : ∀ α ∈ q.support, ∀ i, α i ≤ D := fun α hα i =>
      (MvPolynomial.monomial_le_degreeOf i hα).trans (hdeg i)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = homogenizedSum q D E E' := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : MvPowerSeries σ K, B = ∏ i, τ (h i) ^ D := ⟨_, rfl⟩
    have hP : homogenizedSum q D (fun i => C (m i)⁻¹ * τ (m i * U i)) (fun i => C (m' i)⁻¹ * τ (m' i * U' i))
        = B * Q := by
      rw [hF', hG', homogenizedSum_mul_left q D E E' (fun i => τ (h i)) hsupp, hB, hQ]
    have cP := hasCoeffsIn_homogenizedSum q D _ _ hqz cF' cG'
    apply hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz cP
    rw [hP]
    have hμ0 : ∀ i, m i / a i ≠ 0 := fun i => div_ne_zero (hm0 i) (ha0 i)
    have hν0 : ∀ i, m' i / b i ≠ 0 := fun i => div_ne_zero (hm'0 i) (hb0 i)
    have hFE : (fun i => C (m i / a i) * E i) = fun i => C (a i)⁻¹ * τ (n i) := funext fun i => by
      rw [hE, ← mul_assoc, ← map_mul]
      have := hm0 i; have := ha0 i
      rw [show m i / a i * (m i)⁻¹ = (a i)⁻¹ by field_simp]
    have hGE : (fun i => C (m' i / b i) * E' i) = fun i => C (b i)⁻¹ * τ (d i) := funext fun i => by
      rw [hE', ← mul_assoc, ← map_mul]
      have := hm'0 i; have := hb0 i
      rw [show m' i / b i * (m' i)⁻¹ = (b i)⁻¹ by field_simp]
    have hμ1 : ∀ i, IsIntegralOfValuationOne w (m i / a i)⁻¹ := fun i => by
      rw [inv_div, div_eq_mul_inv]
      refine ⟨w.R.mul_mem (hcond i).2.2.2.2.1.1 (hmU i).2.2, ?_⟩
      rw [w.mul _ (hcond i).2.2.2.2.1.1 _ (hmU i).2.2, hva,
        ← w.mul _ (hmU i).1 _ (hmU i).2.2, mul_inv_cancel₀ (hm0 i), w.one]
    have hν1 : ∀ i, IsIntegralOfValuationOne w (m' i / b i)⁻¹ := fun i => by
      rw [inv_div, div_eq_mul_inv]
      refine ⟨w.R.mul_mem (hcond i).2.2.2.2.2.1.1 (hm'U i).2.2, ?_⟩
      rw [w.mul _ (hcond i).2.2.2.2.2.1.1 _ (hm'U i).2.2, hvb,
        ← w.mul _ (hm'U i).1 _ (hm'U i).2.2, mul_inv_cancel₀ (hm'0 i), w.one]
    have hκ : ∀ α, IsIntegralOfValuationOne w (rescaleFactor (fun i => m i / a i) (fun i => m' i / b i) D α)⁻¹ := fun α => by
      unfold rescaleFactor
      rw [← Finset.prod_inv_distrib]
      exact isIntegralOfValuationOne_prod _ _ fun i _ => by
        rw [mul_inv, ← inv_pow, ← inv_pow]; exact isIntegralOfValuationOne_mul (isIntegralOfValuationOne_pow (hμ1 i) _) (isIntegralOfValuationOne_pow (hν1 i) _)
    have gQ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Q = 1 := by
      have := hind D (rescaleCoeffs q (fun i => m i / a i) (fun i => m' i / b i) D) (fun α => by
          rw [coeff_rescaleCoeffs]
          refine ⟨w.R.mul_mem (hzw (hqz α)) (hκ α).1, ?_⟩
          rw [w.mul _ (hzw (hqz α)) _ (hκ α).1, (hκ α).2, mul_one]
          exact (hwz.2 _ (hqz α)).1)
        ⟨α₀, by rw [coeff_rescaleCoeffs, w.mul _ (hzw (hqz α₀)) _ (hκ α₀).1, (hκ α₀).2, mul_one]; exact toFun_eq_one_of_isUnitIn hwz hα₀⟩
        (fun i => MvPolynomial.degreeOf_le_iff.2 fun β hβ => hsupp β (support_rescaleCoeffs_subset _ _ _ _ hβ) i)
      change Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (homogenizedSum (rescaleCoeffs q (fun i => m i / a i) (fun i => m' i / b i) D) D
        (fun i => C (a i)⁻¹ * τ (n i)) (fun i => C (b i)⁻¹ * τ (d i))) = 1 at this
      rw [← hFE, ← hGE, homogenizedSum_rescaleCoeffs q D E E' hμ0 hν0] at this
      rw [hQ]; exact this
    have hBτ : B = τ (∏ i, h i ^ D) := by rw [hB, map_prod]; simp_rw [map_pow]
    have hhD : (∏ i, h i ^ D) ∈ z := z.prod_mem fun i _ => z.pow_mem (hhz i) _
    have gB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w B = 1 := by
      rw [hBτ]; exact gτ _ hhD (isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hhξ i) _)
    have cB : HasCoeffsIn (z : Set K) B := by rw [hBτ]; exact hkeep _ hhD
    have hProdUnit : IsUnitIn w.R (∏ i, (m i * m' i) ^ D) :=
      isUnitIn_prod _ _ fun i _ => isUnitIn_pow (isUnitIn_mul (hmU i) (hm'U i)) _
    have hProdMulQ : C (∏ i, (m i * m' i) ^ D) * Q
        = homogenizedSum q D (fun i => C (m' i) * τ (n i)) (fun i => C (m i) * τ (d i)) := by
      have e1 : (fun i => C (m' i) * τ (n i)) = fun i => C (m i * m' i) * E i := funext fun i => by
        rw [hE, ← mul_assoc, ← map_mul]
        have := hm0 i
        rw [show m i * m' i * (m i)⁻¹ = m' i by field_simp]
      have e2 : (fun i => C (m i) * τ (d i)) = fun i => C (m i * m' i) * E' i := funext fun i => by
        rw [hE', ← mul_assoc, ← map_mul]
        have := hm'0 i
        rw [show m i * m' i * (m' i)⁻¹ = m i by field_simp]
      rw [e1, e2, homogenizedSum_mul_left q D E E' (fun i => C (m i * m' i)) hsupp, hQ, map_prod]
      simp_rw [map_pow]
    have cMQ : HasCoeffsIn (z : Set K) (C (∏ i, (m i * m' i) ^ D) * Q) := by
      rw [hProdMulQ]
      exact hasCoeffsIn_homogenizedSum q D _ _ hqz (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hm'z i)) (hkeep _ (hcond i).1))
        (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hmz i)) (hkeep _ (hcond i).2.1))
    have cQw : HasCoeffsIn (w.R : Set K) Q := by
      rw [hQ]
      exact hasCoeffsIn_homogenizedSum q D _ _ (fun α => hzw (hqz α))
        (fun i => by
          rw [hE]; exact hasCoeffsIn_mul (hasCoeffsIn_C (hmU i).2.2) (hasCoeffsIn_mono hzw (hkeep _ (hcond i).1)))
        (fun i => by
          rw [hE']; exact hasCoeffsIn_mul (hasCoeffsIn_C (hm'U i).2.2) (hasCoeffsIn_mono hzw (hkeep _ (hcond i).2.1)))
    rw [gaussNorm_mul_of_C_mul_hasCoeffsIn hG hN hwz hProdUnit cMQ cB cQw, gB, gQ, one_mul]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients

end LeadingCoefficientRatios

section PresentationWordMembership

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ P L L') : ∀ b ∈ L', ∃ a ∈ L, P a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a', ha', hP⟩ := ih b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hP⟩

theorem isMember_of_isPresentationWordAt {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {z : Subalgebra k K}
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) : ∀ p ∈ l, IsMember c z p := by
  obtain ⟨l', rfl, h2⟩ := hl
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_mem_left_of_forall₂ h2 p hp
    exact Or.inr ⟨m, hm, hpm⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  refine Submodule.span_induction (fun y hy => hS hy) R.zero_mem
    (fun _ _ _ _ h1 h2 => R.add_mem h1 h2) (fun r y _ hy => ?_) hx
  show (r : K) * y ∈ R
  exact R.mul_mem r.2 hy

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun r y _ hy => ?_) hx
    have := (Submodule.span R' S).smul_mem (⟨r, h r.2⟩ : R') hy
    exact this
  · exact Submodule.span_mono Submodule.subset_span

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients

end PresentationWordMembership

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rankCodimOfCodimLE_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RankCodimOfCodimLE k := by
  intro K _ _ j F W V c W' hW hVW hInv hW' w hw z hz hwz m hcod
  obtain ⟨hWvar, -, hMod, -, -, -⟩ := hM.var hW
  obtain ⟨R₀', hR₀'V, -⟩ := hw.2.2
  have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨R₀', hR₀'V⟩
  rcases hcod with ⟨R, hR, hwR, hun⟩ | ⟨R, hR, hwR, l, hl, η, hη, ξ, hξ, hηξ, ρ, n, d, a, b, htr, hcond, hind⟩
  · have hv : IsNormalSeparatedVariety W' := by
      rcases hW' with rfl | ⟨J, hJ, -, rfl⟩
      exacts [hVvar, (hNb.var hVvar hJ.1).1]
    obtain rfl : R = z := hP.cen_uniq hv hR hz hwR hwz
    exact Or.inl hun
  have H : IsNormalSeparatedVariety W' ∧ (∀ R' ∈ W', ∀ p, IsMember c R' p → Preserves p.τ R') ∧
      (∀ R' ∈ W', ∃ R₁ ∈ V, Dominates R' R₁) ∧
      (∀ z ∈ W', ∀ ξ ∈ W', w.HasCenterOn z → η.HasCenterOn ξ → ∀ l, c.IsPresentationWordAt z l →
        (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ) := by
    rcases hW' with rfl | ⟨J, hJ, hJcos, rfl⟩
    · exact ⟨hVvar, fun R' hR' p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR' hp).1,
        fun R' hR' => ⟨R', hR', le_rfl, fun _ h => h⟩,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen0 c hW hVW hInv w hw η hη z hz ξ hξ hwz hηξ l hl⟩
    · refine ⟨(hNb.var hVvar hJ.1).1, (hCh.isEquivariant_and_blowup_of_isStable c hVvar hInv hJ).2, fun R' hR' => ?_,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen c hW hVW hInv w hw η hη J hJ hJcos z hz ξ hξ hwz hηξ l hl⟩
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR'
      exact ⟨R₁, hR₁, hd⟩
  obtain ⟨hW'var, hEqv, hdom, hgam⟩ := H
  obtain rfl : R = z := hP.cen_uniq hW'var hR hz hwR hwz
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW'var hR
  have hzpt : IsPoint R := ⟨A, hA, hzA⟩
  obtain ⟨hzloc, -, -, hzN, -⟩ := hB.pt hzpt
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have := (wordExpansion l).fin
  have hτfun : (wordExpansion l).τ = ⇑τ := funext fun f => (hτeq f).symm
  have hmem := isMember_of_isPresentationWordAt c hl
  have hkeepP : ∀ p ∈ l, Preserves p.τ R := fun p hp => hEqv R hR p (hmem p hp)
  have hkeep : Preserves τ R := by
    have := hSA.word_keeps l (S := (R : Set K)) R.zero_mem hkeepP
    rwa [hτfun] at this
  have hME := fun p (hp : p ∈ l) =>
    hCh.mono_eqv c hW hVW hInv R hzpt (hdom R hR) p (hmem p hp) (hkeepP p hp)
  have hsc : ∀ m ∈ monomials (pullback F.X F.π) R, IsUnitMultiple R τ m := fun m hm => by
    have := hSA.word_scales l (R := R) hkeepP (fun p hp => (hME p hp).2 m hm)
    rwa [hτfun] at this
  obtain ⟨hηv, hGen⟩ := hgam R hR ξ hξ hwR hηξ l hl
  rw [hτfun] at hηv hGen hind
  have hzξ : IsLocalizationOf R ξ := (hB.spec_iff.1 hGen.1).2
  obtain ⟨R₁, hR₁, hd₁⟩ := hdom R hR
  obtain ⟨R₀, hR₀, hd₀⟩ := hMod.1 R₁ (hVW.1 hR₁)
  have hdz := dominates_trans hd₁ hd₀
  have hXopen : IsOpenIn F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  obtain ⟨hπsub, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hπT⟩ := hI.at_pt hXopen F.idl hR₀
  have hξloc := hP.cen_loc hηξ
  have hπz : pullback F.X F.π R = spanIn R (F.π R₀) := hI.pull_at F.var hR₀ hzloc hdz
  obtain ⟨R'', ⟨hR''s, hdξ⟩, -⟩ := hB.centre hξloc (hdz.1.trans hzξ.1)
  obtain ⟨hR''X, hR₀R''⟩ := (hV.gen F.var hR₀).1 hR''s
  have hπξ : pullback F.X F.π ξ = spanIn ξ (pullback F.X F.π R) := by
    rw [hI.pull_at F.var hR''X hξloc hdξ, hI.gen F.var F.idl hR₀ hR''X hR₀R'', spanIn_spanIn_of_le hdξ.1, hπz,
      spanIn_spanIn_of_le hzξ.1]
  have hπR : pullback F.X F.π R ⊆ R := by rw [hπz]; exact spanIn_subset (hπsub.trans hdz.1)
  have hne : ∃ f ∈ pullback F.X F.π R, f ≠ 0 := ⟨f₀, by
    rw [hπz]; apply Submodule.subset_span; rw [hπT]; exact Submodule.subset_span hf₀T, hf₀⟩
  have hrad0 : (0 : K) ∈ radicalIn R (pullback F.X F.π R) :=
    ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hradK : Preserves τ (radicalIn R (pullback F.X F.π R)) := by
    have := hSA.word_keeps l hrad0 fun p hp => hKp.krad p.τ (hkeepP p hp) hπR (hME p hp).1
    rwa [hτfun] at this
  have hradC : ∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radicalIn R (pullback F.X F.π R)) (τ f) := fun f hf =>
    hradK f ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hmono : ∀ n ∈ monomials (pullback F.X F.π) ξ, ∃ m ∈ monomials (pullback F.X F.π) R, IsUnitIn ξ (n / m) := fun n hn => by
    obtain ⟨m, hm, hu, -⟩ := (hGD τ R ξ (pullback F.X F.π) hτmove hzpt hkeep hGen hπR hne hπξ hradC).1 n hn
    exact ⟨m, hm, hu⟩
  obtain ⟨N, U, N', U', hc, hr⟩ := exists_ratiosAlgIndependent_of_leadingCoeffs hG hzN hwR hηξ hzξ τ hkeep hηv hmono hsc n d a b hcond hind
  refine Or.inr ⟨l, hl, ρ, N, U, N', U', htr, ?_, ?_⟩ <;> rw [hτfun]
  · exact hc
  · exact hr
