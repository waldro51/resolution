module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DegreeZeroPart

@[expose] public section

section PowerSumNonvanishing

open scoped BigOperators
open Polynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
universe u

section
variable {R : Type*} [CommRing R] [IsDomain R] (b : R →+* R)

theorem sum_mul_pow_mul_pow_sub_ne_zero (f g : R) (hbf : b (b f) = b f) (hbg : b (b g) = b g) (hg0 : b g ≠ 0)
    (ht : f * b g - g * b f ≠ 0) (D : ℕ) (a : ℕ → R) (ha : ∀ j, b (a j) = a j)
    (hne : ∃ j ≤ D, a j ≠ 0) :
    ∑ j ∈ Finset.range (D + 1), a j * f ^ j * g ^ (D - j) ≠ 0 := by
  classical
  intro hsum
  have hPp : (RingHom.ker b).IsPrime := RingHom.ker_isPrime b
  have memP : ∀ x, x ∈ RingHom.ker b ↔ b x = 0 := fun x => RingHom.mem_ker
  let S := Localization.AtPrime (RingHom.ker b)
  let ι : R →+* S := algebraMap R S
  have hinj : Function.Injective ι :=
    IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker b))
  have hgU : IsUnit (ι g) := (IsLocalization.AtPrime.isUnit_to_map_iff S (RingHom.ker b) g).mpr (by
      show g ∉ RingHom.ker b
      rw [memP]; exact hg0)
  obtain ⟨gi, hgi⟩ : ∃ gi, ι g * gi = 1 := ⟨↑hgU.unit⁻¹, hgU.mul_val_inv⟩
  let T := b.eqLocus (RingHom.id R)
  let φ : T →+* S := ι.comp T.subtype
  let c : ℕ → T := fun j => ⟨a j * b g ^ (D - j), by
    show b (a j * b g ^ (D - j)) = a j * b g ^ (D - j)
    rw [map_mul, map_pow, ha, hbg]⟩
  let pp : T[X] := ∑ j ∈ Finset.range (D + 1), C (c j) * X ^ j
  have hpp : pp ≠ 0 := by
    obtain ⟨j₀, hj₀, ha₀⟩ := hne
    intro h0
    have hc : pp.coeff j₀ = c j₀ := by
      simp only [pp, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀))]
    rw [h0, Polynomial.coeff_zero] at hc
    have : (c j₀ : R) = 0 := by rw [← hc]; rfl
    exact mul_ne_zero ha₀ (pow_ne_zero _ hg0) this
  let h' : S := ι (b g * f) * gi
  have E1 : ι g ^ D * eval₂ φ h' pp = ι (b g ^ D * ∑ j ∈ Finset.range (D + 1), a j * f ^ j * g ^ (D - j)) := by
    simp only [pp, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨e, he⟩ : ∃ e, D = e + j := ⟨D - j, by omega⟩
    have hDj : D - j = e := by omega
    show ι g ^ D * (ι (a j * b g ^ (D - j)) * h' ^ j) = _
    rw [hDj, he]
    simp only [h', map_mul, map_pow]
    have hgij : ι g ^ j * gi ^ j = 1 := by rw [← mul_pow, hgi, one_pow]
    linear_combination (ι (a j) * ι (b g) ^ (e + j) * ι f ^ j * ι g ^ e) * hgij
  have hg0' : ι g ≠ 0 := hgU.ne_zero
  have E1' : eval₂ φ h' pp = 0 := by
    rw [hsum, mul_zero, map_zero] at E1
    rcases mul_eq_zero.mp E1 with h | h
    · exact absurd h (pow_ne_zero _ hg0')
    · exact h
  let f0T : T := ⟨b f, hbf⟩
  let x : S := h' - ι (b f)
  let pp2 : T[X] := pp.comp (X + C f0T)
  have E2 : eval₂ φ x pp2 = 0 := by
    simp only [pp2, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have : x + φ f0T = h' := by simp only [x, φ, f0T]; exact sub_add_cancel _ _
    rw [this]; exact E1'
  have hpp2 : pp2 ≠ 0 := by
    intro h0
    apply hpp
    have : pp = pp2.comp (X - C f0T) := by
      simp only [pp2, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X]
    rw [this, h0, Polynomial.zero_comp]
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd pp2 hpp2 0
  rw [map_zero, sub_zero] at hq hnd
  have hq0 : q.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.mpr h)
  have hx : x * ι g = ι (f * b g - g * b f) := by
    simp only [x, h', map_mul, map_sub]
    linear_combination (ι (b g) * ι f) * hgi
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx
    exact ht (hinj (by rw [← hx, map_zero]))
  have htP : f * b g - g * b f ∈ RingHom.ker b := by
    rw [memP, map_sub, map_mul, map_mul, hbf, hbg]; ring
  have hxm : x ∈ IsLocalRing.maximalIdeal S := by
    have h1 : ι (f * b g - g * b f) ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker b) _).mpr htP
    have : x = x * ι g * gi := by rw [mul_assoc, hgi, mul_one]
    rw [this, hx]
    exact Ideal.mul_mem_right _ _ h1
  have E3 : eval₂ φ x q = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at E2
    rcases mul_eq_zero.mp E2 with h | h
    · exact absurd h (pow_ne_zero _ hxne)
    · exact h
  have E4 := congrArg (IsLocalRing.residue S) E3
  rw [Polynomial.hom_eval₂, (IsLocalRing.residue_eq_zero_iff x).mpr hxm, Polynomial.eval₂_at_zero,
    map_zero] at E4
  have E5 : ι (q.coeff 0 : R) ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.residue_eq_zero_iff _).mp E4
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker b), memP] at E5
  have hfix : b (q.coeff 0 : R) = (q.coeff 0 : R) := (q.coeff 0).2
  apply hq0
  apply Subtype.ext
  rw [← hfix, E5]; rfl
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts

end PowerSumNonvanishing

section ExponentBoxSucc

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u

theorem sum_exponentBox_add_eq_sum_finAppendExponent {M : Type*} [AddCommMonoid M] {ρ s D : ℕ} (f : (Fin (ρ + s) →₀ ℕ) → M) :
    ∑ ν ∈ exponentBox (ρ + s) D, f ν = ∑ β ∈ exponentBox s D, ∑ α ∈ exponentBox ρ D, f (finAppendExponent α β) := by
  have hp := Finset.sum_product_right (s := exponentBox ρ D) (t := exponentBox s D) (f := fun p => f (finAppendExponent p.1 p.2))
  simp only at hp
  rw [← hp]
  refine Finset.sum_nbij' (fun ν => (leftExponent ν, rightExponent ν)) (fun p => finAppendExponent p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    exact Finset.mem_product.mpr ((mem_exponentBox_add_iff ν).mp hν)
  · intro p hp
    rw [mem_exponentBox_add_iff, leftExponent_finAppendExponent, rightExponent_finAppendExponent]
    exact Finset.mem_product.mp hp
  · intro ν _
    exact finAppendExponent_leftExponent_rightExponent ν
  · intro p _
    rw [leftExponent_finAppendExponent, rightExponent_finAppendExponent]
  · intro ν _
    rw [finAppendExponent_leftExponent_rightExponent]

section
variable {L : Type u} [Field L] {σ β : Type}

theorem sum_inl_injective : Function.Injective (Sum.inl : σ → σ ⊕ β) := Sum.inl_injective

theorem monomialProduct_append_finAppendExponent {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (α : Fin ρ →₀ ℕ) (γ : Fin 1 →₀ ℕ) :
    monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) (finAppendExponent α γ) =
      renameVars Sum.inl (monomialProduct D F G α) * (F₀ ^ γ 0 * G₀ ^ (D - γ 0)) := by
  unfold monomialProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, finAppendExponent_castAdd, finAppendExponent_natAdd, Fin.prod_univ_one]
  rw [renameVars_prod sum_inl_injective]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [renameVars_mul sum_inl_injective, renameVars_pow sum_inl_injective, renameVars_pow sum_inl_injective]

theorem renameVars_inl_ne_zero {X : MvPowerSeries σ L} (h : X ≠ 0) : renameVars (Sum.inl : σ → σ ⊕ β) X ≠ 0 := by
  intro h0
  apply h
  ext d
  rw [← coeff_renameVars_mapDomain sum_inl_injective X d, h0, map_zero, map_zero]

theorem single_mem_exponentBox_one {D j : ℕ} (hj : j ≤ D) : Finsupp.single (0 : Fin 1) j ∈ exponentBox 1 D := by
  rw [mem_exponentBox]
  intro i
  rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]
  exact hj

theorem single_zero_apply_zero_fin_one (γ : Fin 1 →₀ ℕ) : Finsupp.single (0 : Fin 1) (γ 0) = γ := by
  exact Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]

theorem sum_exponentBox_succ_monomialProduct_append {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (g : (Fin (ρ + 1) →₀ ℕ) → L) :
    ∑ ν ∈ exponentBox (ρ + 1) D, C (g ν) * monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν =
    ∑ j ∈ Finset.range (D + 1), renameVars Sum.inl (∑ α ∈ exponentBox ρ D, C (g (finAppendExponent α (Finsupp.single 0 j))) * monomialProduct D F G α)
      * F₀ ^ j * G₀ ^ (D - j) := by
  rw [sum_exponentBox_add_eq_sum_finAppendExponent]
  simp only [monomialProduct_append_finAppendExponent]
  refine Finset.sum_nbij' (fun γ => γ 0) (fun j => Finsupp.single 0 j) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_exponentBox γ).mp hγ 0))
  · intro j hj
    exact single_mem_exponentBox_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro γ _
    exact single_zero_apply_zero_fin_one γ
  · intro j _
    exact Finsupp.single_eq_same
  · intro γ _
    rw [single_zero_apply_zero_fin_one, renameVars_sum sum_inl_injective, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [renameVars_mul sum_inl_injective, renameVars_C sum_inl_injective]
    ring
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts

end ExponentBoxSucc

section LiftCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u

section
variable {L : Type u} [Field L] {σ β : Type}

theorem sum_exponentBox_succ_monomialProduct_append_ne_zero {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (hR : ∀ D (g : (Fin ρ →₀ ℕ) → L), (∃ α ∈ exponentBox ρ D, g α ≠ 0) → ∑ α ∈ exponentBox ρ D, C (g α) * monomialProduct D F G α ≠ 0)
    (hG : inrDegreeZeroPart G₀ ≠ 0) (ht : F₀ * inrDegreeZeroPart G₀ - G₀ * inrDegreeZeroPart F₀ ≠ 0) (D : ℕ) (g : (Fin (ρ + 1) →₀ ℕ) → L)
    (hg : ∃ ν ∈ exponentBox (ρ + 1) D, g ν ≠ 0) :
    ∑ ν ∈ exponentBox (ρ + 1) D, C (g ν) * monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν ≠ 0 := by
  have : IsDomain (MvPowerSeries (σ ⊕ β) L) := NoZeroDivisors.to_isDomain _
  rw [sum_exponentBox_succ_monomialProduct_append]
  refine sum_mul_pow_mul_pow_sub_ne_zero inrDegreeZeroPartHom F₀ G₀ (inrDegreeZeroPart_idem F₀) (inrDegreeZeroPart_idem G₀) hG ht D
    (fun j => renameVars Sum.inl (∑ α ∈ exponentBox ρ D, C (g (finAppendExponent α (Finsupp.single 0 j))) * monomialProduct D F G α))
    (fun j => inrDegreeZeroPart_renameVars_inl _) ?_
  obtain ⟨ν, hν, hgν⟩ := hg
  obtain ⟨h1, h2⟩ := (mem_exponentBox_add_iff ν).mp hν
  refine ⟨rightExponent ν 0, (mem_exponentBox _).mp h2 0, renameVars_inl_ne_zero (hR D _ ⟨leftExponent ν, h1, ?_⟩)⟩
  rw [single_zero_apply_zero_fin_one, finAppendExponent_leftExponent_rightExponent]
  exact hgν
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) {τ : Type}

def liftCoeffs (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) : MvPowerSeries τ z := fun d => ⟨coeff d F, hF d⟩

theorem coeff_liftCoeffs (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) (d : τ →₀ ℕ) :
    coeff d (liftCoeffs z F hF) = ⟨coeff d F, hF d⟩ := rfl

theorem map_liftCoeffs (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map z.val.toRingHom (liftCoeffs z F hF) = F := by
  ext d
  rw [coeff_map]
  rfl

theorem liftCoeffs_eq_of_map_eq (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) (Y : MvPowerSeries τ z)
    (hY : MvPowerSeries.map z.val.toRingHom Y = F) : liftCoeffs z F hF = Y := by
  ext d
  rw [coeff_liftCoeffs]
  show coeff d F = z.val.toRingHom (coeff d Y)
  rw [← coeff_map, hY]

theorem liftCoeffs_congr {F F' : MvPowerSeries τ K} (e : F = F') (hF : HasCoeffsIn (z : Set K) F) (hF' : HasCoeffsIn (z : Set K) F') :
    liftCoeffs z F hF = liftCoeffs z F' hF' := by
  subst e
  rfl

theorem hasCoeffsIn_C (a : K) (ha : a ∈ z) : HasCoeffsIn (z : Set K) (C a : MvPowerSeries τ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact z.zero_mem

theorem hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries τ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => hF i hi d

variable [IsLocalRing z]

theorem hasUnitCoeff_iff_map_residue_ne_zero (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) :
    HasUnitCoeff z F ↔ MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F hF) ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h0
    have h1 := congrArg (coeff d) h0
    rw [coeff_map, map_zero, coeff_liftCoeffs] at h1
    have hu : IsUnit (⟨coeff d F, hF d⟩ : z) := (isUnitIn_iff_isUnit z _).mp hd
    exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h1) hu
  · intro h
    obtain ⟨d, hd⟩ : ∃ d, coeff d (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F hF)) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (by ext d; rw [hc d, map_zero])
    rw [coeff_map, coeff_liftCoeffs] at hd
    exact ⟨d, isUnitIn_of_residue_ne_zero z _ hd⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts

end LiftCoefficients

section ResidueOfLiftedCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K)

theorem hasCoeffsIn_inrDegreeZeroPart {σ β : Type} {F : MvPowerSeries (σ ⊕ β) K} (hF : HasCoeffsIn (z : Set K) F) :
    HasCoeffsIn (z : Set K) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F) := by
  intro d
  rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart]
  split_ifs
  · exact hF d
  · exact z.zero_mem

variable [IsLocalRing z]

theorem map_residue_liftCoeffs_sum_monomialProduct {τ : Type} {n D : ℕ} (F G : Fin n → MvPowerSeries τ K) (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → K) (hg : ∀ ν, g ν ∈ z)
    (hS : HasCoeffsIn (z : Set K) (∑ ν ∈ s, C (g ν) * monomialProduct D F G ν)) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ hS) =
      ∑ ν ∈ s, C (IsLocalRing.residue z ⟨g ν, hg ν⟩) * monomialProduct D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hF i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hG i))) ν := by
  rw [liftCoeffs_eq_of_map_eq z _ hS (∑ ν ∈ s, C (⟨g ν, hg ν⟩ : z) * ∏ i, liftCoeffs z (F i) (hF i) ^ ν i * liftCoeffs z (G i) (hG i) ^ (D - ν i))]
  · simp only [map_sum, map_mul, map_prod, map_pow, MvPowerSeries.map_C]
    rfl
  · simp only [map_sum, map_mul, map_prod, map_pow, MvPowerSeries.map_C, map_liftCoeffs]
    rfl

theorem map_residue_liftCoeffs_renameVars {σ β : Type} (F : MvPowerSeries σ K) (h1 : HasCoeffsIn (z : Set K) (renameVars (Sum.inl : σ → σ ⊕ β) F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ h1) =
      renameVars Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)) := by
  ext d
  rw [coeff_map, coeff_liftCoeffs]
  by_cases h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d
  · obtain ⟨d₀, rfl⟩ := h
    rw [coeff_renameVars_mapDomain sum_inl_injective (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)), coeff_map, coeff_liftCoeffs]
    congr 1
    exact Subtype.ext (coeff_renameVars_mapDomain sum_inl_injective F d₀)
  · have e : (⟨coeff d (renameVars Sum.inl F), h1 d⟩ : z) = 0 := Subtype.ext (coeff_renameVars_eq_zero_of_not_exists F h)
    rw [e, map_zero, coeff_renameVars_eq_zero_of_not_exists _ h]

theorem map_residue_liftCoeffs_inrDegreeZeroPart {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) (h1 : HasCoeffsIn (z : Set K) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ h1) = inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)) := by
  classical
  ext d
  rw [coeff_map, coeff_liftCoeffs, coeff_inrDegreeZeroPart]
  split_ifs with h
  · rw [coeff_map, coeff_liftCoeffs]
    congr 1
    apply Subtype.ext
    show coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F) = coeff d F
    rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart, if_pos h]
  · have e : (⟨coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F), h1 d⟩ : z) = 0 := Subtype.ext (by
      show coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F) = 0
      rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart, if_neg h])
    rw [e, map_zero]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts

end ResidueOfLiftedCoefficients
