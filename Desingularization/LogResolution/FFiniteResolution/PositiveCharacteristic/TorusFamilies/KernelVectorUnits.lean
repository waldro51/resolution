module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RatiosAlgebraicIndependence
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section RenameMapExponentBox

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

noncomputable def exponentBox (ρ D : ℕ) : Finset (Fin ρ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin ρ => Finset.range (D + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

theorem mem_exponentBox {ρ D : ℕ} (α : Fin ρ →₀ ℕ) : α ∈ exponentBox ρ D ↔ ∀ i, α i ≤ D := by
  simp only [exponentBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    have := hf i
    show f i ≤ D
    omega
  · intro h
    refine ⟨α, fun i => Nat.lt_succ_of_le (h i), ?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply α

section
variable {K : Type u} [Field K] {σ : Type} {ρ : ℕ}

noncomputable def monomialProduct (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) : MvPowerSeries σ K :=
  ∏ i, F i ^ α i * G i ^ (D - α i)

theorem support_subset_exponentBox {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : ∀ i, q.degreeOf i ≤ D) : q.support ⊆ exponentBox ρ D := by
  intro α hα
  rw [mem_exponentBox]
  intro i
  exact (MvPolynomial.degreeOf_le_iff.mp (hq i)) α hα

theorem homogenizedSum_eq_sum_exponentBox {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ exponentBox ρ D) (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D F G = ∑ α ∈ exponentBox ρ D, C (q.coeff α) * monomialProduct D F G α := by
  unfold homogenizedSum monomialProduct
  apply Finset.sum_subset hq
  intro α _ hα
  rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul]

theorem coeff_homogenizedSum {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ exponentBox ρ D) (F G : Fin ρ → MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff d (homogenizedSum q D F G) = ∑ a : exponentBox ρ D, q.coeff a.1 * coeff d (monomialProduct D F G a.1) := by
  rw [homogenizedSum_eq_sum_exponentBox hq, map_sum]
  rw [← Finset.sum_coe_sort (exponentBox ρ D)]
  simp only [coeff_C_mul]

noncomputable def polynomialOnBox (D : ℕ) (g : exponentBox ρ D → K) : MvPolynomial (Fin ρ) K :=
  ∑ a : exponentBox ρ D, MvPolynomial.monomial a.1 (g a)

theorem coeff_polynomialOnBox {D : ℕ} (g : exponentBox ρ D → K) (β : Fin ρ →₀ ℕ) :
    (polynomialOnBox D g).coeff β = if h : β ∈ exponentBox ρ D then g ⟨β, h⟩ else 0 := by
  classical
  unfold polynomialOnBox
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Subtype.ext hb')
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro rfl
    exact h b.2

theorem coeff_polynomialOnBox_coe {D : ℕ} (g : exponentBox ρ D → K) (a : exponentBox ρ D) : (polynomialOnBox D g).coeff a.1 = g a := by
  rw [coeff_polynomialOnBox, dif_pos a.2]

theorem support_polynomialOnBox_subset {D : ℕ} (g : exponentBox ρ D → K) : (polynomialOnBox D g).support ⊆ exponentBox ρ D := by
  intro β hβ
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_polynomialOnBox, dif_neg h] at hβ
  exact hβ rfl

theorem degreeOf_polynomialOnBox_le {D : ℕ} (g : exponentBox ρ D → K) (i : Fin ρ) : (polynomialOnBox D g).degreeOf i ≤ D := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro β hβ
  exact (mem_exponentBox β).mp (support_polynomialOnBox_subset g hβ) i
end

section
variable {κ : Type u} [Field κ]

theorem span_range_eq_top_of_forall_exists_sum_ne_zero {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → κ)
    (hP : ∀ c : ι → κ, (∃ i, c i ≠ 0) → ∃ d, ∑ i, c i * v d i ≠ 0) :
    Submodule.span κ (Set.range v) = ⊤ := by
  by_contra hW
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hW)
  set c : ι → κ := fun i => f (fun j => if i = j then 1 else 0) with hc
  have hfx : ∀ x : ι → κ, f x = ∑ i, x i * c i := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [map_sum, map_smul, smul_eq_mul, hc]
  have hex : ∃ i, c i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hf0
    apply LinearMap.ext
    intro x
    rw [hfx x]
    simp [hne]
  obtain ⟨d, hd⟩ := hP c hex
  have hmem : v d ∈ LinearMap.ker f := hWf (Submodule.subset_span ⟨d, rfl⟩)
  rw [LinearMap.mem_ker, hfx] at hmem
  apply hd
  rw [← hmem]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem eq_zero_of_span_eq_top_of_sum_map_eq_zero {κ' : Type u} [Field κ'] (f : κ →+* κ') {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → κ)
    (hsp : Submodule.span κ (Set.range v) = ⊤) (g : ι → κ') (hg : ∀ d, ∑ i, g i * f (v d i) = 0) : ∀ i, g i = 0 := by
  intro i₀
  have hmem : (fun j => if i₀ = j then (1 : κ) else 0) ∈ Submodule.span κ (Set.range v) := by
    rw [hsp]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hci : ∀ i, ∑ d ∈ c.support, c d * v d i = if i₀ = i then 1 else 0 := by
    intro i
    have := congrFun hc i
    simpa [Finsupp.sum, Finset.sum_apply] using this
  have h1 : g i₀ = ∑ i, g i * f (if i₀ = i then 1 else 0) := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [h1]
  simp_rw [← hci, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  have : ∀ i, g i * (f (c d) * f (v d i)) = f (c d) * (g i * f (v d i)) := fun i => by ring
  simp_rw [this, ← Finset.mul_sum, hg d, mul_zero]

end

section
variable {κ κ' : Type u} [Field κ] [Field κ'] (f : κ →+* κ') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def renameMap (P : MvPowerSeries σ κ) : MvPowerSeries σ' κ' := rename e (map f P)

theorem renameMap_mul (P Q : MvPowerSeries σ κ) : renameMap f e (P * Q) = renameMap f e P * renameMap f e Q := by
  unfold renameMap
  rw [map_mul, map_mul]

theorem renameMap_pow (P : MvPowerSeries σ κ) (n : ℕ) : renameMap f e (P ^ n) = renameMap f e P ^ n := by
  unfold renameMap
  rw [map_pow, map_pow]

theorem renameMap_prod {ι : Type*} (s : Finset ι) (P : ι → MvPowerSeries σ κ) : renameMap f e (∏ i ∈ s, P i) = ∏ i ∈ s, renameMap f e (P i) := by
  unfold renameMap
  rw [map_prod, map_prod]

theorem coeff_renameMap_embDomain (P : MvPowerSeries σ κ) (d : σ →₀ ℕ) : coeff (Finsupp.embDomain e d) (renameMap f e P) = f (coeff d P) := by
  unfold renameMap
  rw [coeff_embDomain_rename, coeff_map]

theorem renameMap_ne_zero {P : MvPowerSeries σ κ} (h : P ≠ 0) : renameMap f e P ≠ 0 := by
  intro h0
  apply h
  ext d
  have := coeff_renameMap_embDomain f e P d
  rw [h0, map_zero] at this
  rw [map_zero]
  exact (map_eq_zero_iff f f.injective).mp this.symm

theorem monomialProduct_renameMap {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ κ) (α : Fin ρ →₀ ℕ) :
    monomialProduct D (fun i => renameMap f e (F i)) (fun i => renameMap f e (G i)) α = renameMap f e (monomialProduct D F G α) := by
  unfold monomialProduct
  rw [renameMap_prod]
  simp only [renameMap_mul, renameMap_pow]

theorem ratiosAlgebraicallyIndependent_renameMap {t : ℕ} {A B : Fin t → MvPowerSeries σ κ} (h : RatiosAlgebraicallyIndependent A B) :
    RatiosAlgebraicallyIndependent (fun i => renameMap f e (A i)) (fun i => renameMap f e (B i)) := by
  classical
  refine ⟨fun i => renameMap_ne_zero f e (h.1 i), fun D q' hq' hd h0 => hq' ?_⟩
  set v : (σ →₀ ℕ) → exponentBox t D → κ := fun d a => coeff d (monomialProduct D A B a.1) with hv
  have hsp : Submodule.span κ (Set.range v) = ⊤ := by
    apply span_range_eq_top_of_forall_exists_sum_ne_zero
    intro c hc
    by_contra hno
    simp only [not_exists, not_not] at hno
    obtain ⟨a, ha⟩ := hc
    apply h.2 D (polynomialOnBox D c) (fun h0 => ha (by rw [← coeff_polynomialOnBox_coe c a, h0, MvPolynomial.coeff_zero, Finsupp.zero_apply])) (degreeOf_polynomialOnBox_le c)
    ext d
    rw [coeff_homogenizedSum (support_polynomialOnBox_subset c), map_zero]
    simp only [coeff_polynomialOnBox_coe]
    exact hno d
  have hk := eq_zero_of_span_eq_top_of_sum_map_eq_zero f v hsp (fun a => q'.coeff a.1) (fun d => by
    have := congrArg (coeff (Finsupp.embDomain e d)) h0
    rw [coeff_homogenizedSum (support_subset_exponentBox hd), map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [monomialProduct_renameMap, coeff_renameMap_embDomain])
  ext β
  rw [MvPolynomial.coeff_zero]
  by_cases hβ : β ∈ exponentBox t D
  · exact hk ⟨β, hβ⟩
  · by_contra hne
    exact hβ (support_subset_exponentBox hd (MvPolynomial.mem_support_iff.mpr hne))

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end RenameMapExponentBox

section ResiduePolynomial

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) [IsLocalRing z] {σ : Type}

theorem residueSeries_monomialProduct {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) :
    residueSeries z (monomialProduct D F G α) = monomialProduct D (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) α := by
  unfold monomialProduct
  rw [residueSeries_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _), residueSeries_pow z (hF i), residueSeries_pow z (hG i)]

theorem hasCoeffsIn_monomialProduct {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (monomialProduct D F G α) :=
  hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)

theorem residueSeries_homogenizedSum {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z)
    (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z))
    (hqb : ∀ α, qb.coeff α = IsLocalRing.residue z ⟨q.coeff α, hq α⟩)
    (h1 : q.support ⊆ exponentBox ρ D) (h2 : qb.support ⊆ exponentBox ρ D) :
    residueSeries z (homogenizedSum q D F G) = homogenizedSum qb D (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) := by
  rw [homogenizedSum_eq_sum_exponentBox h1, homogenizedSum_eq_sum_exponentBox h2,
    residueSeries_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_monomialProduct z hF hG α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_monomialProduct z hF hG α), residueSeries_C z (hq α), residueSeries_monomialProduct z hF hG, hqb]

noncomputable def residuePolynomial {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z) :=
  ∑ α ∈ q.support, MvPolynomial.monomial α
    (IsLocalRing.residue z (by classical exact if h : q.coeff α ∈ z then (⟨_, h⟩ : z) else 0))

theorem coeff_residuePolynomial {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (α : Fin ρ →₀ ℕ) :
    (residuePolynomial z q).coeff α = IsLocalRing.residue z ⟨q.coeff α, hq α⟩ := by
  classical
  unfold residuePolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ q.support
  · rw [Finset.sum_eq_single α]
    · rw [if_pos rfl, dif_pos (hq α)]
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd hα h
  · rw [Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = α) => hα (h ▸ hb))]
    have h0 : q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
    have : (⟨q.coeff α, hq α⟩ : z) = 0 := Subtype.ext h0
    rw [this, map_zero]

theorem support_residuePolynomial_subset {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) : (residuePolynomial z q).support ⊆ q.support := by
  classical
  intro α hα
  by_contra h
  rw [MvPolynomial.mem_support_iff] at hα
  apply hα
  unfold residuePolynomial
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun b hb => by
    rw [MvPolynomial.coeff_monomial, if_neg (fun (h' : b = α) => h (h' ▸ hb))]

noncomputable def liftResiduePolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) : MvPolynomial (Fin ρ) K :=
  ∑ α ∈ qb.support, MvPolynomial.monomial α
    (((IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose : z) : K)

theorem coeff_liftResiduePolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    (liftResiduePolynomial z qb).coeff α = if α ∈ qb.support then
      (((IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose : z) : K) else 0 := by
  classical
  unfold liftResiduePolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hα
  · rw [Finset.sum_eq_single α]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd hα h
  · exact Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = α) => hα (h ▸ hb))

theorem coeff_liftResiduePolynomial_mem {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    (liftResiduePolynomial z qb).coeff α ∈ z := by
  rw [coeff_liftResiduePolynomial]; split_ifs
  · exact Subtype.mem _
  · exact z.zero_mem

theorem coeff_eq_residue_coeff_liftResiduePolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    qb.coeff α = IsLocalRing.residue z ⟨(liftResiduePolynomial z qb).coeff α, coeff_liftResiduePolynomial_mem z qb α⟩ := by
  classical
  by_cases hα : α ∈ qb.support
  · have e : (⟨(liftResiduePolynomial z qb).coeff α, coeff_liftResiduePolynomial_mem z qb α⟩ : z) =
        (IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose :=
      Subtype.ext (by show (liftResiduePolynomial z qb).coeff α = _; rw [coeff_liftResiduePolynomial, if_pos hα])
    rw [e, (IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose_spec]
  · have e : (⟨(liftResiduePolynomial z qb).coeff α, coeff_liftResiduePolynomial_mem z qb α⟩ : z) = 0 :=
      Subtype.ext (by show (liftResiduePolynomial z qb).coeff α = ((0 : z) : K); rw [coeff_liftResiduePolynomial, if_neg hα]; rfl)
    rw [e, map_zero, MvPolynomial.notMem_support_iff.mp hα]

theorem support_liftResiduePolynomial_subset {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) :
    (liftResiduePolynomial z qb).support ⊆ qb.support := by
  intro α hα
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_liftResiduePolynomial, if_neg h] at hα
  exact hα rfl

theorem ratiosAlgebraicallyIndependent_residueSeries {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) :
    RatiosAlgebraicallyIndependent (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) := by
  have hF : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (h.1 i).1
  have hG : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (h.1 i).2.1
  refine ⟨fun i => (hasUnitCoeff_iff_residueSeries_ne_zero z (hG i)).mp (h.1 i).2.2, fun D qb hqb hd => ?_⟩
  have hs1 : (liftResiduePolynomial z qb).support ⊆ exponentBox ρ D := (support_liftResiduePolynomial_subset z qb).trans (support_subset_exponentBox hd)
  have hdeg : ∀ i, (liftResiduePolynomial z qb).degreeOf i ≤ D := fun i =>
    MvPolynomial.degreeOf_le_iff.mpr fun α hα => (mem_exponentBox α).mp (hs1 hα) i
  obtain ⟨α₀, hα₀⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hqb)
  have hu : ∃ α, IsUnitIn z ((liftResiduePolynomial z qb).coeff α) :=
    ⟨α₀, (isUnitIn_iff_residue_ne_zero z ⟨_, coeff_liftResiduePolynomial_mem z qb α₀⟩).mpr (by
      rw [← coeff_eq_residue_coeff_liftResiduePolynomial]; exact MvPolynomial.mem_support_iff.mp hα₀)⟩
  have hU := h.2 D (liftResiduePolynomial z qb) (coeff_liftResiduePolynomial_mem z qb) hu hdeg
  have hc : HasCoeffsIn (z : Set K) (homogenizedSum (liftResiduePolynomial z qb) D F G) := by
    rw [homogenizedSum_eq_sum_exponentBox hs1]
    exact hasCoeffsIn_sum z _ _ fun α _ =>
      hasCoeffsIn_mul z (hasCoeffsIn_C z (coeff_liftResiduePolynomial_mem z qb α)) (hasCoeffsIn_monomialProduct z hF hG α)
  rw [hasUnitCoeff_iff_residueSeries_ne_zero z hc, residueSeries_homogenizedSum z hF hG (liftResiduePolynomial z qb) (coeff_liftResiduePolynomial_mem z qb) qb (coeff_eq_residue_coeff_liftResiduePolynomial z qb) hs1
    (support_subset_exponentBox hd)] at hU
  exact hU

theorem ratiosAlgIndependent_of_residueSeries {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (h : RatiosAlgebraicallyIndependent (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i))) :
    RatiosAlgIndependent z F G := by
  refine ⟨fun i => ⟨hF i, hG i, (hasUnitCoeff_iff_residueSeries_ne_zero z (hG i)).mpr (h.1 i)⟩, fun D q hq hu hd => ?_⟩
  have hs1 : q.support ⊆ exponentBox ρ D := support_subset_exponentBox hd
  have hs2 : (residuePolynomial z q).support ⊆ exponentBox ρ D := (support_residuePolynomial_subset z q).trans hs1
  have hc : HasCoeffsIn (z : Set K) (homogenizedSum q D F G) := by
    rw [homogenizedSum_eq_sum_exponentBox hs1]
    exact hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_monomialProduct z hF hG α)
  rw [hasUnitCoeff_iff_residueSeries_ne_zero z hc, residueSeries_homogenizedSum z hF hG q hq (residuePolynomial z q) (coeff_residuePolynomial z q hq) hs1 hs2]
  refine h.2 D (residuePolynomial z q) ?_ ?_
  · obtain ⟨α, hα⟩ := hu
    intro h0
    have := coeff_residuePolynomial z q hq α
    rw [h0, MvPolynomial.coeff_zero] at this
    exact ((isUnitIn_iff_residue_ne_zero z ⟨_, hq α⟩).mp hα) this.symm
  · exact fun i => MvPolynomial.degreeOf_le_iff.mpr fun α hα => (mem_exponentBox α).mp (hs2 hα) i

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end ResiduePolynomial

section LaurentMonomialRescale

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_map_val (z : Subalgebra k K) {σ : Type} (X : MvPowerSeries σ z) :
    HasCoeffsIn (z : Set K) (map z.val.toRingHom X) := fun d => by rw [coeff_map]; exact (coeff d X).2

theorem liftCoeffsOrZero_map_val (z : Subalgebra k K) {σ : Type} (X : MvPowerSeries σ z) : liftCoeffsOrZero z (map z.val.toRingHom X) = X :=
  map_subtype_injective z (map_liftCoeffsOrZero z (hasCoeffsIn_map_val z X))

section
variable (z : Subalgebra k K) (z' : Subalgebra k K') (ψ : z →+* z') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def renameMapSubalgebraVal (P : MvPowerSeries σ K) : MvPowerSeries σ' K' :=
  map z'.val.toRingHom (rename e (map ψ (liftCoeffsOrZero z P)))

theorem hasCoeffsIn_renameMapSubalgebraVal (P : MvPowerSeries σ K) : HasCoeffsIn (z' : Set K') (renameMapSubalgebraVal z z' ψ e P) := hasCoeffsIn_map_val z' _

variable [IsLocalRing z] [IsLocalRing z'] [IsLocalHom ψ]

theorem residueSeries_renameMapSubalgebraVal (P : MvPowerSeries σ K) :
    residueSeries z' (renameMapSubalgebraVal z z' ψ e P) = renameMap (IsLocalRing.ResidueField.map ψ) e (residueSeries z P) := by
  unfold residueSeries renameMapSubalgebraVal renameMap
  rw [liftCoeffsOrZero_map_val, ← rename_map, map_map, map_map]
  congr 2

theorem residueSeries_laurentMonomialNum {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    residueSeries z (laurentMonomialNum F G kk j) = laurentMonomialNum (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j := by
  unfold laurentMonomialNum
  rw [residueSeries_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _), residueSeries_pow z (hF i), residueSeries_pow z (hG i)]

theorem residueSeries_laurentMonomialDen {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    residueSeries z (laurentMonomialDen F G kk j) = laurentMonomialDen (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j := by
  unfold laurentMonomialDen
  rw [residueSeries_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hG i) _) (hasCoeffsIn_pow z (hF i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_pow z (hG i) _) (hasCoeffsIn_pow z (hF i) _), residueSeries_pow z (hF i), residueSeries_pow z (hG i)]

theorem ratiosAlgIndependent_of_laurentMonomial_rescale {N t : ℕ} {F G : Fin N → MvPowerSeries σ K} (hR : RatiosAlgIndependent z F G) (kk : Fin t → Fin N → ℤ)
    (hk : Function.Injective (fun β : Fin t →₀ ℕ => fun i => ∑ j, (β j : ℤ) * kk j i))
    (F'' G'' : Fin t → MvPowerSeries σ' K') (hF'' : ∀ j, HasCoeffsIn (z' : Set K') (F'' j))
    (hG'' : ∀ j, HasCoeffsIn (z' : Set K') (G'' j)) (hU : ∀ j, HasUnitCoeff z' (G'' j))
    (hrel : ∀ j, F'' j * renameMapSubalgebraVal z z' ψ e (laurentMonomialDen F G kk j) = G'' j * renameMapSubalgebraVal z z' ψ e (laurentMonomialNum F G kk j)) :
    RatiosAlgIndependent z' F'' G'' := by
  have hF : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (hR.1 i).1
  have hG : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (hR.1 i).2.1
  have h3 := ratiosAlgebraicallyIndependent_renameMap (IsLocalRing.ResidueField.map ψ) e (ratiosAlgebraicallyIndependent_laurentMonomial (ratiosAlgebraicallyIndependent_residueSeries z hR) kk hk)
  have e1 : (fun j => renameMap (IsLocalRing.ResidueField.map ψ) e (laurentMonomialNum (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j)) =
      fun j => residueSeries z' (renameMapSubalgebraVal z z' ψ e (laurentMonomialNum F G kk j)) := funext fun j => by rw [residueSeries_renameMapSubalgebraVal, residueSeries_laurentMonomialNum z hF hG]
  have e2 : (fun j => renameMap (IsLocalRing.ResidueField.map ψ) e (laurentMonomialDen (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) kk j)) =
      fun j => residueSeries z' (renameMapSubalgebraVal z z' ψ e (laurentMonomialDen F G kk j)) := funext fun j => by rw [residueSeries_renameMapSubalgebraVal, residueSeries_laurentMonomialDen z hF hG]
  rw [e1, e2] at h3
  apply ratiosAlgIndependent_of_residueSeries z' hF'' hG''
  refine ratiosAlgebraicallyIndependent_of_mul_eq_mul h3 (fun j => (hasUnitCoeff_iff_residueSeries_ne_zero z' (hG'' j)).mp (hU j)) fun j => ?_
  rw [← residueSeries_mul z' (hF'' j) (hasCoeffsIn_renameMapSubalgebraVal z z' ψ e _), ← residueSeries_mul z' (hG'' j) (hasCoeffsIn_renameMapSubalgebraVal z z' ψ e _), hrel j]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end LaurentMonomialRescale

section KernelVectorUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem exists_injective_kernel_vectors (N r : ℕ) (v : Fin N → Fin r → ℤ) :
    ∃ kk : Fin (N - r) → Fin N → ℤ, (∀ j l, ∑ i, kk j i * v i l = 0) ∧
      Function.Injective (fun β : Fin (N - r) →₀ ℕ => fun i => ∑ j, (β j : ℤ) * kk j i) := by
  classical
  let T : (Fin N → ℚ) →ₗ[ℚ] (Fin r → ℚ) := Matrix.mulVecLin (Matrix.of fun l i => (v i l : ℚ))
  have hrk : N - r ≤ Module.finrank ℚ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℚ (LinearMap.range T) ≤ r := by
      have := Submodule.finrank_le (LinearMap.range T)
      simpa using this
    simp only [Module.finrank_fin_fun] at h1
    omega
  set d := Module.finrank ℚ (LinearMap.ker T)
  let bK := Module.finBasis ℚ (LinearMap.ker T)
  let w : Fin (N - r) → Fin N → ℚ := fun j => (bK (Fin.castLE hrk j) : Fin N → ℚ)
  have hw : LinearIndependent ℚ w := by
    have h1 := bK.linearIndependent.comp (Fin.castLE hrk) (Fin.castLE_injective hrk)
    exact h1.map' (LinearMap.ker T).subtype (Submodule.ker_subtype _)
  have hwT : ∀ j, T (w j) = 0 := fun j => (bK (Fin.castLE hrk j)).2
  let dn : Fin (N - r) → ℕ := fun j => ∏ i, (w j i).den
  have hdn : ∀ j, (dn j : ℚ) ≠ 0 := fun j => by
    simp only [dn, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (w j i).den_nz
  let kk : Fin (N - r) → Fin N → ℤ := fun j i => (w j i).num * ∏ i' ∈ Finset.univ.erase i, ((w j i').den : ℤ)
  have hkk : ∀ j i, ((kk j i : ℤ) : ℚ) = (dn j : ℚ) * w j i := by
    intro j i
    simp only [kk, dn, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => ((w j i').den : ℚ)) (Finset.mem_univ i)]
    have := Rat.mul_den_eq_num (w j i)
    rw [← this]
    ring
  refine ⟨kk, fun j l => ?_, fun β β' h => ?_⟩
  · have h0 := congrFun (hwT j) l
    have e : (T (w j)) l = ∑ i, (v i l : ℚ) * w j i := by
      simp [T, Matrix.mulVec, dotProduct]
    rw [e] at h0
    simp only [Pi.zero_apply] at h0
    have : ((∑ i, kk j i * v i l : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hkk]
      rw [← mul_zero (dn j : ℚ), ← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact_mod_cast this
  · have h' : ∀ i, ∑ j, ((β j : ℚ) - β' j) * dn j * w j i = 0 := by
      intro i
      have := congrFun h i
      simp only at this
      have hq : ((∑ j, (β j : ℤ) * kk j i : ℤ) : ℚ) = ((∑ j, (β' j : ℤ) * kk j i : ℤ) : ℚ) := by rw [this]
      push_cast at hq
      simp_rw [hkk] at hq
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hq
      rw [← hq]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hli := Fintype.linearIndependent_iff.mp hw (fun j => ((β j : ℚ) - β' j) * dn j) (by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h' i)
    ext j
    have := hli j
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast sub_eq_zero.mp h1
    · exact absurd h1 (hdn j)

theorem zpow_finset_sum {G : Type*} [CommGroup G] (a : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ j ∈ s, f j) = ∏ j ∈ s, a ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitsOfSubalgebra (R : Subalgebra k K) : Subgroup Kˣ where
  carrier := {x | IsUnitIn R (x : K)}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨?_, ?_, ?_⟩
    · push_cast; exact R.mul_mem ha1 hb1
    · push_cast; exact mul_ne_zero ha2 hb2
    · push_cast; rw [mul_inv]; exact R.mul_mem ha3 hb3
  one_mem' := ⟨by simp [R.one_mem], by simp, by simp [R.one_mem]⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using ha3
    · simp
    · simpa using ha1

theorem prod_toNat_div_prod_toNat_eq_prod_div_zpow {L : Type*} [Field L] {N t : ℕ} {x y : Fin N → L} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    (∏ i, x i ^ (kk j i).toNat * y i ^ (-kk j i).toNat) / (∏ i, y i ^ (kk j i).toNat * x i ^ (-kk j i).toNat) =
      ∏ i, (x i / y i) ^ kk j i := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (kk j i)]
  rw [zpow_sub₀ (div_ne_zero (hx i) (hy i)), zpow_natCast, zpow_natCast, div_pow, div_pow]
  have := hx i; have := hy i
  field_simp

theorem isUnitIn_prod_div_zpow_of_mem_kernel (ξ : Subalgebra k K) {N r t : ℕ} (n n' : Fin N → K) (hn : ∀ i, n i ≠ 0) (hn' : ∀ i, n' i ≠ 0)
    (e : Fin r → Kˣ) (a a' : Fin N → Fin r → ℕ) (ha : ∀ i, IsUnitIn ξ (n i / ∏ l, (e l : K) ^ a i l))
    (ha' : ∀ i, IsUnitIn ξ (n' i / ∏ l, (e l : K) ^ a' i l)) (kk : Fin t → Fin N → ℤ)
    (hker : ∀ j l, ∑ i, kk j i * ((a i l : ℤ) - a' i l) = 0) (j : Fin t) :
    IsUnitIn ξ (∏ i, (n i / n' i) ^ kk j i) := by
  let nu : Fin N → Kˣ := fun i => Units.mk0 (n i) (hn i)
  let nu' : Fin N → Kˣ := fun i => Units.mk0 (n' i) (hn' i)
  let U : Fin N → Kˣ := fun i => nu i / ∏ l, e l ^ a i l
  let U' : Fin N → Kˣ := fun i => nu' i / ∏ l, e l ^ a' i l
  have hU : ∀ i, U i ∈ unitsOfSubalgebra ξ := fun i => by
    show IsUnitIn ξ ((U i : Kˣ) : K); simpa [U, nu] using ha i
  have hU' : ∀ i, U' i ∈ unitsOfSubalgebra ξ := fun i => by
    show IsUnitIn ξ ((U' i : Kˣ) : K); simpa [U', nu'] using ha' i
  have key : ∏ i, (nu i / nu' i) ^ kk j i = ∏ i, (U i / U' i) ^ kk j i := by
    have e1 : ∀ i, nu i / nu' i = U i / U' i * ∏ l, e l ^ ((a i l : ℤ) - a' i l) := by
      intro i
      have h2 : ∏ l, e l ^ ((a i l : ℤ) - a' i l) = (∏ l, e l ^ a i l) / ∏ l, e l ^ a' i l := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun l _ => by rw [zpow_sub, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      rw [h2]
      simp only [U, U']
      rw [div_div_div_eq, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
      ac_rfl
    simp_rw [e1, mul_zpow, Finset.prod_mul_distrib]
    have e2 : ∏ i, (∏ l, e l ^ ((a i l : ℤ) - a' i l)) ^ kk j i = 1 := by
      simp_rw [← Finset.prod_zpow, ← zpow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun l _ => ?_
      rw [← zpow_finset_sum]
      have := hker j l
      rw [show ∑ i, ((a i l : ℤ) - a' i l) * kk j i = 0 by rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
      exact zpow_zero _
    rw [e2, mul_one]
  have hmem : ∏ i, (U i / U' i) ^ kk j i ∈ unitsOfSubalgebra ξ :=
    Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (Subgroup.div_mem _ (hU i) (hU' i)) _
  have hval : (((∏ i, (nu i / nu' i) ^ kk j i : Kˣ)) : K) = ∏ i, (n i / n' i) ^ kk j i := by
    push_cast
    rfl
  rw [← hval, key]
  exact hmem

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end KernelVectorUnits
