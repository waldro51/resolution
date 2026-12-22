module

public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.OrthogonalPBasis.CoeffNormBound
public import Desingularization.OrthogonalPBasis.OrthogonalPowExpansion
public import Desingularization.LogResolution.UniformizationStates.TriangularFrames
public import Desingularization.OrthogonalPBasis.IsometricPBasisMap
public import Desingularization.OrthogonalPBasis.TaylorMap

@[expose] public section

section OrthonormalPBasisResidue

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mem_valuationSubring_iff_norm_le_one {x : E} : x ∈ (NormedField.valuation (K := E)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := E)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have ha1 : ‖(a : E)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.mp a.2
  constructor
  · intro hnu
    by_contra hge
    have h1 : ‖(a : E)‖ = 1 := le_antisymm ha1 (not_lt.mp hge)
    have h0 : (a : E) ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    apply hnu
    refine IsUnit.of_mul_eq_one (a := a) ⟨(a : E)⁻¹, mem_valuationSubring_iff_norm_le_one.mpr (by rw [norm_inv, h1, inv_one])⟩ ?_
    exact Subtype.ext (by simp [mul_inv_cancel₀ h0])
  · intro hlt hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have e := congrArg (fun t : (NormedField.valuation (K := E)).valuationSubring => ‖(t : E)‖) hb
    push_cast at e
    rw [norm_mul, norm_one] at e
    have hb1 : ‖(b : E)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.mp b.2
    have : ‖(a : E)‖ * ‖(b : E)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb1) hlt
    linarith

variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

theorem isPBasis_residue_of_isOrthonormalPBasis (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → E) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (zb : σ → Desingularization.NonarchimedeanAnalysis.NormResidueField E) (hl : ∀ s, ∃ a : (NormedField.valuation (K := E)).valuationSubring,
      (a : E) = z s ∧ IsLocalRing.residue _ a = zb s) : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p zb := by
  choose w hw1 hw2 using hl
  have key : ∀ c : (σ → Fin p) → (NormedField.valuation (K := E)).valuationSubring,
      IsLocalRing.residue _ (∑ I, (∏ m, w m ^ (I m : ℕ)) * c I ^ p) =
        ∑ I, (∏ m, zb m ^ (I m : ℕ)) * IsLocalRing.residue _ (c I) ^ p := by
    intro c
    simp [map_sum, map_mul, map_prod, map_pow, hw2]
  have coe_key : ∀ c : (σ → Fin p) → (NormedField.valuation (K := E)).valuationSubring,
      (((∑ I, (∏ m, w m ^ (I m : ℕ)) * c I ^ p :
        (NormedField.valuation (K := E)).valuationSubring)) : E) =
        ∑ I, (∏ m, z m ^ (I m : ℕ)) * (c I : E) ^ p := by
    intro c
    push_cast
    simp [hw1]
  intro x
  obtain ⟨a0, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨c, hc⟩ := hz.1 (a0 : E)
  have hcn : ∀ I, ‖c I‖ ≤ 1 := fun I => by
    have h := (hz.2 c I).1
    rw [← hc] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h.trans (mem_valuationSubring_iff_norm_le_one.mp a0.2))
  let c' : (σ → Fin p) → (NormedField.valuation (K := E)).valuationSubring :=
    fun I => ⟨c I, mem_valuationSubring_iff_norm_le_one.mpr (hcn I)⟩
  have ha0 : a0 = ∑ I, (∏ m, w m ^ (I m : ℕ)) * c' I ^ p :=
    Subtype.ext (by rw [coe_key]; exact hc)
  refine ⟨fun I => IsLocalRing.residue _ (c' I), by rw [ha0, key], ?_⟩
  intro b hb
  choose b' hb' using fun I => IsLocalRing.residue_surjective (b I)
  have hdiff : IsLocalRing.residue _ ((∑ I, (∏ m, w m ^ (I m : ℕ)) * b' I ^ p) - a0) = 0 := by
    rw [map_sub, key]
    simp only [hb']
    rw [← hb, sub_self]
  rw [residue_eq_zero_iff_norm_lt_one] at hdiff
  have e := Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.sum_basisMonomial_mul_sub_pow (p := p) (k := 1) z (fun I => (b' I : E)) (fun I => (c' I : E))
  simp only [pow_one, Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.basisMonomial] at e
  have hd : ‖∑ I, (∏ m, z m ^ (I m : ℕ)) * ((b' I : E) - (c' I : E)) ^ p‖ < 1 := by
    rw [e, ← coe_key, ← coe_key, ← ha0]
    push_cast at hdiff ⊢
    exact hdiff
  funext I
  have h2 := lt_of_le_of_lt (hz.2 (fun I => (b' I : E) - (c' I : E)) I).1 hd
  rw [pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero] at h2
  have h3 : IsLocalRing.residue _ (b' I - c' I) = 0 := by
    rw [residue_eq_zero_iff_norm_lt_one]
    push_cast
    exact h2
  rw [map_sub, sub_eq_zero, hb'] at h3
  exact h3

end

end Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue

end OrthonormalPBasisResidue

section TaylorMapCoefficients

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue
open Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {n : ℕ} {E : Type u} [Field E] (K : Subfield E)

def CoeffsMem (f : MvPowerSeries (Fin n) E) : Prop := ∀ I, coeff I f ∈ K

lemma coeffsMem_add {f g : MvPowerSeries (Fin n) E} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f + g) :=
  fun I => by rw [map_add]; exact K.add_mem (hf I) (hg I)

lemma coeffsMem_mul {f g : MvPowerSeries (Fin n) E} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f * g) :=
  fun I => by
    classical
    rw [coeff_mul]; exact K.sum_mem fun x _ => K.mul_mem (hf _) (hg _)

lemma coeffsMem_C {c : E} (hc : c ∈ K) : CoeffsMem K (C c : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_C]; split_ifs; exacts [hc, K.zero_mem]

lemma coeffsMem_one : CoeffsMem K (1 : MvPowerSeries (Fin n) E) := by
  simpa using coeffsMem_C K (n := n) K.one_mem

lemma coeffsMem_X (m : Fin n) : CoeffsMem K (X m : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_X]; split_ifs; exacts [K.one_mem, K.zero_mem]

lemma coeffsMem_pow {f : MvPowerSeries (Fin n) E} (hf : CoeffsMem K f) (k : ℕ) : CoeffsMem K (f ^ k) := by
  induction k with
  | zero => simpa using coeffsMem_one K
  | succ k ih => rw [pow_succ]; exact coeffsMem_mul K ih hf

lemma coeffsMem_prod {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (hf : ∀ i ∈ s, CoeffsMem K (f i)) : CoeffsMem K (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsMem_one K
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsMem_mul K (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma coeffsMem_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (hf : ∀ i ∈ s, CoeffsMem K (f i)) : CoeffsMem K (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]; exact K.sum_mem fun i hi => hf i hi I

end

variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

lemma coeffsMem_truncatedTaylorMap (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (K : Subfield E) (hzK : ∀ s, z s ∈ K)
    (hK : ∀ x ∈ K, ∃ a : (Fin n → Fin p) → E, (∀ I, a I ∈ K) ∧
      x = ∑ I, (∏ s, z s ^ (I s : ℕ)) * a I ^ p) :
    ∀ N, ∀ x ∈ K, CoeffsMem K (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.truncatedTaylorMap hu N x) := by
  intro N
  induction N with
  | zero => intro x hx; rw [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.truncatedTaylorMap_zero_eq_C]; exact coeffsMem_C K hx
  | succ N ih =>
    intro x hx
    obtain ⟨a, haK, ha⟩ := hK x hx
    have hex : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthPowerExpansion hu x = a := Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthPowerExpansion_eq_of_eq_sum hu a ha
    rw [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.truncatedTaylorMap_succ, hex]
    refine coeffsMem_sum K _ fun I _ => coeffsMem_mul K ?_ (coeffsMem_pow K (ih _ (haK I)) _)
    exact coeffsMem_prod K _ fun m _ => coeffsMem_pow K (coeffsMem_add K (coeffsMem_C K (hzK m)) (coeffsMem_X K m)) _

theorem exists_taylorMap_orthonormalPBasis : ExistsTaylorMapOrthonormalPBasis.{u} p := by
  intro E _ _ _ n z hu
  refine ⟨Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hu, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.constantCoeff_taylorMap hu, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap_basis hu, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_coeff_taylorMap_le hu, ?_⟩
  intro K hzK hK x hx I Ω _ ι₁ ι₂ hι
  apply hι
  rw [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap_apply, coeff_apply]
  exact coeffsMem_truncatedTaylorMap hu K hzK hK _ x hx I

end Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue

end TaylorMapCoefficients

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
open Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

theorem exists_taylorMap_orthonormalPBasis {p : ℕ} [Fact p.Prime] : ExistsTaylorMapOrthonormalPBasis.{u} p := Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue.exists_taylorMap_orthonormalPBasis

theorem orthonormalPBasis_properties {p : ℕ} [Fact p.Prime] : OrthonormalPBasisStability.{u} p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ _ σ _ _ z hz zb hl
    exact isPBasis_residue_of_isOrthonormalPBasis σ z hz zb hl
  · intro N _ _ _ K K1 n z h hK hN hsep
    exact Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_of_isSeparable N K K1 n z h hK hN hsep
  · intro N _ _ _ _ K'' Kc j e u s z hu hus hKc hz
    exact ⟨Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_sumElim_closure N K'' Kc j e u s z hu hus hKc hz, Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.norm_coeff_le_norm_eval N K'' j e u s hu hus⟩
  · intro C M _ _ _ _ f σ _ _ z hf hz hsph himm
    exact Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_map_of_isometry f z hf hz hsph himm

end Desingularization.LogResolution.AdditivePolynomials
