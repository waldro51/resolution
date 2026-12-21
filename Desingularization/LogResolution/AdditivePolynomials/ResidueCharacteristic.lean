module

public import Desingularization.LogResolution.AdditivePolynomials.PBasisCombination
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

section IntegralCoefficients

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I).trans h

lemma hasIntegralCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma hasIntegralCoeffs_mul_of_hasIntegralCoeffs {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) :=
  hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)).trans
      (mul_le_one₀ (supNorm_le_one_of_hasIntegralCoeffs hf) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (supNorm_le_one_of_hasIntegralCoeffs hg)))

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c) (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]; exact hc)

def integralSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasIntegralCoeffs f}
  one_mem' := hasIntegralCoeffs_C (by simp)
  zero_mem' := fun I => by simp
  add_mem' := hasIntegralCoeffs_add
  neg_mem' := hasIntegralCoeffs_neg
  mul_mem' := hasIntegralCoeffs_mul_of_hasIntegralCoeffs

def normLtOneAddSubgroup (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : AddSubgroup (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasBoundedCoeffs f ∧ Desingularization.NonarchimedeanAnalysis.supNorm f < 1}
  zero_mem' := ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_lt_one⟩
  add_mem' := fun ha hb => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ha.1 hb.1, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le ha.1 hb.1).trans_lt (max_lt ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg ha.1, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]; exact ha.2⟩

lemma hasIntegralCoeffs_inv {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (h1 : ‖constantCoeff f‖ = 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f⁻¹ := by
  classical
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv, h1, inv_one]
    · rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
      refine norm_sum_le_one _ _ fun x hx => ?_
      split_ifs with hlt
      · rw [norm_mul]
        exact mul_le_one₀ (hf _) (norm_nonneg _) (ih _ hlt)
      · simp

lemma norm_natCast_eq_one {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    ‖(n : P)‖ = 1 := by
  have hz : ((n : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    intro hd
    exact absurd (Nat.le_of_dvd h0 hd) (not_le.2 hlt)
  set m := ((n : ZMod p)⁻¹).val
  have hzm : ((n * m : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz]
  have e : ((n * m : ℕ) : P) = 1 := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) P), hzm, map_one]
  have h2 : ‖(n : P)‖ * ‖(m : P)‖ = 1 := by rw [← norm_mul, ← Nat.cast_mul, e, norm_one]
  have hn1 := IsUltrametricDist.norm_natCast_le_one P n
  have hm1 := IsUltrametricDist.norm_natCast_le_one P m
  nlinarith [norm_nonneg (n : P), norm_nonneg (m : P)]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end IntegralCoefficients

section JacobianDualDerivation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def jacobian (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Matrix.of fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l)

noncomputable def jacobianInv (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (jacobian t).det⁻¹ • (jacobian t).adjugate

lemma jacobian_mul_jacobianInv {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : constantCoeff (jacobian t).det ≠ 0) : jacobian t * jacobianInv t = 1 := by
  rw [jacobianInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, MvPowerSeries.inv_mul_cancel _ h, one_smul]

lemma hasIntegralCoeffs_det_jacobian_and_adjugate {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (jacobian t).det ∧ ∀ k l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((jacobian t).adjugate k l) := by
  let B : Matrix (Fin j) (Fin j) (integralSubring j P) := Matrix.of fun l k => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (ht l) k⟩
  have hB : (integralSubring j P).subtype.mapMatrix B = jacobian t := by ext l k; rfl
  refine ⟨?_, fun k l => ?_⟩
  · rw [← hB, ← RingHom.map_det]; exact (B.det).2
  · rw [← hB, ← RingHom.map_adjugate]; exact (B.adjugate k l).2

lemma hasIntegralCoeffs_jacobianInv {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l)) (h1 : ‖constantCoeff (jacobian t).det‖ = 1)
    (k l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (jacobianInv t k l) := by
  rw [jacobianInv, Matrix.smul_apply, smul_eq_mul]
  exact hasIntegralCoeffs_mul_of_hasIntegralCoeffs (hasIntegralCoeffs_inv (hasIntegralCoeffs_det_jacobian_and_adjugate ht).1 h1) ((hasIntegralCoeffs_det_jacobian_and_adjugate ht).2 k l)

noncomputable def dualDerivation (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun f := ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
  map_add' f g := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, mul_add, Finset.sum_add_distrib]

lemma supNorm_formalPartialDeriv_le {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) (k : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm x :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_formalPartialDeriv_le k x K).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx _)

theorem isDerivationSystem_dualDerivation {p : ℕ} [Fact p.Prime] [CharP P p] {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l))
    (h1 : ‖constantCoeff (jacobian t).det‖ = 1) : IsDerivationSystem (normLtOneAddSubgroup j P) t (dualDerivation t) p where
  leib i a b := by
    simp only [dualDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  dt i l := by
    have h0 : constantCoeff (jacobian t).det ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have := congrFun (congrFun (jacobian_mul_jacobianInv h0) l) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [jacobian, Matrix.of_apply] at this
    show ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l) = _
    rw [show (∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l)) = ∑ k, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l) * jacobianInv t k i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil, Ne.symm hil]
  da i x hx := by
    show ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x ∈ normLtOneAddSubgroup j P
    refine AddSubgroup.sum_mem (normLtOneAddSubgroup j P) fun k _ => ?_
    have hN := hasIntegralCoeffs_jacobianInv ht h1 k i
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hN) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hx.1 k), ?_⟩
    calc Desingularization.NonarchimedeanAnalysis.supNorm (jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (jacobianInv t k i) * Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) :=
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hN) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hx.1 k)
      _ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm x := mul_le_mul (supNorm_le_one_of_hasIntegralCoeffs hN) (supNorm_formalPartialDeriv_le hx.1 k) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul]; exact hx.2
  ta l x hx := by
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs (ht l)) hx.1, ?_⟩
    calc Desingularization.NonarchimedeanAnalysis.supNorm (t l * x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (t l) * Desingularization.NonarchimedeanAnalysis.supNorm x := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs (ht l)) hx.1
      _ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm x := mul_le_mul_of_nonneg_right (supNorm_le_one_of_hasIntegralCoeffs (ht l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx.2
  nn n h0 hlt x hx := by
    have hn1 : ‖(n : P)‖ = 1 := norm_natCast_eq_one h0 hlt
    have hn0 : (n : P) ≠ 0 := by intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
    have hc : (n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (n : P) := (map_natCast C n).symm
    have hbx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
      have e : x = C (n : P)⁻¹ * ((n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * x) := by
        rw [hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]
      rw [e]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) hx.1
    refine ⟨hbx, ?_⟩
    have := hx.2
    rwa [hc, ← smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hbx, hn1, one_mul] at this

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end JacobianDualDerivation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma polydiscSeries_natCast_char_eq_zero : ((p : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← map_natCast (C (σ := Fin j) (R := P)), CharP.cast_eq_zero, map_zero]

lemma field_natCast_char_eq_zero : ((p : ℕ) : G.E) = 0 := by
  have h0 : ((p : ℕ) : G.O) = 0 := Subtype.ext (by simp [polydiscSeries_natCast_char_eq_zero])
  rw [← map_natCast G.ψ, h0, map_zero]

instance instCharPCompletedField : CharP G.E p := (CharP.charP_iff_prime_eq_zero hp.out).2 (field_natCast_char_eq_zero G)

lemma normResidueField_natCast_char_eq_zero : ((p : ℕ) : Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) = 0 := by
  have h : ((p : ℕ) : (NormedField.valuation (K := G.E)).valuationSubring) = 0 :=
    Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue _), h, map_zero]

instance instCharPResidueField : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (normResidueField_natCast_char_eq_zero G)

lemma norm_embedding_le_one_of_hasIntegralCoeffs {f : G.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]
  exact supNorm_le_one_of_hasIntegralCoeffs hf

lemma norm_embedding_algebraMap (c : P) : ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

lemma exists_residue_eq_mul_inv (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (y : Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) :
    ∃ a b : G.O, ‖G.ψ a‖ ≤ 1 ∧ ‖G.ψ b‖ = 1 ∧ y = residue (G.ψ a) * (residue (G.ψ b))⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := exists_residue_eq y
  obtain ⟨a, b, hab⟩ := G.dense z 1 one_pos
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    rw [hb, div_zero, sub_zero] at hab
    rw [(residue_eq_zero_iff hz).2 hab, map_zero, residue_zero, zero_mul]
  obtain ⟨c, hc⟩ := hbig ‖G.ψ b‖ (norm_nonneg _)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact hb (norm_eq_zero.1 hc.symm)
  set a' := algebraMap P G.O c⁻¹ * a
  set b' := algebraMap P G.O c⁻¹ * b
  have hq : G.ψ a' / G.ψ b' = G.ψ a / G.ψ b := by
    have hci : G.ψ (algebraMap P G.O c⁻¹) ≠ 0 := by
      intro h
      have h2 := norm_embedding_algebraMap G c⁻¹
      rw [h, norm_zero, norm_inv] at h2
      exact inv_ne_zero (norm_ne_zero_iff.2 hc0) h2.symm
    simp only [a', b', map_mul]
    exact mul_div_mul_left _ _ hci
  have hb' : ‖G.ψ b'‖ = 1 := by
    simp only [b', map_mul, norm_mul, norm_embedding_algebraMap, norm_inv, hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)
  have hq1 : ‖G.ψ a' / G.ψ b'‖ ≤ 1 := by
    have e : G.ψ a' / G.ψ b' = z - (z - G.ψ a / G.ψ b) := by rw [hq]; ring
    rw [e, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hz (by rw [norm_neg]; exact hab.le))
  have ha' : ‖G.ψ a'‖ ≤ 1 := by rwa [norm_div, hb', div_one] at hq1
  refine ⟨a', b', ha', hb', ?_⟩
  rw [residue_congr hz hq1 (by rw [hq]; exact hab), div_eq_mul_inv,
    residue_mul ha' (by rw [norm_inv, hb', inv_one]), residue_inv hb']

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
