module

public import Desingularization.LogResolution.ContractionFlows.FiniteFibers
public import Desingularization.LogResolution.ContractionFlows.FlatQuotientConditions
public import Mathlib.RingTheory.Artinian.Ring

@[expose] public section

section FrobeniusRootSubstitution

section FiberIdealFinrank

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma span_range_mk_basisBounded_eq_top {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    Submodule.span P (Set.range fun i => Ideal.Quotient.mkₐ P (fiberIdeal w z) (hB.basisBounded i)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : Ideal.Quotient.mk (fiberIdeal w z) x = Ideal.Quotient.mkₐ P (fiberIdeal w z)
      (∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.basisBounded i) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact hB.sub_sum_smul_basisBounded_mem_fiberIdeal hz x
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma finrank_quotient_fiberIdeal_le {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    Module.finrank P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) ≤ d := by
  have := finrank_range_le_card (R := P) (fun i => Ideal.Quotient.mkₐ P (fiberIdeal w z) (hB.basisBounded i))
  rwa [Set.finrank, hB.span_range_mk_basisBounded_eq_top hz, finrank_top, Fintype.card_fin] at this

lemma quotient_pow_eq_zero_of_isNilpotent {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) (hy : IsNilpotent y) :
    y ^ d = 0 := by
  obtain ⟨n, hn⟩ := hy
  have := hB.finite_quotient_of_fiberIdeal_le hz (fiberIdeal w z) le_rfl
  have h1 : LinearMap.ker (LinearMap.mulLeft P y ^ n) = ⊤ := by
    rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero, LinearMap.ker_zero]
  have h3 : (1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) ∈
      LinearMap.ker (LinearMap.mulLeft P y ^ Module.finrank P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z)) :=
    Module.End.ker_pow_le_ker_pow_finrank _ n (h1 ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at h3
  rw [← Nat.sub_add_cancel (hB.finrank_quotient_fiberIdeal_le hz), pow_add, h3, mul_zero]

theorem pow_sub_C_mem_fiberIdeal [IsAlgClosed P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hrad : IsRadicial p w)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hconst : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f)
    {z a : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (haz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m) {N : ℕ}
    (hN : d ≤ p ^ N) :
    (⟨f ^ p ^ N - C (Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ N), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)⟩ :
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) ∈ fiberIdeal w z := by
  set c := Desingularization.NonarchimedeanAnalysis.evalTsum a f with hc
  have := hB.finite_quotient_of_fiberIdeal_le hz (fiberIdeal w z) le_rfl
  have : IsArtinianRing (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) := IsArtinianRing.of_finite P _
  set y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z :=
    Ideal.Quotient.mk _ ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ c) with hy
  have hyJ : y ∈ (⊥ : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z)).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let M := m.comap (Ideal.Quotient.mk (fiberIdeal w z))
    have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hIM : fiberIdeal w z ≤ M := fun x hx => by
      show Ideal.Quotient.mk (fiberIdeal w z) x ∈ m
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact m.zero_mem
    obtain ⟨χ, hχ0, hχ⟩ := hB.exists_algHom_ker_eq_of_fiberIdeal_le hz M hIM
    obtain ⟨a', ha', hχa, ha'z⟩ := exists_point_of_algHom_comp_subst hB hp.out.pos hrad hz χ hχ
    have h0 : χ ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ c) = 0 := by
      rw [map_sub, AlgHom.commutes, hχa, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
      exact hconst a' a ha' ha fun m => by rw [ha'z, haz]
    exact (hχ0 _).1 h0
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z)
  have hyn : IsNilpotent y := ⟨n, by
    have := Ideal.pow_mem_pow hyJ n
    rw [hn, Ideal.zero_eq_bot] at this
    exact (Submodule.mem_bot _).1 this⟩
  have hyq : y ^ p ^ N = 0 := by
    rw [← Nat.sub_add_cancel hN, pow_add, hB.quotient_pow_eq_zero_of_isNilpotent hz y hyn, mul_zero]
  have hchar : CharP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).injective p
  have heq : ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ c) ^ p ^ N =
      ⟨f ^ p ^ N - C (c ^ p ^ N), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)⟩ := by
    rw [sub_pow_char_pow]
    apply Subtype.ext
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_pow]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← heq, map_pow]
  exact hyq

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end FiberIdealFinrank

section ConstantOnFibersPower

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

theorem exists_pow_eq_subst_of_constant_on_fibers (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hrad : IsRadicial p w)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hconst : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f) :
    ∃ N : ℕ, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ N = subst w g := by
  have := hP.ac
  have hN : d ≤ p ^ d := (Nat.lt_pow_self hp.out.one_lt).le
  set A := basisCoeffs hB (f ^ p ^ d) with hA
  set E := basisCoeffs hB 1 with hE
  have hrel : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ c : P, ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (A i) = c * Desingularization.NonarchimedeanAnalysis.evalTsum z (E i) := by
    intro z hz
    obtain ⟨a, ha, haz⟩ := hB.exists_evalTsum_eq_of_isRadicial hp.out.pos hrad hz
    refine ⟨Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ d, fun i => ?_⟩
    have hmem := hB.pow_sub_C_mem_fiberIdeal hrad hf hconst hz ha haz hN
    have h0 := hB.evalTsum_basisCoeffs_eq_zero_of_mem_fiberIdeal hz hmem i
    have hsplit : f ^ p ^ d - C (Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ d) =
        f ^ p ^ d + subst w (C (-(Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ d))) * 1 := by
      rw [hB.subst_C, mul_one, map_neg, sub_eq_add_neg]
    simp only at h0
    rw [hsplit, hB.basisCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one),
      hB.basisCoeffs_subst_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Pi.add_apply,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hB.hasBoundedCoeffs_basisCoeffs _ _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hB.hasBoundedCoeffs_basisCoeffs _ _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hB.hasBoundedCoeffs_basisCoeffs _ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at h0
    rw [← hA, ← hE] at h0
    linear_combination h0
  have hAEProportional : ∀ i l, A i * E l = A l * E i := by
    intro i l
    have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A i) := hB.hasBoundedCoeffs_basisCoeffs _
    have hb' : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (E i) := hB.hasBoundedCoeffs_basisCoeffs _
    refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb i) (hb' l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb l) (hb' i))) fun z hz => ?_)
    obtain ⟨c, hc⟩ := hrel z hz
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb i) (hb' l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb l) (hb' i)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hb i) (hb' l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hb l) (hb' i), hc i, hc l]
    ring
  obtain ⟨l, hl, -⟩ := hB.exists_basisCoeffs_one_hasConstantNorm
  obtain ⟨hInvBounded, hH⟩ := hasBoundedCoeffs_inv_and_mul_inv_eq_one hl
  refine ⟨d, A l * (E l)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_basisCoeffs _ _) hInvBounded, ?_⟩
  have hAi : ∀ i, A i = A l * (E l)⁻¹ * E i := fun i => by
    calc A i = A i * (E l * (E l)⁻¹) := by rw [hE, hH, mul_one]
      _ = (A i * E l) * (E l)⁻¹ := by ring
      _ = A l * (E l)⁻¹ * E i := by rw [hAEProportional]; ring
  calc f ^ p ^ d = ∑ i, subst w (A i) * bas i := hB.eq_sum_subst_basisCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _)
    _ = ∑ i, subst w (A l * (E l)⁻¹) * (subst w (E i) * bas i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hAi i, hB.subst_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_basisCoeffs _ _) hInvBounded) (hB.hasBoundedCoeffs_basisCoeffs _ _), mul_assoc]
    _ = subst w (A l * (E l)⁻¹) := by
        rw [← Finset.mul_sum, hE, ← hB.one_eq_sum_basisCoeffs, mul_one]

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end ConstantOnFibersPower

section PowCharCoefficients

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p]

lemma mvPolynomial_pow_char_eq_sum (T : MvPolynomial (Fin j) P) :
    T ^ p = ∑ I ∈ T.support, MvPolynomial.monomial (p • I) (AddMonoidAlgebra.coeff T I ^ p) := by
  conv_lhs => rw [T.as_sum]
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.monomial_pow]

lemma mvPolynomial_coeff_smul_pow_char (T : MvPolynomial (Fin j) P) (I : Fin j →₀ ℕ) :
    AddMonoidAlgebra.coeff (T ^ p) (p • I) = AddMonoidAlgebra.coeff T I ^ p := by
  classical
  rw [mvPolynomial_pow_char_eq_sum, MvPolynomial.coeff_sum]
  have hinj : Function.Injective fun J : Fin j →₀ ℕ => p • J :=
    smul_right_injective _ hp.out.ne_zero
  by_cases hI : I ∈ T.support
  · rw [Finset.sum_eq_single I]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro J _ hJ
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => hJ (hinj h))]
    · intro h
      exact absurd hI h
  · rw [MvPolynomial.notMem_support_iff.1 hI, zero_pow hp.out.ne_zero]
    refine Finset.sum_eq_zero fun J hJ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    rw [hinj h] at hJ
    exact hI hJ

lemma mvPolynomial_coeff_pow_char_eq_zero_of_ne_smul (T : MvPolynomial (Fin j) P) {K : Fin j →₀ ℕ} (hK : ¬∃ I, K = p • I) :
    AddMonoidAlgebra.coeff (T ^ p) K = 0 := by
  classical
  rw [mvPolynomial_pow_char_eq_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [MvPolynomial.coeff_monomial, if_neg]
  intro h
  exact hK ⟨J, h.symm⟩

lemma coeff_pow_char_eq_coeff_truncBox_pow (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (H ^ p) = AddMonoidAlgebra.coeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox K.degree H ^ p) K := by
  have := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.charP_polydiscSeries (j := j) (P := P) p
  have hsplit : H = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox K.degree H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (H - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox K.degree H) := by ring
  have hR := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox K.degree H).pow p
  conv_lhs => rw [hsplit]
  rw [add_pow_char, map_add, hR K (by
      have := hp.out.one_lt
      calc K.degree < K.degree + 1 := Nat.lt_succ_self _
        _ ≤ (K.degree + 1) * p := Nat.le_mul_of_pos_right _ (by omega)), add_zero,
    ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

lemma coeff_smul_pow_char (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff (p • I) (H ^ p) = coeff I H ^ p := by
  rw [coeff_pow_char_eq_coeff_truncBox_pow, mvPolynomial_coeff_smul_pow_char, ← MvPolynomial.coeff_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_truncBox, if_pos]
  rw [Finsupp.le_def]
  intro m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boxExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  refine le_trans ?_ (Finsupp.le_degree m (p • I))
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ hp.out.pos

lemma coeff_pow_char_eq_zero_of_ne_smul (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin j →₀ ℕ} (hK : ¬∃ I, K = p • I) : coeff K (H ^ p) = 0 := by
  rw [coeff_pow_char_eq_coeff_truncBox_pow, mvPolynomial_coeff_pow_char_eq_zero_of_ne_smul _ hK]

variable [IsAlgClosed P]

theorem exists_pow_char_eq_of_formalPartialDeriv_eq_zero {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) (hpd : ∀ m, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m G = 0) :
    ∃ G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G₁ ∧ G₁ ^ p = G := by
  classical
  let root : P → P := fun x => Classical.choose (IsAlgClosed.exists_pow_nat_eq x hp.out.pos)
  have hroot : ∀ x, root x ^ p = x := fun x =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp.out.pos)
  let G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => root (coeff (p • I) G)
  have hc : ∀ I, coeff I G₁ = root (coeff (p • I) G) := fun _ => rfl
  refine ⟨G₁, ⟨max 1 (Desingularization.NonarchimedeanAnalysis.supNorm G), fun I => ?_⟩, ?_⟩
  · rw [hc]
    by_cases h1 : ‖root (coeff (p • I) G)‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      refine le_trans ?_ (le_max_right _ _)
      calc ‖root (coeff (p • I) G)‖ ≤ ‖root (coeff (p • I) G)‖ ^ p :=
            le_self_pow₀ h1.le hp.out.ne_zero
        _ = ‖coeff (p • I) G‖ := by rw [← norm_pow, hroot]
        _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG _
  · ext K
    by_cases h : ∃ I, K = p • I
    · obtain ⟨I, rfl⟩ := h
      rw [coeff_smul_pow_char, hc, hroot]
    · rw [coeff_pow_char_eq_zero_of_ne_smul _ h]
      symm
      have hm : ∃ m, ¬ p ∣ K m := by
        by_contra hc'
        push Not at hc'
        refine h ⟨K.mapRange (· / p) (Nat.zero_div p), Finsupp.ext fun m => ?_⟩
        rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Nat.mul_div_cancel' (hc' m)]
      obtain ⟨m, hm⟩ := hm
      have hK0 : K m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
      have hle : Finsupp.single m 1 ≤ K := by
        rw [Finsupp.single_le_iff]
        omega
      have := congrArg (coeff (K - Finsupp.single m 1)) (hpd m)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_zero, tsub_add_cancel_of_le hle] at this
      have hcast : ((((K - Finsupp.single m 1 : Fin j →₀ ℕ)) m + 1 : ℕ) : P) ≠ 0 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel (by omega)]
        rw [Ne, CharP.cast_eq_zero_iff P p]
        exact hm
      exact (mul_eq_zero.1 this).resolve_left hcast

end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end PowCharCoefficients

section FrobeniusRootSubstitution

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] [IsAlgClosed P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

theorem exists_eq_subst_of_pow_char_eq_subst (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) {F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G)
    (h : F ^ p = subst w G) : ∃ G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G₁ ∧ F = subst w G₁ := by
  have := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.charP_polydiscSeries (j := j) (P := P) p
  have hv : Matrix.vecMul (fun a => subst w (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv a G)) (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (w a)) = 0 := by
    funext l
    have h1 : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (F ^ p) = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [h, hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hB.isAdmissibleSubst le_rfl zero_lt_one hG l] at h1
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, hB.subst_eq_comp]
    exact h1
  have hdet : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (w a)).det ≠ 0 := by
    intro h0
    apply hjac.1
    have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w = 0 := h0
    rw [this, map_zero]
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  have hpd : ∀ a, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv a G = 0 := fun a =>
    hB.eq_of_subst_eq (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hG a) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero (by rw [hB.subst_zero]; exact congrFun hz a)
  obtain ⟨G₁, hG₁, hpow⟩ := exists_pow_char_eq_of_formalPartialDeriv_eq_zero (p := p) hG hpd
  refine ⟨G₁, hG₁, frobenius_inj (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p ?_⟩
  rw [frobenius_def, frobenius_def, h, ← hpow, hB.subst_pow hG₁]

theorem exists_eq_subst_of_pow_char_pow_eq_subst (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) (N : ℕ) {F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G)
    (h : F ^ p ^ N = subst w G) : ∃ G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G₁ ∧ F = subst w G₁ := by
  induction N generalizing F G with
  | zero => exact ⟨G, hG, by simpa using h⟩
  | succ N ih =>
    rw [pow_succ, pow_mul] at h
    obtain ⟨G', hG', h'⟩ := hB.exists_eq_subst_of_pow_char_eq_subst hjac hG h
    exact ih hF hG' h'

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end FrobeniusRootSubstitution

end FrobeniusRootSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

theorem quotientSurjectiveFiniteFibers_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] : QuotientSurjectiveFiniteFibers k p := by
  intro j P _ _ _ w hP hq
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have := hP.ac
  obtain ⟨d, bas, hB⟩ := exists_isOrthonormalBasis_of_isQuotientPolydisc hq
  have hrad : IsRadicial p w := hq.2.2.2
  exact ⟨fun g hg => hB.supNorm_subst hg, fun z hz =>
    ⟨hB.exists_evalTsum_eq_of_isRadicial hp.out.pos hrad hz, hB.finite_setOf_evalTsum_eq hz⟩⟩

theorem descendsOfConstantOnFibers_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] : DescendsOfConstantOnFibers k p := by
  intro j P _ _ _ w f hP hq hf hconst
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨d, bas, hB⟩ := exists_isOrthonormalBasis_of_isQuotientPolydisc hq
  obtain ⟨N, g, hg, hfg⟩ := hB.exists_pow_eq_subst_of_constant_on_fibers hP hq.2.2.2 hf hconst
  obtain ⟨G₁, hG₁, hf1⟩ := hB.exists_eq_subst_of_pow_char_pow_eq_subst hq.2.1 N hf hg hfg
  exact ⟨G₁, hG₁, by rw [hf1, hB.supNorm_subst hG₁], hf1⟩

end Desingularization.LogResolution.ArtinSchreierFlows
