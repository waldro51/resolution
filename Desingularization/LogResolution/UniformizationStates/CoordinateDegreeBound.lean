module

public import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound
public import Desingularization.CompleteValuedFields.IntegralBasisRepr
public import Desingularization.LogResolution.UniformizationStates.PolynomialLattice
public import Desingularization.CompleteValuedFields.GradedGenerators
public import Desingularization.CompleteValuedFields.DenominatorTotalDegree
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Desingularization.CompleteValuedFields.InvertFirstVar

@[expose] public section

section PolynomialLatticeFinitelyGenerated

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem polynomialLatticeFG {p : ℕ} [Fact p.Prime] : PolynomialLatticeFG.{u} p := by
  unfold PolynomialLatticeFG
  intro κ _ _ j u hspan _ e N M d F _ _ _ A hinj
  obtain ⟨J, _, b, hb⟩ := Desingularization.NonarchimedeanAnalysis.Dehomogenization.exists_family_eq_sum_mul_pow_pow (ι := Fin j → Fin p) (fun I => evalMonomial u I) hspan e d
  have : CharP F p := charP_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin e) κ) F).comp C)
    ((IsFractionRing.injective (MvPolynomial (Fin e) κ) F).comp (C_injective (Fin e) κ)) p
  obtain ⟨Δ, C, hΔ, hbd⟩ := Desingularization.NonarchimedeanAnalysis.Dehomogenization.exists_denominator_totalDegree_le b d hb A hinj
  let Λ : ℕ → (Fin N → F) → Prop := fun m y => ∃ z : Fin M → MvPolynomial (Fin e) κ,
    (∀ b', ∑ a, A a b' * y a ^ p ^ d = algebraMap _ F (z b')) ∧ ∀ b', (z b').totalDegree ≤ p ^ d * m
  obtain ⟨t, lam, lev, h1, h2, h3⟩ := Desingularization.NonarchimedeanAnalysis.Dehomogenization.exists_graded_generators_of_totalDegree_le Λ Δ hΔ C
    (fun m y ⟨z, hz, hzd⟩ => hbd m y z hz hzd)
  choose π hπ hπd using h1
  exact ⟨Δ, C, t, lam, lev, π, hΔ, fun i b' => ⟨hπ i b', hπd i b'⟩, h2,
    fun m y z hz hzd => h3 m y ⟨z, hz, hzd⟩⟩

end Desingularization.LogResolution.AlgClosedValuedFields

end PolynomialLatticeFinitelyGenerated

section IntegralCommonDenominator

open Module

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.CommonDenominators

theorem exists_common_denominator_repr_of_isIntegral {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {j : ℕ} (u : Fin j → κ)
    (hsp : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, evalMonomial u I * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → κ, ∑ I, evalMonomial u I * c I ^ p = 0 → c = 0)
    {e : ℕ} {F L : Type u} [Field F] [Field L] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] [Algebra F L] [Algebra (MvPolynomial (Fin e) κ) L]
    [IsScalarTower (MvPolynomial (Fin e) κ) F L] {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ Δ : MvPolynomial (Fin e) κ, Δ ≠ 0 ∧ ∀ x : L, IsIntegral (MvPolynomial (Fin e) κ) x →
      ∃ c : Fin f → MvPolynomial (Fin e) κ, ∀ a,
        algebraMap _ F Δ * b.repr x a = algebraMap _ F (c a) := by
  classical
  have : CharP F p := charP_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin e) κ) F).comp MvPolynomial.C)
    ((IsFractionRing.injective (MvPolynomial (Fin e) κ) F).comp (MvPolynomial.C_injective (Fin e) κ)) p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : FiniteDimensional F L := Module.Finite.of_basis b
  set Ls := separableClosure F L
  have : CharP Ls p := charP_of_injective_algebraMap (algebraMap F Ls).injective p
  have : FiniteDimensional Ls L := inferInstance
  have hq := IsPurelyInseparable.exponent_def' Ls p (L := L)
  set d := IsPurelyInseparable.exponent Ls L
  set R := MvPolynomial (Fin e) κ
  have : IsScalarTower R F Ls := inferInstance
  obtain ⟨β, D, hD0, hD⟩ := Desingularization.NonarchimedeanAnalysis.Homogenization.exists_basis_mul_repr_integral_of_isIntegral (R := R) (K := F) (E := Ls)
  have hbq : ∀ a, ∃ w : Ls, (w : L) = b a ^ p ^ d := fun a => by
    obtain ⟨w, hw⟩ := hq (b a); exact ⟨w, hw⟩
  choose bq hbq using hbq
  have hpow : ∀ yy : Fin f → F, ((∑ a, yy a • b a) ^ p ^ d : L) = ((∑ a, yy a ^ p ^ d • bq a : Ls) : L) := by
    intro yy
    rw [sum_pow_char_pow]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_pow, hbq]
  set A : Fin f → Fin (finrank F Ls) → F := fun a k => algebraMap R F D * β.repr (bq a) k
  have hA : ∀ (yy : Fin f → F) k, ∑ a, A a k * yy a ^ p ^ d =
      algebraMap R F D * β.repr (∑ a, yy a ^ p ^ d • bq a) k := by
    intro yy k
    simp only [A, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hD0' : algebraMap R F D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hD0
  have hanis : ∀ yy : Fin f → F, (∀ k, ∑ a, A a k * yy a ^ p ^ d = 0) → yy = 0 := by
    intro yy h
    have h1 : (∑ a, yy a ^ p ^ d • bq a : Ls) = 0 := by
      apply β.repr.injective
      ext k
      have := h k
      rw [hA, mul_eq_zero] at this
      simpa [hD0'] using this
    have h2 : (∑ a, yy a • b a : L) = 0 := by
      have := hpow yy
      rw [h1] at this
      exact (by simpa using this : _ ∧ _).1
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent yy h2)
  obtain ⟨Δ, C, t, lam, lev, π, hΔ0, -, -, h3⟩ :=
    polynomialLatticeFG (p := p) κ j u hsp hind e f (finrank F Ls) d F A hanis
  refine ⟨Δ, hΔ0, fun x hx => ?_⟩
  set yy := b.repr x
  obtain ⟨xq, hxq⟩ := hq x
  have hxq' : xq = ∑ a, yy a ^ p ^ d • bq a := by
    apply Subtype.ext
    rw [← hpow, b.sum_repr]
    exact hxq
  have hxi : IsIntegral R xq := by
    have h1 : IsIntegral R (x ^ p ^ d) := hx.pow _
    rw [← hxq] at h1
    exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom F Ls L).restrictScalars R)
      (algebraMap Ls L).injective).1 h1
  choose z hz using hD xq hxi
  have hz' : ∀ k, ∑ a, A a k * yy a ^ p ^ d = algebraMap R F (z k) := by
    intro k; rw [hA, ← hxq', hz]
  have hdeg : ∀ k, (z k).totalDegree ≤ p ^ d * ∑ k', (z k').totalDegree := fun k =>
    (Finset.single_le_sum (f := fun k' => (z k').totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos d))
  obtain ⟨g, -, hg⟩ := h3 _ yy z hz' hdeg
  have hΔ0' : algebraMap R F Δ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hΔ0
  refine ⟨fun a => ∑ i, g i * lam i a, fun a => ?_⟩
  rw [hg a, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hΔ0'' : algebraMap (MvPolynomial (Fin e) κ) F Δ ≠ 0 := hΔ0'
  rw [map_mul]
  field_simp

end Desingularization.LogResolution.AlgClosedValuedFields.CommonDenominators

end IntegralCommonDenominator

section CommonDenominatorDegreeBound

open MvPolynomial Module

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.CommonDenominators

section
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {j : ℕ} (u : Fin j → κ)
    (hsp : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, evalMonomial u I * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → κ, ∑ I, evalMonomial u I * c I ^ p = 0 → c = 0)
include hsp hind

theorem exists_common_denominator_repr_of_monic_root {e : ℕ} {F L : Type u} [Field F] [Field L] [Algebra F L]
    (ψ : MvPolynomial (Fin e) κ →+* F) (hfrac : @IsFractionRing _ _ F _ ψ.toAlgebra)
    {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ Δ : MvPolynomial (Fin e) κ, Δ ≠ 0 ∧ ∀ y : L,
      (∃ P : Polynomial (MvPolynomial (Fin e) κ), P.Monic ∧
        Polynomial.eval₂ ((algebraMap F L).comp ψ) y P = 0) →
      ∃ c : Fin f → MvPolynomial (Fin e) κ, ∀ a, ψ Δ * b.repr y a = ψ (c a) := by
  let _ : Algebra (MvPolynomial (Fin e) κ) F := ψ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin e) κ) L := ((algebraMap F L).comp ψ).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin e) κ) F L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Δ, h0, h⟩ := exists_common_denominator_repr_of_isIntegral (e := e) u hsp hind b
  exact ⟨Δ, h0, fun y ⟨P, hP, hy⟩ => h y ⟨P, hP, hy⟩⟩

theorem exists_common_denominator_repr_totalDegree_le {e : ℕ} {F L : Type u} [Field F] [Field L]
    [Algebra (MvPolynomial (Fin (e + 1)) κ) F] [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F]
    [Algebra F L] [Algebra (MvPolynomial (Fin (e + 1)) κ) L]
    [IsScalarTower (MvPolynomial (Fin (e + 1)) κ) F L] {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ (Δ : MvPolynomial (Fin (e + 1)) κ) (C : ℕ), Δ ≠ 0 ∧ ∀ (m : ℕ) (x : L)
      (g : Polynomial (MvPolynomial (Fin (e + 1)) κ)), g.Monic → Polynomial.aeval x g = 0 →
      (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) →
      ∃ c : Fin f → MvPolynomial (Fin (e + 1)) κ, (∀ a, (c a).totalDegree ≤ m + C) ∧
        ∀ a, algebraMap _ F Δ * b.repr x a = algebraMap _ F (c a) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (e + 1)) κ) F
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_common_denominator_repr_of_isIntegral (e := e + 1) u hsp hind b
  obtain ⟨D1, hD10, hD1⟩ := exists_common_denominator_repr_of_monic_root u hsp hind (Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F) (Desingularization.NonarchimedeanAnalysis.Homogenization.isFractionRing_invertFirstVarHom hinj) b
  set Dg := Δ.totalDegree
  set E := D1.totalDegree
  set δ := Desingularization.NonarchimedeanAnalysis.Homogenization.homogenize E D1
  have hδ0 : δ ≠ 0 := fun h => hD10 (Desingularization.NonarchimedeanAnalysis.Homogenization.eq_zero_of_homogenize_eq_zero E D1 le_rfl h)
  have hk1 := Desingularization.NonarchimedeanAnalysis.Homogenization.algebraMap_homogenize hinj E D1 le_rfl
  have hk2 := Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom_homogenize_mul_firstVar_pow hinj Dg Δ le_rfl
  have hx0 := Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar_ne_zero hinj (κ := κ) (F := F)
  refine ⟨Δ, Dg + E, hΔ0, fun m x g hg hx hdeg => ?_⟩
  obtain ⟨c, hc⟩ := hΔ x ⟨g, hg, hx⟩
  obtain ⟨c', hc'⟩ := hD1 _ (Desingularization.NonarchimedeanAnalysis.Homogenization.exists_monic_eval₂_inv_firstVar_pow_mul_eq_zero hinj m x g hg hx hdeg)
  refine ⟨c, fun a => ?_, hc⟩
  have hrep : b.repr (algebraMap F L (Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ m)⁻¹ * x) a = (Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ m)⁻¹ * b.repr x a := by
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h1 := hc' a
  rw [hrep] at h1
  have h2 : Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F D1 * b.repr x a = Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F (c' a) * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ m := by
    rw [← h1]; field_simp
  have h3 : algebraMap _ F (c a * δ) = Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F (Desingularization.NonarchimedeanAnalysis.Homogenization.homogenize Dg Δ * c' a) * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ (m + (Dg + E)) := by
    rw [map_mul, map_mul, ← hc a, hk1, ← hk2, pow_add, pow_add]
    linear_combination (Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F (Desingularization.NonarchimedeanAnalysis.Homogenization.homogenize Dg Δ) * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ Dg * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ E) * h2
  have h4 := Desingularization.NonarchimedeanAnalysis.Homogenization.totalDegree_le_of_algebraMap_eq_mul_firstVar_pow hinj _ _ _ h3
  by_cases hca : c a = 0
  · simp [hca]
  rw [totalDegree_mul_of_isDomain hca hδ0] at h4
  omega

end

theorem smul_eq_sum_smul_basis_of_repr {R F L : Type u} [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] {f : ℕ} (b : Basis (Fin f) F L) (Δ : R) (x : L)
    (c : Fin f → R) (h : ∀ a, algebraMap R F Δ * b.repr x a = algebraMap R F (c a)) :
    Δ • x = ∑ i, c i • b i := by
  rw [← algebraMap_smul F Δ x]
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, h a, algebraMap_smul]

theorem totalDegree_fin_zero {κ : Type u} [CommRing κ] (P : MvPolynomial (Fin 0) κ) : P.totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [totalDegree]
  refine Finset.sup_le fun d _ => ?_
  rw [Subsingleton.elim d 0, Finsupp.sum_zero_index]

end Desingularization.LogResolution.AlgClosedValuedFields.CommonDenominators

end CommonDenominatorDegreeBound

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields.CommonDenominators Desingularization.NonarchimedeanAnalysis.Homogenization

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem coordinateDegreeBoundOfIntegral {p : ℕ} [Fact p.Prime] : CoordinateDegreeBoundOfIntegral.{u} p := by
  unfold CoordinateDegreeBoundOfIntegral
  intro κ _ _ j u hsp hind e f L _ _ b hinj hli hspan
  let F := FractionRing (MvPolynomial (Fin e) κ)
  let _ : Algebra F L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin e) κ) F L :=
    IsScalarTower.of_algebraMap_eq (fun r => (IsFractionRing.lift_algebraMap hinj r).symm)
  have hliF : LinearIndependent F b :=
    (LinearIndependent.iff_fractionRing (MvPolynomial (Fin e) κ) F).1 hli
  have hsp' : ⊤ ≤ Submodule.span F (Set.range b) := by
    intro x _
    obtain ⟨d, c, hd, hx⟩ := hspan x
    have hd' : algebraMap (MvPolynomial (Fin e) κ) F d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ F)).2 hd
    have hx' : x = ∑ i, ((algebraMap (MvPolynomial (Fin e) κ) F d)⁻¹ *
        algebraMap (MvPolynomial (Fin e) κ) F (c i)) • b i := by
      simp_rw [← smul_smul, ← Finset.smul_sum, algebraMap_smul, ← hx, ← algebraMap_smul F d x,
        smul_smul, inv_mul_cancel₀ hd', one_smul]
    rw [hx']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bb := Module.Basis.mk hliF hsp'
  have hbb : ∀ i, bb i = b i := fun i => Module.Basis.mk_apply hliF hsp' i
  cases e with
  | zero =>
    obtain ⟨Δ, hΔ0, hΔ⟩ := exists_common_denominator_repr_of_isIntegral (e := 0) u hsp hind bb
    refine ⟨Δ, 0, hΔ0, fun m x g hg hx _ => ?_⟩
    obtain ⟨c, hc⟩ := hΔ x ⟨g, hg, hx⟩
    refine ⟨c, fun i => by rw [totalDegree_fin_zero]; omega, ?_⟩
    have := smul_eq_sum_smul_basis_of_repr bb Δ x c hc
    simpa only [hbb] using this
  | succ e =>
    obtain ⟨Δ, C, hΔ0, h⟩ := exists_common_denominator_repr_totalDegree_le (e := e) u hsp hind bb
    refine ⟨Δ, C, hΔ0, fun m x g hg hx hdeg => ?_⟩
    obtain ⟨c, hcd, hc⟩ := h m x g hg hx hdeg
    have := smul_eq_sum_smul_basis_of_repr bb Δ x c hc
    exact ⟨c, hcd, by simpa only [hbb] using this⟩

end Desingularization.LogResolution.AlgClosedValuedFields
