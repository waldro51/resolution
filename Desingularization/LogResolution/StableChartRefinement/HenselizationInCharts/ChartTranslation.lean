module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PowerSeriesFlow
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.AdditiveLawExpansion
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.CenterSubalgebra
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis

@[expose] public section

section RegularLogChart

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TaylorTranslationChart
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure RegularLogChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) K B ∧ (R : Set Ω) = centerLocalization (normValuation Ω) B
  x_mem : ∀ i, x i ∈ R ∧ x i ≠ 0 ∧ ‖x i‖ < 1
  y_mem : ∀ j, y j ∈ R ∧ ‖y j‖ < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, ‖f‖ < 1 → MemIdealSpan R (Sum.elim x y) f
  res_pb : ∀ f ∈ R, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    ‖f - ∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1
  res_pind : ∀ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) →
    ‖∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1 → ∀ I, ‖g I‖ < 1
  pb : ∀ f ∈ K, ∃! a : (Fin r ⊕ Fin c ⊕ Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
    f = ∑ I, (∏ j, (Sum.elim x (Sum.elim y W) j) ^ (I j : ℕ)) * a I ^ ringExpChar Ω

variable {K : IntermediateField k Ω}
abbrev RegularLogChart.CoordIndex (σ : RegularLogChart K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def RegularLogChart.coords (σ : RegularLogChart K) : σ.CoordIndex → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def RegularLogChart.monomialCoordsOrOne (σ : RegularLogChart K) : σ.CoordIndex → Ω := Sum.elim σ.x fun _ => 1

structure TaylorTranslation (K : IntermediateField k Ω) where
  σ : RegularLogChart K
  l : σ.CoordIndex
  τ : K →ₐ[k] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  taylor_coord : ∀ i (f n : K), (f : Ω) = σ.coords i → (n : Ω) = σ.monomialCoordsOrOne i →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

end Desingularization.LogResolution.FormalFlows.TaylorTranslationChart

namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
def ExistsTranslationOfChartTranslation : Prop := ∀ (K : IntermediateField k Ω) (Ax : TaylorTranslationChart.TaylorTranslation K),
  ∃ A : PowerSeriesFlow K, (A.cap : ℝ) = Ax.cap ∧ A.τ = Ax.τ ∧ A.Sg = Ax.σ.R
end Desingularization.LogResolution.FormalFlows

end RegularLogChart

section GroupLawCondition

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace FormalGroupLawCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

section
variable {R : Type*} [CommRing R]

noncomputable def lawPolynomialOption (c : R) : MvPolynomial (Option Unit) R :=
  MvPolynomial.X none + MvPolynomial.X (some ()) + MvPolynomial.C c * MvPolynomial.X none * MvPolynomial.X (some ())

noncomputable def lawPolynomialFinTwo (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

def finTwoToOptionUnit : Fin 2 → Option Unit := fun i => if i = 0 then none else some ()

theorem finTwoToOptionUnit_injective : Function.Injective finTwoToOptionUnit := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [finTwoToOptionUnit]

theorem rename_lawPolynomialFinTwo (c : R) : MvPolynomial.rename finTwoToOptionUnit (lawPolynomialFinTwo c) = lawPolynomialOption c := by
  simp [lawPolynomialFinTwo, lawPolynomialOption, finTwoToOptionUnit]

theorem groupLawCoeff_eq_coeff_pow {F : Type*} [Field F] (c : F) (e e₁ e₂ : ℕ) : groupLawCoeff c e e₁ e₂ =
    AddMonoidAlgebra.coeff (lawPolynomialOption c ^ e) ((Finsupp.single () e₂).optionElim e₁) := by
  have hy : (Finsupp.single () e₂).optionElim e₁ = (Finsupp.single (0 : Fin 2) e₁ + Finsupp.single (1 : Fin 2) e₂).mapDomain finTwoToOptionUnit := by
    ext i
    rcases i with _ | ⟨⟩
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
  rw [hy, ← rename_lawPolynomialFinTwo, ← map_pow, MvPolynomial.coeff_rename_mapDomain finTwoToOptionUnit finTwoToOptionUnit_injective]
  rfl

noncomputable def lawPowerSeries (c : R) : MvPowerSeries (Option Unit) R := (lawPolynomialOption c : MvPowerSeries (Option Unit) R)

theorem constantCoeff_lawPowerSeries (c : R) : MvPowerSeries.constantCoeff (lawPowerSeries c) = 0 := by
  simp [lawPowerSeries, lawPolynomialOption]

theorem hasSubst_lawPowerSeries (c : R) : PowerSeries.HasSubst (lawPowerSeries c) := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_lawPowerSeries c)

theorem coeff_lawPowerSeries_pow (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = AddMonoidAlgebra.coeff (lawPolynomialOption c ^ d) y := by
  rw [lawPowerSeries, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

theorem coeff_lawPowerSeries_pow_eq_zero_of_degree_lt (c : R) {d : ℕ} {y : Option Unit →₀ ℕ} (h : y.degree < d) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_lawPowerSeries c)))

theorem degree_optionElim_single (e₁ e₂ : ℕ) : ((Finsupp.single () e₂).optionElim e₁).degree = e₁ + e₂ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

end

theorem map_coeff_lawPolynomialOption_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    φ (AddMonoidAlgebra.coeff (lawPolynomialOption c ^ d) y) = AddMonoidAlgebra.coeff (lawPolynomialOption (φ c) ^ d) y := by
  rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp [lawPolynomialOption]

def coeffSubring (U : Subalgebra k Ω) : Subring (PowerSeries K) where
  carrier := {p | ∀ e, ((PowerSeries.coeff e p : K) : Ω) ∈ U}
  mul_mem' {a b} ha hb e := by
    change K.val (PowerSeries.coeff e (a * b)) ∈ U
    rw [PowerSeries.coeff_mul, map_sum]
    exact sum_mem fun x _ => by rw [map_mul]; exact mul_mem (ha _) (hb _)
  one_mem' e := by
    simp only [Set.mem_ofPred_eq, PowerSeries.coeff_one]
    split_ifs
    · simp [one_mem]
    · simp [zero_mem]
  add_mem' {a b} ha hb e := by
    simp only [Set.mem_ofPred_eq, map_add, IntermediateField.coe_add] at *; exact add_mem (ha e) (hb e)
  zero_mem' e := by simp [zero_mem]
  neg_mem' {a} ha e := by
    simp only [Set.mem_ofPred_eq, map_neg, IntermediateField.coe_neg] at *; exact neg_mem (ha e)

def SatisfiesLawAt (τ : K →ₐ[k] PowerSeries K) (c : K) (x : K) : Prop :=
  ∀ e₁ e₂, expansionCoeff τ e₂ (PowerSeries.coeff e₁ (τ x)) =
    ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff τ e x * groupLawCoeff (c : Ω) e e₁ e₂

theorem expansionCoeff_of_eq_C (τ : K →ₐ[k] PowerSeries K) {z : K} (hz : τ z = PowerSeries.C z) (e : ℕ) :
    expansionCoeff τ e z = if e = 0 then (z : Ω) else 0 := by
  simp only [expansionCoeff, hz, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem satisfiesLawAt_of_eq_C (τ : K →ₐ[k] PowerSeries K) (c : K) {z : K} (hz : τ z = PowerSeries.C z) : SatisfiesLawAt τ c z := by
  intro n e2
  rw [Finset.sum_eq_single 0]
  · rw [expansionCoeff_of_eq_C τ hz, if_pos rfl, hz, PowerSeries.coeff_C]
    simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn; rw [if_pos rfl, expansionCoeff_of_eq_C τ hz]
      by_cases he : e2 = 0
      · subst he; simp
      · rw [if_neg he, if_neg]; · simp
        intro h; apply he
        have := congrArg (fun x => x 1) h; simpa using this.symm
    · rw [if_neg hn]
      have : expansionCoeff τ e2 0 = 0 := by simp [expansionCoeff]
      rw [this, if_neg]; · simp
      intro h; apply hn
      have := congrArg (fun x => x 0) h; simpa using this.symm
  · intro e _ he; rw [expansionCoeff_of_eq_C τ hz, if_neg he, zero_mul]
  · intro h; simp at h

theorem satisfiesLawAt_of_satisfiesLawAt_pBasis (τ : K →ₐ[k] PowerSeries K) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    (p : ℕ) [Fact p.Prime] [CharP K p] (tt : Fin D → K)
    (hpb : ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * a I ^ p)
    (c : K) (htt : ∀ i, SatisfiesLawAt τ c (tt i)) (f : K) : SatisfiesLawAt τ c f := by
  set T := τ with hT
  let Lh : K →+* PowerSeries (PowerSeries K) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : K →+* PowerSeries (PowerSeries K) :=
    (MvPowerSeries.optionEquivLeft Unit K).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      expansionCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2; simp [Lh, PowerSeries.coeff_map, expansionCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), expansionCoeff T e x * groupLawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit K (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : K) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum K.val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, groupLawCoeff_eq_coeff_pow]
      congr 1
      exact map_coeff_lawPolynomialOption_pow K.val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hLR : ∀ x, SatisfiesLawAt T c x → Lh x = Rh x := by
    intro x hx
    ext n e2
    change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω)
    rw [hL, hR]; exact hx n e2
  have hEq : Lh = Rh := by
    let E := MvPowerSeries.optionEquivLeft Unit K
    have hc : ∀ F : PowerSeries (PowerSeries K), MvPowerSeries.constantCoeff (E.symm F) =
        PowerSeries.coeff 0 (PowerSeries.coeff 0 F) := fun F => by
      have h := MvPowerSeries.coeff_coeff_optionEquivLeft (E.symm F) 0 0
      rw [show MvPowerSeries.optionEquivLeft Unit K (E.symm F) = F from E.apply_symm_apply F] at h
      have h0 : (0 : Unit →₀ ℕ).optionElim 0 = 0 := by ext i; rcases i with _ | i <;> simp
      rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.coeff 0 F)]; rfl
    have h := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.AdditiveFormalGroupLaw.ringHom_ext_of_pBasis p tt hpb (E.symm.toRingEquiv.toRingHom.comp Lh)
      (E.symm.toRingEquiv.toRingHom.comp Rh) (fun x => by
        change MvPowerSeries.constantCoeff (E.symm (Lh x)) = MvPowerSeries.constantCoeff (E.symm (Rh x))
        rw [hc, hc]
        apply Subtype.ext
        rw [hL x 0 0, hR x 0 0]
        simp [groupLawCoeff, expansionCoeff, hτ0]) (fun i => by
        change E.symm (Lh (tt i)) = E.symm (Rh (tt i))
        rw [hLR _ (htt i)])
    refine RingHom.ext fun x => E.symm.injective ?_
    exact RingHom.congr_fun h x
  intro e₁ e₂
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : K) : Ω)) (RingHom.congr_fun hEq f)
  beta_reduce at key
  rw [hL, hR] at key
  exact key

theorem single_add_single_eq_iff_fin_two (n e2 a b : ℕ) :
    (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 e2 = Finsupp.single 0 a + Finsupp.single 1 b) ↔ n = a ∧ e2 = b := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem groupLawCoeff_zero (c : Ω) (n e2 : ℕ) : groupLawCoeff c 0 n e2 = if n = 0 ∧ e2 = 0 then 1 else 0 := by
  simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
  have : (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 + Finsupp.single 1 0 := by simp
  rw [this]
  by_cases h : n = 0 ∧ e2 = 0
  · rw [if_pos ((single_add_single_eq_iff_fin_two _ _ _ _).2 ⟨h.1.symm, h.2.symm⟩), if_pos h]
  · rw [if_neg (fun h' => h (by have := (single_add_single_eq_iff_fin_two _ _ _ _).1 h'; omega)), if_neg h]

theorem groupLawCoeff_one (c : Ω) (n e2 : ℕ) : groupLawCoeff c 1 n e2 =
    (if n = 1 ∧ e2 = 0 then 1 else 0) + (if n = 0 ∧ e2 = 1 then 1 else 0) + c * (if n = 1 ∧ e2 = 1 then 1 else 0) := by
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Ω) = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0) 1 := by
    simp [MvPolynomial.X]
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) = MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X]
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  simp only [groupLawCoeff, pow_one, mul_assoc, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  rw [hX01, hX0, hX1]
  simp only [MvPolynomial.coeff_monomial, single_add_single_eq_iff_fin_two]
  congr 1
  · congr 1
    · by_cases h : n = 1 ∧ e2 = 0
      · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]
    · by_cases h : n = 0 ∧ e2 = 1
      · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]
  · by_cases h : n = 1 ∧ e2 = 1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]

theorem coeff_C_add_C_mul_X (f ν : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C f + PowerSeries.C ν * PowerSeries.X) =
      if n = 0 then f else if n = 1 then ν else 0 := by
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

theorem satisfiesLawAt_of_eq_C_add_C_mul_X (τ : K →ₐ[k] PowerSeries K) (c f ν : K)
    (hf : τ f = PowerSeries.C f + PowerSeries.C ν * PowerSeries.X)
    (hν : τ ν = PowerSeries.C ν + PowerSeries.C (c * ν) * PowerSeries.X) : SatisfiesLawAt τ c f := by
  have cf : ∀ e, expansionCoeff τ e f = if e = 0 then (f : Ω) else if e = 1 then (ν : Ω) else 0 := by
    intro e; simp only [expansionCoeff, hf, coeff_C_add_C_mul_X]; split_ifs <;> rfl
  have cν : ∀ e, expansionCoeff τ e ν = if e = 0 then (ν : Ω) else if e = 1 then (c : Ω) * ν else 0 := by
    intro e; simp only [expansionCoeff, hν, coeff_C_add_C_mul_X]; split_ifs <;> simp
  intro n e2
  rw [Finset.sum_eq_add 0 1 zero_ne_one]
  · rw [cf, cf, if_pos rfl, if_neg one_ne_zero, if_pos rfl, groupLawCoeff_zero, groupLawCoeff_one, hf, coeff_C_add_C_mul_X]
    rcases n with _ | _ | n
    · rw [if_pos rfl, cf]
      rcases e2 with _ | _ | e2 <;> simp
    · have h1 : (if (0:ℕ) + 1 = 0 then f else if 0 + 1 = 1 then ν else 0) = ν := by simp
      rw [h1, cν]
      rcases e2 with _ | _ | e2 <;> simp [mul_comm]
    · rw [if_neg (by omega), if_neg (by omega)]
      simp [expansionCoeff]
  · intro e _ he
    rw [cf, if_neg he.1, if_neg he.2, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h
    have : n = 0 ∧ e2 = 0 := by rw [Finset.mem_range] at h; omega
    rw [this.1, this.2, groupLawCoeff_one]; simp

end FormalGroupLawCoefficients
end Desingularization.LogResolution.FormalFlows

end GroupLawCondition

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace FormalGroupLawCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

theorem expansionCoeff_mem_of_mem (p : ℕ) [hp : Fact p.Prime] [CharP K p] (U : Subalgebra k Ω) (τ : K →ₐ[k] PowerSeries K)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (tt : Fin D → K) (hτt : ∀ i, τ (tt i) ∈ coeffSubring U)
    (hsp : ∀ f : K, (f : Ω) ∈ U → ∃ c : (Fin D → Fin p) → K, (∀ I, ((c I : K) : Ω) ∈ U) ∧
      f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * c I ^ p) (f : K) (hf : (f : Ω) ∈ U) (e : ℕ) : expansionCoeff τ e f ∈ U := by
  haveI : CharP (PowerSeries K) p := charP_of_injective_ringHom (PowerSeries.C_injective (R := K)) p
  have key : ∀ n : ℕ, ∀ f : K, (f : Ω) ∈ U → ∃ P ∈ coeffSubring (K := K) U, PowerSeries.X ^ (n + 1) ∣ τ f - P := by
    intro n
    induction n with
    | zero =>
      intro f hf
      refine ⟨PowerSeries.C f, fun e => ?_, ?_⟩
      · rw [PowerSeries.coeff_C]; split_ifs
        · exact hf
        · exact zero_mem _
      · rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, hτ0, PowerSeries.constantCoeff_C, sub_self]
    | succ n ih =>
      intro f hf
      obtain ⟨c, hc, rfl⟩ := hsp f hf
      choose P hP hd using fun I => ih (c I) (hc I)
      refine ⟨∑ I, (∏ i, τ (tt i) ^ (I i : ℕ)) * P I ^ p,
        sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (hτt i) _) (pow_mem (hP I) _), ?_⟩
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun I _ => ?_
      rw [map_mul, map_prod, map_pow]
      simp only [map_pow]
      rw [← mul_sub, ← sub_pow_char]
      refine Dvd.dvd.mul_left ?_ _
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd (hd I) p)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by nlinarith [hp.out.two_le])
  obtain ⟨P, hP, hd⟩ := key e f hf
  have h0 := PowerSeries.X_pow_dvd_iff.1 hd e (Nat.lt_succ_self e)
  rw [map_sub, sub_eq_zero] at h0
  unfold expansionCoeff
  rw [h0]; exact hP e

variable (σ : TaylorTranslationChart.RegularLogChart K)
theorem mem_field_of_mem_ring {x : Ω} (hx : x ∈ σ.R) : x ∈ K := by
  obtain ⟨κ, B, hB, hS⟩ := σ.aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩
theorem coords_mem_ring (i : σ.CoordIndex) : σ.coords i ∈ σ.R := by
  rcases i with a | b | c
  exacts [(σ.x_mem a).1, (σ.y_mem b).1, σ.W_mem c]
theorem monomialCoordsOrOne_mem_ring (i : σ.CoordIndex) : σ.monomialCoordsOrOne i ∈ σ.R := by
  rcases i with a | b
  exacts [(σ.x_mem a).1, one_mem _]
theorem normValuation_lt_one_iff {z : Ω} : normValuation Ω z < 1 ↔ ‖z‖ < 1 := by
  rw [show normValuation Ω z = ‖z‖₊ from rfl, ← NNReal.coe_lt_coe]; simp

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents in
theorem hasPBasisComponentsIn_coords [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (e : Fin D ≃ σ.CoordIndex) {f : Ω} (hf : f ∈ σ.R) :
    HasPBasisComponentsIn (ringExpChar Ω) (σ.coords ∘ e) σ.R f := by
  obtain ⟨κ, B, hB, hS⟩ := σ.aff
  have hR : σ.R = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective (hS.trans (coe_centerSubalgebra (w := normValuation Ω) B).symm)
  have hT : ∀ i, (σ.coords ∘ e) i ∈ σ.R := fun i => coords_mem_ring σ _
  have h := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness.mem_closure_pow_union_range_of_isAffineModel hk hB (x := σ.x) (y := σ.y) (W := σ.W)
    (fun i => ⟨hR ▸ (σ.x_mem i).1, normValuation_lt_one_iff.2 (σ.x_mem i).2.2⟩) (fun j => ⟨hR ▸ (σ.y_mem j).1, normValuation_lt_one_iff.2 (σ.y_mem j).2⟩)
    (fun l => hR ▸ σ.W_mem l) (fun f hf h1 => hR ▸ σ.max_eq f (hR ▸ hf) (normValuation_lt_one_iff.1 h1))
    (fun f hf => by
      obtain ⟨g, hg, h⟩ := σ.res_pb f (hR ▸ hf)
      exact ⟨g, fun I => hR ▸ hg I, normValuation_lt_one_iff.2 h⟩) f (hR ▸ hf)
  rw [← hR] at h
  clear hf
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · simpa using hasPBasisComponentsIn_mul_pow _ _ (Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.hasPBasisComponentsIn_one (p := ringExpChar Ω) hT) ha
    · have := Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.hasPBasisComponentsIn_self (p := ringExpChar Ω) hT (e.symm i)
      simpa [TaylorTranslationChart.RegularLogChart.coords] using this
  | zero => exact hasPBasisComponentsIn_zero _ _
  | one => exact Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.hasPBasisComponentsIn_one hT
  | add x y _ _ hx hy => exact hasPBasisComponentsIn_add _ _ hx hy
  | neg x _ hx =>
    have := hasPBasisComponentsIn_mul_pow _ _ hx (neg_mem (one_mem σ.R))
    rwa [neg_one_pow_char, mul_neg_one] at this
  | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul _ _ hT hx hy

end FormalGroupLawCoefficients

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.FormalGroupLawCoefficients in
theorem existsTranslationOfChartTranslation_of_charP {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsTranslationOfChartTranslation k Ω := by
  have hq : p = ringExpChar Ω := by
    haveI : ExpChar Ω p := ExpChar.prime Fact.out
    exact (ringExpChar.eq Ω p).symm
  subst hq
  intro K Ax
  haveI : CharP K (ringExpChar Ω) := (RingHom.charP_iff_charP K.val.toRingHom _).2 inferInstance
  let idx : Fin (Fintype.card Ax.σ.CoordIndex) ≃ Ax.σ.CoordIndex := (Fintype.equivFin _).symm
  let tI : Ax.σ.CoordIndex → K := fun i => ⟨Ax.σ.coords i, mem_field_of_mem_ring Ax.σ (coords_mem_ring Ax.σ i)⟩
  let ttK : Fin (Fintype.card Ax.σ.CoordIndex) → K := tI ∘ idx
  let νK : Ax.σ.CoordIndex → K := fun i => ⟨Ax.σ.monomialCoordsOrOne i, mem_field_of_mem_ring Ax.σ (monomialCoordsOrOne_mem_ring Ax.σ i)⟩
  have hcoord : ∀ i, Ax.τ (ttK i) = PowerSeries.C (ttK i) +
      (if idx i = Ax.l then PowerSeries.C (νK (idx i)) * PowerSeries.X else 0) :=
    fun i => Ax.taylor_coord (idx i) (ttK i) (νK (idx i)) rfl rfl
  let c : K := Sum.elim (fun _ => (1 : K)) (fun _ => (0 : K)) Ax.l
  have hc1 : ‖(c : Ω)‖ ≤ 1 := by
    rcases hl : Ax.l with a | b <;> simp [c, hl]
  have hcfix : Ax.τ c = PowerSeries.C c := by
    rcases hl : Ax.l with a | b <;> simp [c, hl]
  have hνl : Ax.τ (νK Ax.l) = PowerSeries.C (νK Ax.l) + PowerSeries.C (c * νK Ax.l) * PowerSeries.X := by
    rcases hl : Ax.l with a | b
    · have := Ax.taylor_coord (Sum.inl a) (νK (Sum.inl a)) (νK (Sum.inl a)) rfl rfl
      rw [hl, if_pos rfl] at this
      rw [this]; simp [c, hl]
    · have h1 : νK (Sum.inr b) = 1 := Subtype.ext rfl
      rw [h1]; simp [c, hl]
  have hτt : ∀ i, Ax.τ (ttK i) ∈ coeffSubring Ax.σ.R := by
    intro i
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h]
      intro e; rw [coeff_C_add_C_mul_X]
      split_ifs
      · exact coords_mem_ring Ax.σ _
      · exact monomialCoordsOrOne_mem_ring Ax.σ _
      · exact zero_mem _
    · rw [hcoord, if_neg h, add_zero]
      intro e; rw [PowerSeries.coeff_C]
      split_ifs
      · exact coords_mem_ring Ax.σ _
      · exact zero_mem _
  have hpoly : ∀ i, ∃ d, ∀ e, d < e → expansionCoeff Ax.τ e (ttK i) = 0 := by
    intro i
    refine ⟨1, fun e he => ?_⟩
    simp only [expansionCoeff]
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h, coeff_C_add_C_mul_X, if_neg (by omega), if_neg (by omega)]; rfl
    · rw [hcoord, if_neg h, add_zero, PowerSeries.coeff_C, if_neg (by omega)]; rfl
  have hlaw : ∀ i, SatisfiesLawAt Ax.τ c (ttK i) := by
    intro i
    by_cases h : idx i = Ax.l
    · refine satisfiesLawAt_of_eq_C_add_C_mul_X Ax.τ c (ttK i) (νK (idx i)) (by rw [hcoord, if_pos h]) ?_
      rw [h]; exact hνl
    · exact satisfiesLawAt_of_eq_C Ax.τ c (by rw [hcoord, if_neg h, add_zero])
  have hpI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar Ω) tI := by
    intro f
    obtain ⟨a, ⟨ha, hf⟩, hu⟩ := Ax.σ.pb f f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, fun b hb => ?_⟩
    · apply Subtype.ext
      simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
      push_cast
      exact hf
    · have := hu (fun I => (b I : Ω)) ⟨fun I => (b I).2, by
        have h := congrArg Subtype.val hb
        simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial] at h
        push_cast at h
        exact h⟩
      funext I
      exact Subtype.ext (congrFun this I)
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar Ω) ttK := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv idx hpI
  have hsp : ∀ f : K, (f : Ω) ∈ Ax.σ.R → ∃ c : (Fin (Fintype.card Ax.σ.CoordIndex) → Fin (ringExpChar Ω)) → K,
      (∀ I, ((c I : K) : Ω) ∈ Ax.σ.R) ∧ f = ∑ I, (∏ i, ttK i ^ (I i : ℕ)) * c I ^ ringExpChar Ω := by
    intro f hf
    obtain ⟨a, ha, e⟩ := hasPBasisComponentsIn_coords Ax.σ hk idx hf
    refine ⟨fun I => ⟨a I, mem_field_of_mem_ring Ax.σ (ha I)⟩, ha, Subtype.ext ?_⟩
    push_cast
    exact e
  let capN : ℝ≥0 := ⟨Ax.cap, Ax.cap_pos.le⟩
  have hc0 : 0 < capN := NNReal.coe_pos.1 Ax.cap_pos
  have hc1' : capN < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact Ax.cap_lt
  exact ⟨{ τ := Ax.τ, τ0 := Ax.id0, cap := capN, cap_pos := hc0, cap_lt := hc1', Sg := Ax.σ.R
           Sg_aff := Ax.σ.aff, Sg_co := fun f e hf => expansionCoeff_mem_of_mem _ _ Ax.τ Ax.id0 ttK hτt hsp f hf e
           D := _, tt := ttK, tt_mem := fun i => coords_mem_ring Ax.σ _, pb := hpb, span := hsp, poly := hpoly
           lawc := c, law_le := hc1, map_lawConst_eq_C := hcfix
           law := fun f => satisfiesLawAt_of_satisfiesLawAt_pBasis Ax.τ Ax.id0 _ ttK hpb c hlaw f }, rfl, rfl, rfl⟩

end Desingularization.LogResolution.FormalFlows
