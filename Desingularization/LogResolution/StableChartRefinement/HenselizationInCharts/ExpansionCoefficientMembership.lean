module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedTaylorMap
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section

section GroupLawPowerSeries

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {R : Type*} [CommRing R]

noncomputable def lawPolynomialOption (c : R) : MvPolynomial (Option Unit) R :=
  MvPolynomial.X none + MvPolynomial.X (some ()) + MvPolynomial.C c * MvPolynomial.X none * MvPolynomial.X (some ())

noncomputable def lawPolynomialFinTwo (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

def finTwoToOptionUnit : Fin 2 → Option Unit := fun i => if i = 0 then none else some ()

theorem finTwoToOptionUnit_injective : Function.Injective finTwoToOptionUnit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [finTwoToOptionUnit]

theorem rename_lawPolynomialFinTwo (c : R) : MvPolynomial.rename finTwoToOptionUnit (lawPolynomialFinTwo c) = lawPolynomialOption c := by
  simp [lawPolynomialFinTwo, lawPolynomialOption, finTwoToOptionUnit]

theorem groupLawCoeff_eq {F : Type*} [Field F] (c : F) (e e₁ e₂ : ℕ) : groupLawCoeff c e e₁ e₂ =
    AddMonoidAlgebra.coeff (lawPolynomialOption c ^ e) ((Finsupp.single () e₂).optionElim e₁) := by
  have hy : (Finsupp.single () e₂).optionElim e₁ =
      (Finsupp.single (0 : Fin 2) e₁ + Finsupp.single (1 : Fin 2) e₂).mapDomain finTwoToOptionUnit := by
    ext i
    rcases i with _ | ⟨⟩
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
    · simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, finTwoToOptionUnit]
  rw [hy, ← rename_lawPolynomialFinTwo, ← map_pow, MvPolynomial.coeff_rename_mapDomain finTwoToOptionUnit finTwoToOptionUnit_injective]
  rfl

noncomputable def lawPowerSeries (c : R) : MvPowerSeries (Option Unit) R := (lawPolynomialOption c : MvPowerSeries (Option Unit) R)

theorem constantCoeff_lawPowerSeries (c : R) : MvPowerSeries.constantCoeff (lawPowerSeries c) = 0 := by
  simp [lawPowerSeries, lawPolynomialOption]

theorem hasSubst_lawPowerSeries (c : R) : PowerSeries.HasSubst (lawPowerSeries c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_lawPowerSeries c)

theorem coeff_lawPowerSeries_pow (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = AddMonoidAlgebra.coeff (lawPolynomialOption c ^ d) y := by
  rw [lawPowerSeries, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

theorem coeff_lawPowerSeries_pow_eq_zero (c : R) {d : ℕ} {y : Option Unit →₀ ℕ} (h : y.degree < d) :
    MvPowerSeries.coeff y (lawPowerSeries c ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_lawPowerSeries c)))

theorem degree_optionElim_single (e₁ e₂ : ℕ) : ((Finsupp.single () e₂).optionElim e₁).degree = e₁ + e₂ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]
  simp

end

theorem map_coeff_lawPolynomialOption {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : ℕ) (y : Option Unit →₀ ℕ) :
    φ (AddMonoidAlgebra.coeff (lawPolynomialOption c ^ d) y) = AddMonoidAlgebra.coeff (lawPolynomialOption (φ c) ^ d) y := by
  rw [← MvPolynomial.coeff_map, map_pow]
  congr 2
  simp [lawPolynomialOption]

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem extendedTaylorAlgHom_inclusion (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (f : L) :
    extendedTaylorAlgHom A.τ hr hG A.τ0 (inclusion b f) = PowerSeries.map (inclusion b) (A.τ f) := extendedTaylorRingHom_inclusion A.τ hr hG A.τ0 f

theorem extendedTaylorAlgHom_familyElem (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (i : Fin m) :
    extendedTaylorAlgHom A.τ hr hG A.τ0 (familyElem (L := L) b i) = PowerSeries.C (familyElem b i) := extendedTaylorRingHom_familyElem A.τ hr hG A.τ0 i

theorem expansionCoeff_extendedTaylorAlgHom_inclusion (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (e : ℕ) (f : L) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (inclusion b f) = expansionCoeff A.τ e f := by
  simp [expansionCoeff, extendedTaylorAlgHom_inclusion, PowerSeries.coeff_map]

theorem expansionCoeff_extendedTaylorAlgHom_familyElem (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (e : ℕ) (i : Fin m) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (familyElem (L := L) b i) = if e = 0 then b i else 0 := by
  simp only [expansionCoeff, extendedTaylorAlgHom_familyElem, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem expansionCoeff_coeff_extendedTaylorAlgHom_eq_sum (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (f : adjoinFamily L b) (e₁ e₂ : ℕ) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e₂ (PowerSeries.coeff e₁ (extendedTaylorAlgHom A.τ hr hG A.τ0 f)) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e f * groupLawCoeff ((inclusion b A.lawc : adjoinFamily L b) : Ω) e e₁ e₂ := by
  set T := extendedTaylorAlgHom A.τ hr hG A.τ0 with hT
  set c : adjoinFamily L b := inclusion b A.lawc with hc
  let Lh : adjoinFamily L b →+* PowerSeries (PowerSeries (adjoinFamily L b)) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : adjoinFamily L b →+* PowerSeries (PowerSeries (adjoinFamily L b)) :=
    (MvPowerSeries.optionEquivLeft Unit (adjoinFamily L b)).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : adjoinFamily L b) : Ω) =
      expansionCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2
    simp [Lh, PowerSeries.coeff_map, expansionCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : adjoinFamily L b) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), expansionCoeff T e x * groupLawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit (adjoinFamily L b) (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : adjoinFamily L b) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum (adjoinFamily L b).val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, groupLawCoeff_eq]
      congr 1
      exact map_coeff_lawPolynomialOption (adjoinFamily L b).val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hEq : Lh = Rh := by
    apply ringHom_ext_adjoinFamily
    · intro g
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (inclusion b g))) : adjoinFamily L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (inclusion b g))) : adjoinFamily L b) : Ω)
      rw [hL, hR]
      have h1 : PowerSeries.coeff n (T (inclusion b g)) = inclusion b (PowerSeries.coeff n (A.τ g)) := by
        rw [hT, extendedTaylorAlgHom_inclusion, PowerSeries.coeff_map]
      rw [h1, expansionCoeff_extendedTaylorAlgHom_inclusion, A.law g n e2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [expansionCoeff_extendedTaylorAlgHom_inclusion]
      rfl
    · intro i
      ext n e2
      change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh (familyElem b i))) : adjoinFamily L b) : Ω) =
        ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh (familyElem b i))) : adjoinFamily L b) : Ω)
      rw [hL, hR, Finset.sum_eq_single 0]
      · rw [expansionCoeff_extendedTaylorAlgHom_familyElem, if_pos rfl, hT, extendedTaylorAlgHom_familyElem, PowerSeries.coeff_C]
        simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
        by_cases hn : n = 0
        · subst hn
          rw [if_pos rfl, expansionCoeff_extendedTaylorAlgHom_familyElem]
          by_cases he : e2 = 0
          · subst he
            simp
          · rw [if_neg he, if_neg]
            · simp
            intro h
            apply he
            have := congrArg (fun x => x 1) h
            simpa using this.symm
        · rw [if_neg hn]
          have : expansionCoeff T e2 0 = 0 := by simp [expansionCoeff]
          rw [this, if_neg]
          · simp
          intro h
          apply hn
          have := congrArg (fun x => x 0) h
          simpa using this.symm
      · intro e _ he
        rw [expansionCoeff_extendedTaylorAlgHom_familyElem, if_neg he, zero_mul]
      · intro h
        simp at h
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : adjoinFamily L b) : Ω))
    (RingHom.congr_fun hEq f)
  rw [hL, hR] at key
  exact key

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end GroupLawPowerSeries

section CenterSubalgebra

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_inj]; simp

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_le_coe]; simp

theorem le_centerSubalgebra (X : Subalgebra k Ω) : X ≤ centerSubalgebra (normValuation Ω) X := fun x hx =>
  ⟨x, hx, 1, one_mem _, by simp, by simp⟩

theorem centerSubalgebra_mono {X Y : Subalgebra k Ω} (h : X ≤ Y) : centerSubalgebra (normValuation Ω) X ≤ centerSubalgebra (normValuation Ω) Y := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerSubalgebra_centerSubalgebra_le (X : Subalgebra k Ω) : centerSubalgebra (normValuation Ω) (centerSubalgebra (normValuation Ω) X) ≤ centerSubalgebra (normValuation Ω) X := by
  rintro _ ⟨_, ⟨g1, hg1, h1, hh1, e1, rfl⟩, _, ⟨g2, hg2, h2, hh2, e2, rfl⟩, e, rfl⟩
  have : normValuation Ω g2 = 1 := by rw [map_div₀, e2, div_one] at e; exact e
  exact ⟨g1 * h2, mul_mem hg1 hh2, h1 * g2, mul_mem hh1 hg2, by rw [map_mul, e1, this, one_mul],
    by rw [div_div_div_eq]⟩

theorem centerSubalgebra_eq_of_le {X Y : Subalgebra k Ω} (h1 : X ≤ Y) (h2 : Y ≤ centerSubalgebra (normValuation Ω) X) : centerSubalgebra (normValuation Ω) Y = centerSubalgebra (normValuation Ω) X :=
  le_antisymm ((centerSubalgebra_mono h2).trans (centerSubalgebra_centerSubalgebra_le X)) (centerSubalgebra_mono h1)

theorem inv_mem_centerSubalgebra {X : Subalgebra k Ω} {h : Ω} (hh : h ∈ X) (h1 : normValuation Ω h = 1) : h⁻¹ ∈ centerSubalgebra (normValuation Ω) X :=
  ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩

theorem norm_le_one_of_mem_centerSubalgebra {X : Subalgebra k Ω} (hX : ∀ x ∈ X, ‖x‖ ≤ 1) {y : Ω} (hy : y ∈ centerSubalgebra (normValuation Ω) X) : ‖y‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hy
  rw [norm_div, normValuation_eq_one_iff.1 h1, div_one]
  exact hX g hg

theorem mem_centerSubalgebra_iff (X : Subalgebra k Ω) (y : Ω) : y ∈ centerSubalgebra (normValuation Ω) X ↔ y ∈ centerLocalization (normValuation Ω) X := Iff.rfl

def unitBall (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : Subalgebra k Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  algebraMap_mem' := hk

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end CenterSubalgebra

section ExtendedCoordinates

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expansionCoeff_mem_centerSubalgebra {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (Y : Subalgebra k Ω) (hYE : (Y : Set Ω) ⊆ E)
    (hY : ∀ y : E, (y : Ω) ∈ Y → ∀ e, expansionCoeff τ e y ∈ centerSubalgebra (normValuation Ω) Y) (x : E) (hx : (x : Ω) ∈ centerSubalgebra (normValuation Ω) Y) (e : ℕ) :
    expansionCoeff τ e x ∈ centerSubalgebra (normValuation Ω) Y := by
  obtain ⟨g, hg, h, hh, h1, hxe⟩ := hx
  set gE : E := ⟨g, hYE hg⟩
  set hE : E := ⟨h, hYE hh⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hE0 : hE ≠ 0 := fun h' => hh0 (congrArg Subtype.val h')
  have hx' : x = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hxe, div_eq_mul_inv])
  have hinv : ∀ n, expansionCoeff τ n hE⁻¹ ∈ centerSubalgebra (normValuation Ω) Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [expansionCoeff_zero τ hτ0]; simpa [hE] using inv_mem_centerSubalgebra hh h1
      have hrec := mul_expansionCoeff_inv_succ τ hτ0 hE0 n
      have : expansionCoeff τ (n + 1) hE⁻¹ = h⁻¹ * -∑ i ∈ Finset.range (n + 1), expansionCoeff τ (i + 1) hE * expansionCoeff τ (n - i) hE⁻¹ := by
        rw [← hrec]; simp only [hE]; field_simp
      rw [this]
      refine mul_mem (inv_mem_centerSubalgebra hh h1) (neg_mem (sum_mem fun i hi => mul_mem (hY hE hh _) (ih _ ?_)))
      have := Finset.mem_range.mp hi; omega
  rw [hx', expansionCoeff_mul_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hY gE hg i) (hinv _)

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω}

theorem mem_of_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  have hBL : ∀ y ∈ B, y ∈ L := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
  exact div_mem (hBL g hg) (hBL h hh)

theorem norm_le_one_of_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) : ‖x‖ ≤ 1 := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ centerSubalgebra (normValuation Ω) B := by rw [mem_centerSubalgebra_iff, ← hS]; exact hx
  exact norm_le_one_of_mem_centerSubalgebra (fun y hy => normValuation_le_one_iff.1 (hB.2.1 y hy)) hx'

def supAdjoinFamily (A : PowerSeriesFlow L) (b : Fin m → Ω) : Subalgebra k Ω := A.Sg ⊔ Algebra.adjoin k (Set.range b)

theorem norm_le_one_of_mem_supAdjoinFamily (A : PowerSeriesFlow L) (hb : ∀ i, ‖b i‖ ≤ 1) {x : Ω} (hx : x ∈ supAdjoinFamily A b) : ‖x‖ ≤ 1 := by
  have hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => norm_le_one_of_mem_axisRing A (A.Sg.algebraMap_mem c)
  have h1 : A.Sg ≤ unitBall hk := fun y hy => norm_le_one_of_mem_axisRing A hy
  have h2 : Algebra.adjoin k (Set.range b) ≤ unitBall hk := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i)
  exact (sup_le h1 h2) hx

theorem supAdjoinFamily_subset (A : PowerSeriesFlow L) : (supAdjoinFamily A b : Set Ω) ⊆ adjoinFamily L b := by
  have h1 : A.Sg ≤ (adjoinFamily L b).toSubalgebra := fun y hy => (le_sup_left : L ≤ adjoinFamily L b) (mem_of_mem_axisRing A hy)
  have h2 : Algebra.adjoin k (Set.range b) ≤ (adjoinFamily L b).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinFamily b i)
  exact sup_le h1 h2

noncomputable def extendedCoordinates (A : PowerSeriesFlow L) (b : Fin m → Ω) : Fin (A.D + m) → adjoinFamily L b :=
  Fin.append (fun i => inclusion b (A.tt i)) (familyElem b)

theorem range_extendedCoordinates (A : PowerSeriesFlow L) :
    Set.range (fun i => ((extendedCoordinates A b i : adjoinFamily L b) : Ω)) = Set.range (fun i => ((A.tt i : L) : Ω)) ∪ Set.range b := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · left; exact ⟨i, by simp [extendedCoordinates]⟩
    · right; exact ⟨i, by simp [extendedCoordinates]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp [extendedCoordinates]⟩
    · exact ⟨Fin.natAdd A.D i, by simp [extendedCoordinates]⟩

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ExtendedCoordinates

section ExpansionCoefficientMembership

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expansionCoeff_algebraMap {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (e : ℕ) (c : k) :
    expansionCoeff τ e (algebraMap k E c) = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [expansionCoeff, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs <;> simp

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem norm_le_one_of_isGaussPoint (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) (i : Fin m) : ‖b i‖ ≤ 1 :=
  normValuation_le_one_iff.1 ((hG.1 i).le.trans (hr1 i))

theorem expansionCoeff_mem_centerSubalgebra_supAdjoinFamily (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (y : adjoinFamily L b)
    (hy : (y : Ω) ∈ supAdjoinFamily A b) (e : ℕ) : expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e y ∈ centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) := by
  set T := extendedTaylorAlgHom A.τ hr hG A.τ0
  let U : Subalgebra k Ω :=
    { carrier := {x | ∃ hx : x ∈ adjoinFamily L b, ∀ e, expansionCoeff T e ⟨x, hx⟩ ∈ centerSubalgebra (normValuation Ω) (supAdjoinFamily A b)}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, fun e => ?_⟩
        have : (⟨x * y, mul_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [this, expansionCoeff_mul]
        exact sum_mem fun p _ => mul_mem (hx' _) (hy' _)
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨add_mem hx hy, fun e => ?_⟩
        have : (⟨x + y, add_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, expansionCoeff_add]
        exact add_mem (hx' _) (hy' _)
      algebraMap_mem' := fun c => ⟨_root_.algebraMap_mem (adjoinFamily L b) c, fun e => by
        have : (⟨algebraMap k Ω c, _root_.algebraMap_mem (adjoinFamily L b) c⟩ : adjoinFamily L b) =
            algebraMap k (adjoinFamily L b) c := rfl
        rw [this, expansionCoeff_algebraMap]
        split_ifs
        · exact _root_.algebraMap_mem _ c
        · exact zero_mem _⟩ }
  have hSg : A.Sg ≤ U := fun x hx => by
    have hL := mem_of_mem_axisRing A hx
    refine ⟨(le_sup_left : L ≤ adjoinFamily L b) hL, fun e => ?_⟩
    have : (⟨x, (le_sup_left : L ≤ adjoinFamily L b) hL⟩ : adjoinFamily L b) = inclusion b ⟨x, hL⟩ := rfl
    rw [this, expansionCoeff_extendedTaylorAlgHom_inclusion]
    exact le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ supAdjoinFamily A b) (A.Sg_co ⟨x, hL⟩ e hx))
  have hb : Algebra.adjoin k (Set.range b) ≤ U := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨apply_mem_adjoinFamily b i, fun e => ?_⟩
    have : (⟨b i, apply_mem_adjoinFamily b i⟩ : adjoinFamily L b) = familyElem b i := rfl
    rw [this, expansionCoeff_extendedTaylorAlgHom_familyElem]
    split_ifs
    · exact le_centerSubalgebra _ ((le_sup_right : _ ≤ supAdjoinFamily A b) (Algebra.subset_adjoin ⟨i, rfl⟩))
    · exact zero_mem _
  obtain ⟨hx, h⟩ := (sup_le hSg hb : supAdjoinFamily A b ≤ U) hy
  exact h e

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ExpansionCoefficientMembership
