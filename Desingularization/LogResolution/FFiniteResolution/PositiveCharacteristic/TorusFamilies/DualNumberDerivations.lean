module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInRadicalIn
public import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

section ResidueBasisDescent

section DescentHypotheses

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure DescentHypotheses {σ : Type} (τ : PowerSeriesHom k K σ) (z ξ : Subalgebra k K) (π : IdealSheaf k K) : Prop where
  move : IsConstantCoeffSection τ
  pt : IsPoint z
  keep : Preserves τ z
  gen : IsGenericTranslate τ z ξ
  sub : π z ⊆ z
  ne : ∃ f ∈ π z, f ≠ 0
  ext : π ξ = spanIn ξ (π z)
  hrad : ∀ f ∈ π z, HasCoeffsIn (GlobalPresentations.radicalIn z (π z)) (τ f)

section
variable {σ : Type} {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.isLocalizationOf (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : IsLocalizationOf z ξ :=
  (hB.spec_iff.mp H.gen.1).2

theorem DescentHypotheses.le_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : z ≤ ξ :=
  (H.isLocalizationOf hB).1

theorem DescentHypotheses.isPoint_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : IsPoint ξ := by
  obtain ⟨A, hA, hzA⟩ := H.pt
  exact ⟨A, hA, hB.trans hzA H.gen.1⟩

theorem DescentHypotheses.preserves_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) : Preserves τ ξ :=
  hK.kloc τ H.move H.keep (H.isLocalizationOf hB)

theorem DescentHypotheses.ideal_mono (H : DescentHypotheses τ z ξ π) : π z ⊆ π ξ := by
  rw [H.ext]
  exact subset_spanIn _ _

theorem DescentHypotheses.ideal_subset_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : π ξ ⊆ ξ := by
  rw [H.ext]
  exact spanIn_subset_of_subset (H.sub.trans (H.le_localization hB))

theorem DescentHypotheses.exists_ne_zero_mem_ideal (H : DescentHypotheses τ z ξ π) : ∃ f ∈ π ξ, f ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := H.ne
  exact ⟨f, H.ideal_mono hf, h0⟩

theorem DescentHypotheses.hasCoeffsIn_radicalIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) :
    ∀ f ∈ π ξ, HasCoeffsIn (radicalIn ξ (π ξ)) (τ f) := by
  have h1 : ∀ f ∈ π z, HasCoeffsIn (spanIn ξ (radicalIn ξ (π ξ))) (τ f) := by
    intro f hf d
    rw [spanIn_radicalIn]
    exact radicalIn_mono (H.le_localization hB) (H.ideal_mono.trans (subset_spanIn _ _)) (H.hrad f hf d)
  intro f hf
  rw [H.ext] at hf
  have := hK.kspan τ (H.preserves_localization hB hK) h1 f hf
  rwa [spanIn_radicalIn] at this

theorem DescentHypotheses.isUnitMultiple_of_mem_monomials (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K} (hm : m ∈ monomials π z) :
    IsUnitMultiple z τ m :=
  hK.kmono τ H.move H.pt H.keep H.sub H.ne H.hrad hm.1 hm.2.1 hm.2.2

theorem DescentHypotheses.isUnitMultiple_localization_of_mem_monomials (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K}
    (hm : m ∈ monomials π ξ) : IsUnitMultiple ξ τ m :=
  hK.kmono τ H.move (H.isPoint_localization hB) (H.preserves_localization hB hK) (H.ideal_subset_localization hB) H.exists_ne_zero_mem_ideal (H.hasCoeffsIn_radicalIn hB hK)
    hm.1 hm.2.1 hm.2.2

theorem hasCoeffsIn_C_mul_spanIn {R : Subalgebra k K} {S : Set K} {m : K} {u : MvPowerSeries σ K}
    (hu : HasCoeffsIn R u) (hm : m ∈ S) : HasCoeffsIn (spanIn R S) (C m * u) := by
  intro d
  rw [coeff_C_mul, mul_comm]
  exact mul_mem_spanIn (hu d) (subset_spanIn _ _ hm)

theorem DescentHypotheses.mem_monomials_and_isUnitIn_iff (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K}
    (hm : m ∈ monomials π z) : m ∈ monomials π ξ ∧ (IsUnitIn ξ m ↔ IsUnitIn z m) := by
  refine ⟨⟨H.le_localization hB hm.1, hm.2.1, ?_⟩, ?_, isUnitIn_mono (H.le_localization hB)⟩
  · rw [H.ext]
    calc spanIn ξ (π z) ⊆ spanIn ξ (radicalIn ξ {m}) :=
          spanIn_mono (hm.2.2.trans (radicalIn_mono (H.le_localization hB) (subset_spanIn _ _)))
      _ = radicalIn ξ {m} := spanIn_radicalIn
  · intro hU
    obtain ⟨d, hd⟩ := (H.gen.2 m hm.1).mp hU
    obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_of_mem_monomials hK hm
    rw [hτ, coeff_C_mul] at hd
    refine ⟨hm.1, hm.2.1, ?_⟩
    have : m⁻¹ = coeff d u * (m * coeff d u)⁻¹ := by
      have hu0 : coeff d u ≠ 0 := fun h => hd.2.1 (by rw [h, mul_zero])
      field_simp
    rw [this]
    exact mul_mem (hu d) hd.2.2

end

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.exists_monomials_div_isUnitIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K}
    (hm : m ∈ monomials π ξ) :
    ∃ m' ∈ monomials π z, IsUnitIn ξ (m / m') ∧ (IsUnitIn ξ m ↔ IsUnitIn z m') := by
  obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_localization_of_mem_monomials hB hK hm
  set I : Set K := {f | f ∈ z ∧ f ∈ spanIn ξ {m}} with hIdef
  have hIk : Preserves τ I := by
    rintro f ⟨hfz, hfm⟩ d
    refine ⟨H.keep f hfz d, ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.mp hfm
    rw [map_mul, hτ]
    have h1 : HasCoeffsIn (spanIn ξ {m}) (C m * u) :=
      hasCoeffsIn_C_mul_spanIn (S := {m}) hu (Set.mem_singleton m)
    have h2 : HasCoeffsIn ξ (τ a) := H.preserves_localization hB hK a ha
    have h3 := hA.coefIn_mul (K := K) (R := ξ) (S := {m}) (F := τ a) (G := C m * u) h2 h1
    exact h3 d
  have hIz : I ⊆ z := fun f hf => hf.1
  have hIs : spanIn z I = I := spanIn_setOf_mem_spanIn_of_le (H.le_localization hB) _
  obtain ⟨a, haz, b, hbz, hbU, hmab⟩ := (H.isLocalizationOf hB).2 m hm.1
  have hb0 : b ≠ 0 := hbU.2.1
  have ha : a = b * m := by
    rw [hmab]
    field_simp
  have haI : a ∈ I := ⟨haz, mem_spanIn_singleton.mpr ⟨b, hbU.1, ha⟩⟩
  have hmI : m ∈ spanIn ξ I := by
    have : m = b⁻¹ * a := by
      rw [ha]
      field_simp
    rw [this]
    exact mul_mem_spanIn hbU.2.2 (subset_spanIn _ _ haI)
  have hIm : spanIn ξ I = spanIn ξ {m} := by
    refine Set.Subset.antisymm ?_ ?_
    · calc spanIn ξ I ⊆ spanIn ξ (spanIn ξ {m}) := spanIn_mono (fun f hf => hf.2)
        _ = _ := spanIn_idem _ _
    · calc spanIn ξ {m} ⊆ spanIn ξ (spanIn ξ I) :=
            spanIn_mono (Set.singleton_subset_iff.mpr hmI)
        _ = _ := spanIn_idem _ _
  obtain ⟨g, hgI, hIg⟩ := hK.exists_eq_span_singleton_of_isGenericTranslate τ H.move H.pt H.keep H.gen hIz hIs hIk hIm
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hIg] at haI
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.mp haI
    rw [mul_zero, ha] at hc
    exact mul_ne_zero hb0 hm.2.1 hc
  obtain ⟨c, hc, hgc⟩ := mem_spanIn_singleton.mp hgI.2
  have hmg : m ∈ spanIn ξ {g} := by
    rw [← spanIn_spanIn_of_le (H.le_localization hB), ← hIg]
    exact hmI
  obtain ⟨h, hh, hmh⟩ := mem_spanIn_singleton.mp hmg
  have hmu : IsUnitIn ξ (m / g) := by
    refine ⟨?_, div_ne_zero hm.2.1 hg0, ?_⟩
    · rw [hmh, mul_div_assoc, div_self hg0, mul_one]
      exact hh
    · rw [inv_div, hgc, mul_div_assoc, div_self hm.2.1, mul_one]
      exact hc
  refine ⟨g, ⟨hgI.1, hg0, ?_⟩, hmu, ?_, ?_⟩
  · intro f hf
    obtain ⟨-, n, hn⟩ := hm.2.2 (H.ideal_mono hf)
    refine ⟨H.sub hf, n, ?_⟩
    have : f ^ n ∈ I := ⟨pow_mem (H.sub hf) n, hn⟩
    rwa [hIg] at this
  · intro hU
    have h1 : (1 : K) ∈ I :=
      ⟨one_mem z, mem_spanIn_singleton.mpr ⟨m⁻¹, hU.2.2, (inv_mul_cancel₀ hm.2.1).symm⟩⟩
    rw [hIg] at h1
    obtain ⟨e, he, he1⟩ := mem_spanIn_singleton.mp h1
    refine ⟨hgI.1, hg0, ?_⟩
    have : g⁻¹ = e := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hg0]
      exact he1.symm
    rw [this]
    exact he
  · intro hU
    refine ⟨hm.1, hm.2.1, ?_⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hg0 (by rw [hgc, zero_mul])
    have : m⁻¹ = g⁻¹ * c := by
      rw [hgc, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    rw [this]
    exact mul_mem ((H.le_localization hB) hU.2.2) hc

theorem DescentHypotheses.spanIn_monomials_nonUnitsIn_inter_eq (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) :
    spanIn ξ (monomials π ξ ∩ nonUnitsIn ξ) ∩ z = spanIn z (monomials π z ∩ nonUnitsIn z) := by
  set P := monomials π z ∩ nonUnitsIn z with hP
  have hPz : P ⊆ z := fun f hf => hf.1.1
  have ha : spanIn ξ (monomials π ξ ∩ nonUnitsIn ξ) = spanIn ξ P := by
    refine Set.Subset.antisymm ?_ ?_
    · refine spanIn_subset_of_closed ?_ (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
        (fun _ ha _ hx => mul_mem_spanIn ha hx)
      rintro m ⟨hm, hmN⟩
      obtain ⟨m', hm', hu, hiff⟩ := H.exists_monomials_div_isUnitIn hB hA hK hm
      have hm'P : m' ∈ P := ⟨hm', hm'.1, fun h => hmN.2 (hiff.mpr h)⟩
      have : m = m / m' * m' := by field_simp [hm'.2.1]
      rw [this]
      exact mul_mem_spanIn hu.1 (subset_spanIn _ _ hm'P)
    · refine spanIn_mono ?_
      rintro m ⟨hm, hmN⟩
      obtain ⟨h1, h2⟩ := H.mem_monomials_and_isUnitIn_iff hB hK hm
      exact ⟨h1, h1.1, fun h => hmN.2 (h2.mp h)⟩
  rw [ha]
  have hsc : ∀ R : Subalgebra k K, z ≤ R → ∀ f ∈ P, HasCoeffsIn (spanIn R P) (τ f) := by
    intro R hR f hf
    obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_of_mem_monomials hK hf.1
    rw [hτ]
    exact hasCoeffsIn_C_mul_spanIn (fun d => hR (hu d)) hf
  refine Set.Subset.antisymm ?_
    (fun f hf => ⟨spanIn_subset_spanIn_of_le (H.le_localization hB) hf, spanIn_subset_of_subset hPz hf⟩)
  have hI'k : Preserves τ {f | f ∈ z ∧ f ∈ spanIn ξ P} := by
    rintro f ⟨hfz, hfP⟩ d
    exact ⟨H.keep f hfz d, hK.kspan τ (H.preserves_localization hB hK) (hsc ξ (H.le_localization hB)) f hfP d⟩
  have hIk : Preserves τ (spanIn z P) := fun f hf => hK.kspan τ H.keep (hsc z le_rfl) f hf
  have := hK.ff τ H.move H.pt H.keep H.gen (spanIn_subset_of_subset hPz) (Set.sep_subset _ _)
    (spanIn_idem _ _) (spanIn_setOf_mem_spanIn_of_le (H.le_localization hB) _) hIk hI'k (by
      rw [spanIn_spanIn_of_le (H.le_localization hB)]
      calc spanIn ξ {f | f ∈ z ∧ f ∈ spanIn ξ P} ⊆ spanIn ξ (spanIn ξ P) :=
            spanIn_mono (fun f hf => hf.2)
        _ = _ := spanIn_idem _ _)
  rintro f ⟨hf1, hf2⟩
  exact this ⟨hf2, hf1⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end DescentHypotheses

section MonomialRatioSubgroup

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitsSubgroup (R : Subalgebra k K) : Subgroup Kˣ where
  carrier := {u | IsUnitIn R (u : K)}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by simp, by rw [Units.val_mul, mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩
  one_mem' := ⟨one_mem R, one_ne_zero, by simp⟩
  inv_mem' {a} ha := ⟨by rw [Units.val_inv_eq_inv_val]; exact ha.2.2, by simp, by
    rw [Units.val_inv_eq_inv_val, inv_inv]; exact ha.1⟩

theorem mul_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} {n₁ n₂ : K} (h₁ : n₁ ∈ monomials π z) (h₂ : n₂ ∈ monomials π z) :
    n₁ * n₂ ∈ monomials π z := by
  refine ⟨mul_mem h₁.1 h₂.1, mul_ne_zero h₁.2.1 h₂.2.1, fun f hf => ?_⟩
  obtain ⟨hfz, a, ha⟩ := h₁.2.2 hf
  obtain ⟨-, b, hb⟩ := h₂.2.2 hf
  obtain ⟨c, hc, hca⟩ := mem_spanIn_singleton.mp ha
  obtain ⟨c', hc', hcb⟩ := mem_spanIn_singleton.mp hb
  refine ⟨hfz, a + b, mem_spanIn_singleton.mpr ⟨c * c', mul_mem hc hc', ?_⟩⟩
  rw [pow_add, hca, hcb]; ring

theorem one_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) : (1 : K) ∈ monomials π z :=
  ⟨one_mem z, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton.mpr ⟨f, h hf, by ring⟩⟩⟩

theorem unit_mul_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} {u n : K} (hu : IsUnitIn z u) (hn : n ∈ monomials π z) :
    u * n ∈ monomials π z := by
  refine ⟨mul_mem hu.1 hn.1, mul_ne_zero hu.2.1 hn.2.1, fun f hf => ?_⟩
  obtain ⟨hfz, a, ha⟩ := hn.2.2 hf
  obtain ⟨c, hc, hca⟩ := mem_spanIn_singleton.mp ha
  refine ⟨hfz, a, mem_spanIn_singleton.mpr ⟨c * u⁻¹, mul_mem hc hu.2.2, ?_⟩⟩
  rw [hca]; field_simp [hu.2.1]

def monomialRatioSubgroup (π : IdealSheaf k K) (z : Subalgebra k K) (h : π z ⊆ z) : Subgroup Kˣ where
  carrier := {x | ∃ n₁ ∈ monomials π z, ∃ n₂ ∈ monomials π z, (x : K) = n₁ / n₂}
  mul_mem' := by
    rintro a b ⟨n₁, h₁, n₂, h₂, ha⟩ ⟨n₃, h₃, n₄, h₄, hb⟩
    refine ⟨n₁ * n₃, mul_mem_monomials h₁ h₃, n₂ * n₄, mul_mem_monomials h₂ h₄, ?_⟩
    rw [Units.val_mul, ha, hb]; field_simp
  one_mem' := ⟨1, one_mem_monomials h, 1, one_mem_monomials h, by simp⟩
  inv_mem' := by
    rintro a ⟨n₁, h₁, n₂, h₂, ha⟩
    exact ⟨n₂, h₂, n₁, h₁, by rw [Units.val_inv_eq_inv_val, ha, inv_div]⟩

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.preserves_spanIn_singleton (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {n : K} (hn : n ∈ monomials π z) :
    Preserves τ (spanIn z {n}) := by
  refine fun f hf => hK.kspan τ H.keep (S := {n}) (T := {n}) ?_ f hf
  rintro g rfl
  obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_of_mem_monomials hK hn
  rw [hτ]; exact hasCoeffsIn_C_mul_spanIn hu rfl

theorem DescentHypotheses.div_mem_of_mem_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {n₁ n₂ : K} (h₁ : n₁ ∈ monomials π z)
    (h₂ : n₂ ∈ monomials π z) (h : n₂ / n₁ ∈ ξ) : n₂ / n₁ ∈ z := by
  have hs : ∀ n ∈ monomials π z, spanIn z {n} ⊆ z := fun n hn =>
    spanIn_subset_of_subset (Set.singleton_subset_iff.mpr hn.1)
  have := hK.ff τ H.move H.pt H.keep H.gen (hs n₁ h₁) (hs n₂ h₂) (spanIn_idem _ _) (spanIn_idem _ _)
    (H.preserves_spanIn_singleton hK h₁) (H.preserves_spanIn_singleton hK h₂) (by
      rw [spanIn_spanIn_of_le (H.le_localization hB), spanIn_spanIn_of_le (H.le_localization hB)]
      calc spanIn ξ {n₂} ⊆ spanIn ξ (spanIn ξ {n₁}) := spanIn_mono (Set.singleton_subset_iff.mpr
            (mem_spanIn_singleton.mpr ⟨n₂ / n₁, h, by field_simp [h₁.2.1]⟩))
        _ = _ := spanIn_idem _ _)
  obtain ⟨c, hc, hcn⟩ := mem_spanIn_singleton.mp (this (subset_spanIn z {n₂} rfl))
  rw [hcn, mul_div_assoc, div_self h₁.2.1, mul_one]; exact hc

theorem DescentHypotheses.mem_unitsSubgroup_of_mem_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {x : Kˣ}
    (hx : x ∈ monomialRatioSubgroup π z H.sub) (hu : x ∈ unitsSubgroup ξ) : x ∈ unitsSubgroup z := by
  obtain ⟨n₁, h₁, n₂, h₂, hx⟩ := hx
  change IsUnitIn ξ (x : K) at hu
  change IsUnitIn z (x : K)
  rw [hx] at hu ⊢
  refine ⟨H.div_mem_of_mem_localization hB hK h₂ h₁ hu.1, hu.2.1, ?_⟩
  have h2 := hu.2.2
  rw [inv_div] at h2 ⊢
  exact H.div_mem_of_mem_localization hB hK h₁ h₂ h2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end MonomialRatioSubgroup

section LaurentMonomialUnits

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  (unitsSubgroup R).mul_mem (x := Units.mk0 x hx.2.1) (y := Units.mk0 y hy.2.1) hx hy

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x : Fin r → ℤ) : ∃ a ∈ Q, ∃ b ∈ Q, x = a - b := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', Q.add_mem ha ha', b + b', Q.add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem laurentMonomial_eq_coe {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e a = (laurentMonomial e a : K) := rfl

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a * (laurentMonomial e b)⁻¹ := by
  simp [laurentMonomial, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomial e (Pi.single i 1) = e i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.exists_units_laurentMonomial_mem_monomials (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hQ : MonomialsMemMono k) (H : DescentHypotheses τ z ξ π)
    (c : LogCoordinates ξ (π ξ)) : ∃ e' : Fin c.r → Kˣ, ∀ a ∈ c.Q, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a ∈ monomials π z ∧
      IsUnitIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a) ∧ (a ≠ 0 → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a ∈ nonUnitsIn z) := by
  have hmq := fun a (ha : a ∈ c.Q) => hQ K π ξ (H.isPoint_localization hB) (H.ideal_subset_localization hB) c a ha
  have hψ : ∀ a, a ∈ c.Q → ∃ m' ∈ monomials π z, IsUnitIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / m') ∧ (IsUnitIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a) ↔ IsUnitIn z m') :=
    fun a ha => H.exists_monomials_div_isUnitIn hB hA hK (hmq a ha).1
  choose! ψ hψm hψu hψi using hψ
  have hg : ∀ i, ∃ a ∈ c.Q, ∃ b ∈ c.Q, Pi.single i 1 = a - b := fun i => exists_eq_sub_of_closure_eq_top c.gen _
  choose A hAQ B hBQ hAB using hg
  let Ψ : ∀ a, a ∈ c.Q → Kˣ := fun a ha => Units.mk0 (ψ a) (hψm a ha).2.1
  let w : ∀ a, a ∈ c.Q → Kˣ := fun a ha => Units.mk0 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / ψ a) (hψu a ha).2.1
  have hw : ∀ a (ha : a ∈ c.Q), w a ha = laurentMonomial c.e a * (Ψ a ha)⁻¹ := fun a ha => by
    ext; simp [w, Ψ, laurentMonomial_eq_coe, div_eq_mul_inv]
  let e' : Fin c.r → Kˣ := fun i => Ψ (A i) (hAQ i) * (Ψ (B i) (hBQ i))⁻¹
  have hei : ∀ i, c.e i = laurentMonomial c.e (A i) * (laurentMonomial c.e (B i))⁻¹ := fun i => by
    rw [← laurentMonomial_sub, ← hAB, laurentMonomial_single]
  have hstep : ∀ i, w (B i) (hBQ i) * (w (A i) (hAQ i))⁻¹ = e' i * (c.e i)⁻¹ := fun i => by
    rw [hw (B i) (hBQ i), hw (A i) (hAQ i), hei i]
    simp only [e', mul_inv_rev, inv_inv]
    ac_rfl
  have K1 : ∀ a (ha : a ∈ c.Q), IsUnitIn z (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / ψ a) := by
    intro a ha
    let x : Kˣ := laurentMonomial e' a * (Ψ a ha)⁻¹
    have hxv : (x : K) = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / ψ a := by simp [x, Ψ, laurentMonomial_eq_coe, div_eq_mul_inv]
    have hxM : x ∈ monomialRatioSubgroup π z H.sub := by
      refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ ?_ _)
        (Subgroup.inv_mem _ ⟨ψ a, hψm a ha, 1, one_mem_monomials H.sub, by simp [Ψ]⟩)
      exact ⟨ψ (A i), hψm _ (hAQ i), ψ (B i), hψm _ (hBQ i), by simp [e', Ψ, div_eq_mul_inv]⟩
    have hxU : x ∈ unitsSubgroup ξ := by
      have : x = (∏ i, (w (B i) (hBQ i) * (w (A i) (hAQ i))⁻¹) ^ a i) * w a ha := by
        rw [Finset.prod_congr rfl (fun i _ => by rw [hstep i]), hw a ha]
        have h1 : ∏ i, (e' i * (c.e i)⁻¹) ^ a i = laurentMonomial e' a * (laurentMonomial c.e a)⁻¹ := by
          simp only [laurentMonomial, mul_zpow, Finset.prod_mul_distrib, inv_zpow, Finset.prod_inv_distrib]
        rw [h1]
        simp only [x, mul_assoc, inv_mul_cancel_left]
      rw [this]
      refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _
        (Subgroup.mul_mem _ (hψu _ (hBQ i)) (Subgroup.inv_mem _ (hψu _ (hAQ i)))) _) (hψu a ha)
    have := H.mem_unitsSubgroup_of_mem_localization hB hK hxM hxU
    change IsUnitIn z (x : K) at this
    rwa [hxv] at this
  refine ⟨e', fun a ha => ⟨?_, ?_, fun ha0 => ⟨?_, fun hU => ?_⟩⟩⟩
  · have : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / ψ a * ψ a := by field_simp [(hψm a ha).2.1]
    rw [this]
    exact unit_mul_mem_monomials (K1 a ha) (hψm a ha)
  · have : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a = (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / ψ a) / (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / ψ a) := by
      field_simp [(hψm a ha).2.1]
    rw [this]
    exact isUnitIn_div (hψu a ha) (isUnitIn_mono (H.le_localization hB) (K1 a ha))
  · have : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / ψ a * ψ a := by field_simp [(hψm a ha).2.1]
    rw [this]
    exact mul_mem (K1 a ha).1 (hψm a ha).1
  · have h1 : ψ a = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a / ψ a) := by
      field_simp [(hψm a ha).2.1, hU.2.1]
    have h2 : IsUnitIn z (ψ a) := by
      rw [h1]
      exact isUnitIn_div hU (K1 a ha)
    exact ((hmq a ha).2.mpr ha0).2 ((hψi a ha).mpr h2)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end LaurentMonomialUnits

section ResidueBasisDescent

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {S : Set K} {y : K} {n : ℕ} (hy : y ∈ R) (h : y ^ n ∈ radicalIn R S) :
    y ∈ radicalIn R S := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hy, n * m, by rw [pow_mul]; exact hm⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) {x : K} (hx : x ∈ monomials π z) (n : ℕ) :
    x ^ n ∈ monomials π z := by
  induction n with
  | zero => simpa using one_mem_monomials h
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hx

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.radicalIn_eq_radicalIn_singleton (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m x : K} (hm : m ∈ ξ)
    (hx : x ∈ monomials π z) (hmx : IsUnitIn ξ (m / x)) (hrm : radicalIn ξ (π ξ) = radicalIn ξ {m}) :
    radicalIn z (π z) = radicalIn z {x} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro f ⟨hf, n, hn⟩
    have : f ^ n ∈ radicalIn z {x} := by
      have h2 : spanIn z (π z) ⊆ radicalIn z {x} := by
        calc spanIn z (π z) ⊆ spanIn z (radicalIn z {x}) := spanIn_mono hx.2.2
          _ = _ := spanIn_radicalIn
      exact h2 hn
    exact mem_radicalIn_of_pow_mem hf this
  · have hxr : x ∈ radicalIn z (π z) := by
      obtain ⟨-, N, hN⟩ : m ∈ radicalIn ξ (π ξ) := by
        rw [hrm]; exact subset_radicalIn (Set.singleton_subset_iff.mpr hm) rfl
      rw [H.ext, spanIn_idem] at hN
      have hxN : x ^ N ∈ spanIn ξ (π z) := by
        have hm0 : m ≠ 0 := fun h => hmx.2.1 (by rw [h, zero_div])
        have : x ^ N = (x / m) ^ N * m ^ N := by rw [← mul_pow, div_mul_cancel₀ x hm0]
        rw [this]
        refine mul_mem_spanIn (pow_mem ?_ N) hN
        have := (isUnitIn_inv hmx).1; rwa [inv_div] at this
      have hI := hK.krad τ H.keep H.sub H.hrad
      have := hK.ff τ H.move H.pt H.keep H.gen (by exact fun f hf => hf.1)
        (spanIn_subset_of_subset (Set.singleton_subset_iff.mpr (pow_mem hx.1 N))) spanIn_radicalIn (spanIn_idem _ _) hI
        (H.preserves_spanIn_singleton hK (pow_mem_monomials H.sub hx N)) (by
          rw [spanIn_spanIn_of_le (H.le_localization hB)]
          calc spanIn ξ {x ^ N} ⊆ spanIn ξ (spanIn ξ (π z)) := spanIn_mono (Set.singleton_subset_iff.mpr hxN)
            _ = spanIn ξ (π z) := spanIn_idem _ _
            _ ⊆ spanIn ξ (radicalIn z (π z)) := spanIn_mono (subset_radicalIn H.sub))
      exact mem_radicalIn_of_pow_mem hx.1 (this (subset_spanIn z _ rfl))
    rintro f ⟨hf, n, hn⟩
    have h2 : spanIn z {x} ⊆ radicalIn z (π z) := by
      calc spanIn z {x} ⊆ spanIn z (radicalIn z (π z)) := spanIn_mono (Set.singleton_subset_iff.mpr hxr)
        _ = _ := spanIn_radicalIn
    exact mem_radicalIn_of_pow_mem hf (h2 hn)

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end ResidueBasisDescent

end ResidueBasisDescent

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

def DualNumbers (κ : Type u) [Field κ] : Type u := TrivSqZeroExt κ κ

namespace DualNumbers
variable {κ : Type u} [Field κ]

noncomputable instance instCommRing : CommRing (DualNumbers κ) :=
  inferInstanceAs (CommRing (TrivSqZeroExt κ κ))

def fst (x : DualNumbers κ) : κ := TrivSqZeroExt.fst (x : TrivSqZeroExt κ κ)

def snd (x : DualNumbers κ) : κ := TrivSqZeroExt.snd (x : TrivSqZeroExt κ κ)

def mk (a b : κ) : DualNumbers κ := (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : TrivSqZeroExt κ κ)

@[simp] theorem fst_mk (a b : κ) : fst (mk a b) = a := by simp [fst, mk]

@[simp] theorem snd_mk (a b : κ) : snd (mk a b) = b := by simp [snd, mk]

@[simp] theorem fst_add (x y : DualNumbers κ) : fst (x + y) = fst x + fst y :=
  TrivSqZeroExt.fst_add x y

@[simp] theorem snd_add (x y : DualNumbers κ) : snd (x + y) = snd x + snd y :=
  TrivSqZeroExt.snd_add x y

@[simp] theorem fst_sub (x y : DualNumbers κ) : fst (x - y) = fst x - fst y :=
  TrivSqZeroExt.fst_sub x y

@[simp] theorem fst_mul (x y : DualNumbers κ) : fst (x * y) = fst x * fst y :=
  TrivSqZeroExt.fst_mul x y

@[simp] theorem snd_mul (x y : DualNumbers κ) : snd (x * y) = fst x * snd y + fst y * snd x := by
  have h := TrivSqZeroExt.snd_mul (x : TrivSqZeroExt κ κ) (y : TrivSqZeroExt κ κ)
  rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
  unfold snd fst
  exact h.trans (by ring)

end DualNumbers

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
