module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway

@[expose] public section

section RestrictIdeal

section MapComapLocalSubalgebras

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem mem_map {R : Subalgebra k K} {x : K'} : x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  unfold residueImage
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩

theorem apply_mem_map {R : Subalgebra k K} (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R := by
  exact mem_map.2 ⟨f, hf, rfl⟩

theorem map_mono {R S : Subalgebra k K} (h : R ≤ S) : residueImage ρ R ≤ residueImage ρ S := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
  exact mem_map.2 ⟨f, h hf, rfl⟩

theorem apply_ne_zero_iff_isUnit (hρ : IsResidueMap ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ IsUnitIn ξ (f : K) := by
  rw [Ne, hρ.2 f, not_not]

theorem isUnit_of_le {R : Subalgebra k K} (h : R ≤ ξ) {x : K} (hx : IsUnitIn R x) : IsUnitIn ξ x := by
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩

def unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : ξ := ⟨(f : K)⁻¹, h.2.2⟩

theorem mul_inverse_eq_one (f : ξ) (h : IsUnitIn ξ (f : K)) : f * unitInv f h = 1 := by
  apply Subtype.ext
  show (f : K) * (f : K)⁻¹ = 1
  exact mul_inv_cancel₀ h.2.1

theorem apply_inverse_eq_inv (f : ξ) (h : IsUnitIn ξ (f : K)) : ρ (unitInv f h) = (ρ f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, mul_inverse_eq_one, map_one]

theorem isUnit_map_apply (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) (f : ξ) (hf : IsUnitIn R (f : K)) :
    IsUnitIn (residueImage ρ R) (ρ f) := by
  have hu : IsUnitIn ξ (f : K) := isUnit_of_le hRξ hf
  refine ⟨apply_mem_map f hf.1, (apply_ne_zero_iff_isUnit hρ f).2 hu, ?_⟩
  rw [← apply_inverse_eq_inv f hu]
  exact apply_mem_map (unitInv f hu) hf.2.2

theorem isLocalSubalgebra_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (residueImage ρ R) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
  rcases hR _ hf with h | h
  · exact Or.inl (isUnit_map_apply hρ hRξ f h)
  · right
    have h' : IsUnitIn R ((1 - f : ξ) : K) := by simpa using h
    have := isUnit_map_apply hρ hRξ (1 - f) h'
    simpa [map_sub, map_one] using this

theorem apply_mem_nonUnits_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) (f : ξ)
    (hf : (f : K) ∈ nonUnitsIn R) : ρ f ∈ nonUnitsIn (residueImage ρ R) := by
  obtain ⟨hfR, hfn⟩ := hf
  refine ⟨apply_mem_map f hfR, fun hu => ?_⟩
  obtain ⟨g, hg, hge⟩ := mem_map.1 hu.2.2
  have hfg : ρ (f * g) = 1 := by
    rw [map_mul, hge, mul_inv_cancel₀ hu.2.1]
  have hmem : (f : K) * g ∈ R := R.mul_mem hfR hg
  rcases hR _ hmem with h | h
  · exact hfn (BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left h hfR hg)
  · have h1 : IsUnitIn ξ ((1 - f * g : ξ) : K) := by
      have := isUnit_of_le hRξ h
      simpa using this
    have h0 : ρ (1 - f * g) = 0 := by rw [map_sub, map_one, hfg, sub_self]
    exact (hρ.2 _).1 h0 h1

theorem exists_mem_nonUnits_of_mem_nonUnits_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) {x : K'}
    (hx : x ∈ nonUnitsIn (residueImage ρ R)) : ∃ f : ξ, (f : K) ∈ nonUnitsIn R ∧ ρ f = x := by
  obtain ⟨hxm, hxn⟩ := hx
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hxm
  exact ⟨f, ⟨hf, fun hu => hxn (isUnit_map_apply hρ hRξ f hu)⟩, rfl⟩

theorem isLocalizationOf_map (hρ : IsResidueMap ξ ρ) {A R : Subalgebra k K} (hRξ : R ≤ ξ) (h : IsLocalizationOf A R) :
    IsLocalizationOf (residueImage ρ A) (residueImage ρ R) := by
  obtain ⟨hAR, hloc⟩ := h
  refine ⟨map_mono hAR, ?_⟩
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hy
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hloc _ hf
  have haξ : a ∈ ξ := hRξ (hAR ha)
  have hbξ : b ∈ ξ := hRξ (hAR hb)
  have hbu' : IsUnitIn R ((⟨b, hbξ⟩ : ξ) : K) := hbu
  refine ⟨ρ ⟨a, haξ⟩, apply_mem_map (⟨a, haξ⟩ : ξ) ha, ρ ⟨b, hbξ⟩, apply_mem_map (⟨b, hbξ⟩ : ξ) hb,
    isUnit_map_apply hρ hRξ _ hbu', ?_⟩
  have hb0 : ρ ⟨b, hbξ⟩ ≠ 0 := (apply_ne_zero_iff_isUnit hρ _).2 (isUnit_of_le hRξ hbu')
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  show (f : K) * b = a
  rw [hfab, div_mul_cancel₀ a hbu.2.1]

theorem map_mem_spec_map (hρ : IsResidueMap ξ ρ) {A R : Subalgebra k K} (hRξ : R ≤ ξ) (h : R ∈ spec A) :
    residueImage ρ R ∈ spec (residueImage ρ A) := by
  obtain ⟨hloc, hL⟩ := BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 h
  exact BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.2
    ⟨isLocalSubalgebra_map hρ hRξ hloc, isLocalizationOf_map hρ hRξ hL⟩

def preimageSubalgebra (ρ : ξ →ₐ[k] K') (R' : Subalgebra k K') : Subalgebra k K := (R'.comap ρ).map ξ.val

theorem mem_comap {R' : Subalgebra k K'} {x : K} : x ∈ preimageSubalgebra ρ R' ↔ ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R' := by
  unfold preimageSubalgebra
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem comap_le (R' : Subalgebra k K') : preimageSubalgebra ρ R' ≤ ξ := by
  intro x hx
  exact (mem_comap.1 hx).1

theorem isUnit_comap_of_isUnit_apply (hρ : IsResidueMap ξ ρ) {R' : Subalgebra k K'} (f : ξ) (hf : IsUnitIn R' (ρ f)) :
    IsUnitIn (preimageSubalgebra ρ R') (f : K) := by
  have hu : IsUnitIn ξ (f : K) := (apply_ne_zero_iff_isUnit hρ f).1 hf.2.1
  refine ⟨mem_comap.2 ⟨f.2, hf.1⟩, hu.2.1, mem_comap.2 ⟨hu.2.2, ?_⟩⟩
  show ρ (unitInv f hu) ∈ R'
  rw [apply_inverse_eq_inv]
  exact hf.2.2

theorem isUnit_apply_of_isUnit_comap (hρ : IsResidueMap ξ ρ) {R' : Subalgebra k K'} (f : ξ) (hf : IsUnitIn (preimageSubalgebra ρ R') (f : K)) :
    IsUnitIn R' (ρ f) := by
  obtain ⟨h1, h0, hinv⟩ := hf
  obtain ⟨hf1, hfR⟩ := mem_comap.1 h1
  obtain ⟨hi, hiR⟩ := mem_comap.1 hinv
  have hu : IsUnitIn ξ (f : K) := ⟨f.2, h0, hi⟩
  refine ⟨hfR, (apply_ne_zero_iff_isUnit hρ f).2 hu, ?_⟩
  rw [← apply_inverse_eq_inv f hu]
  exact hiR

theorem isLocalSubalgebra_comap (hρ : IsResidueMap ξ ρ) {R' : Subalgebra k K'} (hR' : IsLocalSubalgebra R') : IsLocalSubalgebra (preimageSubalgebra ρ R') := by
  intro x hx
  obtain ⟨h, hxR⟩ := mem_comap.1 hx
  rcases hR' _ hxR with hu | hu
  · exact Or.inl (isUnit_comap_of_isUnit_apply hρ ⟨x, h⟩ hu)
  · right
    have hu' : IsUnitIn R' (ρ (1 - ⟨x, h⟩ : ξ)) := by
      rw [map_sub, map_one]
      exact hu
    have := isUnit_comap_of_isUnit_apply hρ (1 - ⟨x, h⟩ : ξ) hu'
    simpa using this

theorem dominates_comap_of_dominates_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R)
    (hd : Dominates R' (residueImage ρ R)) : Dominates (preimageSubalgebra ρ R') R := by
  obtain ⟨hle, hnu⟩ := hd
  have hsub : R ≤ preimageSubalgebra ρ R' := by
    intro x hx
    exact mem_comap.2 ⟨hRξ hx, hle (apply_mem_map (⟨x, hRξ hx⟩ : ξ) hx)⟩
  refine ⟨hsub, ?_⟩
  rintro x ⟨hxR, hxn⟩
  refine ⟨hsub hxR, fun hu => ?_⟩
  have hn := hnu (apply_mem_nonUnits_map hρ hRξ hR ⟨x, hRξ hxR⟩ ⟨hxR, hxn⟩)
  exact hn.2 (isUnit_apply_of_isUnit_comap hρ ⟨x, hRξ hxR⟩ hu)

theorem isLocalSubalgebra_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hRA).1

theorem liesOverInClosure_unique (hV : VarietyProperties k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {R' : Subalgebra k K'} {R₁ R₂ : Subalgebra k K} (hR' : IsLocalSubalgebra R') (h1 : LiesOverInClosure X ρ R' R₁)
    (h2 : LiesOverInClosure X ρ R' R₂) : R₁ = R₂ := by
  have hl1 := isLocalSubalgebra_of_mem hV hX h1.1
  have hl2 := isLocalSubalgebra_of_mem hV hX h2.1
  exact hV.dom_eq hX h1.1 h2.1 (isLocalSubalgebra_comap hρ hR')
    (dominates_comap_of_dominates_map hρ h1.2.1 hl1 h1.2.2)
    (dominates_comap_of_dominates_map hρ h2.2.1 hl2 h2.2.2)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end MapComapLocalSubalgebras

section NormalizationOfSubalgebras

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

section
variable {L : Type u} [Field L] [Algebra k L]
theorem normalization_le_of_isValuation (hB : SubalgebraSpecProperties k) {A O : Subalgebra k L} (hO : IsValuationSubalgebra O) (hAO : A ≤ O) :
    GlobalPresentations.normalization A ≤ O :=
  Algebra.adjoin_le (fun _ hy => (hB.normal_val.1 hy) O hO hAO)

theorem mem_normalization_iff (hB : SubalgebraSpecProperties k) {A : Subalgebra k L} {x : L} : x ∈ GlobalPresentations.normalization A ↔ IsIntegral A x :=
  ⟨fun hx => hB.normal_val.2 (fun O hO hAO => normalization_le_of_isValuation hB hO hAO hx),
    fun hx => Algebra.subset_adjoin hx⟩

theorem le_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  (mem_normalization_iff hB).2 (hB.normal_val.2 (fun _ _ hAO => hAO hx))

theorem normalization_mono (hB : SubalgebraSpecProperties k) {A B : Subalgebra k L} (h : A ≤ B) : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B :=
  fun x hx => (mem_normalization_iff hB).2 (hB.normal_val.2 (fun O hO hBO =>
    (hB.normal_val.1 ((mem_normalization_iff hB).1 hx)) O hO (h.trans hBO)))

theorem normalization_le_of_normal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k L} (h : A ≤ R) (hR : IsNormal R) :
    GlobalPresentations.normalization A ≤ R := fun x hx => hR x (hB.normal_val.2 (fun O hO hRO =>
    (hB.normal_val.1 ((mem_normalization_iff hB).1 hx)) O hO (h.trans hRO)))

theorem normalization_eq_self_of_normal (hB : SubalgebraSpecProperties k) {A : Subalgebra k L} (hA : IsNormal A) : GlobalPresentations.normalization A = A :=
  le_antisymm (normalization_le_of_normal hB le_rfl hA) (le_normalization hB A)
end

theorem fg_map {O : Subalgebra k K} (hO : O.FG) (hOξ : O ≤ ξ) : (residueImage ρ O).FG := by
  unfold residueImage
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ ξ.val Subtype.val_injective
  have : (O.comap ξ.val).map ξ.val = O := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hOξ hx⟩, hx, rfl⟩
  rw [this]; exact hO

theorem isFractionField_map (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K} (hξ : ξ ∈ spec O) : IsFractionSubalgebra (residueImage ρ O) := by
  have hl := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).2
  have h := isLocalizationOf_map hρ le_rfl hl
  intro x
  obtain ⟨f, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, e⟩ := h.2 _ (apply_mem_map f f.2)
  exact ⟨a, ha, b, hb, hbu.2.1, e⟩

theorem mem_spec_and_isAffineChart_normalization_map (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) :
    ξ ∈ spec O ∧ GlobalPresentations.IsAffineChart (GlobalPresentations.normalization (residueImage ρ O)) := by
  have hξ := hV.chart_mem hX hOX hξX hOξ
  exact ⟨hξ, (hN (fg_map hO.1 hOξ) (isFractionField_map hρ hξ)).1⟩

theorem exists_liesOverInClosure_of_mem_spec_normalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    {R' : Subalgebra k K'} (h : R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O))) :
    ∃ R ∈ spec O, LiesOverInClosure X ρ R' R ∧ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ R)) := by
  have hl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 h
  have hNR : GlobalPresentations.normalization (residueImage ρ O) ≤ R' := hl.2.1
  have hOP : O ≤ preimageSubalgebra ρ R' := fun o ho =>
    mem_comap.2 ⟨hOξ ho, hNR (le_normalization hB _ (apply_mem_map ⟨o, hOξ ho⟩ ho))⟩
  obtain ⟨R, ⟨hRO, hdom⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates (isLocalSubalgebra_comap hρ hl.1) hOP
  have hRξ : R ≤ ξ := hdom.1.trans (comap_le R')
  have hRR' : residueImage ρ R ≤ R' := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
    exact (mem_comap.1 (hdom.1 hf)).2
  have hb : LiesOverInClosure X ρ R' R := by
    refine ⟨hOX hRO, hRξ, hRR', fun x hx => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_mem_nonUnits_of_mem_nonUnits_map hρ hRξ hx
    exact ⟨hRR' (apply_mem_map f hf.1), fun hu => (hdom.2 hf).2 (isUnit_comap_of_isUnit_apply hρ f hu)⟩
  have hnorm : IsNormal R' := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint ⟨_, (mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ).2, h⟩).2.1
  exact ⟨R, hRO, hb, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_of_le_of_le h (normalization_mono hB (map_mono (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRO)))
    (normalization_le_of_normal hB hRR' hnorm)⟩

theorem mem_spec_normalization_residueImage_iff (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (R' : Subalgebra k K') :
    R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) ↔ R' ∈ restrictSpace X ρ ∧ ∃ R ∈ spec O, LiesOverInClosure X ρ R' R := by
  constructor
  · intro h
    obtain ⟨R, hRO, hb, hs⟩ := exists_liesOverInClosure_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ h
    exact ⟨⟨R, hb, hs⟩, R, hRO, hb⟩
  · rintro ⟨⟨R₀, hb₀, hs₀⟩, R, hRO, hb⟩
    have hl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hs₀
    have e := liesOverInClosure_unique hV hρ hX hl.1 hb₀ hb
    subst e
    have hNR : GlobalPresentations.normalization (residueImage ρ O) ≤ R' :=
      (normalization_mono hB (map_mono (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRO))).trans hl.2.1
    obtain ⟨R'', ⟨hR''N, hd⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hNR
    obtain ⟨R₁, -, hb₁, hs₁⟩ := exists_liesOverInClosure_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ hR''N
    have hb₁' : LiesOverInClosure X ρ R' R₁ := ⟨hb₁.1, hb₁.2.1, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd hb₁.2.2⟩
    have e := liesOverInClosure_unique hV hρ hX hl.1 hb₁' hb₀
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hl.2.1
    have e1 := hu R' ⟨hs₀, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl R'⟩
    have e2 := hu R'' ⟨hs₁, hd⟩
    rw [e1, ← e2]; exact hR''N

theorem isNormalSeparatedVariety_restrictSpace (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) : IsNormalSeparatedVariety (restrictSpace X ρ) := by
  obtain ⟨⟨s, hsf, -, hsc, hXe⟩, -⟩ := id hX
  have hsX : ∀ A ∈ s, spec A ⊆ X := fun A hA R hR => by
    rw [hXe]; exact Set.mem_biUnion hA hR
  have hmem : ∀ R ∈ X, ∃ A ∈ s, R ∈ spec A := fun R hR => by
    rw [hXe] at hR
    simpa using hR
  refine ⟨⟨(fun A => GlobalPresentations.normalization (residueImage ρ A)) '' {A | A ∈ s ∧ A ≤ ξ}, (hsf.subset (show {A | A ∈ s ∧ A ≤ ξ} ⊆ s from fun A h => h.1)).image _,
    ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hξA⟩ := hmem ξ hξX
    exact ⟨_, A, ⟨hA, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξA⟩, rfl⟩
  · rintro _ ⟨A, ⟨hA, hAξ⟩, rfl⟩
    exact (mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ).2
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨R, hb, -⟩ := id h
      obtain ⟨A, hA, hRA⟩ := hmem R hb.1
      have hAξ : A ≤ ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRA).trans hb.2.1
      refine ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, ?_⟩
      exact (mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').2 ⟨h, R, hRA, hb⟩
    · rintro ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, h⟩
      exact ((mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').1 h).1
  · intro R₁' h₁ R₂' h₂ O' hO' hd₁ hd₂
    obtain ⟨R₁, hb₁, hs₁⟩ := h₁
    obtain ⟨R₂, hb₂, hs₂⟩ := h₂
    have hO'l := (hB.val hO').1
    have e : R₁ = R₂ := hV.dom_eq hX hb₁.1 hb₂.1 (isLocalSubalgebra_comap hρ hO'l)
      (dominates_comap_of_dominates_map hρ hb₁.2.1 (isLocalSubalgebra_of_mem hV hX hb₁.1)
        (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd₁ hb₁.2.2))
      (dominates_comap_of_dominates_map hρ hb₂.2.1 (isLocalSubalgebra_of_mem hV hX hb₂.1)
        (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd₂ hb₂.2.2))
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hO'l (((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hs₁).2.1).trans hd₁.1)
    rw [hu R₁' ⟨hs₁, hd₁⟩, hu R₂' ⟨hs₂, hd₂⟩]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end NormalizationOfSubalgebras

section RestrictIdeal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem mul_mem_spanIn {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {S : Set L} {a y : L} (ha : a ∈ R)
    (hy : y ∈ spanIn R S) : a * y ∈ spanIn R S :=
  Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hy

theorem exists_residue_mem_spanIn_of_mem_spanIn {R : Subalgebra k K} {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hRR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ ξ) {T : Set K'} (hT : residueImageSet ρ S ⊆ spanIn R' T) {x : K} (hx : x ∈ spanIn R S) :
    ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ spanIn R' T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hT ⟨⟨x, hS hx⟩, hx, rfl⟩⟩
  | zero =>
    refine ⟨ξ.zero_mem, ?_⟩
    have h0 : ρ ⟨0, ξ.zero_mem⟩ = 0 := map_zero ρ
    rw [h0]
    exact (Submodule.span R' T).zero_mem
  | add x y _ _ ihx ihy =>
    obtain ⟨hx, hx'⟩ := ihx
    obtain ⟨hy, hy'⟩ := ihy
    refine ⟨ξ.add_mem hx hy, ?_⟩
    have hadd : ρ ⟨x + y, ξ.add_mem hx hy⟩ = ρ ⟨x, hx⟩ + ρ ⟨y, hy⟩ := by
      rw [← map_add]
      rfl
    rw [hadd]
    exact (Submodule.span R' T).add_mem hx' hy'
  | smul r x _ ih =>
    obtain ⟨hx, hx'⟩ := ih
    have hr : (r : K) ∈ ξ := hRξ r.2
    refine ⟨ξ.mul_mem hr hx, ?_⟩
    have hmul : ρ ⟨(r : K) * x, ξ.mul_mem hr hx⟩ = ρ ⟨(r : K), hr⟩ * ρ ⟨x, hx⟩ := by
      rw [← map_mul]
      rfl
    show ρ ⟨(r : K) * x, ξ.mul_mem hr hx⟩ ∈ spanIn R' T
    rw [hmul]
    exact mul_mem_spanIn (hRR' (apply_mem_map (⟨(r : K), hr⟩ : ξ) r.2)) hx'

theorem spanIn_residueImageSet_spanIn {R : Subalgebra k K} {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hRR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ ξ) : spanIn R' (residueImageSet ρ (spanIn R S)) = spanIn R' (residueImageSet ρ S) := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro z ⟨f, hf, rfl⟩
    obtain ⟨_, hz⟩ := exists_residue_mem_spanIn_of_mem_spanIn hRξ hRR' hS (Submodule.subset_span) hf
    exact hz
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    rintro z ⟨f, hf, rfl⟩
    exact ⟨f, Submodule.subset_span hf, rfl⟩

theorem restrictIdeal_eq_spanIn (hV : VarietyProperties k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (J : IdealSheaf k K)
    {R' : Subalgebra k K'} {R : Subalgebra k K} (hR' : IsLocalSubalgebra R') (hb : LiesOverInClosure X ρ R' R) :
    restrictIdeal X ρ J R' = spanIn R' (residueImageSet ρ (J R)) := by
  unfold restrictIdeal
  congr 1
  ext z
  constructor
  · rintro ⟨R₀, hb₀, hz⟩
    rw [liesOverInClosure_unique hV hρ hX hR' hb₀ hb] at hz
    exact hz
  · intro hz
    exact ⟨R, hb, hz⟩

theorem isGeneratedOn_restrictIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (J : IdealSheaf k K) (S : Set K) (hG : IsGeneratedOn O J S) :
    IsGeneratedOn (GlobalPresentations.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S) := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro z ⟨f, hf, rfl⟩
    exact le_normalization hB _ (apply_mem_map f (hG.1 hf))
  · obtain ⟨-, R, hRO, hb⟩ := (mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ R').1 hR'
    have hl := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hR').1
    rw [restrictIdeal_eq_spanIn hV hρ hX J hl hb, hG.2 R hRO]
    exact spanIn_residueImageSet_spanIn hb.2.1 hb.2.2.1 (fun x hx => hOξ (hG.1 hx))

theorem isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    (hξX : ξ ∈ X) (R : Subalgebra k K) (hR : R ∈ X) (hRξ : R ≤ ξ) :
    IsLocalSubalgebra (residueImage ρ R) ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ (∃ R' ∈ restrictSpace X ρ, LiesOverInClosure X ρ R' R) ∧
    (IsNormal (residueImage ρ R) → ∀ R', (R' ∈ restrictSpace X ρ ∧ LiesOverInClosure X ρ R' R) ↔ R' = residueImage ρ R) ∧
    ∀ R₁ ∈ X, R ≤ R₁ → R₁ ≤ ξ → residueImage ρ R₁ ∈ spec (residueImage ρ R) := by
  have hRl := isLocalSubalgebra_of_mem hV hX hR
  have hl := isLocalSubalgebra_map hρ hRξ hRl
  refine ⟨hl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
    have hAξ : A ≤ ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRA).trans hRξ
    have hξA := hV.chart_mem hX hAX hξX hAξ
    exact ⟨residueImage ρ A, fg_map hA.1 hAξ, isFractionField_map hρ hξA, map_mem_spec_map hρ hRξ hRA⟩
  · obtain ⟨O', hO', hd⟩ := hB.val_ex hl
    have hNO : GlobalPresentations.normalization (residueImage ρ R) ≤ O' := normalization_le_of_isValuation hB hO' hd.1
    obtain ⟨R', ⟨hs, hd'⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates (hB.val hO').1 hNO
    have hle : residueImage ρ R ≤ R' := (le_normalization hB _).trans (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hs).2.1
    have hb : LiesOverInClosure X ρ R' R := ⟨hR, hRξ, hle, fun x hx =>
      ⟨hle hx.1, fun hu => (hd.2 hx).2 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hd'.1 hu)⟩⟩
    exact ⟨R', ⟨R, hb, hs⟩, hb⟩
  · intro hn R'
    constructor
    · rintro ⟨⟨R₀, hb₀, hs₀⟩, hb⟩
      have hR'l := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hs₀).1
      have e := liesOverInClosure_unique hV hρ hX hR'l hb₀ hb
      subst e
      rw [normalization_eq_self_of_normal hB hn] at hs₀
      obtain ⟨_, -, hu⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hR'l hb.2.2.1
      rw [hu R' ⟨hs₀, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl R'⟩, hu _ ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_self hl, hb.2.2⟩]
    · rintro rfl
      have hb : LiesOverInClosure X ρ (residueImage ρ R) R := ⟨hR, hRξ, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl _⟩
      refine ⟨⟨R, hb, ?_⟩, hb⟩
      rw [normalization_eq_self_of_normal hB hn]
      exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_self hl
  · intro R₁ hR₁ h1 h2
    exact map_mem_spec_map hρ h2 ((hV.gen hX hR).2 ⟨hR₁, h1⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end RestrictIdeal

end RestrictIdeal

section ColonIdeal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_isUnitIn_mem_ideal_of_forall_dominates (hB : SubalgebraSpecProperties k) {A N C : Subalgebra k L} (hAN : A ≤ N)
    (hint : ∀ n ∈ N, IsIntegral A n) (hC : C ∈ spec A) (I : Ideal N)
    (hI : ∀ Q : Ideal N, Q.IsPrime → Dominates (localizationAt N Q) C → ¬ I ≤ Q) :
    ∃ m : A, IsUnitIn C (m : L) ∧ Subalgebra.inclusion hAN m ∈ I := by
  by_contra H
  push_neg at H
  have hAC := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hC
  obtain ⟨p, hp, hpu, -, -⟩ := hB.atPrime hAC hC
  letI : Algebra A N := (Subalgebra.inclusion hAN).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral A N := ⟨fun n => by
    let g : N →ₐ[A] L :=
      { toFun := fun n => (n : L), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff g Subtype.val_injective).1 (hint n n.2)⟩
  haveI := hp
  have hcomap : I.comap (algebraMap A N) ≤ p := by
    intro a ha
    rw [hpu]
    intro hu
    exact H a hu ha
  obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I hcomap
  have hQm : ∀ a : A, Subalgebra.inclusion hAN a ∈ Q ↔ ¬ IsUnitIn C (a : L) := by
    intro a
    rw [← hpu, ← hQp, Ideal.mem_comap]
    rfl
  have hl := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hC).2
  have hfr : ∀ x ∈ C, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn C b ∧ x = a / b ∧ x ∈ localizationAt N Q ∧
      IsUnitIn (localizationAt N Q) b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
    have hbQ : Subalgebra.inclusion hAN ⟨b, hb⟩ ∉ Q := fun h => (hQm ⟨b, hb⟩).1 h hbu
    have hbu' : IsUnitIn (localizationAt N Q) b := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ (Subalgebra.inclusion hAN ⟨b, hb⟩)).2 hbQ
    refine ⟨a, ha, b, hb, hbu, rfl, ?_, hbu'⟩
    rw [div_eq_mul_inv]
    exact (localizationAt N Q).mul_mem (Algebra.subset_adjoin (Or.inl (hAN ha))) hbu'.2.2
  refine hI Q hQ ⟨fun x hx => by obtain ⟨-, -, -, -, -, -, h, -⟩ := hfr x hx; exact h, fun x hx => ?_⟩ hIQ
  obtain ⟨a, ha, b, hb, hbu, rfl, hmem, hbu'⟩ := hfr x hx.1
  refine ⟨hmem, fun hu => ?_⟩
  have hau : ¬ IsUnitIn C a := fun h => hx.2 (by
    rw [div_eq_mul_inv]; exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul h (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv hbu))
  have haQ : Subalgebra.inclusion hAN ⟨a, ha⟩ ∈ Q := (hQm ⟨a, ha⟩).2 hau
  have h2 : IsUnitIn (localizationAt N Q) (a / b * b) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hu hbu'
  rw [div_mul_cancel₀ _ hbu.2.1] at h2
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ _).1 h2 haQ
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem spanIn_subset {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {S : Set L} (h : S ⊆ R) :
    spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => show (r : L) * x ∈ R; exact R.mul_mem r.2 hx

theorem spanIn_one {L : Type u} [Field L] [Algebra k L] (R : Subalgebra k L) :
    spanIn R {1} = (R : Set L) := by
  ext x
  constructor
  · exact fun hx => spanIn_subset (Set.singleton_subset_iff.2 R.one_mem) hx
  · intro hx
    have := mul_mem_spanIn (S := {1}) hx (Submodule.subset_span rfl)
    rwa [mul_one] at this

theorem preimageIdeal_of_not_le {X : BirationalSpace k K} {J' : IdealSheaf k K'} {R : Subalgebra k K} (hR : ¬ R ≤ ξ) :
    preimageIdeal X ρ J' R = (R : Set K) := by
  ext f
  constructor
  · exact fun hf => hf.1
  · exact fun hf => ⟨hf, fun _ _ _ hb => absurd hb.2.1 hR⟩

theorem exists_isUnitIn_not_isUnitIn_of_not_le {O R : Subalgebra k K} (hOξ : O ≤ ξ) (hl : IsLocalizationOf O R) (hR : ¬ R ≤ ξ) :
    ∃ b ∈ O, IsUnitIn R b ∧ ¬ IsUnitIn ξ b := by
  by_contra H
  push_neg at H
  apply hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
  have hbξ := H b hb hbu
  rw [div_eq_mul_inv]
  exact ξ.mul_mem (hOξ ha) hbξ.2.2

theorem exists_residue_eq_mul_of_isUnitIn (hρ : IsResidueMap ξ ρ) {O R : Subalgebra k K} (hRξ : R ≤ ξ) (hl : IsLocalizationOf O R) {m : K'}
    (hmu : IsUnitIn (residueImage ρ R) m) : ∃ t c : ξ, (t : K) ∈ O ∧ (c : K) ∈ O ∧ IsUnitIn R (t : K) ∧ ρ t = m * ρ c := by
  obtain ⟨r, hr, hre⟩ := mem_map.1 hmu.2.2
  obtain ⟨c, hc, t, ht, htu, hrct⟩ := hl.2 r hr
  let t' : ξ := ⟨t, hRξ (hl.1 ht)⟩
  let c' : ξ := ⟨c, hRξ (hl.1 hc)⟩
  have e : r * t' = c' := Subtype.ext (by
    show (r : K) * t = c
    rw [hrct]; field_simp [htu.2.1])
  have e2 : ρ r * ρ t' = ρ c' := by rw [← map_mul, e]
  rw [hre] at e2
  refine ⟨t', c', ht, hc, htu, ?_⟩
  rw [← e2, ← mul_assoc, mul_inv_cancel₀ hmu.2.1, one_mul]

def colonIdeal {L : Type u} [Field L] [Algebra k L] (N : Subalgebra k L) (T : Set L) (y : L) : Ideal N where
  carrier := {n | (n : L) * y ∈ spanIn N T}
  add_mem' {a b} ha hb := by
    show ((a : L) + b) * y ∈ spanIn N T
    rw [add_mul]; exact (Submodule.span N T).add_mem ha hb
  zero_mem' := by
    show (0 : L) * y ∈ spanIn N T
    rw [zero_mul]; exact (Submodule.span N T).zero_mem
  smul_mem' c x hx := by
    show ((c : L) * x) * y ∈ spanIn N T
    rw [mul_assoc]; exact mul_mem_spanIn c.2 hx

end

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end ColonIdeal

section PreimageIdealCoherence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isGeneratedOn_preimageIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O)
    (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) (J' : IdealSheaf k K') (hJ : IsCoherentIdeal (restrictSpace X ρ) J') :
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} := by
  have hNc := (mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ).2
  have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
  have hNX : spec (GlobalPresentations.normalization (residueImage ρ O)) ⊆ restrictSpace X ρ := fun R' h => ((hiff R').1 h).1
  obtain ⟨T, -, hTN, -, hTe⟩ := hJ _ hNc hNX
  have hsec : sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J' = spanIn (GlobalPresentations.normalization (residueImage ρ O)) T :=
    (hI.sec_gen ⟨hTN, hTe⟩).1
  refine ⟨fun f hf => hf.1, fun R hRO => ?_⟩
  have hRl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hRO
  have hS0R : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} ⊆ (R : Set K) :=
    fun f hf => hRl.2.1 hf.1
  by_cases hRξ : R ≤ ξ
  swap
  · rw [preimageIdeal_of_not_le hRξ]
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbO, hbu, hbξ⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hOξ hRl.2 hRξ
      have hbS : b ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} := by
        refine ⟨hbO, fun h => ?_⟩
        have : ρ ⟨b, h⟩ = 0 := (hρ.2 _).2 hbξ
        rw [this, hsec]
        exact (Submodule.span _ T).zero_mem
      have := mul_mem_spanIn (R.mul_mem hx hbu.2.2) (Submodule.subset_span hbS)
      rwa [mul_assoc, inv_mul_cancel₀ hbu.2.1, mul_one] at this
    · exact fun hx => spanIn_subset hS0R hx
  ext x
  constructor
  · rintro ⟨hxR, hx'⟩
    obtain ⟨a, haO, s, hsO, hsu, rfl⟩ := hRl.2.2 _ hxR
    let a' : ξ := ⟨a, hOξ haO⟩
    let s' : ξ := ⟨s, hOξ hsO⟩
    have hxξ : a / s ∈ ξ := hRξ hxR
    have haJ : ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)), LiesOverInClosure X ρ R' R → ρ a' ∈ spanIn R' T := by
      intro R' hR'N hb
      have h1 := hx' hxξ R' ((hiff R').1 hR'N).1 hb
      rw [hTe R' hR'N] at h1
      have e : ρ a' = ρ s' * ρ ⟨a / s, hxξ⟩ := by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        show a = s * (a / s)
        field_simp [hsu.2.1]
      rw [e]
      exact mul_mem_spanIn (hb.2.2.1 (apply_mem_map s' (hRl.2.1 hsO))) h1
    obtain ⟨m, hmu, hmI⟩ := exists_isUnitIn_mem_ideal_of_forall_dominates hB (le_normalization hB (residueImage ρ O)) (fun n hn => (mem_normalization_iff hB).1 hn)
      (map_mem_spec_map hρ hRξ hRO) (colonIdeal _ T (ρ a')) (by
        intro Q hQ hd hIQ
        have hR'N : localizationAt (GlobalPresentations.normalization (residueImage ρ O)) Q ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) := ⟨Q, hQ, rfl⟩
        have h1 := haJ _ hR'N ⟨hOX hRO, hRξ, hd⟩
        obtain ⟨b, hbN, hbu, hbm⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spanIn_iff_of_isLocalizationOf (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalizationOf_localizationAt hQ)).1 h1
        have hbI : (⟨b, hbN⟩ : GlobalPresentations.normalization (residueImage ρ O)) ∈ colonIdeal _ T (ρ a') := hbm
        exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ ⟨b, hbN⟩).1 hbu (hIQ hbI))
    have hmI' : (m : K') * ρ a' ∈ spanIn (GlobalPresentations.normalization (residueImage ρ O)) T := hmI
    obtain ⟨t, c, htO, hcO, htu, hte⟩ := exists_residue_eq_mul_of_isUnitIn hρ hRξ hRl.2 hmu
    have htS : (t : K) * a ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} := by
      refine ⟨O.mul_mem htO haO, fun h => ?_⟩
      have e : ρ ⟨(t : K) * a, h⟩ = ρ t * ρ a' := by rw [← map_mul]; rfl
      have e2 : ρ t * ρ a' = ρ c * ((m : K') * ρ a') := by rw [hte]; ring
      rw [e, e2, hsec]
      exact mul_mem_spanIn (le_normalization hB _ (apply_mem_map c hcO)) hmI'
    have hts : IsUnitIn R ((t : K) * s) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul htu hsu
    have := mul_mem_spanIn hts.2.2 (Submodule.subset_span htS)
    have e : ((t : K) * s)⁻¹ * ((t : K) * a) = a / s := by
      field_simp [htu.2.1, hsu.2.1]
    rwa [e] at this
  · intro hx
    refine ⟨spanIn_subset hS0R hx, fun h R' hR' hb => ?_⟩
    have hR'N := (hiff R').2 ⟨hR', R, hRO, hb⟩
    rw [hTe R' hR'N]
    have hsub : residueImageSet ρ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} ⊆
        spanIn R' T := by
      rintro z ⟨f, hf, rfl⟩
      rw [← hTe R' hR'N]
      exact (hf.2 f.2).2 R' hR'N
    obtain ⟨_, hz⟩ := exists_residue_mem_spanIn_of_mem_spanIn hRξ hb.2.2.1 (by exact fun f hf => hOξ hf.1) hsub hx
    exact hz

theorem isCoherentIdeal_preimageIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) (J' : IdealSheaf k K') (hJ : IsCoherentIdeal (restrictSpace X ρ) J') :
    IsCoherentIdeal X (preimageIdeal X ρ J') := by
  apply hI.loc
  intro R hR
  by_cases hRξ : R ≤ ξ
  · obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
    have hOξ : O ≤ ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRO).trans hRξ
    refine ⟨O, _, hO, hRO, isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ, ?_⟩
    have hcN := mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ
    have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
    have hNX : spec (GlobalPresentations.normalization (residueImage ρ O)) ⊆ restrictSpace X ρ := fun R' h => ((hiff R').1 h).1
    obtain ⟨T, -, hTN, ⟨t, htT, ht0⟩, hTe⟩ := hJ _ hcN.2 hNX
    have hsec : sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J' = spanIn (GlobalPresentations.normalization (residueImage ρ O)) T :=
      (hI.sec_gen ⟨hTN, hTe⟩).1
    obtain ⟨a', ha', b', hb', hb0, hab⟩ := isFractionField_map hρ hcN.1 t
    have ha'S : a' ∈ spanIn (GlobalPresentations.normalization (residueImage ρ O)) T := by
      have := mul_mem_spanIn (le_normalization hB _ hb') (Submodule.subset_span htT : t ∈ spanIn _ T)
      rwa [hab, mul_div_cancel₀ _ hb0] at this
    obtain ⟨f, hfO, rfl⟩ := mem_map.1 ha'
    refine ⟨f, ⟨hfO, fun h => ?_⟩, fun hf0 => ?_⟩
    · rw [hsec]; exact ha'S
    · have : f = 0 := Subtype.ext hf0
      rw [this, map_zero, zero_div] at hab
      exact ht0 hab
  · have hne : ξ ≠ ⊤ := fun h => hRξ (h ▸ le_top)
    obtain ⟨-, hop⟩ := hI.closure hX hξX hne
    obtain ⟨A, hA, hRA, hAsub⟩ := hop.2 R ⟨hR, hRξ⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [preimageIdeal_of_not_le (hAsub hR₁).2, spanIn_one]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end PreimageIdealCoherence

section ClosureNormalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem closureNormalizationProperties_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hN : NormalizationFinite k) : ClosureNormalizationProperties k := by
  intro K K' _ _ _ _ X ξ ρ hX hξX hρ
  refine ⟨isNormalSeparatedVariety_restrictSpace hB hV hN hρ hX hξX,
    fun R' R₁ R₂ hR' h1 h2 => liesOverInClosure_unique hV hρ hX hR' h1 h2,
    fun R hR hRξ => isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage hB hV hρ hX hξX R hR hRξ,
    fun O hO hOX hOξ => ?_,
    fun J R' R hR' hb => restrictIdeal_eq_spanIn hV hρ hX J hR' hb,
    fun J' hJ => ⟨isCoherentIdeal_preimageIdeal hB hV hI hN hρ hX hξX J' hJ,
      fun O hO hOX hOξ => isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ⟩⟩
  have hc := mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ
  exact ⟨hc.1, hc.2, mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ,
    fun J S hG => isGeneratedOn_restrictIdeal hB hV hN hρ hX hξX hO hOX hOξ J S hG⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem closureNormalizationProperties_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k)
    (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) :
    ClosureNormalizationProperties k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties.closureNormalizationProperties_of_normalizationFinite hB hV hI hN

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end ClosureNormalization
