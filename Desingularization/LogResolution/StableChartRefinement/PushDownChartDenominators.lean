module

public import Desingularization.LogResolution.StableChartRefinement.AdjoinImageGenerators

@[expose] public section

section ChartQuotients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem inj {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) : Function.Injective φ := φ.toRingHom.injective

theorem exists_eq_div_of_mem_chart (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {x : Ω} (hx : x ∈ Z.R₁.R) :
    ∃ n ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ∃ d ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀),
      ‖Z.Qb d‖ = 1 ∧ x = Z.Qb n / Z.Qb d := by
  have hx' : x ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
    rw [← hG]; exact hx
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx'
  obtain ⟨n, hn, rfl⟩ := exists_apply_eq_of_mem_adjoin_image hg
  obtain ⟨d, hd, rfl⟩ := exists_apply_eq_of_mem_adjoin_image hh
  refine ⟨n, hn, d, hd, ?_, rfl⟩
  have : ‖Z.Qb d‖₊ = 1 := hw
  simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this

theorem exists_eq_div_of_extendedPoint_mem_chart (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {t : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (ht : Z.Qb t ∈ Z.R₁.R) :
    ∃ n ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ∃ d ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀),
      ‖Z.Qb d‖ = 1 ∧ t = n / d := by
  obtain ⟨n, hn, d, hd, h1, he⟩ := exists_eq_div_of_mem_chart Z hG ht
  refine ⟨n, hn, d, hd, h1, inj Z.Qb ?_⟩
  rw [he, map_div₀]

theorem apply_div_mem_centerRing_of_norm_eq_one (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : IsImageCenterChart Z H₀ ϑ C') {n d : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hn : n ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) (hd : d ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))
    (h1 : ‖ϑ d‖ = 1) : ϑ (n / d) ∈ C'.R := by
  have : ϑ (n / d) ∈ (C'.R : Set Ω) := by
    rw [hR.1, map_div₀]
    refine ⟨ϑ n, apply_mem_adjoin_image ϑ hn, ϑ d, apply_mem_adjoin_image ϑ hd, ?_, rfl⟩
    rw [normValuation_apply]; exact NNReal.eq (by simpa using h1)
  exact this

theorem apply_mem_centerRing_of_mem_adjoin (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : IsImageCenterChart Z H₀ ϑ C') {n : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hn : n ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) : ϑ n ∈ C'.R := by
  have := apply_div_mem_centerRing_of_norm_eq_one Z hR hn (one_mem _) (by simp)
  simpa using this

theorem isMonomial_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖ = 1) : C.IsMonomial e :=
  ⟨e, he, by rw [normValuation_apply]; exact NNReal.eq (by simpa using h1), 0, by simp⟩

theorem isMonomial_mul {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) :
    C.IsMonomial (f * g) := by
  obtain ⟨e, he, he1, α, rfl⟩ := hf
  obtain ⟨e', he', he1', α', rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], α + α', ?_⟩
  have hx0 : ∀ i, C.x i ≠ 0 := fun i => C.valIndep.1 i
  simp only [Pi.add_apply, zpow_add₀ (hx0 _), Finset.prod_mul_distrib]
  ring

theorem isMonomial_pow {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (m : ℕ) : C.IsMonomial (f ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isMonomial_of_norm_eq_one C (one_mem _) (by simp)
  | succ m ih => rw [pow_succ]; exact isMonomial_mul C ih hf

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ChartQuotients

section AdjoinVariablesDenominators

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem hasMonomialDenominators_map_adjoinVars (Z : GaussExtension Y) :
    Z.R₁.HasMonomialDenominators (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb) := by
  have h := Z.den
  have hA : adjoinVars Z = Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) := by
    show Z.A₁ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z)) = _
    rw [range_variables]
  rw [hA]
  exact h

theorem exists_finset_adjoinVars_le_adjoin_groundUnion (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) : ∃ T : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
    (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val ≤ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg T) ∧
    ∀ t ∈ T, (t : Ω) ∈ adjoinVars Z := by
  have hA := (isAffineModel_adjoinVars hB Z).1
  obtain ⟨s, hs⟩ := hA.exists_finset_eq_adjoin_union
  have hsA : ∀ y ∈ s, y ∈ adjoinVars Z := fun y hy => by
    rw [hs]
    exact Algebra.subset_adjoin (Or.inr hy)
  have hmem : ∀ y ∈ s, ∃ t : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (t : Ω) = y :=
    fun y hy => ⟨⟨y, hA.le_toSubalgebra (hsA y hy)⟩, rfl⟩
  choose! t ht using hmem
  refine ⟨s.image t, ?_, ?_⟩
  · have hle : adjoinVars Z ≤
        (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg (s.image t))).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
      rw [hs]
      apply Algebra.adjoin_le
      rintro y (hy | hy)
      · exact Subalgebra.mem_map.2 ⟨⟨y, ground_mem_adjoinTuple Z y hy⟩, Algebra.subset_adjoin (Or.inl hy), rfl⟩
      · exact Subalgebra.mem_map.2
          ⟨t y, Algebra.subset_adjoin (Or.inr (Finset.mem_image_of_mem _ hy)), ht y hy⟩
    intro d hd
    obtain ⟨z, hz, hzd⟩ := Subalgebra.mem_map.1 (hle hd)
    have hzd' : z = d := Subtype.ext hzd
    rw [← hzd']
    exact hz
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [ht y hy]
    exact hsA y hy

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end AdjoinVariablesDenominators

section UnitDivMonomialDenominator

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_denominator_eq_unit_div_mul_monomial (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) :
    ∀ h ∈ H₀, ∃ β ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val, h * β ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val ∧
      ∃ ne ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ∃ de ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀),
        ‖Z.Qb ne‖ = 1 ∧ ‖Z.Qb de‖ = 1 ∧ ∃ α : Fin Z.R₁.r → ℤ, Z.Qb β = Z.Qb ne / Z.Qb de * ∏ j, Z.R₁.x j ^ α j := by
  intro h hh
  obtain ⟨b, hb, hmono, hbm⟩ := (hasMonomialDenominators_map_adjoinVars Z).2 (Z.Qb h) (mem_chart_of_mem_adjoin_image Z hG (Algebra.subset_adjoin ⟨h, Or.inr hh, rfl⟩))
  obtain ⟨β, hβ, rfl⟩ := Subalgebra.mem_map.1 hb
  obtain ⟨δ, hδ, hδe⟩ := Subalgebra.mem_map.1 hbm
  have hhβ : h * β = δ := inj Z.Qb (by rw [map_mul]; exact hδe.symm)
  obtain ⟨e, he, he1, α, heq⟩ := hmono
  obtain ⟨ne, hne, de, hde, hd1, rfl⟩ := exists_eq_div_of_mem_chart Z hG he
  have hn1 : ‖Z.Qb ne‖ = 1 := by
    have : ‖Z.Qb ne / Z.Qb de‖₊ = 1 := he1
    have h2 : ‖Z.Qb ne / Z.Qb de‖ = 1 := by simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    rwa [norm_div, hd1, div_one] at h2
  exact ⟨β, hβ, hhβ ▸ hδ, ne, hne, de, hde, hn1, hd1, α, heq⟩

theorem isMonomial_apply_of_eq_unit_div_mul_monomial (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : IsImageCenterChart Z H₀ ϑ C') (hX : HasTransportedParams Z ϑ C') {β ne de : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hne : ne ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))
    (hde : de ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) (hn1 : ‖ϑ ne‖ = 1) (hd1 : ‖ϑ de‖ = 1)
    (α : Fin Z.R₁.r → ℤ) (heq : Z.Qb β = Z.Qb ne / Z.Qb de * ∏ j, Z.R₁.x j ^ α j) : C'.IsMonomial (ϑ β) := by
  obtain ⟨hr, hx⟩ := hX
  choose f hf using hx
  have hprod : ∏ j, Z.R₁.x j ^ α j = Z.Qb (∏ i, f i ^ α (Fin.cast hr i)) := by
    rw [map_prod]
    simp only [map_zpow₀, (hf _).1]
    exact (Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)).symm
  have hβ : β = ne / de * ∏ i, f i ^ α (Fin.cast hr i) := by
    apply inj Z.Qb; rw [heq, hprod, map_mul, map_div₀]
  refine ⟨ϑ (ne / de), apply_div_mem_centerRing_of_norm_eq_one Z hR hne hde hd1, ?_, fun i => α (Fin.cast hr i), ?_⟩
  · rw [normValuation_apply]; apply NNReal.eq; simp [map_div₀, hn1, hd1]
  · rw [hβ, map_mul, map_prod]; simp only [map_zpow₀, (hf _).2]

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitDivMonomialDenominator

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem pushDownChart_denOver : PushedChartDenOver (X := X) (Y := Y) := by
  intro Z _j _hj hZ H₀ hG
  obtain ⟨T, hDT, hTA⟩ := exists_finset_adjoinVars_le_adjoin_groundUnion hZ.1 Z
  have ht : ∀ t ∈ T, ∃ n ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀),
      ∃ d ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ‖Z.Qb d‖ = 1 ∧ t = n / d :=
    fun t htT => exists_eq_div_of_extendedPoint_mem_chart Z hG ((hasMonomialDenominators_map_adjoinVars Z).1 (Subalgebra.mem_map.2 ⟨t, hTA t htT, rfl⟩))
  choose! nt hnt dt hdt hdt1 htq using ht
  choose! β hβ hhβ ne hne de hde hne1 hde1 α hα using exists_denominator_eq_unit_div_mul_monomial Z hG
  refine ⟨T.image dt ∪ H₀.image ne ∪ H₀.image de, fun c ϑ hT hK C' hR hX => ?_⟩
  have kdt : ∀ t ∈ T, ‖ϑ (dt t)‖ = 1 := fun t h =>
    (hK _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))).trans (hdt1 t h)
  have kne : ∀ h ∈ H₀, ‖ϑ (ne h)‖ = 1 := fun t h =>
    (hK _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))).trans (hne1 t h)
  have kde : ∀ h ∈ H₀, ‖ϑ (de h)‖ = 1 := fun t h =>
    (hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))).trans (hde1 t h)
  have hmono : ∀ h ∈ H₀, C'.IsMonomial (ϑ (β h)) := fun h hh =>
    isMonomial_apply_of_eq_unit_div_mul_monomial Z hR hX (hne h hh) (hde h hh) (kne h hh) (kde h hh) (α h) (hα h hh)
  set P := ∏ h ∈ H₀, β h with hPdef
  have hP : P ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := prod_mem (fun h hh => hβ h hh)
  have hPm : C'.IsMonomial (ϑ P) := by
    rw [hPdef, map_prod]
    exact Finset.prod_induction _ C'.IsMonomial (fun _ _ => isMonomial_mul C') (isMonomial_of_norm_eq_one C' (one_mem _) (by simp)) hmono
  have hpow : ∀ x ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ∃ m : ℕ,
      x * P ^ m ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, mul_one]; exact (isAffineModel_adjoinVars hZ.1 Z).1.ground_subset _ hx⟩
      refine ⟨1, ?_⟩
      rw [pow_one, hPdef, ← Finset.mul_prod_erase H₀ β hx, ← mul_assoc]
      exact mul_mem (hhβ x hx) (prod_mem (fun h hh => hβ h (Finset.mem_of_mem_erase hh)))
    | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨mx, hmx⟩ := hx
      obtain ⟨my, hmy⟩ := hy
      refine ⟨mx + my, ?_⟩
      have : (x + y) * P ^ (mx + my) = (x * P ^ mx) * P ^ my + (y * P ^ my) * P ^ mx := by ring
      rw [this]; exact add_mem (mul_mem hmx (pow_mem hP _)) (mul_mem hmy (pow_mem hP _))
    | mul x y _ _ hx hy =>
      obtain ⟨mx, hmx⟩ := hx
      obtain ⟨my, hmy⟩ := hy
      refine ⟨mx + my, ?_⟩
      have : (x * y) * P ^ (mx + my) = (x * P ^ mx) * (y * P ^ my) := by ring
      rw [this]; exact mul_mem hmx hmy
  constructor
  · intro z hz
    obtain ⟨d, hd, rfl⟩ := Subalgebra.mem_map.1 hz
    have hle : (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg T)).map ϑ ≤ C'.R := by
      rw [← adjoin_image_eq_map]
      apply Algebra.adjoin_le
      rintro _ ⟨t, htT | htT, rfl⟩
      · exact apply_mem_centerRing_of_mem_adjoin Z hR (Algebra.subset_adjoin (Or.inl htT))
      rw [htq t htT]
      exact apply_div_mem_centerRing_of_norm_eq_one Z hR (hnt t htT) (hdt t htT) (kdt t htT)
    exact hle (Subalgebra.mem_map.2 ⟨d, hDT hd, rfl⟩)
  · intro f hf
    have hf' : f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
      rw [← hR.1]; exact hf
    obtain ⟨g, hg, h', hh', hw, rfl⟩ := hf'
    obtain ⟨nn, hnn, rfl⟩ := exists_apply_eq_of_mem_adjoin_image hg
    obtain ⟨dd, hdd, rfl⟩ := exists_apply_eq_of_mem_adjoin_image hh'
    have hdd1 : ‖ϑ dd‖ = 1 := by
      have : ‖ϑ dd‖₊ = 1 := hw
      simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    have hdd0 : ϑ dd ≠ 0 := by intro h0; rw [h0] at hdd1; simp at hdd1
    obtain ⟨mn, hmn⟩ := hpow nn hnn
    obtain ⟨md, hmd⟩ := hpow dd hdd
    refine ⟨ϑ (dd * P ^ md * P ^ mn), Subalgebra.mem_map.2 ⟨_, mul_mem hmd (pow_mem hP _), rfl⟩, ?_, ?_⟩
    · rw [map_mul, map_mul, map_pow, map_pow]
      exact isMonomial_mul C' (isMonomial_mul C' (isMonomial_of_norm_eq_one C' (apply_mem_centerRing_of_mem_adjoin Z hR hdd) hdd1) (isMonomial_pow C' hPm md)) (isMonomial_pow C' hPm mn)
    · refine Subalgebra.mem_map.2 ⟨nn * P ^ mn * P ^ md, mul_mem hmn (pow_mem hP _), ?_⟩
      simp only [map_mul, map_pow]
      field_simp

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
