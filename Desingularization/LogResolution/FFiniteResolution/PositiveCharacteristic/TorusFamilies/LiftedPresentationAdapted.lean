module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt

@[expose] public section

section CubeAlgebraAdjoinRange

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact _root_.isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, ?_, ?_⟩
    · intro h0; apply h1.2.1; simp [h0]
    · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h1.2.2
  · right
    refine ⟨?_, ?_, ?_⟩
    · show i (1 - x) ∈ R'; rw [map_sub, map_one]; exact h1.1
    · intro h0; apply h1.2.1; rw [← map_one i, ← map_sub, h0, map_zero]
    · show i (1 - x)⁻¹ ∈ R'; rw [map_inv₀, map_sub, map_one]; exact h1.2.2

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem dominates_comap (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hxU⟩
  refine ⟨h.1 ⟨x, hxR, rfl⟩, ?_⟩
  intro hU
  have h2 : i x ∈ nonUnitsIn (R.map i) := by
    refine ⟨⟨x, hxR, rfl⟩, ?_⟩
    rintro ⟨_, hx0, ⟨y, hy, hyx⟩⟩
    apply hxU
    refine ⟨hxR, ?_, ?_⟩
    · intro h0; apply hx0; simp [h0]
    · have : y = x⁻¹ := by
        apply i.toRingHom.injective
        show i y = i x⁻¹
        rw [map_inv₀]; exact hyx
      rw [← this]; exact hy
  exact (h.2 h2).2 ⟨hU.1, by intro h0; apply hU.2.1; exact (map_eq_zero_iff i i.toRingHom.injective).mp h0,
    by rw [← map_inv₀]; exact hU.2.2⟩

variable {ι : Type}

def cubeAlgebra (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = GlobalPresentations.normalization (cubeAlgebra i A g v N) := rfl

theorem cubeAlgebra_eq_adjoin (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
    (hT : Algebra.adjoin k T = A) :
    cubeAlgebra i A g v N = Algebra.adjoin k (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
  unfold cubeAlgebra
  rw [← hT, AlgHom.map_adjoin]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · apply Algebra.adjoin_mono
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (Algebra.subset_adjoin hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem cubeAlgebra_fg [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hA : A.FG) : (cubeAlgebra i A g v N).FG := by
  obtain ⟨T, hTf, hT⟩ := Subalgebra.fg_def.mp hA
  rw [Subalgebra.fg_def]
  exact ⟨_, ((hTf.image _).union (Set.finite_range _)).union (Set.finite_range _),
    (cubeAlgebra_eq_adjoin i A g v N T hT).symm⟩

def fractionSubalgebra (B : Subalgebra k K') : Subalgebra k K' where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' := by
    intro c
    exact ⟨algebraMap k K' c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero, by rw [div_one]⟩

theorem inv_mem_fractionSubalgebra (B : Subalgebra k K') {x : K'} (hx : x ∈ fractionSubalgebra B) : x⁻¹ ∈ fractionSubalgebra B := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
  · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem isFractionSubalgebra_cubeAlgebra (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra (cubeAlgebra i A g v N) := by
  intro x
  let F := (fractionSubalgebra (cubeAlgebra i A g v N)).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
      refine ⟨i p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)), i q,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), ?_, by rw [map_div₀]⟩
      intro h0; exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (cubeAlgebra i A g v N).one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem adjoin_range_union_eq_top (i : K →ₐ[k] K') (A : Subalgebra k K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : IsFractionSubalgebra A) :
    IntermediateField.adjoin k (Set.range (fun a : A => i a) ∪ Set.range v) = ⊤ := by
  rw [eq_top_iff, ← hQ.2.2, IntermediateField.adjoin_le_iff]
  rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
    rw [map_div₀]
    exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨p, hp⟩, rfl⟩))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨q, hq⟩, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end CubeAlgebraAdjoinRange

section LiftedPresentation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem mapCoeffs_eq_map {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    mapCoeffs i F = MvPowerSeries.map (i : K →+* K') F := by
  ext d
  rw [coeff_map, coeff_mapCoeffs]
  rfl

theorem constantCoeff_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    constantCoeff (mapCoeffs i F) = i (constantCoeff F) := by
  rw [mapCoeffs_eq_map]
  simp

theorem mapCoeffs_C {σ : Type} (i : K →ₐ[k] K') (x : K) : mapCoeffs i (C x : MvPowerSeries σ K) = C (i x) := by
  rw [mapCoeffs_eq_map]
  simp

noncomputable def mapSeriesHom {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) :
    K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  { (MvPowerSeries.map (i : K →+* K')).comp (τ : K →+* MvPowerSeries σ K) with
    commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot (k := k) _ }

theorem mapSeriesHom_apply {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (f : K) :
    mapSeriesHom i τ f = mapCoeffs i (τ f) := by
  rw [mapCoeffs_eq_map]
  rfl

theorem exists_isConstantCoeffSection_extension (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation k K) :
    ∃ τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin p.N) K', IsConstantCoeffSection τ' ∧ (∀ f, τ' (i f) = mapCoeffs i (p.τ f)) ∧
      ∀ a, τ' (v a) = C (v a) := by
  obtain ⟨τ', h1, h2, h3⟩ := hPowerSeriesHomExt.ext i v (mapSeriesHom i p.τ) (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by rw [mapSeriesHom_apply, constantCoeff_mapCoeffs, p.id0]) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, mapSeriesHom_apply], h3⟩

noncomputable def liftPres (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) : LocalPresentation k K' where
  N := p.N
  τ := Classical.choose (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)
  id0 := (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).1
  T := i p.T
  ε := p.ε
  apply_radius := by rw [(Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).2.1, p.apply_radius, mapCoeffs_C]

section
variable (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation k K)

theorem liftPres_radius : (liftPres hPowerSeriesHomExt i v N hQ p).T = i p.T := rfl
theorem liftPres_expansion_map (f : K) : (liftPres hPowerSeriesHomExt i v N hQ p).τ (i f) = mapCoeffs i (p.τ f) :=
  (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).2.1 f
theorem liftPres_expansion_var (a : ι) : (liftPres hPowerSeriesHomExt i v N hQ p).τ (v a) = C (v a) :=
  (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).2.2 a
theorem isConstantCoeffSection_liftPres : IsConstantCoeffSection (liftPres hPowerSeriesHomExt i v N hQ p).τ :=
  (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).1

theorem liftPres_inducesFixingVariables : InducesFixingVariables i v p (liftPres hPowerSeriesHomExt i v N hQ p) := by
  refine ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, liftPres_expansion_var hPowerSeriesHomExt i v N hQ p⟩
  show coeff d ((liftPres hPowerSeriesHomExt i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
  rw [liftPres_expansion_map]
  change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
    i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
  rw [finCongr_refl]
  exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end LiftedPresentation

section LiftedPresentationInduces

section FormalGroupLaw

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def formalGroupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem formalGroupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) : HasSubst (formalGroupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold formalGroupLaw; split_ifs <;> simp)

theorem formalGroupLaw_map (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (formalGroupLaw n T ε j).map (i : K →+* K') = formalGroupLaw n (i T) ε j := by
  unfold formalGroupLaw; split_ifs <;> simp

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem compExpansion_map_eq_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (f : K) : compExpansion τ' τ' (i f) = mapCoeffs i (compExpansion τ τ f) := by
  ext d; rw [coeff_compExpansion, h, coeff_mapCoeffs, h, coeff_mapCoeffs, coeff_mapCoeffs, coeff_compExpansion]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := DFunLike.congr_fun h1 x; simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := DFunLike.congr_fun h2 x; simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this

theorem compExpansion_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
    (h₁ : τ₁ x = C x) (h₂ : τ₂ x = C x) : compExpansion τ₁ τ₂ x = C x := by
  classical
  ext d
  rw [coeff_compExpansion, h₂, coeff_C, coeff_C]
  by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [if_pos hd2, h₁, coeff_C]
    by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).2 ⟨hd1, hd2⟩)]
    · rw [if_neg hd1, if_neg (fun h => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).1)]
  · rw [if_neg hd2, map_zero, map_zero, if_neg (fun h => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).2)]

theorem compExpansion_eq_subst_formalGroupLaw (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, compExpansion τ τ f = subst (formalGroupLaw n T ε) (τ f)) (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, compExpansion τ' τ' f = subst (formalGroupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (formalGroupLaw_hasSubst n (i T) ε)).restrictScalars (⊥ : Subfield k)).comp τ'
  have hψ : ∀ f, ψ f = subst (formalGroupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have hagree : ∀ f ∈ Set.range i ∪ Set.range v, φ f = ψ f := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, compExpansion_map_eq_mapCoeffs i τ' τ hi a, hp a, hi, mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst (formalGroupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact formalGroupLaw_map i n T ε j
    · rw [hφ, hψ, hv, compExpansion_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (formalGroupLaw_hasSubst n (i T) ε), AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp
  have key := hPowerSeriesHomExtensionLaws.algHom_ext_of_eq_on_algebraMap (Set.range i ∪ Set.range v) φ ψ hQ2
    (fun c => hagree _ (Or.inl ⟨algebraMap k K c, i.commutes c⟩)) hagree
  intro f
  rw [← hφ, key, hψ]

theorem isGroupLaw_liftPres (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) (hp : p.IsGroupLaw) : (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).IsGroupLaw :=
  compExpansion_eq_subst_formalGroupLaw hSA hPowerSeriesHomExtensionLaws i v hQ.2.2 p.N p.τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ p.T p.ε hp (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ p)
    (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end FormalGroupLaw

section PrincipalCover

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton {R : Subalgebra k K} {t x : K} : x ∈ spanIn R {t} ↔ ∃ r ∈ R, x = r * t := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R S ⊆ spanIn R T := by
  unfold spanIn at *
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  spanIn_subset_of_subset_spanIn (h.trans (subset_spanIn R T))

theorem mem_integralClosureIdeal_of_mem_spanIn {R : Subalgebra k K} {I : Set K} {x : K} (h : x ∈ spanIn R I) : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  classical
  refine ⟨1, fun j => if j = 1 then -x else 0, one_pos, fun j => ?_, ?_⟩
  · dsimp only
    by_cases hj : j = 1
    · subst hj
      rw [if_pos rfl, pow_one]
      exact Submodule.neg_mem _ h
    · rw [if_neg hj]
      exact Submodule.zero_mem _
  · simp

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem pullback_eq_spanIn (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    (hl : IsLocalSubalgebra R) (J : IdealSheaf k K) : pullback X J R = spanIn R (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₁, hR₁, hd, hf⟩
    rw [hV.dom_eq hX hR₁ hR hl hd (dominates_refl R)] at hf
    exact hf
  · intro hf
    exact ⟨R, hR, dominates_refl R, hf⟩

theorem isLocalizationOf_localizationAway (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {h : K} (hh : h ∈ A) (h0 : h ≠ 0) :
    IsLocalizationOf A (localizationAway A h) := by
  refine ⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (hB.mem_away hh h0).mp hx
  have hhA : ∀ y ∈ A, y ∈ localizationAway A h := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  refine ⟨h ^ n * x, hn, h ^ n, A.pow_mem hh n, ⟨hhA _ (A.pow_mem hh n), pow_ne_zero _ h0, ?_⟩, ?_⟩
  · have hinv : h⁻¹ ∈ localizationAway A h := Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
    rw [← inv_pow]
    exact (localizationAway A h).pow_mem hinv n
  · field_simp

theorem exists_finite_principal_cover_of_isAffineChart (hB : SubalgebraSpecProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hI : IsCoherentIdeal X π)
    (hP : ∀ R ∈ X, GlobalPresentations.IsPrincipalAt π R) {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) (hAX : spec A ⊆ X) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ (∀ R ∈ spec A, ∃ h ∈ T, IsUnitIn R h) ∧
      ∀ h ∈ T, h ≠ 0 ∧ ∃ g ∈ localizationAway A h, g ≠ 0 ∧ ∀ R ∈ spec (localizationAway A h), π R = spanIn R {g} := by
  obtain ⟨S, hSf, hSA, ⟨f₀, hf₀S, hf₀⟩, hS⟩ := hI A hA hAX
  let G : Set K := {h | h ∈ A ∧ h ≠ 0 ∧ ∃ g ∈ localizationAway A h, g ≠ 0 ∧
    ∀ R ∈ spec (localizationAway A h), π R = spanIn R {g}}
  have hcov : ∀ R ∈ spec A, ∃ h ∈ G, IsUnitIn R h := by
    intro R hR
    obtain ⟨hRl, hRA⟩ := hB.spec_iff.mp hR
    obtain ⟨g₀, hg₀⟩ := hP R (hAX hR)
    have hS' : spanIn R S = spanIn R {g₀} := by rw [← hS R hR, hg₀]
    have hg₀0 : g₀ ≠ 0 := by
      rintro rfl
      have : f₀ ∈ spanIn R {(0 : K)} := hS' ▸ subset_spanIn R S hf₀S
      obtain ⟨r, _, hr⟩ := mem_spanIn_singleton.mp this
      exact hf₀ (by simp [hr])
    obtain ⟨t, htS, ht0, ht⟩ := hB.gen_of_princ hRl hg₀0 hS'
    have hT : {x | ∃ s ∈ S, x = s / t}.Finite := by
      have : {x | ∃ s ∈ S, x = s / t} = (fun s => s / t) '' S := by
        ext x
        simp [eq_comm]
      rw [this]
      exact hSf.image _
    have hTR : {x | ∃ s ∈ S, x = s / t} ⊆ R := by
      rintro _ ⟨s, hs, rfl⟩
      have : s ∈ spanIn R {t} := ht ▸ subset_spanIn R S hs
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp this
      rw [mul_div_assoc, div_self ht0, mul_one]
      exact hr
    obtain ⟨h, hhA, hhU, hsub⟩ := hB.spread hR hT hTR
    refine ⟨h, ⟨hhA, hhU.2.1, t, Algebra.subset_adjoin (Or.inl (hSA htS)), ht0, ?_⟩, hhU⟩
    intro R₂ hR₂
    have hR₂A : R₂ ∈ spec A :=
      ((hB.away_chart hA hhA hhU.2.1).2 ▸ hR₂ : R₂ ∈ {R ∈ spec A | IsUnitIn R h}).1
    rw [hS R₂ hR₂A]
    apply le_antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro s hs
      have hst : s / t ∈ localizationAway A h := hsub ⟨s, hs, rfl⟩
      have hle : localizationAway A h ≤ R₂ := (hB.spec_iff.mp hR₂).2.1
      exact mem_spanIn_singleton.mpr ⟨s / t, hle hst, by rw [div_mul_cancel₀ _ ht0]⟩
    · exact spanIn_mono (Set.singleton_subset_iff.mpr htS)
  obtain ⟨T', hT'G, hT'f, hT'⟩ := hB.qc hA (T := G) (fun h hh => hh.1)
  refine ⟨T', hT'f, fun h hh => (hT'G hh).1, fun R hR => hT' R hR (hcov R hR), fun h hh => ?_⟩
  exact (hT'G hh).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end PrincipalCover

section LiftedPresentationInduces

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

section
variable {L : Type u} [Field L] [Algebra k L] {σ : Type} {S : Subalgebra k L}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (hG : HasCoeffsIn (S : Set L) G) :
    HasCoeffsIn (S : Set L) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => S.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_C {x : L} (hx : x ∈ S) : HasCoeffsIn (S : Set L) (C x : MvPowerSeries σ L) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hx, S.zero_mem]

theorem hasCoeffsIn_one : HasCoeffsIn (S : Set L) (1 : MvPowerSeries σ L) := by
  rw [← map_one (C (σ := σ) (R := L))]
  exact hasCoeffsIn_C S.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (n : ℕ) : HasCoeffsIn (S : Set L) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

end

theorem isUnitMultiple_of_pullback_hasCoeffsIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hKp : PreservationProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K}
    {p : LocalPresentation k K} {A₁ : Subalgebra k K} (hA₁ : GlobalPresentations.IsAffineChart A₁) (hA₁X : spec A₁ ⊆ X) {g : K} (hg : g ∈ A₁)
    (hg0 : g ≠ 0) (hπ : ∀ R ∈ spec A₁, π R = spanIn R {g})
    (hst : ∀ R ∈ spec A₁, ∀ f ∈ pullback X π R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback X π R)) (p.τ f)) : IsUnitMultiple A₁ p.τ g := by
  refine ⟨C g⁻¹ * p.τ g, fun d => ?_, ?_, ?_⟩
  · refine hB.mem_local.mpr ?_
    intro R hR
    have hpt : IsPoint R := ⟨A₁, hA₁, hR⟩
    obtain ⟨hRl, hRn, -⟩ := hB.pt hpt
    have hAR : A₁ ≤ R := (hB.spec_iff.mp hR).2.1
    have hpull : pullback X π R = spanIn R {g} := by
      rw [pullback_eq_spanIn hV hX (hA₁X hR) hRl, hπ R hR, spanIn_spanIn]
    have h1 := hst R hR g (by rw [hpull]; exact subset_spanIn R _ rfl)
    rw [hpull] at h1
    obtain ⟨u, hu, -, hτ⟩ := hKp.princ p.τ p.id0 hRn (hAR hg) hg0 h1
    have : C g⁻¹ * p.τ g = u := by
      rw [hτ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg0, map_one, one_mul]
    rw [this]
    exact hu d
  · rw [map_mul, constantCoeff_C, p.id0, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem inducesPresentation_liftPres (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) {A₀ : Subalgebra k K} (hK : Preserves p.τ (A₀ : Set K)) (hT : p.T ∈ A₀) :
    InducesPresentation A₀ (i.comp A₀.val) p (liftPres hPowerSeriesHomExtensionLaws i v N hQ p) := by
  refine ⟨rfl, fun a => rfl, ⟨hT, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
  · exact hK f f.2 _
  · show coeff d ((liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
    rw [liftPres_expansion_map]
    change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
      i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
    rw [finCongr_refl]
    exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm

theorem cubeAlgebra_le_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeAlgebra i A g v N ≤ cubeChartOfGenerator i A g v N := le_normalization _

theorem map_mem_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) {a : K}
    (ha : a ∈ A) : i a ∈ cubeChartOfGenerator i A g v N :=
  cubeAlgebra_le_cubeChartOfGenerator i A g v N (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end LiftedPresentationInduces

end LiftedPresentationInduces

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem preserves_cubeChartOfGenerator_of_isConstantCoeffSection (hKp : PreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K')
    (hmove : IsConstantCoeffSection τ') (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (hv : ∀ a, τ' (v a) = C (v a))
    {A₁ : Subalgebra k K} (hA₁ : GlobalPresentations.IsAffineChart A₁) {g : K}
    (hkeep : Preserves τ (A₁ : Set K)) (hsc : IsUnitMultiple (A₁ : Set K) τ g) :
    Preserves τ' (cubeChartOfGenerator i A₁ g v N) := by
  rw [cubeChartOfGenerator_eq]
  have hBn : cubeAlgebra i A₁ g v N ≤ GlobalPresentations.normalization (cubeAlgebra i A₁ g v N) := le_normalization _
  apply hKp.mapsCoeffsInto_normalization τ' hmove (cubeAlgebra_fg i A₁ g v N hA₁.1) (isFractionSubalgebra_cubeAlgebra i A₁ g v N hQ hA₁.2.1)
  intro f hf
  refine hKp.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ' (B := GlobalPresentations.normalization (cubeAlgebra i A₁ g v N)) ?_ f hf
  rintro x ((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · change HasCoeffsIn _ (τ' (i a))
    rw [hi]; intro d; rw [coeff_mapCoeffs]
    exact hBn (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hkeep a ha d, rfl⟩)))
  · rw [hv]; exact hasCoeffsIn_C (hBn (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  · obtain ⟨u, hu, -, hτg⟩ := hsc
    have hva : v a ≠ 0 := hQ.2.1.ne_zero a
    have hC0 : (C (v a) : MvPowerSeries (Fin n) K') ≠ 0 := by
      intro h; apply hva; have := congrArg constantCoeff h; simpa using this
    have e1 : τ' (i g ^ N a / v a) * C (v a) = C (i g ^ N a) * (mapCoeffs i u) ^ N a := by
      rw [← hv a, ← map_mul, div_mul_cancel₀ _ hva, map_pow, hi, hτg, mapCoeffs_eq_map,
        mapCoeffs_eq_map, map_mul, map_C, mul_pow, map_pow]
      rfl
    have key : τ' (i g ^ N a / v a) = C (i g ^ N a / v a) * (mapCoeffs i u) ^ N a := by
      apply mul_right_cancel₀ hC0
      rw [e1, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hva]
    rw [key]
    refine hasCoeffsIn_mul (hasCoeffsIn_C (hBn (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))) (hasCoeffsIn_pow (fun d => ?_) _)
    rw [coeff_mapCoeffs]
    exact hBn (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hu d, rfl⟩)))

theorem preserves_liftPres_cubeChartOfGenerator (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hKp : PreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    [Finite ι] (p : LocalPresentation k K) {A₁ : Subalgebra k K} (hA₁ : GlobalPresentations.IsAffineChart A₁) {g : K}
    (hkeep : Preserves p.τ (A₁ : Set K)) (hsc : IsUnitMultiple (A₁ : Set K) p.τ g) :
    Preserves (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N) :=
  preserves_cubeChartOfGenerator_of_isConstantCoeffSection hKp i v N hQ p.N p.τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (isConstantCoeffSection_liftPres hPowerSeriesHomExtensionLaws i v N hQ p) (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ p)
    (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p) hA₁ hkeep hsc

theorem isAdaptedToChart_liftPres_cubeChartOfGenerator (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hAB : CarrierBaseChange k) (hKp : PreservationProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (p : LocalPresentation k K) {A₀ A₁ : Subalgebra k K} (hp : p.IsAdaptedToChart A₀) (hA₀ : GlobalPresentations.IsAffineChart A₀)
    (h01 : A₀ ≤ A₁) {g : K} (hC : GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₁ g v N))
    (hkeep' : Preserves (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ (cubeChartOfGenerator i A₁ g v N)) :
    (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).IsAdaptedToChart (cubeChartOfGenerator i A₁ g v N) :=
  hAB A₀ (cubeChartOfGenerator i A₁ g v N) (i.comp A₀.val) p (liftPres hPowerSeriesHomExtensionLaws i v N hQ p) v hp hC
    (fun a => map_mem_cubeChartOfGenerator i A₁ g v N (h01 a.2))
    (inducesPresentation_liftPres hPowerSeriesHomExtensionLaws i v N hQ p (hKp.kalg hp).1 (hKp.kalg hp).2) (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p)
    (by have := adjoin_range_union_eq_top i A₀ v N hQ hA₀.2.1; exact this) hkeep'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
