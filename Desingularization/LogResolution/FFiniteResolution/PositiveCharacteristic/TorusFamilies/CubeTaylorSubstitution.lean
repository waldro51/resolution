module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

@[expose] public section

section TaylorCompSubst

section CubeAlgebraNormalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem normalization_le_of_isNormal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalSubalgebras.IsNormal R) :
    GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact _root_.isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_mono (hB : SubalgebraSpecProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization A' := by
  unfold GlobalPresentations.normalization
  apply Algebra.adjoin_mono
  intro x hx
  change IsIntegral A x at hx
  change IsIntegral A' x
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0
  exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_mono {R S : Subalgebra k K'} (h : R ≤ S) {x : K'} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

def cubeAlgebra (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalization (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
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
      intro h0
      exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (cubeAlgebra i A g v N).one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem cubeAlgebra_mono (i : K →ₐ[k] K') {A A' : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ) (h : A ≤ A') :
    cubeAlgebra i A g v N ≤ cubeAlgebra i A' g v N := by
  unfold cubeAlgebra
  apply Algebra.adjoin_mono
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Subalgebra.map_mono h hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem cubeAlgebra_le_of_dominates (i : K →ₐ[k] K') {A R : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ)
    {R₁ R' : Subalgebra k K'} (hAR : IsLocalizationOf A R) (hC : cubeChartOfGenerator i A g v N ≤ R₁) (hR' : R.map i ≤ R')
    (hd : Dominates R' R₁) : cubeAlgebra i R g v N ≤ R₁ := by
  have hB0 : cubeAlgebra i A g v N ≤ R₁ := le_trans (le_normalization _) hC
  unfold cubeAlgebra
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨x, hx, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hAR.2 x hx
    have hp1 : i p ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    have hq1 : i q ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    have hqU' : IsUnitIn R' (i q) := isUnitIn_mono hR' (isUnitIn_map i hqU)
    have hqU1 : IsUnitIn R₁ (i q) := by
      by_contra hn
      exact (hd.2 ⟨hq1, hn⟩).2 hqU'
    show i (p / q) ∈ R₁
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem hp1 hqU1.2.2
  · exact hB0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)))
  · exact hB0 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))

theorem exists_isAffineChart_mem_spec_normalization_cubeAlgebra (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (R : Subalgebra k K) (g : K) (hQ : IsCubeVariables i v N) (hR : IsPoint R) (hg : g ∈ R) (R' : Subalgebra k K')
    (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N)) (hd : Dominates R' (R.map i)) :
    ∃ A₀ : Subalgebra k K, GlobalPresentations.IsAffineChart A₀ ∧ A₀ ≤ R ∧ g ∈ A₀ ∧ IsPoint R' ∧
      R' ∈ spec (GlobalPresentations.normalization (cubeAlgebra i A₀ g v N)) := by
  obtain ⟨A₁, hA₁, hRA₁⟩ := hR
  obtain ⟨f, hfA, hfU, hgT⟩ := hB.spread hRA₁ (Set.finite_singleton g) (Set.singleton_subset_iff.mpr hg)
  have hAw := hB.away_chart hA₁ hfA hfU.2.1
  have hRw : R ∈ spec (localizationAway A₁ f) := by rw [hAw.2]; exact ⟨hRA₁, hfU⟩
  set A₀ := localizationAway A₁ f with hA₀def
  have hA₀ : GlobalPresentations.IsAffineChart A₀ := hAw.1
  have hAR : IsLocalizationOf A₀ R := (hB.spec_iff.mp hRw).2
  have hgA : g ∈ A₀ := hgT rfl
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR').1
  rw [cubeChartOfGenerator_eq_normalization] at hR'
  have hQR' : GlobalPresentations.normalization (cubeAlgebra i R g v N) ≤ R' := (hB.spec_iff.mp hR').2.1
  have hC : GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₀ g v N) :=
    (hNF (cubeAlgebra_fg i A₀ g v N hA₀.1) (isFractionSubalgebra_cubeAlgebra i A₀ g v N hQ hA₀.2.1)).1
  have hCQ : cubeChartOfGenerator i A₀ g v N ≤ GlobalPresentations.normalization (cubeAlgebra i R g v N) := normalization_mono hB (cubeAlgebra_mono i g v N hAR.1)
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hloc (le_trans hCQ hQR')
  have hCR₁ : cubeChartOfGenerator i A₀ g v N ≤ R₁ := (hB.spec_iff.mp hR₁).2.1
  have hR₁Q : R₁ ∈ spec (GlobalPresentations.normalization (cubeAlgebra i R g v N)) :=
    hB.mid hR₁ hCQ (normalization_le_of_isNormal hB (cubeAlgebra_le_of_dominates i g v N hAR hCR₁ hd.1 hd₁)
      (hB.pt ⟨_, hC, hR₁⟩).2.1)
  obtain ⟨R₂, -, hu⟩ := hB.centre hloc hQR'
  have e1 := hu R' ⟨hR', le_rfl, subset_rfl⟩
  have e2 := hu R₁ ⟨hR₁Q, hd₁⟩
  have hE : R' = R₁ := by rw [e1, ← e2]
  rw [← hE] at hR₁
  exact ⟨A₀, hA₀, hAR.1, hgA, ⟨_, hC, hR₁⟩, hR₁⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution

end CubeAlgebraNormalization

section PowerSeriesCoeffsIn

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

noncomputable def mapAlgHom (i : K →ₐ[k] K') (σ : Type) : MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  { MvPowerSeries.map (σ := σ) i.toRingHom with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      simp }

theorem mapAlgHom_apply (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : mapAlgHom i σ F = mapCoeffs i F := by
  ext d
  rw [coeff_mapCoeffs]
  exact coeff_map _ _ _

theorem mapAlgHom_C (i : K →ₐ[k] K') {σ : Type} (a : K) : mapAlgHom i σ (C a) = C (i a) :=
  MvPowerSeries.map_C _ _

theorem mapAlgHom_X (i : K →ₐ[k] K') {σ : Type} (s : σ) : mapAlgHom i σ (X s) = X s := by
  classical
  ext d
  rw [mapAlgHom_apply, coeff_mapCoeffs, coeff_X, coeff_X]
  split_ifs <;> simp

theorem constantCoeff_mapAlgHom (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) :
    constantCoeff (mapAlgHom i σ F) = i (constantCoeff F) :=
  constantCoeff_map _ _

noncomputable def substAlgHomOfConstantCoeffZero {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) : MvPowerSeries σ K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K' :=
  (substAlgHom (R := K') (hasSubst_of_constantCoeff_zero hc)).restrictScalars (⊥ : Subfield k)

theorem substAlgHomOfConstantCoeffZero_apply {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (F : MvPowerSeries σ K') :
    substAlgHomOfConstantCoeffZero (k := k) c hc F = subst c F := by
  simp [substAlgHomOfConstantCoeffZero]

theorem substAlgHomOfConstantCoeffZero_C {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (a : K') : substAlgHomOfConstantCoeffZero (k := k) c hc (C a) = C a := by
  rw [substAlgHomOfConstantCoeffZero_apply, subst_C]

theorem substAlgHomOfConstantCoeffZero_X {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (s : σ) : substAlgHomOfConstantCoeffZero (k := k) c hc (X s) = c s := by
  rw [substAlgHomOfConstantCoeffZero_apply, subst_X (hasSubst_of_constantCoeff_zero hc)]

theorem constantCoeff_substAlgHomOfConstantCoeffZero {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (F : MvPowerSeries σ K') :
    constantCoeff (substAlgHomOfConstantCoeffZero (k := k) c hc F) = constantCoeff F := by
  have hF : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h0 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  conv_lhs => rw [hF]
  rw [map_add, substAlgHomOfConstantCoeffZero_C, map_add, substAlgHomOfConstantCoeffZero_apply,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hc) hc h0, constantCoeff_C, add_zero]

theorem mem_spanIn_singleton {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {a f : L} :
    f ∈ spanIn R {a} ↔ ∃ r ∈ R, f = r * a := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem self_mem_spanIn {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} (a : L) :
    a ∈ spanIn R {a} := Submodule.subset_span rfl

theorem spanIn_singleton_subset {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {a : L} (ha : a ∈ R) :
    spanIn R {a} ⊆ R := by
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hf
  exact R.mul_mem hr ha

theorem apply_mem_monomials (i : K →ₐ[k] K') {π : IdealSheaf k K} {π' : IdealSheaf k K'} {R : Subalgebra k K} {R' : Subalgebra k K'}
    {g m : K} (hd : R.map i ≤ R') (hπ : π R = spanIn R {g}) (hπ' : π' R' = spanIn R' {i g})
    (hm : m ∈ monomials π R) : i m ∈ monomials π' R' := by
  refine ⟨hd ⟨m, hm.1, rfl⟩, (map_ne_zero i).mpr hm.2.1, ?_⟩
  intro f hf
  rw [hπ'] at hf
  obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.mp hf
  have hgπ : g ∈ π R := by
    rw [hπ]
    exact self_mem_spanIn g
  obtain ⟨hgR, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨b, hb, hbe⟩ := mem_spanIn_singleton.mp hn
  refine ⟨R'.mul_mem ha (hd ⟨g, hgR, rfl⟩), n, ?_⟩
  rw [mem_spanIn_singleton]
  refine ⟨a ^ n * i b, R'.mul_mem (R'.pow_mem ha n) (hd ⟨b, hb, rfl⟩), ?_⟩
  rw [mul_pow, ← map_pow, hbe, map_mul]
  ring

noncomputable def coeffSeries (R : Subalgebra k K') (σ : Type) : Subring (MvPowerSeries σ K') :=
  (MvPowerSeries.map (σ := σ) R.val.toRingHom).range

theorem hasCoeffsIn_iff_mem_coeffSeries (R : Subalgebra k K') {σ : Type} (F : MvPowerSeries σ K') :
    HasCoeffsIn (R : Set K') F ↔ F ∈ coeffSeries R σ := by
  constructor
  · intro h
    let G : MvPowerSeries σ R := fun d => ⟨coeff d F, h d⟩
    refine ⟨G, ?_⟩
    ext d
    show coeff d (MvPowerSeries.map R.val.toRingHom G) = coeff d F
    rw [coeff_map]
    rfl
  · rintro ⟨G, rfl⟩ d
    rw [coeff_map]
    exact (coeff d G).2

theorem hasCoeffsIn_mul (R : Subalgebra k K') {σ : Type} {F G : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) (hG : HasCoeffsIn (R : Set K') G) : HasCoeffsIn (R : Set K') (F * G) := by
  rw [hasCoeffsIn_iff_mem_coeffSeries] at *
  exact Subring.mul_mem _ hF hG

theorem hasCoeffsIn_sub (R : Subalgebra k K') {σ : Type} {F G : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) (hG : HasCoeffsIn (R : Set K') G) : HasCoeffsIn (R : Set K') (F - G) := by
  rw [hasCoeffsIn_iff_mem_coeffSeries] at *
  exact Subring.sub_mem _ hF hG

theorem hasCoeffsIn_pow (R : Subalgebra k K') {σ : Type} {F : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) (n : ℕ) : HasCoeffsIn (R : Set K') (F ^ n) := by
  rw [hasCoeffsIn_iff_mem_coeffSeries] at *
  exact Subring.pow_mem _ hF n

theorem hasCoeffsIn_one (R : Subalgebra k K') {σ : Type} : HasCoeffsIn (R : Set K') (1 : MvPowerSeries σ K') := by
  rw [hasCoeffsIn_iff_mem_coeffSeries]
  exact Subring.one_mem _

theorem hasCoeffsIn_C (R : Subalgebra k K') {σ : Type} {a : K'} (ha : a ∈ R) :
    HasCoeffsIn (R : Set K') (C a : MvPowerSeries σ K') := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem hasCoeffsIn_C_mul (R : Subalgebra k K') {σ : Type} {a : K'} (ha : a ∈ R) {F : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) : HasCoeffsIn (R : Set K') (C a * F) :=
  hasCoeffsIn_mul R (hasCoeffsIn_C R ha) hF

theorem hasCoeffsIn_mapAlgHom (i : K →ₐ[k] K') {σ : Type} {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : R.map i ≤ R') {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) :
    HasCoeffsIn (R' : Set K') (mapAlgHom i σ F) := by
  intro d
  rw [mapAlgHom_apply, coeff_mapCoeffs]
  exact h ⟨_, hF d, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution

end PowerSeriesCoeffsIn

section TaylorCompSubst

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isLogCoordinateSystem_of_isLogTaylorTranslation (hBallTranslationProperties : BallTranslationProperties k) {L : Type u} [Field L] [Algebra k L] (π : IdealSheaf k L) (R : Subalgebra k L) (g : L)
    (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0) (hπ : π R = spanIn R {g}) (C₀ : LogCoordinates R (π R))
    (τ : L →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) L)
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTaylorTranslation C₀ 1 τ) :
    IsLogCoordinateSystem π R (logCoords C₀.e C₀.y C₀.W) (logCoordFlags C₀.r C₀.c C₀.d) τ := by
  have hsub : π R ⊆ R := by
    rw [hπ]
    exact spanIn_singleton_subset hg
  have hex : ∃ f ∈ π R, f ≠ 0 := ⟨g, by rw [hπ]; exact self_mem_spanIn g, hg0⟩
  exact ((hBallTranslationProperties.pt π R C₀ hR hsub hex).2 τ hτ0).mp hτT

theorem exists_taylor_comp_eq_subst_mapCoeffs (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (R : Subalgebra k K)
    (π : IdealSheaf k K) (g : K) (R' : Subalgebra k K') (π' : IdealSheaf k K') (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0)
    (hπ : π R = spanIn R {g}) (hR' : IsPoint R') (hd : Dominates R' (R.map i)) (hπ' : π' R' = spanIn R' {i g})
    (L : LogCoordinates R (π R)) (L' : LogCoordinates R' (π' R'))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K)
    (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K')
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTaylorTranslation L 1 τ) (hτ'0 : ∀ f, constantCoeff (τ' f) = f)
    (hτ'T : IsLogTaylorTranslation L' 1 τ') :
    ∃ c : (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) → MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K',
      (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f)) := by
  have hL := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties π R g hR hg hg0 hπ L τ hτ0 hτT
  have hig : i g ∈ R' := hd.1 ⟨g, hg, rfl⟩
  have hL' := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties π' R' (i g) hR' hig ((map_ne_zero i).mpr hg0) hπ' L' τ' hτ'0 hτ'T
  let c : (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) → MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K' :=
    Sum.elim (fun j => C (i (L.e j : K))⁻¹ * τ' (i (L.e j)) - 1)
      (Sum.elim (fun j => τ' (i (L.y j)) - C (i (L.y j))) (fun j => τ' (i (L.W j)) - C (i (L.W j))))
  have hne : ∀ j, i (L.e j : K) ≠ 0 := fun j => (map_ne_zero i).mpr (Units.ne_zero _)
  have hc0 : ∀ l, constantCoeff (c l) = 0 := by
    rintro (j | j | j)
    · simp only [c, Sum.elim_inl, map_sub, map_mul, constantCoeff_C, hτ'0, map_one]
      rw [inv_mul_cancel₀ (hne j), sub_self]
    · simp only [c, Sum.elim_inr, Sum.elim_inl, map_sub, constantCoeff_C, hτ'0, sub_self]
    · simp only [c, Sum.elim_inr, map_sub, constantCoeff_C, hτ'0, sub_self]
  have hcR : ∀ l, HasCoeffsIn (R' : Set K') (c l) := by
    rintro (j | j | j)
    · have hm := hL.mem (Sum.inl j)
      simp only [logCoordFlags, logCoords, Sum.elim_inl, if_true] at hm
      obtain ⟨m, hm, m', hm', hem⟩ := hm
      obtain ⟨u, hu, hu1, hum⟩ := hL'.scales (i m) (apply_mem_monomials i hd.1 hπ hπ' hm)
      obtain ⟨u', hu', hu'1, hum'⟩ := hL'.scales (i m') (apply_mem_monomials i hd.1 hπ hπ' hm')
      have hU1 : IsUnitIn R' (constantCoeff u') := by
        rw [hu'1]
        exact ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
      have hinv := hSA.coefIn_inv hu' hU1
      have ha0 : i m ≠ 0 := (map_ne_zero i).mpr hm.2.1
      have hb0 : i m' ≠ 0 := (map_ne_zero i).mpr hm'.2.1
      have he' : i (L.e j : K) = i m / i m' := by rw [hem, map_div₀]
      have key : τ' (i (L.e j : K)) * (C (i m') * u') = C (i m) * u := by
        rw [← hum', ← hum, ← map_mul, he', div_mul_cancel₀ _ hb0]
      have h1 : (C (i m')⁻¹ : MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K') * C (i m') = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
      have hP : C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u' = u := by
        calc C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u'
            = C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u' * (C (i m')⁻¹ * C (i m')) := by
              rw [h1, mul_one]
          _ = C (i (L.e j : K))⁻¹ * C (i m')⁻¹ * (τ' (i (L.e j : K)) * (C (i m') * u')) := by ring
          _ = C (i (L.e j : K))⁻¹ * C (i m')⁻¹ * (C (i m) * u) := by rw [key]
          _ = C ((i (L.e j : K))⁻¹ * (i m')⁻¹ * i m) * u := by simp only [map_mul]; ring
          _ = u := by
            rw [show (i (L.e j : K))⁻¹ * (i m')⁻¹ * i m = 1 by
              rw [he', inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_inv_cancel₀ hb0, one_mul,
                div_self ha0]]
            rw [map_one, one_mul]
      have hPe : C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) = u * u'⁻¹ := by
        calc C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K))
            = C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * (u' * u'⁻¹) := by rw [hinv.2, mul_one]
          _ = (C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u') * u'⁻¹ := by ring
          _ = u * u'⁻¹ := by rw [hP]
      show HasCoeffsIn (R' : Set K') (C (i (L.e j : K))⁻¹ * τ' (i (L.e j)) - 1)
      rw [hPe]
      exact hasCoeffsIn_sub R' (hasCoeffsIn_mul R' hu hinv.1) (hasCoeffsIn_one R')
    · have hm := hL.mem (Sum.inr (Sum.inl j))
      simp only [logCoordFlags, logCoords, Sum.elim_inr, Sum.elim_inl] at hm
      have hy : i (L.y j) ∈ R' := hd.1 ⟨_, hm, rfl⟩
      exact hasCoeffsIn_sub R' (hL'.keeps _ hy) (hasCoeffsIn_C R' hy)
    · have hm := hL.mem (Sum.inr (Sum.inr j))
      simp only [logCoordFlags, logCoords, Sum.elim_inr] at hm
      have hy : i (L.W j) ∈ R' := hd.1 ⟨_, hm, rfl⟩
      exact hasCoeffsIn_sub R' (hL'.keeps _ hy) (hasCoeffsIn_C R' hy)
  refine ⟨c, fun l => ⟨hcR l, hc0 l⟩, ?_⟩
  let φ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K' :=
    τ'.comp (i.restrictScalars (⊥ : Subfield k))
  let φ₂ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K' :=
    (substAlgHomOfConstantCoeffZero (k := k) c hc0).comp ((mapAlgHom i _).comp τ)
  have hφ₂ : ∀ f, φ₂ f = subst c (mapCoeffs i (τ f)) := by
    intro f
    simp only [φ₂, AlgHom.comp_apply, substAlgHomOfConstantCoeffZero_apply, mapAlgHom_apply]
  have heq : φ₁ = φ₂ := by
    refine hPowerSeriesHomExt.uniq (logCoords L.e L.y L.W) φ₁ φ₂ hL.sep ?_ ?_
    · intro f
      simp only [φ₁, φ₂, AlgHom.comp_apply, AlgHom.restrictScalars_apply, constantCoeff_substAlgHomOfConstantCoeffZero,
        constantCoeff_mapAlgHom, hτ0, hτ'0]
    · rintro (j | j | j)
      · have hCa : (C (i (L.e j : K)) : MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K') *
            C (i (L.e j : K))⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (hne j), map_one]
        simp only [φ₁, φ₂, logCoords, Sum.elim_inl, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hτT.1 j,
          map_mul, map_add, map_one, mapAlgHom_C, mapAlgHom_X, substAlgHomOfConstantCoeffZero_C, substAlgHomOfConstantCoeffZero_X, c]
        linear_combination (-(τ' (i (L.e j : K)))) * hCa
      · simp only [φ₁, φ₂, logCoords, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, hτT.2.1 j, map_mul, map_add, map_one, mapAlgHom_C, mapAlgHom_X, substAlgHomOfConstantCoeffZero_C,
          substAlgHomOfConstantCoeffZero_X, c]
        ring
      · simp only [φ₁, φ₂, logCoords, Sum.elim_inr, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          hτT.2.2 j, map_mul, map_add, map_one, mapAlgHom_C, mapAlgHom_X, substAlgHomOfConstantCoeffZero_C, substAlgHomOfConstantCoeffZero_X, c]
        ring
  intro f
  rw [← hφ₂, ← heq]
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution

end TaylorCompSubst

end TaylorCompSubst

section TaylorMapCoeffsSubst

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_mapCoeffs_taylor_eq_subst (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hBallTranslationProperties : BallTranslationProperties k)
    (hST : TaylorSubstitutionOfLogSubmersive k) (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K)
    (π : IdealSheaf k K) (g : K) (π' : IdealSheaf k K') (hQ : IsCubeVariables i v N) (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0)
    (hπ : π R = spanIn R {g}) (R' : Subalgebra k K') (hR's : R' ∈ spec (cubeChartOfGenerator i R g v N))
    (hd : Dominates R' (R.map i)) (hπ' : π' R' = spanIn R' {i g})
    (L : LogCoordinates R (π R)) (L' : LogCoordinates R' (π' R'))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K)
    (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K')
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTaylorTranslation L 1 τ) (hτ'0 : ∀ f, constantCoeff (τ' f) = f)
    (hτ'T : IsLogTaylorTranslation L' 1 τ') :
    ∃ c : (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) → MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K',
      (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f)) := by
  obtain ⟨A₀, hA₀, hA₀R, -, hR', hspec⟩ := exists_isAffineChart_mem_spec_normalization_cubeAlgebra hB hNF i v N R g hQ hR hg R' hR's hd
  have hL := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties π R g hR hg hg0 hπ L τ hτ0 hτT
  have hig : i g ∈ R' := hd.1 ⟨g, hg, rfl⟩
  have hig0 : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hπR' : π' R' ⊆ R' := by rw [hπ']; exact spanIn_singleton_subset hig
  have hπne' : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by rw [hπ']; exact self_mem_spanIn _, hig0⟩
  have hgM : g ∈ monomials π R := ⟨hg, hg0, by
    rw [hπ]; intro f hf; exact ⟨spanIn_singleton_subset hg hf, 1, by rw [pow_one]; exact hf⟩⟩
  obtain ⟨u, hu, -, hug⟩ := hL.scales g hgM
  let ψ₀ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K' := (mapAlgHom i _).comp τ
  obtain ⟨ψ, hψm, hψi, hψv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ₀ (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by simp only [ψ₀, AlgHom.comp_apply, constantCoeff_mapAlgHom, hτ0])
    (fun a => by simp)
  have hqchg : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR's).2.1
  have hv : ∀ a, v a ∈ R' := fun a =>
    hqchg (le_normalization (cubeAlgebra i R g v N) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hgv : ∀ a, i g ^ N a / v a ∈ R' := fun a =>
    hqchg (le_normalization (cubeAlgebra i R g v N) (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
  have hv0 : ∀ a, v a ≠ 0 := fun a => hQ.2.1.ne_zero a
  have hmapu : HasCoeffsIn (R' : Set K') (mapAlgHom i _ u) := hasCoeffsIn_mapAlgHom i hd.1 hu
  have hψg : ψ (i g) = C (i g) * mapAlgHom i _ u := by
    rw [hψi]; simp only [ψ₀, AlgHom.comp_apply, hug, map_mul, mapAlgHom_C]
  have hgen : ∀ f ∈ ((A₀.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)),
      HasCoeffsIn (R' : Set K') (ψ f) := by
    rintro f ((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · show HasCoeffsIn (R' : Set K') (ψ (i a))
      rw [hψi]; exact hasCoeffsIn_mapAlgHom i hd.1 (hL.keeps a (hA₀R ha))
    · rw [hψv]; exact hasCoeffsIn_C R' (hv a)
    · have hCv : (C (v a) : MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K') * C (v a)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (hv0 a), map_one]
      have he : ψ (i g ^ N a / v a) = C (i g ^ N a / v a) * (mapAlgHom i _ u) ^ N a := by
        calc ψ (i g ^ N a / v a) = ψ (i g ^ N a / v a) * (C (v a) * C (v a)⁻¹) := by rw [hCv, mul_one]
          _ = ψ (i g ^ N a / v a * v a) * C (v a)⁻¹ := by rw [map_mul, hψv, mul_assoc]
          _ = ψ (i g) ^ N a * C (v a)⁻¹ := by rw [div_mul_cancel₀ _ (hv0 a), map_pow]
          _ = C (i g ^ N a / v a) * (mapAlgHom i _ u) ^ N a := by
            rw [hψg, mul_pow, ← map_pow, div_eq_mul_inv, map_mul]; ring
      rw [he]
      exact hasCoeffsIn_C_mul R' (hgv a) (hasCoeffsIn_pow R' hmapu _)
  have hKq : ∀ f ∈ cubeAlgebra i A₀ g v N, HasCoeffsIn (R' : Set K') (ψ f) := fun f hf => hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) ψ hgen f hf
  have hKeep : Preserves ψ (R' : Set K') :=
    hBallTranslationProperties.into ψ (cubeAlgebra i A₀ g v N) R' R' hψm hR' (isFractionSubalgebra_cubeAlgebra i A₀ g v N hQ hA₀.2.1) hKq hspec le_rfl
  have hs : ∀ f ∈ spanIn R' {i g}, HasCoeffsIn (spanIn R' {i g}) (ψ f) := by
    refine hK.kspan ψ hKeep ?_
    rintro f rfl d
    rw [hψg, coeff_C_mul]
    exact mem_spanIn_singleton.mpr ⟨coeff d (mapAlgHom i _ u), hmapu d, by ring⟩
  have hrad : ∀ f ∈ π' R', HasCoeffsIn (radicalIn R' (π' R')) (ψ f) := by
    intro f hf d
    rw [hπ'] at hf ⊢
    have h1 := hs f hf d
    exact ⟨spanIn_singleton_subset hig h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  let s : SeriesExpansion K' := ⟨Fin L.r ⊕ Fin L.c ⊕ Fin L.d, inferInstance, ψ⟩
  obtain ⟨c, hcN, hc⟩ := (hST π' R' L' τ' hR' hπR' hπne' hτ'0 hτ'T s ψ (fun _ => rfl) hψm hKeep hrad).1
  refine ⟨c, hcN, fun f => ?_⟩
  rw [← mapAlgHom_apply, ← hc, hψi]
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution

end TaylorMapCoeffsSubst

section CubeTaylorSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeTaylorMapsSubstitution_of_taylorSubstitution (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k)
    (hBallTranslationProperties : BallTranslationProperties k) (hST : TaylorSubstitutionOfLogSubmersive k) : CubeTaylorMapsSubstitution k := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ' C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T
  obtain ⟨A₀, -, -, -, hR', -⟩ := CubeTaylorMapsSubstitution.exists_isAffineChart_mem_spec_normalization_cubeAlgebra hB hNF i v N R g hQ hR hg R' hR's hd
  refine ⟨?_, ?_⟩
  · exact CubeTaylorMapsSubstitution.exists_taylor_comp_eq_subst_mapCoeffs hSA hPowerSeriesHomExtensionLaws hBallTranslationProperties i R π g R' π' hR hg hg0 hπ hR' hd hπ' C₀ C' τ τ'
      hτ0 hτT hτ'0 hτ'T
  · exact CubeTaylorMapsSubstitution.exists_mapCoeffs_taylor_eq_subst hB hNF hPowerSeriesHomExtensionLaws hK hBallTranslationProperties hST i v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ'
      C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeTaylorSubstitution
