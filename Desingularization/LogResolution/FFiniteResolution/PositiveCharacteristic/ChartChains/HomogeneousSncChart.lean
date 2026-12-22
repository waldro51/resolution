module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CellDecompositionConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions

@[expose] public section

section WordExpansion

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sumFinsuppEquivProdFinsupp_zero {a b : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : (a ⊕ b) →₀ ℕ) = (0, 0) := by
  ext x <;> rfl

theorem constantCoeff_wordExpansion (l : List (LocalPresentation k K)) (f : K) : constantCoeff ((wordExpansion l).τ f) = f := by
  induction l generalizing f with
  | nil => exact MvPowerSeries.constantCoeff_C _
  | cons p l ih =>
    show constantCoeff (compExpansion p.τ (wordExpansion l).τ f) = f
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (wordExpansion l).σ) →₀ ℕ)).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (wordExpansion l).σ) →₀ ℕ)).2
        ((wordExpansion l).τ f))) = f
    rw [sumFinsuppEquivProdFinsupp_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih]

theorem hasCoeffsIn_wordExpansion {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hl : ∀ p ∈ l, Preserves p.τ R) :
    ∀ f ∈ R, HasCoeffsIn R ((wordExpansion l).τ f) := by
  induction l with
  | nil =>
    intro f hf d
    have key : ∀ d : Empty →₀ ℕ, coeff d (C f : MvPowerSeries Empty K) ∈ R := by
      intro d
      rw [MvPowerSeries.coeff_C]
      split_ifs
      · exact hf
      · exact R.zero_mem
    exact key d
  | cons p l ih =>
    intro f hf d
    have h1 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) f hf
    exact hl p (List.mem_cons_self) _ (h1 _) _

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem torus_fixes_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (A : LocalizedFrame k) (ζ : A.Point)
    (hG : A.c.IsGaussPoint ζ ζ) : IsInvariantUnderUnitPolydisc ζ A.c.tor.τ := by
  obtain ⟨R, hRX, hcen, hRle, hζX, l, hw, hval⟩ := hG
  obtain ⟨l', rfl, hl'⟩ := hw
  have hkeep : ∀ p ∈ A.c.tor :: l', Preserves p.τ R := fun p hp =>
    (hCh.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hRX ((hCh.word_ok A.c hRX ⟨l', rfl, hl'⟩).1 p hp)).1
  have hbd : ∀ f ∈ R, IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) (A.c.tor.τ f) (ζ.v f) := by
    intro f hf
    have hcoef := hasCoeffsIn_wordExpansion _ hkeep f hf
    have hB1 : IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) ((wordExpansion (A.c.tor :: l')).τ f) 1 :=
      hGaussBoundRules.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) hcoef
    have hB2 : IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) ((wordExpansion (A.c.tor :: l')).τ f) (ζ.v f) :=
      (hGaussBoundRules.gauss_iff hB1).1 (hval f hf).symm.le
    have hfun : (fun _ : Fin A.c.tor.N ⊕ (wordExpansion l').σ => (1 : ℝ)) =
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
      funext x; cases x <;> rfl
    have hB3 : IsBoundedOnPolydisc ζ (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)))
        (compExpansion A.c.tor.τ (wordExpansion l').τ f) (ζ.v f) := by
      rw [← hfun]; exact hB2
    have h4 := (hGaussBoundRules.dbl_iff A.c.tor.τ (wordExpansion l').τ).1 hB3
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have := (h4 d 0).1
      rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_wordExpansion] at this
    · have := (h4 d 0).2
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_wordExpansion, hGaussBoundRules.rp_const, hGaussBoundRules.rp_const] at this
      rw [hGaussBoundRules.rp_const]
      simpa using this
  have hloc : IsLocalizationOf R ζ.R := (hB.spec_iff.1 ((hV.gen A.F.var hRX).2 ⟨hζX, hRle⟩)).2
  exact hGaussBoundRules.frac A.c.tor.τ (fun _ => zero_le_one) A.c.tor.id0 hloc hbd

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells

end WordExpansion

section HomogeneousMonomialFactor

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem exists_eq_mul_prod_zpow_of_isHomogeneous (hQ : CubeGradingCharacterization k) {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {N : ι → ℕ} (hc : IsCube A₀ Ac ic μ N) {f : Ac.K} (hf : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G f) :
    ∃ g, ∃ n : ι → ℤ, f = ic g * ∏ b, μ b ^ n b := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨m, hm⟩ := hf
  have hQ' := (hQ ic ι μ N A₀.F.G Ac.F.G σ ⟨hc.pos, hc.indep, hc.gen⟩ hσ).1
  let l : Fin A₀.j → ℤ := fun i => m (σ.symm (Sum.inl i))
  let e : ι → ℤ := fun a => m (σ.symm (Sum.inr a))
  have hm' : (fun b => Sum.elim l e (σ b)) = m := by
    funext b
    rcases h : σ b with i | a
    · simp only [Sum.elim_inl, l]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr, e]
      rw [← h, Equiv.symm_apply_apply]
  have hmem : f ∈ (Ac.F.G.pc (fun b => Sum.elim l e (σ b)) : Set Ac.K) := by
    rw [hm']
    exact hm
  rw [hQ' l e] at hmem
  obtain ⟨g, -, rfl⟩ := hmem
  exact ⟨g, e, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells

end HomogeneousMonomialFactor

section HomogeneousMaximalIdeal

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem weightedPow_const_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  simp [radiusPow]

theorem preserves_maximalIdeal_of_hasCenter {σ : Type} {τ : K → MvPowerSeries σ K} {w : SeminormPoint k K} {x : Subalgebra k K} (hcen : w.HasCenterOn x)
    (hfix : IsInvariantUnderUnitPolydisc w τ) (hk : Preserves τ x) : Preserves τ (nonUnitsIn x) := by
  intro f hf d
  have hfx : f ∈ x := hf.1
  have hv : w.v f < 1 := ((hcen.2 f hfx).2).2 hf.2
  have hc : coeff d (τ f) ∈ x := hk f hfx d
  have hb := (hfix f (hcen.1 hfx)).2 d
  rw [weightedPow_const_one, mul_one] at hb
  exact ⟨hc, ((hcen.2 _ hc).2).1 (lt_of_le_of_lt hb hv)⟩

theorem isUnitAt_of_eq_div {x : Subalgebra k K} {f a b : K} (ha : IsUnitIn x a) (hb : IsUnitIn x b) (hf : f = a / b) : IsUnitIn x f := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  subst hf
  refine ⟨?_, div_ne_zero ha2 hb2, ?_⟩
  · rw [div_eq_mul_inv]
    exact x.mul_mem ha1 hb3
  · rw [inv_div, div_eq_mul_inv]
    exact x.mul_mem hb1 ha3

theorem maximalIdeal_eq_spanIn_homogeneous (hB : SubalgebraSpecProperties k) (hT : TorusPresentationProperties k) {j : ℕ} {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p)
    {A x : Subalgebra k K} (hA : G.IsGradedSubalgebra A) (hx : x ∈ spec A) (hkA : Preserves p.τ A) (hkN : Preserves p.τ (nonUnitsIn x)) :
    nonUnitsIn x = spanIn x {f | f ∈ A ∧ f ∈ nonUnitsIn x ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} := by
  have hloc := hB.spec_iff.1 hx
  have hnon : spanIn x (nonUnitsIn x) = nonUnitsIn x := hB.nonU_add hloc.1
  have hAx : A ≤ x := hloc.2.1
  let I : Set K := {f | f ∈ A ∧ f ∈ nonUnitsIn x}
  have hIsub : I ⊆ A := fun f hf => hf.1
  have hspan : spanIn A I = I := by
    ext f
    constructor
    · intro hf
      change f ∈ Submodule.span A I at hf
      induction hf using Submodule.span_induction with
      | mem g hg => exact hg
      | zero => exact ⟨A.zero_mem, x.zero_mem, fun h => h.2.1 rfl⟩
      | add g h _ _ hg hh =>
        refine ⟨A.add_mem hg.1 hh.1, ?_⟩
        rw [← hnon]
        exact Submodule.add_mem _ (Submodule.subset_span hg.2) (Submodule.subset_span hh.2)
      | smul a g _ hg =>
        refine ⟨A.mul_mem a.2 hg.1, ?_⟩
        rw [← hnon]
        have : ((⟨(a : K), hAx a.2⟩ : x) • g : K) ∈ Submodule.span x (nonUnitsIn x) :=
          Submodule.smul_mem _ _ (Submodule.subset_span hg.2)
        exact this
    · intro hf
      exact Submodule.subset_span hf
  have hkI : Preserves p.τ I := fun f hf d => ⟨hkA f hf.1 d, hkN f hf.2 d⟩
  have hhom := hT.hom_of_keeps hp hA hIsub hspan hkI
  have hH : {f ∈ I | Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} = {f | f ∈ A ∧ f ∈ nonUnitsIn x ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} :=
    Set.ext fun f => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  rw [hH] at hhom
  ext f
  constructor
  · intro hf
    obtain ⟨a, haA, b, hbA, hbU, rfl⟩ := hloc.2.2 f hf.1
    refine (hB.span_loc hloc.2).2 ⟨b, hbA, hbU, ?_⟩
    have hb0 : b ≠ 0 := hbU.2.1
    have hba : b * (a / b) = a := by field_simp
    rw [hba]
    have haI : a ∈ I := by
      refine ⟨haA, hAx haA, fun hau => hf.2 (isUnitAt_of_eq_div hau hbU rfl)⟩
    rw [hhom] at haI
    exact haI
  · intro hf
    rw [← hnon]
    refine Submodule.span_mono ?_ hf
    exact fun g hg => hg.2.1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells

end HomogeneousMaximalIdeal

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsHomogeneousSncChart (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (hT : TorusPresentationProperties k)
    (hQ : CubeGradingCharacterization k) (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hRS : RegularChartLogCoord k) : ExistsCellDecomposition.ExistsHomogeneousSncChart k := by
  intro A₀ Ac ι _ ic μ Ξ₁ ζ x hcube hst hG hCn hsnc
  have hmodX : Ac.F.IsNormalizedBlowup Ac.space := (hM.self Ac.F).1
  have hmodW : Ac.F.IsNormalizedBlowup (normalizedBlowup Ac.space Ξ₁) := hM.isModel_normalizedBlowup hmodX hst.1
  obtain ⟨-, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  obtain ⟨hxW, hcen⟩ := hCn
  obtain ⟨A, hAc, hAinv, hxA, hAW⟩ := hWinv x hxW
  have htor := Ac.c.isTor
  have hfix := torus_fixes_of_isGaussPoint hB hV hGaussBoundRules hCh Ac ζ hG.2
  have hloc := hB.spec_iff.1 hxA
  have hkx : Preserves Ac.c.tor.τ x := hT.keeps htor hAinv hloc.2
  have hone : IsUnitIn A 1 := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hkA : Preserves Ac.c.tor.τ A :=
    hT.keeps htor hAinv ⟨le_rfl, fun f hf => ⟨f, hf, 1, A.one_mem, hone, (div_one f).symm⟩⟩
  have hkN := preserves_maximalIdeal_of_hasCenter hcen hfix hkx
  have hnonU := maximalIdeal_eq_spanIn_homogeneous hB hT htor hAinv hxA hkA hkN
  obtain ⟨S, hSA, hShom, hSπ⟩ := hWπ.2.1 A hAc hAinv hAW
  obtain ⟨S', -, -, ⟨f0, hf0S', hf0⟩, hS'π⟩ := hWπ.1 A hAc hAW
  have hSne : ∃ f ∈ S, f ≠ 0 := by
    by_contra hcon'
    have hcon : ∀ f ∈ S, f = 0 := fun f hf => by_contra fun h => hcon' ⟨f, hf, h⟩
    have hmem : f0 ∈ spanIn x S := by
      rw [← hSπ x hxA, hS'π x hxA]; exact Submodule.subset_span hf0S'
    have hS0 : Submodule.span x S = ⊥ := Submodule.span_eq_bot.2 hcon
    change f0 ∈ Submodule.span x S at hmem
    rw [hS0] at hmem
    exact hf0 ((Submodule.mem_bot _).1 hmem)
  obtain ⟨c, hcQ⟩ := hsnc
  obtain ⟨c', he, hy, hW, hr, hQ'⟩ := hExistsHomogeneousLogCoord Ac.F.G Ac.boundaryIdeal A x S hAc hAinv hxA hnonU hSA hShom hSne (hSπ x hxA) c
  have hQc' : ∀ a, a ∈ c'.Q ↔ ∀ i, 0 ≤ a i := by
    intro a
    rw [hQ' a, hcQ]
    constructor
    · intro h i
      have := h (Fin.cast hr i)
      have hi : Fin.cast hr.symm (Fin.cast hr i) = i := Fin.ext rfl
      rwa [hi] at this
    · intro h i
      exact h _
  obtain ⟨C, hr2, hc2, hd2, hCR, hrad, hex, hey, heW⟩ := hRS.ofLog c' ⟨A, hAc, hxA⟩ hcen hQc'
  refine ⟨C, hCR, by rw [hCR]; exact hrad, ?_⟩
  intro a
  apply exists_eq_mul_prod_zpow_of_isHomogeneous hQ hcube
  rcases a with i | i | i
  · have h1 := hex (Fin.cast hr2.symm i)
    have hi : Fin.cast hr2 (Fin.cast hr2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G (C.x i)
    rw [← h1]; exact he _
  · have h1 := hey (Fin.cast hc2.symm i)
    have hi : Fin.cast hc2 (Fin.cast hc2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G (C.y i)
    rw [← h1]; exact hy _
  · have h1 := heW (Fin.cast hd2.symm i)
    have hi : Fin.cast hd2 (Fin.cast hd2.symm i) = i := Fin.ext rfl
    rw [hi] at h1
    show Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous Ac.F.G (C.W i)
    rw [← h1]; exact hW _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
