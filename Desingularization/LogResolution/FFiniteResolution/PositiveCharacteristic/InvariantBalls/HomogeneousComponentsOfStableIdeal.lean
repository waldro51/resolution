module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitBall
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions

@[expose] public section

section CubeChartOfGenerator

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem mem_of_mul_monomial_mem_cubeChartOfGenerator (L : CommutativeAlgebraHypotheses k) (hG : GaussExtensionProperties k) (hc : IsCube A B i v N) {affineChart : Subalgebra k A.K} {g : A.K}
    (hg : g ∈ affineChart) {R1 : Subalgebra k A.K} (hR1 : BirationalSubalgebras.IsPoint R1) (hA0 : affineChart ≤ R1) {f : A.K} {e : ι → ℤ}
    (hmem : i f * ∏ t, v t ^ e t ∈ BallFamilies.cubeChartOfGenerator i affineChart g v N) : f ∈ R1 := by
  rw [L.valTest.mem hR1]
  intro w hwR hwC
  have hvars : IsPureTranscendentalBy i v := ⟨hc.indep, hc.gen⟩
  obtain ⟨η, hη, -⟩ := hG.ex i v (fun _ => (1 : ℝ)) w hvars
    (by rw [hwR]; exact fun x => ⟨x, Algebra.mem_top, 1, Algebra.mem_top, one_ne_zero, (div_one x).symm⟩)
    (fun _ => one_pos)
  have htop : η.R = ⊤ := ((hG.top hvars hη (fun _ => one_pos)).1).2 hwR
  have hres : ∀ x, w.v x = η.v (i x) := hη.1.2
  have hv1 : ∀ t, η.v (v t) = 1 := hη.2.2.1
  have hA0le : ∀ a ∈ affineChart, w.v a ≤ 1 := fun a ha => (hwC.2 a (hA0 ha)).1
  have hadj : Algebra.adjoin k ((affineChart.map i : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) ≤
      unitBall η htop := by
    rw [Algebra.adjoin_le_iff]
    rintro x ((hx | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      show η.v (i a) ≤ 1
      rw [← hres]
      exact hA0le a ha
    · show η.v (v t) ≤ 1
      rw [hv1]
    · show η.v (i g ^ N t / v t) ≤ 1
      rw [div_eq_mul_inv, toFun_mul η htop, ← monoidWithZeroHom_apply η htop (v t)⁻¹, map_inv₀, monoidWithZeroHom_apply, hv1, inv_one, mul_one,
        ← monoidWithZeroHom_apply η htop, map_pow, monoidWithZeroHom_apply, ← hres]
      exact pow_le_one₀ (w.nonneg g) (hA0le g hg)
  have hC : BallFamilies.cubeChartOfGenerator i affineChart g v N ≤ unitBall η htop := by
    unfold BallFamilies.cubeChartOfGenerator GlobalPresentations.normalization
    rw [Algebra.adjoin_le_iff]
    intro y hy
    exact toFun_le_one_of_isIntegral η htop (fun a ha => hadj ha) hy
  have := hC hmem
  rw [mem_unitBall_iff, toFun_mul η htop, ← monoidWithZeroHom_apply η htop (∏ t, _), map_prod] at this
  simp only [map_zpow₀, monoidWithZeroHom_apply, hv1, one_zpow, Finset.prod_const_one, mul_one] at this
  rw [hres]
  exact this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end CubeChartOfGenerator

section HomogeneousPrincipalChart

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem le_of_mem_spec (L : CommutativeAlgebraHypotheses k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((L.base.spec_iff.1 h).2).1

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isHomogeneous_mul {j : ℕ} {G : TorusGrading k K j} {a b : K} (ha : BirationalSubalgebras.IsHomogeneous G a) (hb : BirationalSubalgebras.IsHomogeneous G b) :
    BirationalSubalgebras.IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  exact ⟨l + l', G.mul l l' a b hl hl'⟩

theorem isHomogeneous_one {j : ℕ} (G : TorusGrading k K j) : BirationalSubalgebras.IsHomogeneous G (1 : K) := ⟨0, G.one⟩

theorem isHomogeneous_inv {j : ℕ} {G : TorusGrading k K j} {a : K} (ha : BirationalSubalgebras.IsHomogeneous G a) : BirationalSubalgebras.IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨-l, G.inv l a hl⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

structure HomogeneousPrincipalChart (A : LocalizedFrame k) (affineChart : Subalgebra k A.K) (g : A.K) : Prop where
  chart : GlobalPresentations.IsAffineChart affineChart
  sub : spec affineChart ⊆ A.space
  inv : A.F.G.IsGradedSubalgebra affineChart
  gmem : g ∈ affineChart
  g0 : g ≠ 0
  hom : BirationalSubalgebras.IsHomogeneous A.F.G g
  pi : ∀ R ∈ spec affineChart, A.F.π R = spanIn R {g}

theorem exists_homogeneousPrincipalChart_mem_spec (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) :
    ∃ affineChart g, HomogeneousPrincipalChart A affineChart g ∧ R ∈ spec affineChart := by
  classical
  obtain ⟨A1, hA1c, hA1i, hRA1, hA1X⟩ := A.F.inv R hR
  obtain ⟨S, hSf, ⟨hSA, hSgen⟩, hShom, hSnz, ⟨s0, hs0⟩⟩ :=
    L.idls.inv_fin A.F.idl A.F.πinv hA1c hA1i hA1X
  have hRl : BirationalSubalgebras.IsLocalSubalgebra R := (L.base.spec_iff.1 hRA1).1
  obtain ⟨g0, hg0⟩ := A.pp R hR
  have eR : A.F.π R = spanIn R S := hSgen R hRA1
  have hg00 : g0 ≠ 0 := by
    rintro rfl
    have : s0 ∈ spanIn R ({0} : Set A.K) := by rw [← hg0, eR]; exact mem_spanIn_of_mem hs0
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 this
    exact hSnz s0 hs0 (by rw [e, mul_zero])
  obtain ⟨t, htS, ht0, et⟩ := L.base.gen_of_princ hRl hg00 (eR.symm.trans hg0)
  have hden : ∀ s ∈ S, ∃ h ∈ A1, BirationalSubalgebras.IsHomogeneous A.F.G h ∧ IsUnitIn R h ∧ h * s ∈ spanIn A1 {t} := by
    intro s hs
    have hsR : s ∈ spanIn R {t} := by rw [← et]; exact mem_spanIn_of_mem hs
    exact L.grad.denom hA1i hRA1
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hShom t htS)
      (hShom s hs) hsR
  choose! hf hfA hfH hfU hfs using hden
  set T := hSf.toFinset
  set H := ∏ s ∈ T, hf s
  have hHA : H ∈ A1 :=
    Subalgebra.prod_mem _ (fun s hs => hfA s ((Set.Finite.mem_toFinset hSf).1 hs))
  have hHH : BirationalSubalgebras.IsHomogeneous A.F.G H := Finset.prod_induction _ _ (fun _ _ => isHomogeneous_mul) (isHomogeneous_one _)
    (fun s hs => hfH s ((Set.Finite.mem_toFinset hSf).1 hs))
  have hHU : IsUnitIn R H := Finset.prod_induction _ _ (fun _ _ => isUnitIn_mul) (isUnitIn_one R)
    (fun s hs => hfU s ((Set.Finite.mem_toFinset hSf).1 hs))
  obtain ⟨hA0c, hA0s⟩ := L.base.away_chart hA1c hHA hHU.2.1
  refine ⟨BirationalSubalgebras.localizationAway A1 H, t, ⟨hA0c, ?_, ?_, ?_, ht0, hShom t htS, ?_⟩, ?_⟩
  · rw [hA0s]; exact fun R' hR' => hA1X hR'.1
  · exact L.grad.adjoin hA1i (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_inv hHH)
  · exact Algebra.subset_adjoin (Or.inl (hSA htS))
  · intro R' hR'
    rw [hA0s] at hR'
    obtain ⟨hR'1, hR'H⟩ := hR'
    have hle := le_of_mem_spec L hR'1
    rw [hSgen R' hR'1]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset
      intro s hs
      have hsT : s ∈ T := (Set.Finite.mem_toFinset hSf).2 hs
      have hH : H = hf s * ∏ x ∈ T.erase s, hf x := (Finset.mul_prod_erase T hf hsT).symm
      have hs0 : hf s ≠ 0 := fun h0 => hR'H.2.1 (by rw [hH, h0, zero_mul])
      have hp0 : (∏ x ∈ T.erase s, hf x) ≠ 0 := fun h0 => hR'H.2.1 (by rw [hH, h0, mul_zero])
      have hU : IsUnitIn R' (hf s) := by
        refine ⟨hle (hfA s hs), hs0, ?_⟩
        have e : (hf s)⁻¹ = (∏ x ∈ T.erase s, hf x) * H⁻¹ := by
          rw [hH, mul_inv, mul_comm (hf s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
        rw [e]
        exact R'.mul_mem (hle (Subalgebra.prod_mem _ (fun x hx =>
          hfA x ((Set.Finite.mem_toFinset hSf).1 (Finset.mem_of_mem_erase hx))))) hR'H.2.2
      obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (spanIn_subset_of_le hle (hfs s hs))
      refine mem_spanIn_singleton_iff.2 ⟨(hf s)⁻¹ * r, R'.mul_mem hU.2.2 hr, ?_⟩
      rw [mul_assoc, ← e, ← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
    · exact spanIn_mono (Set.singleton_subset_iff.2 htS)
  · rw [hA0s]; exact ⟨hRA1, hHU⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end HomogeneousPrincipalChart

section HomogeneousPrincipalChartCover

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

theorem le_normalization {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (A' : Subalgebra k K) :
    A' ≤ GlobalPresentations.normalization A' := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A' x
  have := isIntegral_algebraMap (R := A') (A := K) (x := ⟨x, hx⟩)
  simpa using this

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_finset_homogeneousPrincipalChart_cover (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) : ∃ s : Finset (Subalgebra k A.K × A.K),
    (∀ c ∈ s, HomogeneousPrincipalChart A c.1 c.2) ∧ ∀ R ∈ A.space, ∃ c ∈ s, R ∈ spec c.1 := by
  classical
  have hch : ∀ x : {R // R ∈ A.space}, ∃ affineChart g, HomogeneousPrincipalChart A affineChart g ∧ x.1 ∈ spec affineChart :=
    fun x => exists_homogeneousPrincipalChart_mem_spec L A x.2
  choose A0f gf hA0f hxf using hch
  obtain ⟨s, hsf, hs⟩ := L.var.subcover (fun x => spec (A0f x)) A.F.var
    (fun x => ⟨(hA0f x).sub, fun R hR => ⟨A0f x, (hA0f x).chart, hR, subset_rfl⟩⟩)
  refine ⟨hsf.toFinset.image (fun x => (A0f x, gf x)), ?_, ?_⟩
  · intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact hA0f x
  · intro R hR
    have h1 : R ∈ ⋃ x, spec (A0f x) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hxf ⟨R, hR⟩⟩
    rw [hs] at h1
    obtain ⟨x, hx, hRx⟩ := Set.mem_iUnion₂.1 h1
    exact ⟨(A0f x, gf x), Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset hsf).2 hx, rfl⟩, hRx⟩

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem isHomogeneous_map_of_isHomogeneous (hc : IsCube A B i v N) {f : A.K} (hf : BirationalSubalgebras.IsHomogeneous A.F.G f) : BirationalSubalgebras.IsHomogeneous B.F.G (i f) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hf
  have := hσ l 0 f hl
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
  exact ⟨_, this⟩

theorem isHomogeneous_variable (hc : IsCube A B i v N) (a : ι) : BirationalSubalgebras.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  have := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have e : i 1 * ∏ t, v t ^ (Pi.single a (1 : ℤ) : ι → ℤ) t = v a := by
    rw [map_one, one_mul, Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [e] at this
  exact ⟨_, this⟩

theorem isAffineChart_cubeChartOfGenerator (L : CommutativeAlgebraHypotheses k) (hCubeChartsOverChart : BallFamilies.CubeChartsOverChart k) (hc : IsCube A B i v N) {affineChart : Subalgebra k A.K} {g : A.K}
    (hA : HomogeneousPrincipalChart A affineChart g) :
    GlobalPresentations.IsAffineChart (BallFamilies.cubeChartOfGenerator i affineChart g v N) ∧ spec (BallFamilies.cubeChartOfGenerator i affineChart g v N) ⊆ B.space ∧ B.F.G.IsGradedSubalgebra (BallFamilies.cubeChartOfGenerator i affineChart g v N) ∧
    (∀ R' ∈ spec (BallFamilies.cubeChartOfGenerator i affineChart g v N), affineChart.map i ≤ R') ∧
    ∀ R' ∈ B.space, affineChart.map i ≤ R' → R' ∈ spec (BallFamilies.cubeChartOfGenerator i affineChart g v N) ∧ ∃ R ∈ spec affineChart, Dominates R' (R.map i) := by
  have hq : BallFamilies.IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨hCc, hCs, hCi⟩ :=
    hCubeChartsOverChart i ι v N A.F.X A.F.π affineChart g hq A.F.var A.F.idl hA.chart hA.sub hA.gmem hA.g0 hA.pi
  have hAC : affineChart.map i ≤ BallFamilies.cubeChartOfGenerator i affineChart g v N := by
    intro x hx
    apply le_normalization
    exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
  refine ⟨hCc, ?_, hCi A.F.G B.F.G hA.inv hA.hom (fun f hf => isHomogeneous_map_of_isHomogeneous hc hf) (fun a => isHomogeneous_variable hc a), ?_, ?_⟩
  · rw [hCs]; intro R' hR'; change R' ∈ B.F.X; rw [hc.X_eq]; exact hR'.1
  · intro R' hR'; exact hAC.trans (le_of_mem_spec L hR')
  · intro R' hR' hle
    obtain ⟨R2, hR2, hd2⟩ := exists_dominates_map_of_isCube hc hR'
    have hl := isLocalSubalgebra_of_mem L B.F.var hR'
    have hS := isLocalSubalgebra_comap i hl
    have hA0S : affineChart ≤ R'.comap i := fun x hx => hle ⟨x, hx, rfl⟩
    obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS hA0S
    have e := L.var.dom_eq A.F.var hR2 (hA.sub hCentreMem) hS (dominates_comap i hd2) hd3
    subst e
    refine ⟨?_, R2, hCentreMem, hd2⟩
    rw [hCs]
    refine ⟨?_, R2, hCentreMem, hd2⟩
    have : R' ∈ B.F.X := hR'
    rwa [hc.X_eq] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end HomogeneousPrincipalChartCover

section AdjoinInvUnits

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (C : Subalgebra k K') (baseAlgebra R1 : Subalgebra k K)

def adjoinInvUnits : Subalgebra k K' :=
  Algebra.adjoin k ((C : Set K') ∪ {y | ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ y = (i s)⁻¹})

variable {i C baseAlgebra R1}

theorem exists_eq_div_of_mem_adjoinInvUnits (hAC : baseAlgebra.map i ≤ C) {y : K'} (hy : y ∈ adjoinInvUnits i C baseAlgebra R1) :
    ∃ c ∈ C, ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ y = c / i s := by
  unfold adjoinInvUnits at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, hs, hU, rfl⟩
    · exact ⟨x, hx, 1, baseAlgebra.one_mem, isUnitIn_one R1, by simp⟩
    · exact ⟨1, C.one_mem, s, hs, hU, by rw [one_div]⟩
  | algebraMap r =>
    exact ⟨algebraMap k K' r, C.algebraMap_mem r, 1, baseAlgebra.one_mem, isUnitIn_one R1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := hx
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := hy
    have h1 : i s1 ≠ 0 := by simpa using hU1.2.1
    have h2 : i s2 ≠ 0 := by simpa using hU2.2.1
    refine ⟨c1 * i s2 + c2 * i s1,
      C.add_mem (C.mul_mem hc1 (hAC ⟨s2, hs2, rfl⟩)) (C.mul_mem hc2 (hAC ⟨s1, hs1, rfl⟩)),
      s1 * s2, baseAlgebra.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    rw [map_mul]; field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := hx
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := hy
    refine ⟨c1 * c2, C.mul_mem hc1 hc2, s1 * s2, baseAlgebra.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    rw [map_mul]; field_simp

theorem isUnitIn_map_of_isUnitIn (hAC : baseAlgebra.map i ≤ C) {Q : Subalgebra k K'} (hQ : adjoinInvUnits i C baseAlgebra R1 ≤ Q) {s : K} (hs : s ∈ baseAlgebra)
    (hU : IsUnitIn R1 s) : IsUnitIn Q (i s) := by
  refine ⟨hQ (Algebra.subset_adjoin (Or.inl (hAC ⟨s, hs, rfl⟩))), by simpa using hU.2.1, ?_⟩
  exact hQ (Algebra.subset_adjoin (Or.inr ⟨s, hs, hU, rfl⟩))

theorem mem_spec_of_mem_spec_adjoinInvUnits (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hR1 : R1 ∈ spec baseAlgebra) (hAC : baseAlgebra.map i ≤ C) {Q : Subalgebra k K'}
    (hQ : Q ∈ spec (adjoinInvUnits i C baseAlgebra R1)) : Q ∈ spec C ∧ R1.map i ≤ Q := by
  obtain ⟨hQl, hCQ, hfrac⟩ := hB.spec_iff.1 hQ
  have hCC : C ≤ adjoinInvUnits i C baseAlgebra R1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨hB.spec_iff.2 ⟨hQl, hCC.trans hCQ, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfrac x hx
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnits hAC ha
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnits hAC hb
    have u1 := isUnitIn_map_of_isUnitIn hAC hCQ hs1 hU1
    have u2 := isUnitIn_map_of_isUnitIn hAC hCQ hs2 hU2
    refine ⟨c1 * i s2, C.mul_mem hc1 (hAC ⟨s2, hs2, rfl⟩), c2 * i s1,
      C.mul_mem hc2 (hAC ⟨s1, hs1, rfl⟩), ?_, ?_⟩
    · have e : c2 * i s1 = c2 / i s2 * (i s2 * i s1) := by field_simp [u2.2.1]
      rw [e]; exact isUnitIn_mul hbU (isUnitIn_mul u2 u1)
    · have h1 := u1.2.1; have h2 := u2.2.1
      have hc2' : c2 ≠ 0 := by
        intro h0; apply hbU.2.1; rw [h0, zero_div]
      field_simp
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    obtain ⟨-, hfr⟩ := (hB.spec_iff.1 hR1).2
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr r hr
    rw [map_div₀, div_eq_mul_inv]
    exact hCQ (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hAC ⟨a, ha, rfl⟩)))
      (Algebra.subset_adjoin (Or.inr ⟨b, hb, hbU, rfl⟩)))

theorem exists_unit_mul_mem_spanIn_of_mem_adjoinInvUnits (hAC : baseAlgebra.map i ≤ C) {S : Set K'} {x : K'} (hx : x ∈ spanIn (adjoinInvUnits i C baseAlgebra R1) S) :
    ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ i s * x ∈ spanIn C S := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact ⟨1, baseAlgebra.one_mem, isUnitIn_one R1, by rw [map_one, one_mul]; exact mem_spanIn_of_mem hy⟩
  | zero =>
    exact ⟨1, baseAlgebra.one_mem, isUnitIn_one R1, by rw [mul_zero]; exact zero_mem (span C S)⟩
  | add a b _ _ ha hb =>
    obtain ⟨s1, hs1, hU1, h1⟩ := ha
    obtain ⟨s2, hs2, hU2, h2⟩ := hb
    refine ⟨s1 * s2, baseAlgebra.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    have e : i (s1 * s2) * (a + b) = (⟨i s2, hAC ⟨s2, hs2, rfl⟩⟩ : C) • (i s1 * a) +
        (⟨i s1, hAC ⟨s1, hs1, rfl⟩⟩ : C) • (i s2 * b) := by
      show _ = i s2 * (i s1 * a) + i s1 * (i s2 * b)
      rw [map_mul]; ring
    rw [e]
    unfold spanIn at *
    exact add_mem (smul_mem _ _ h1) (smul_mem _ _ h2)
  | smul r a _ ha =>
    obtain ⟨s, hs, hU, h⟩ := ha
    obtain ⟨c, hc, s', hs', hU', hr⟩ := exists_eq_div_of_mem_adjoinInvUnits hAC r.2
    have h' : i s' ≠ 0 := by simpa using hU'.2.1
    refine ⟨s * s', baseAlgebra.mul_mem hs hs', isUnitIn_mul hU hU', ?_⟩
    have e : i (s * s') * (r • a) = (⟨c, hc⟩ : C) • (i s * a) := by
      show i (s * s') * ((r : K') * a) = c * (i s * a)
      rw [hr, map_mul]; field_simp
    rw [e]
    unfold spanIn at *
    exact smul_mem _ _ h

theorem exists_unit_mul_mem_spanIn_of_forall_mem_spanIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hR1 : R1 ∈ spec baseAlgebra) (hAC : baseAlgebra.map i ≤ C) {S : Set K'} {x : K'}
    (hx : ∀ Q ∈ spec C, R1.map i ≤ Q → x ∈ spanIn Q S) : ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ i s * x ∈ spanIn C S := by
  apply exists_unit_mul_mem_spanIn_of_mem_adjoinInvUnits hAC
  rw [hB.span_local]
  intro Q hQ
  obtain ⟨h1, h2⟩ := mem_spec_of_mem_spec_adjoinInvUnits hB hR1 hAC hQ
  exact hx Q h1 h2
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end AdjoinInvUnits

section ExponentComponent

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {G : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R G) :
    r * x ∈ spanIn R G := by
  unfold spanIn at *
  exact Submodule.smul_mem _ (⟨r, hr⟩ : R) hx

theorem mul_mem_spanIn_image_mul {R : Subalgebra k K} {G : Set K} {x : K} (c : K) (hx : x ∈ spanIn R G) :
    x * c ∈ spanIn R ((fun y => y * c) '' G) := by
  unfold spanIn at *
  rw [SetLike.mem_coe] at *
  induction hx using span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ a b => rw [add_mul]; exact add_mem a b
  | smul r y _ a =>
    have e : (r • y) * c = r • (y * c) := by
      show ((r : K) * y) * c = (r : K) * (y * c); ring
    rw [e]; exact smul_mem _ r a

theorem isHomogeneous_pow {j : ℕ} {G : TorusGrading k K j} {a : K} (ha : BirationalSubalgebras.IsHomogeneous G a) (n : ℕ) : BirationalSubalgebras.IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => exact ⟨0, by simpa using G.one⟩
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨l, hl⟩ := ih
    obtain ⟨l', hl'⟩ := ha
    exact ⟨l + l', G.mul l l' _ _ hl hl'⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

def exponentComponent (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (Φ : IdealSheaf k B.K) (d : ι → ℕ) :
    IdealSheaf k A.K :=
  fun R => {g | g ∈ R ∧ ∀ R'' ∈ B.space, R.map i ≤ R'' → i g * ∏ t, v t ^ d t ∈ Φ R''}

theorem map_le_cubeChartOfGenerator {affineChart : Subalgebra k A.K} {g : A.K} : affineChart.map i ≤ BallFamilies.cubeChartOfGenerator i affineChart g v N := by
  intro x hx
  apply le_normalization
  exact Algebra.subset_adjoin (Or.inl (Or.inl hx))

theorem mul_mem_of_isCoherentIdeal (L : CommutativeAlgebraHypotheses k) {Φ : IdealSheaf k B.K} (hΦi : IsCoherentIdeal B.space Φ) {Q : Subalgebra k B.K} (hQ : Q ∈ B.space) {r x : B.K}
    (hr : r ∈ Q) (hx : x ∈ Φ Q) : r * x ∈ Φ Q := by
  have e := (L.idls.at_pt (isOpenIn_self L B.F.var) hΦi hQ).2.1
  rw [← e]
  exact mul_mem_spanIn hr (by rw [e]; exact hx)

theorem exponentComponent_isGeneratedOn_homogeneous (L : CommutativeAlgebraHypotheses k) (hCubeChartsOverChart : BallFamilies.CubeChartsOverChart k) (hc : IsCube A B i v N) {Φ : IdealSheaf k B.K} (hΦi : IsCoherentIdeal B.space Φ)
    (hΦv : B.F.G.IsHomogeneousIdeal B.space Φ) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'')
    {affineChart : Subalgebra k A.K} {g : A.K} (hA : HomogeneousPrincipalChart A affineChart g) :
    ∃ S, BirationalSubalgebras.IsGeneratedOn affineChart (exponentComponent A B i v Φ d) S ∧ (∀ f ∈ S, BirationalSubalgebras.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
  classical
  obtain ⟨hCc, hCsub, hCi, hCge, hCpts⟩ := isAffineChart_cubeChartOfGenerator L hCubeChartsOverChart hc hA
  obtain ⟨S, -, ⟨hSC, hSgen⟩, hShom, -, -⟩ := L.idls.inv_fin hΦi hΦv hCc hCi hCsub
  set C := BallFamilies.cubeChartOfGenerator i affineChart g v N
  set vd := ∏ t, v t ^ d t
  have char : ∀ a : A.K, (∀ R'' ∈ B.space, affineChart.map i ≤ R'' → i a * vd ∈ Φ R'') → i a * vd ∈ spanIn C S := by
    intro a h
    rw [L.base.span_local]
    intro Q hQ
    rw [← hSgen Q hQ]
    exact h Q (hCsub hQ) (hCge Q hQ)
  set Mh := {a | a ∈ affineChart ∧ i a * vd ∈ spanIn C S ∧ BirationalSubalgebras.IsHomogeneous A.F.G a}
  have hdec : ∀ a ∈ affineChart, i a * vd ∈ spanIn C S → a ∈ spanIn affineChart Mh := by
    intro a ha hm
    obtain ⟨s, c, hc', rfl⟩ := L.grad.decomp hA.inv ha
    obtain ⟨σ, hσ⟩ := hc.wt
    let W : (Fin A.j → ℤ) → (Fin B.j → ℤ) := fun l b => Sum.elim l (fun t => (d t : ℤ)) (σ b)
    let Wi : (Fin B.j → ℤ) → (Fin A.j → ℤ) := fun w a => w (σ.symm (Sum.inl a))
    have hWi : ∀ l, Wi (W l) = l := by intro l; funext a; simp [W, Wi]
    let c' : (Fin B.j → ℤ) → B.K := fun w => if W (Wi w) = w then i (c (Wi w)) * vd else 0
    have hc'pc : ∀ w, c' w ∈ B.F.G.pc w := by
      intro w
      simp only [c']
      split_ifs with h
      · have := hσ (Wi w) (fun t => (d t : ℤ)) (c (Wi w)) (hc' (Wi w)).1
        simp only [zpow_natCast] at this
        convert this using 2
        exact h.symm
      · exact zero_mem _
    have hc'W : ∀ l, c' (W l) = i (c l) * vd := by intro l; simp only [c', hWi, if_true]
    have hsum : ∑ w ∈ s.image W, c' w = i (∑ l ∈ s, c l) * vd := by
      rw [Finset.sum_image (fun x _ y _ hxy => by rw [← hWi x, ← hWi y, hxy])]
      simp only [hc'W, map_sum, Finset.sum_mul]
    have hcomp := L.grad.comp (s.image W) c' hCi hShom hc'pc (by rw [hsum]; exact hm)
    show _ ∈ (Submodule.span affineChart Mh : Set A.K)
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ (fun l hl => subset_span ?_)
    refine ⟨(hc' l).2, ?_, ⟨l, (hc' l).1⟩⟩
    rw [← hc'W]
    exact hcomp (W l) (Finset.mem_image_of_mem W hl)
  refine ⟨Mh, ⟨fun a ha => ha.1, fun R1 hR1 => ?_⟩, fun a ha => ha.2.2, ?_⟩
  · have hA0R1 := le_of_mem_spec L hR1
    apply Set.Subset.antisymm
    · rintro x ⟨hx, hxc⟩
      obtain ⟨-, hfr⟩ := (L.base.spec_iff.1 hR1).2
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
      have hb0 : i b ≠ 0 := by simpa using hbU.2.1
      have hloc : ∀ Q ∈ spec C, R1.map i ≤ Q → i a * vd ∈ spanIn Q S := by
        intro Q hQ hle
        rw [← hSgen Q hQ]
        have h1 := hxc Q (hCsub hQ) hle
        have e : i a * vd = i b * (i (a / b) * vd) := by rw [map_div₀]; field_simp
        rw [e]
        exact mul_mem_of_isCoherentIdeal L hΦi (hCsub hQ) (hle ⟨b, hA0R1 hb, rfl⟩) h1
      obtain ⟨s, hs, hsU, hsx⟩ := exists_unit_mul_mem_spanIn_of_forall_mem_spanIn L.base hR1 map_le_cubeChartOfGenerator hloc
      have hm : s * a ∈ spanIn affineChart Mh :=
        hdec (s * a) (affineChart.mul_mem hs ha) (by rw [map_mul, mul_assoc]; exact hsx)
      have hsb : IsUnitIn R1 (s * b) := isUnitIn_mul hsU hbU
      have e : a / b = (s * b)⁻¹ * (s * a) := by
        have := hsU.2.1
        have := hbU.2.1
        field_simp
      rw [e]
      exact mul_mem_spanIn hsb.2.2 (spanIn_subset_of_le hA0R1 hm)
    · intro x hx
      refine ⟨spanIn_subset_of_subset (by exact fun y hy => hA0R1 hy.1) hx, fun R'' hR'' hle => ?_⟩
      have hspec := hCpts R'' hR'' ((Subalgebra.map_mono hA0R1).trans hle)
      have h2 : i x * vd ∈ spanIn R'' ((fun y => y * vd) '' (i '' Mh)) :=
        mul_mem_spanIn_image_mul vd (map_mem_spanIn_image i hle hx)
      rw [← (L.idls.at_pt (isOpenIn_self L B.F.var) hΦi hR'').2.1]
      refine spanIn_subset_spanIn_of_subset ?_ h2
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      apply mem_spanIn_of_mem
      rw [hSgen R'' hspec.1]
      exact spanIn_subset_of_le (le_of_mem_spec L hspec.1) hm.2.1
  · obtain ⟨K0, hK0⟩ := hcos
    refine ⟨g ^ K0, ⟨affineChart.pow_mem hA.gmem _, char _ ?_, isHomogeneous_pow hA.hom _⟩, pow_ne_zero _ hA.g0⟩
    intro R'' hR'' hle
    obtain ⟨-, R, hR, hd⟩ := hCpts R'' hR'' hle
    have hgR : g ∈ A.F.π R := by rw [hA.pi R hR]; exact mem_spanIn_singleton_self R g
    exact hK0 R (hA.sub hR) g hgR R'' hR'' hd.1
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end ExponentComponent

section StableExponentComponent

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

theorem exists_mem_right_of_forall₂ {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, r a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_coeff_expansion_map_mul_monomial {p : LocalPresentation k A.K} {p' : LocalPresentation k B.K} (hp : InducesFixingVariables i v p p') (f : A.K) (d : ι → ℕ) (α) :
    ∃ β, coeff β (p'.τ (i f * ∏ t, v t ^ d t)) = i (coeff α (p.τ f)) * ∏ t, v t ^ d t := by
  obtain ⟨⟨h, -, -, hco⟩, hv⟩ := hp
  refine ⟨Finsupp.equivMapDomain (finCongr h).symm α, ?_⟩
  have hvd : p'.τ (∏ t, v t ^ d t) = C (∏ t, v t ^ d t) := by
    rw [map_prod, map_prod]; exact Finset.prod_congr rfl (fun t _ => by rw [map_pow, map_pow, hv t])
  rw [map_mul, hvd, coeff_mul_C]
  obtain ⟨hf', e⟩ := hco ⟨f, Algebra.mem_top⟩ (Finsupp.equivMapDomain (finCongr h).symm α)
  rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e
  rw [show i f = (i.comp (Subalgebra.val ⊤)) ⟨f, Algebra.mem_top⟩ from rfl, e]
  rfl

theorem isStable_exponentComponent (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (hCubeChartsOverChart : BallFamilies.CubeChartsOverChart k) (hc : IsCube A B i v N) {Φ : IdealSheaf k B.K}
    (hΦi : IsCoherentIdeal B.space Φ) (hΦv : B.F.G.IsHomogeneousIdeal B.space Φ)
    (hΦs : ∀ R'' ∈ B.space, ∀ p', BallFamilies.IsMember B.c R'' p' → BallFamilies.Preserves p'.τ (Φ R'')) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'') :
    A.IsStable (exponentComponent A B i v Φ d) := by
  have hgen : ∀ R ∈ A.space, ∃ affineChart S, ∃ g, HomogeneousPrincipalChart A affineChart g ∧ R ∈ spec affineChart ∧ BirationalSubalgebras.IsGeneratedOn affineChart (exponentComponent A B i v Φ d) S ∧
      (∀ f ∈ S, BirationalSubalgebras.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
    intro R hR
    obtain ⟨affineChart, g, hA, hRA⟩ := exists_homogeneousPrincipalChart_mem_spec L A hR
    obtain ⟨S, hS, hSh, hSn⟩ := exponentComponent_isGeneratedOn_homogeneous L hCubeChartsOverChart hc hΦi hΦv d hcos hA
    exact ⟨affineChart, S, g, hA, hRA, hS, hSh, hSn⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply L.idls.loc
    intro R hR
    obtain ⟨affineChart, S, g, hA, hRA, hS, -, hSn⟩ := hgen R hR
    exact ⟨affineChart, S, hA.chart, hRA, hS, hSn⟩
  · apply L.idls.inv_loc
    intro R hR
    obtain ⟨affineChart, S, g, hA, hRA, hS, hSh, -⟩ := hgen R hR
    exact ⟨affineChart, S, hA.chart, hA.inv, hRA, hS, hSh⟩
  · intro R hR
    obtain ⟨K0, hK0⟩ := hcos
    rw [L.idls.pull_self A.F.var A.F.idl hR]
    intro p hp
    have hpR : p ∈ R := apply_subset_of_isCoherentIdeal L A.F.var A.F.idl hR hp
    exact ⟨hpR, K0, mem_spanIn_of_mem ⟨R.pow_mem hpR _, fun R'' hR'' hle => hK0 R hR p hp R'' hR'' hle⟩⟩
  · intro m hm R hR p hp f hf α
    apply L.icl.span.2.2.1
    apply mem_spanIn_of_mem
    have hkeep := (FC.chainProperties.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
    refine ⟨hkeep f hf.1 α, fun R'' hR'' hle => ?_⟩
    obtain ⟨m', hm', hrel⟩ := exists_mem_right_of_forall₂ hc.lifts hm
    have hl := isLocalSubalgebra_of_mem L B.F.var hR''
    have hS := isLocalSubalgebra_comap i hl
    have hRS : R ≤ R''.comap i := fun x hx => hle ⟨x, hx, rfl⟩
    have hpS : p ∈ m.presentationsAt (R''.comap i) := by
      obtain ⟨idx, rfl, R₀, hR₀, hdom⟩ := hp
      obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((le_of_mem_spec L hR₀).trans (hdom.1.trans hRS))
      exact ⟨idx, rfl, R3, hCentreMem, hd3⟩
    obtain ⟨p', hp', hind⟩ := (hrel R'' hR'').2 p hpS
    obtain ⟨β, hβ⟩ := exists_coeff_expansion_map_mul_monomial hind f d α
    have := hΦs R'' hR'' p' (Or.inr ⟨m', hm', hp'⟩) _ (hf.2 R'' hR'' hle) β
    rwa [hβ] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end StableExponentComponent

section IntegralClosureMulPow

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem le_of_dominates (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {R R1 S : Subalgebra k K} (hR : R ∈ X) (hR1 : R1 ∈ X) (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hRS : R ≤ S) (hd : Dominates S R1) :
    R ≤ R1 := by
  obtain ⟨A1, -, hRA1, hA1X⟩ := L.var.pt hX hR
  obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((le_of_mem_spec L hRA1).trans hRS)
  have e := L.var.dom_eq hX hR1 (hA1X hCentreMem) hS hd hd3
  subst e
  intro x hx
  obtain ⟨-, hfr⟩ := (L.base.spec_iff.1 hRA1).2
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
  have hbR1 : b ∈ R1 := le_of_mem_spec L hCentreMem hb
  have hbU1 : IsUnitIn R1 b := by
    by_contra hn
    exact (hd.2 ⟨hbR1, hn⟩).2 ⟨hRS hbU.1, hbU.2.1, hRS hbU.2.2⟩
  rw [div_eq_mul_inv]
  exact R1.mul_mem (le_of_mem_spec L hCentreMem ha) hbU1.2.2

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem exists_eq_map_mul_monomial_of_isHomogeneous (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) (hc : IsCube A B i v N) {x : B.K} (hx : BirationalSubalgebras.IsHomogeneous B.F.G x) :
    ∃ f : A.K, ∃ e : ι → ℤ, x = i f * ∏ t, v t ^ e t := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨w, hw⟩ := hx
  have h1 := (hCubeGradingCharacterization i ι v N A.F.G B.F.G σ ⟨hc.pos, hc.indep, hc.gen⟩ hσ).1 (fun a => w (σ.symm (Sum.inl a)))
    (fun t => w (σ.symm (Sum.inr t)))
  have hw' : (fun b => Sum.elim (fun a => w (σ.symm (Sum.inl a))) (fun t => w (σ.symm (Sum.inr t))) (σ b)) = w := by
    funext b
    rcases h : σ b with a | t
    · simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]
  rw [hw'] at h1
  have : x ∈ (B.F.G.pc w : Set B.K) := hw
  rw [h1] at this
  obtain ⟨f, -, rfl⟩ := this
  exact ⟨f, _, rfl⟩

theorem variable_ne_zero (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCube A B i v N) (a : ι) : v a ≠ 0 :=
  (((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2 ⊤ (L.var.top B.F.var)).2.1

def integralClosureMulPow (B : LocalizedFrame k) {ι : Type} [Fintype ι] (Ξ : IdealSheaf k B.K) (v : ι → B.K) (n : ℕ) : IdealSheaf k B.K :=
  BirationalSubalgebras.integralClosureIdeal (mulIdeal Ξ (principalIdeal ((∏ t, v t) ^ n)))

theorem isCoherentIdeal_integralClosureMulPow (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (FC : FamilyHypotheses k) (C : OrderCalculus k) (hc : IsCube A B i v N) {Ξ : IdealSheaf k B.K}
    (hΞ : B.IsStable Ξ) (n : ℕ) : IsCoherentIdeal B.space (integralClosureMulPow B Ξ v n) ∧ B.F.G.IsHomogeneousIdeal B.space (integralClosureMulPow B Ξ v n) ∧
      ∀ R'' ∈ B.space, ∀ p', BallFamilies.IsMember B.c R'' p' → BallFamilies.Preserves p'.τ (integralClosureMulPow B Ξ v n R'') := by
  have hP : B.IsStable (principalIdeal ((∏ t, v t) ^ n)) := by
    rw [← Finset.prod_pow]; exact isStable_principalIdeal_prod_pow_vars Fm C hc (fun _ => n)
  have hM : B.IsStable (mulIdeal Ξ (principalIdeal ((∏ t, v t) ^ n))) := ((C.see.st B).2.2 _ _ hΞ hP).1
  have hInv : BallFamilies.IsStable B.c B.space (mulIdeal Ξ (principalIdeal ((∏ t, v t) ^ n))) := ⟨hM.1.1, hM.1.2.1, hM.2⟩
  have hEqv := (FC.chainProperties.isEquivariant_and_blowup_of_isStable B.c B.F.var B.F.inv hInv).1
  have hS := (FC.stability.icl_rad B.c B.F.var B.F.inv hEqv hInv).1
  exact ⟨hS.1, L.iclInv hM.1.1 hM.1.2.1, hS.2⟩

theorem exists_pow_mul_monomial_mem_integralClosureMulPow (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCube A B i v N) {Ξ : IdealSheaf k B.K} (hΞ : B.IsStable Ξ) (n : ℕ) :
    ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → ∀ d : ι → ℕ,
      i (p ^ K) * ∏ t, v t ^ d t ∈ integralClosureMulPow B Ξ v n R'' := by
  have hπB : IsCoherentIdeal B.space B.boundaryIdeal := (L.model.var (L.model.self B.F).1).2.2.2.1.1
  obtain ⟨M₀, hM₀⟩ := L.idls.pow_le B.F.var hΞ.1.1 hπB hΞ.1.2.2
  refine ⟨M₀ + n * ∑ a, N a, ?_⟩
  intro R hR p hp R'' hR'' hle d
  have h'' : R'' ∈ B.F.X := hR''
  rw [hc.X_eq] at h''
  obtain ⟨R1, hR1, hd1, hspec⟩ := h''
  have hl := isLocalSubalgebra_of_mem L B.F.var hR''
  have hRR1 : R ≤ R1 :=
    le_of_dominates L A.F.var hR hR1 (isLocalSubalgebra_comap i hl) (fun x hx => hle ⟨x, hx, rfl⟩) (dominates_comap i hd1)
  have hpR1 : p ∈ A.F.π R1 := by
    rw [L.idls.gen A.F.var A.F.idl hR hR1 hRR1]; exact mem_spanIn_of_mem hp
  have hR''le := le_of_mem_spec L hspec
  have hv0 : ∀ a, v a ≠ 0 := variable_ne_zero L Fm hc
  have hv : ∀ a, v a ∈ R'' := fun a =>
    hR''le (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hq : ∀ a, i p ^ N a / v a ∈ R'' := by
    intro a
    apply hR''le
    apply le_normalization
    apply Algebra.subset_adjoin
    refine Or.inr (Set.mem_iUnion.2 ⟨a, p ^ N a, ?_, by show i (p ^ N a) / v a = _; rw [map_pow]⟩)
    show p ^ N a ∈ ((Submodule.span R1 (A.F.π R1) ^ N a : Submodule R1 A.K) : Set A.K)
    exact Submodule.pow_mem_pow _ (subset_span hpR1) _
  have hip : i p ∈ B.boundaryIdeal R'' := by
    show i p ∈ pullback B.F.X B.F.π R''
    rw [L.idls.pull_self B.F.var B.F.idl hR'', hc.π_eq R'' hR'', pullbackIdeal_apply_eq_spanIn_image i L.var A.F.var hR1 hl hd1]
    exact mem_spanIn_of_mem ⟨p, hpR1, rfl⟩
  have hpow : i p ^ M₀ ∈ Ξ R'' := by
    apply hM₀ M₀ le_rfl R'' hR''
    show i p ^ M₀ ∈ ((Submodule.span R'' (B.boundaryIdeal R'') ^ M₀ : Submodule R'' B.K) : Set B.K)
    exact Submodule.pow_mem_pow _ (subset_span hip) _
  set y := ∏ a, (i p ^ N a / v a) ^ n
  have hy : y ∈ R'' := Subalgebra.prod_mem _ (fun a _ => Subalgebra.pow_mem _ (hq a) _)
  have hvd : ∏ t, v t ^ d t ∈ R'' := Subalgebra.prod_mem _ (fun a _ => Subalgebra.pow_mem _ (hv a) _)
  have hy' : y * (∏ t, v t) ^ n = i p ^ (n * ∑ a, N a) := by
    simp only [y]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun a _ => show (i p ^ N a / v a) ^ n * v a ^ n = i p ^ (n * N a) by
      rw [← mul_pow, div_mul_cancel₀ _ (hv0 a), ← pow_mul, mul_comm])]
    rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have e : i (p ^ (M₀ + n * ∑ a, N a)) * ∏ t, v t ^ d t =
      (i p ^ M₀ * (y * ∏ t, v t ^ d t)) * (∏ t, v t) ^ n := by
    rw [map_pow, pow_add, ← hy']; ring
  rw [e]
  apply L.icl.span.2.2.1
  apply mem_spanIn_of_mem
  apply mem_spanIn_of_mem
  exact ⟨_, mul_mem_of_isCoherentIdeal L hΞ.1.1 hR'' (R''.mul_mem hy hvd) hpow, _, mem_spanIn_singleton_self _ _, by ring⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end IntegralClosureMulPow

section MonomialQuotientOfStableIdeal

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem of_gaussExtensionProperties (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (FC : FamilyHypotheses k) (C : OrderCalculus k) (hG : GaussExtensionProperties k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k)
    (hCubeChartsOverChart : BallFamilies.CubeChartsOverChart k) : HomogeneousComponentsOfStableIdeal k := by
  intro A B i ι _ v N hc Ξ hΞ
  classical
  obtain ⟨s, hsg, hscov⟩ := exists_finset_homogeneousPrincipalChart_cover L A
  have hgenS : ∀ c ∈ s, ∃ S : Set B.K, S.Finite ∧ BirationalSubalgebras.IsGeneratedOn (BallFamilies.cubeChartOfGenerator i c.1 c.2 v N) Ξ S ∧
      ∀ x ∈ S, ∃ f : A.K, ∃ e : ι → ℤ, x = i f * ∏ t, v t ^ e t := by
    intro c hc'
    obtain ⟨hCc, hCsub, hCi, -, -⟩ := isAffineChart_cubeChartOfGenerator L hCubeChartsOverChart hc (hsg c hc')
    obtain ⟨S, hSf, hSg, hSh, -, -⟩ := L.idls.inv_fin hΞ.1.1 hΞ.1.2.1 hCc hCi hCsub
    exact ⟨S, hSf, hSg, fun x hx => exists_eq_map_mul_monomial_of_isHomogeneous hCubeGradingCharacterization hc (hSh x hx)⟩
  choose! Sf hSf hSg hSe using hgenS
  choose! ff ee hfe using hSe
  set E : Set (ι → ℤ) := ⋃ c ∈ (s : Set (Subalgebra k A.K × A.K)), ee c '' Sf c
  have hEfin : E.Finite := Set.Finite.biUnion s.finite_toSet (fun c hc' => (hSf c hc').image _)
  set n : ℕ := ∑ e ∈ hEfin.toFinset, ∑ t, (-(e t)).toNat
  have hnn : ∀ e ∈ E, ∀ t, 0 ≤ e t + n := by
    intro e he t
    have h1 : (-(e t)).toNat ≤ ∑ t', (-(e t')).toNat :=
      Finset.single_le_sum (f := fun t' => (-(e t')).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h2 : ∑ t', (-(e t')).toNat ≤ n :=
      Finset.single_le_sum (f := fun e' : ι → ℤ => ∑ t', (-(e' t')).toNat) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset hEfin).2 he)
    have h3 : -(e t) ≤ ((-(e t)).toNat : ℤ) := Int.self_le_toNat _
    omega
  set D : Finset (ι → ℕ) := insert 0 (hEfin.toFinset.image (fun (e : ι → ℤ) t => (e t + (n : ℤ)).toNat))
  obtain ⟨hΦi, hΦv, hΦs⟩ := isCoherentIdeal_integralClosureMulPow L Fm FC C hc hΞ n
  obtain ⟨K0, hK0⟩ := exists_pow_mul_monomial_mem_integralClosureMulPow L Fm hc hΞ n
  have hv0 : ∀ a, v a ≠ 0 := variable_ne_zero L Fm hc
  refine ⟨D, exponentComponent A B i v (integralClosureMulPow B Ξ v n), n, Finset.insert_nonempty _ _,
    fun d => isStable_exponentComponent L FC hCubeChartsOverChart hc hΦi hΦv hΦs d ⟨K0, fun R hR p hp R'' hR'' hle => hK0 R hR p hp R'' hR'' hle d⟩,
    fun R'' hR'' => ?_⟩
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_map_of_isCube hc hR''
  have hl := isLocalSubalgebra_of_mem L B.F.var hR''
  apply Set.Subset.antisymm
  · apply L.icl.mono le_rfl
    show monomialIdealSum A B i v D (exponentComponent A B i v (integralClosureMulPow B Ξ v n)) R'' ⊆ integralClosureIdeal R'' _
    unfold monomialIdealSum
    rw [← L.icl.span.1]
    apply spanIn_subset_spanIn_of_subset
    intro z hz
    obtain ⟨d, -, y, hy, rfl⟩ := Set.mem_iUnion₂.1 hz
    rw [pullbackIdeal_apply_eq_spanIn_image i L.var A.F.var hR1 hl hd1] at hy
    refine spanIn_subset_spanIn_of_subset ?_ (mul_mem_spanIn_image_mul _ hy)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_spanIn_of_mem (hg.2 R'' hR'' hd1.1)
  · apply L.icl.mono le_rfl
    obtain ⟨c, hcs, hR1c⟩ := hscov R1 hR1
    obtain ⟨-, -, -, -, hpts⟩ := isAffineChart_cubeChartOfGenerator L hCubeChartsOverChart hc (hsg c hcs)
    have hA0R1 := le_of_mem_spec L hR1c
    have hR''C := (hpts R'' hR'' ((Subalgebra.map_mono hA0R1).trans hd1.1)).1
    have hR1pt : BirationalSubalgebras.IsPoint R1 := by
      obtain ⟨A1, hA1, hRA1, -⟩ := L.var.pt A.F.var hR1
      exact ⟨A1, hA1, hRA1⟩
    have key : ∀ x ∈ Sf c, x * (∏ t, v t) ^ n ∈ monomialIdealSum A B i v D (exponentComponent A B i v (integralClosureMulPow B Ξ v n)) R'' := by
      intro x hx
      have hxe := hfe c hcs x hx
      have heE : ee c x ∈ E := Set.mem_iUnion₂.2 ⟨c, hcs, x, hx, rfl⟩
      set d : ι → ℕ := fun t => (ee c x t + (n : ℤ)).toNat with hd
      have hdD : d ∈ D :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨ee c x, (Set.Finite.mem_toFinset hEfin).2 heE, rfl⟩)
      have hxd : x * (∏ t, v t) ^ n = i (ff c x) * ∏ t, v t ^ d t := by
        conv_lhs => rw [hxe]
        rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        rw [← zpow_natCast (v t) n, ← zpow_add₀ (hv0 t), ← zpow_natCast (v t) (d t), hd]
        dsimp only
        rw [Int.toNat_of_nonneg (hnn _ heE t)]
      have hf : ff c x ∈ exponentComponent A B i v (integralClosureMulPow B Ξ v n) d R1 := by
        refine ⟨mem_of_mul_monomial_mem_cubeChartOfGenerator L hG hc (hsg c hcs).gmem hR1pt hA0R1
          (by rw [← hxe]; exact (hSg c hcs).1 hx), ?_⟩
        intro R''' hR''' hle
        have hC3 := (hpts R''' hR''' ((Subalgebra.map_mono hA0R1).trans hle)).1
        rw [← hxd]
        apply L.icl.span.2.2.1
        apply mem_spanIn_of_mem
        apply mem_spanIn_of_mem
        exact ⟨x, by rw [(hSg c hcs).2 R''' hC3]; exact mem_spanIn_of_mem hx, _, mem_spanIn_singleton_self _ _, rfl⟩
      rw [hxd]
      unfold monomialIdealSum
      apply mem_spanIn_of_mem
      refine Set.mem_iUnion₂.2 ⟨d, hdD, i (ff c x), ?_, rfl⟩
      rw [pullbackIdeal_apply_eq_spanIn_image i L.var A.F.var hR1 hl hd1]
      exact mem_spanIn_of_mem ⟨ff c x, hf, rfl⟩
    show mulIdeal Ξ (principalIdeal ((∏ b, v b) ^ n)) R'' ⊆ _
    unfold mulIdeal
    rw [← L.icl.span.1]
    apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [(hSg c hcs).2 R'' hR''C] at ha
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hb
    have h2 : a * (∏ t, v t) ^ n ∈
        spanIn R'' (integralClosureIdeal R'' (monomialIdealSum A B i v D (exponentComponent A B i v (integralClosureMulPow B Ξ v n)) R'')) := by
      refine spanIn_subset_spanIn_of_subset ?_ (mul_mem_spanIn_image_mul _ ha)
      rintro _ ⟨x, hx, rfl⟩
      exact mem_spanIn_of_mem (L.icl.span.2.2.1 (mem_spanIn_of_mem (key x hx)))
    have := mul_mem_spanIn hr h2
    convert this using 1
    ring
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end MonomialQuotientOfStableIdeal

section HomogeneousComponentsOfStableIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem stableBlowupOrdersMonomials_of_monomialIsQuotientOfStable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStable k) : StableBlowupOrdersMonomials k := by
  intro A B i ι _ v N hc s y S hs hy hS
  classical
  obtain ⟨I, hI, hIz⟩ := HomogeneousComponentsOfStableIdeal.exists_isStable_isPrincipalAt_orders_quotients L Fm C hMonomialIsQuotientOfStable hc hs hy S hS (S ×ˢ S)
    (fun q hq => Finset.mem_product.1 hq)
  refine ⟨I, hI, fun y' hy' hB hd => ?_⟩
  obtain ⟨⟨T, hT, hTf, -, e⟩, hpr⟩ := hIz y' hy' hB hd
  exact ⟨⟨T, hT, hTf, e⟩, fun hp f hf g hg => hpr hp (f, g) (Finset.mem_product.2 ⟨hf, hg⟩)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end HomogeneousComponentsOfStableIdeal
