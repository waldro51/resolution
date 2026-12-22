module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions

@[expose] public section

section DominationComap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChainPreservesChartAdjoin
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R : Subalgebra k K') (f : K) :
    IsUnitIn (R.comap i) f ↔ IsUnitIn R (i f) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a, (map_ne_zero i).2 b, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, (map_ne_zero i).1 b, c⟩

theorem hasCenter_comap_of_isRestriction (i : K →ₐ[k] K') {w' : SeminormPoint k K'} {w : SeminormPoint k K} (h : IsRestriction i w' w) {R' : Subalgebra k K'}
    (hc : w'.HasCenterOn R') : w.HasCenterOn (R'.comap i) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [h.1]
    exact hc.1 hf
  · rw [h.2 f, isUnitIn_comap_iff]
    exact hc.2 (i f) hf

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R R₀ : Subalgebra k K} (hc : w.HasCenterOn R) (hd : Dominates R R₀) : w.HasCenterOn R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 f (hd.1 hf)
  refine ⟨h1, h2.trans ?_⟩
  constructor
  · intro hnu hu
    exact hnu ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (hd.2 ⟨hf, hnu⟩).2

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun f hf => h.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩),
    fun f hf => ⟨h.1 (Subalgebra.mem_map.2 ⟨f, hf.1, rfl⟩), ?_⟩⟩
  rw [isUnitIn_comap_iff]
  have hN : i f ∈ nonUnitsIn (R.map i) := by
    refine ⟨Subalgebra.mem_map.2 ⟨f, hf.1, rfl⟩, fun hu => hf.2 ⟨hf.1, ?_, ?_⟩⟩
    · intro h0
      exact hu.2.1 (by rw [h0, map_zero])
    · obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hu.2.2
      have : g = f⁻¹ := (i : K →+* K').injective (by show i g = i f⁻¹; rw [hgi, map_inv₀])
      exact this ▸ hg
  exact (h.2 hN).2

theorem exists_dominates_comap_of_mem_monomialCube (i : K →ₐ[k] K') {ι : Type} {V : BirationalSpace k K} {π : IdealSheaf k K} {v : ι → K'} {N : ι → ℕ}
    {R' : Subalgebra k K'} (h : R' ∈ monomialCube i V π v N) : ∃ R ∈ V, Dominates (R'.comap i) R := by
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, dominates_comap_of_dominates_map i hd⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem r.2 hx

theorem boundaryIdeal_subset {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  exact spanIn_subset fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx))

theorem pullback_subset {j : ℕ} (F : TorusVarietyWithBoundary k K j) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset F hR₀ hf)

theorem isOpenIn_self {j : ℕ} (F : TorusVarietyWithBoundary k K j) : IsOpenIn F.X F.X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, -, hRA, hAX⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hAX⟩⟩

theorem logCoord_mem_monomials {η : SeminormPoint k K} (C : LogRegularLocalRing η) (π : IdealSheaf k K) (hπ : π C.R ⊆ C.R)
    (hrad : radicalIn C.R (π C.R) = radicalIn C.R {∏ i, C.x i}) (i : Fin C.r) : C.x i ∈ monomials π C.R := by
  have hx : ∀ j, C.x j ∈ C.R := fun j => by
    have : C.x j ∈ nonUnitsIn C.R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)
    exact this.1
  refine ⟨hx i, C.x_ne i, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn C.R (π C.R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hf'
  obtain ⟨hfR, n, hn⟩ := hf'
  refine ⟨hfR, n, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  show f ^ n ∈ Submodule.span C.R {C.x i}
  rw [← hr, ← Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ i)]
  apply Submodule.mem_span_singleton.2
  refine ⟨r * ⟨∏ j ∈ Finset.univ.erase i, C.x j, prod_mem fun j _ => hx j⟩, ?_⟩
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  ring
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChainPreservesChartAdjoin

end DominationComap

section AdjoinEqTopAlgHom

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChainPreservesChartAdjoin
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

theorem equivMapDomain_finCongr_refl {n : ℕ} (h : n = n) (d : Fin n →₀ ℕ) : Finsupp.equivMapDomain (finCongr h) d = d := by
  ext x; simp

theorem hasCoeffsIn_and_isUnitMultiple_map_of_adjoin_eq_top {k K₀ Kc K₁ : Type u} [Field k] [Field K₀] [Algebra k K₀] [Field Kc] [Algebra k Kc] [Field K₁]
    [Algebra k K₁] {ι : Type} (ic : K₀ →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K₀ →ₐ[k] K₁) (κ : Kc →ₐ[k] K₁)
    (hgen : IntermediateField.adjoin k (Set.range ic ∪ Set.range μ) = ⊤) (hκ : ∀ f, κ (ic f) = i₁ f)
    {n₀ n₁ n₂ : ℕ} (h₁ : n₁ = n₀) (h₂ : n₂ = n₀) (τ₀ : K₀ → MvPowerSeries (Fin n₀) K₀)
    (τ₁ : K₁ →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n₁) K₁) (τc : Kc →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n₂) Kc)
    (hi₁ : ∀ f d, coeff d (τ₁ (i₁ f)) = i₁ (coeff (Finsupp.equivMapDomain (finCongr h₁) d) (τ₀ f)))
    (hic : ∀ f d, coeff d (τc (ic f)) = ic (coeff (Finsupp.equivMapDomain (finCongr h₂) d) (τ₀ f)))
    (hμ₁ : ∀ b, τ₁ (κ (μ b)) = C (κ (μ b))) (hμc : ∀ b, τc (μ b) = C (μ b)) :
    ∀ (Sc : Set Kc) (B : Set K₁), (∀ g ∈ Sc, κ g ∈ B) →
      (∀ g, HasCoeffsIn Sc (τc g) → HasCoeffsIn B (τ₁ (κ g))) ∧ (∀ x, IsUnitMultiple Sc τc x → IsUnitMultiple B τ₁ (κ x)) := by
  subst h₁; subst h₂
  simp only [equivMapDomain_finCongr_refl] at hi₁ hic
  have key : ∀ g, τ₁ (κ g) = MvPowerSeries.map (κ : Kc →+* K₁) (τc g) := by
    intro g
    have := AlgHom.congr_fun (BallFamilies.PowerSeriesHomExtension.algHom_ext_of_range_algebraMap_subset (k := k) (Set.range ic ∪ Set.range μ) (τ₁.comp (κ.restrictScalars (⊥ : Subfield k))) ((MvPowerSeries.mapAlgHom (κ.restrictScalars (⊥ : Subfield k))).comp τc) hgen
      (by
        rintro f (⟨f, rfl⟩ | ⟨b, rfl⟩)
        · ext d
          simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map, hκ, hi₁, hic]
          exact (hκ _).symm
        · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPowerSeries.mapAlgHom_apply, hμ₁, hμc, MvPowerSeries.map_C]
          rfl)) g
    simpa [MvPowerSeries.mapAlgHom_apply] using this
  intro Sc B hB
  refine ⟨fun g hg d => ?_, fun x hx => ?_⟩
  · rw [key, MvPowerSeries.coeff_map]; exact hB _ (hg d)
  · obtain ⟨u, hu, hu0, hxu⟩ := hx
    refine ⟨MvPowerSeries.map (κ : Kc →+* K₁) u, fun d => ?_, ?_, ?_⟩
    · rw [MvPowerSeries.coeff_map]; exact hB _ (hu d)
    · rw [MvPowerSeries.constantCoeff_map, hu0, map_one]
    · rw [key, hxu, map_mul, MvPowerSeries.map_C]; rfl

theorem exists_mem_of_forall₂_of_forall₂_of_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {T : β → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, List.Forall₂ P as bs → List.Forall₂ Q as cs →
      List.Forall₂ T bs ds → ∀ x ∈ ds, ∃ a b c, b ∈ bs ∧ c ∈ cs ∧ P a b ∧ Q a c ∧ T b x
  | _, _, _, _, List.Forall₂.nil, _, h, x, hx => by cases h; simp at hx
  | _, _, _, _, List.Forall₂.cons hab hP, List.Forall₂.cons hac hQ, List.Forall₂.cons hbd hT, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, _, List.mem_cons_self, List.mem_cons_self, hab, hac, hbd⟩
      · obtain ⟨a, b, c, hb, hc, h1, h2, h3⟩ := exists_mem_of_forall₂_of_forall₂_of_forall₂ hP hQ hT x hx
        exact ⟨a, b, c, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hc, h1, h2, h3⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChainPreservesChartAdjoin

end AdjoinEqTopAlgHom

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChainPreservesChartAdjoin
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem chainPreservesChartAdjoin_of_chainProperties (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k) (hMod : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hCh : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k)
    (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k) : ChainPreservesChartAdjoin k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hIn X A₁ i₁ v η₁ κ hcube hG hκi hκμ s R l hs hCn hW hκR γ q hq
  obtain ⟨l', hll, hF⟩ := hW
  obtain rfl : l = l' := (List.cons.inj hll).2
  have h1 := hcube.lifts
  have h2 := hIn.cube.lifts
  unfold LiftsFamilies at h1 h2
  obtain ⟨m, m', mc, -, hmcM, hL1, hLc, hqm⟩ := exists_mem_of_forall₂_of_forall₂_of_forall₂ h1 h2 hF q hq
  obtain ⟨i', rfl, R₀, hR₀s, hRR₀⟩ := hqm
  have hR₀X : R₀ ∈ A₁.space := (m'.chart i').2.1 hR₀s
  obtain ⟨p, hp, hind1⟩ := (hL1 R₀ hR₀X).1 (m'.p i') ⟨i', rfl, R₀, hR₀s, dominates_refl R₀⟩
  have hc₁ : η.HasCenterOn (R₀.comap i₁) := hasCenter_comap_of_isRestriction i₁ hG.1 (hasCenter_of_dominates hCn.2 hRR₀)
  have hR₀X' : R₀ ∈ monomialCube i₁ A₀.space A₀.F.π v (fun _ => 1) := hcube.X_eq ▸ hR₀X
  obtain ⟨y, hyX, hdy⟩ := exists_dominates_comap_of_mem_monomialCube i₁ hR₀X'
  have hGc := (X.cell γ).2.1
  have hCnc := (X.cell γ).2.2.1
  obtain ⟨R'', hR''X, -, -, -, -, -, -, hdR''⟩ := hCnc.1
  have hc₂ : η.HasCenterOn (R''.comap ic) := hasCenter_comap_of_isRestriction ic hGc.1 (hasCenter_of_dominates hCnc.2 hdR'')
  have hR''X' : R'' ∈ monomialCube ic A₀.space A₀.F.π μ (fun _ => 1) := hIn.cube.X_eq ▸ hR''X
  obtain ⟨z, hzX, hdz⟩ := exists_dominates_comap_of_mem_monomialCube ic hR''X'
  obtain rfl : y = z := hPt.cen_uniq A₀.F.var hyX hzX (hasCenter_of_dominates hc₁ hdy) (hasCenter_of_dominates hc₂ hdz)
  have hp' : p ∈ m.presentationsAt (R''.comap ic) := by
    rw [hCh.at_dom m A₀.F.var hyX (hPt.cen_loc hc₂) hdz, ← hCh.at_dom m A₀.F.var hyX (hPt.cen_loc hc₁) hdy]
    exact hp
  obtain ⟨pc, hpc, hindc⟩ := (hLc R'' hR''X).2 p hp'
  have hpcC : pc ∈ mc.presentationsAt (X.C γ).R := by
    obtain ⟨i'', rfl, R₃, h3, hd3⟩ := hpc
    exact ⟨i'', rfl, R₃, h3, dominates_trans hdR'' hd3⟩
  have hMem : IsMember Ac.c (X.C γ).R pc := Or.inr ⟨mc, hmcM, hpcC⟩
  have hInv : IsStable Ac.c Ac.space X.Ξ₁ := ⟨X.st.1.1, X.st.1.2.1, X.st.2⟩
  have hkeep : Preserves pc.τ (X.C γ).R := (hCh.isEquivariant_and_blowup_of_isStable Ac.c Ac.F.var Ac.F.inv hInv).2 _ hCnc.1 pc hMem
  have hmono : ∀ i, (X.C γ).x i ∈ monomials (pullback Ac.F.X Ac.F.π) (X.C γ).R :=
    logCoord_mem_monomials _ _ (pullback_subset Ac.F _) (X.cell γ).2.2.2.1
  have hsc : ∀ i, IsUnitMultiple (X.C γ).R pc.τ ((X.C γ).x i) := fun i =>
    (hCh.mono_eqv Ac.c (hMod.self Ac.F).1 (isOpenIn_self Ac.F) Ac.F.inv _ (X.C γ).pt ⟨R'', hR''X, hdR''⟩ pc hMem
      hkeep).2 _ (hmono i)
  obtain ⟨⟨e₁, -, -, hco₁⟩, hv₁⟩ := hind1
  obtain ⟨⟨e₂, -, -, hco₂⟩, hμc⟩ := hindc
  have T := hasCoeffsIn_and_isUnitMultiple_map_of_adjoin_eq_top ic μ i₁ (κ γ) hIn.cube.gen (hκi γ) e₁ e₂ (fun f => p.τ f) (m'.p i').τ pc.τ
    (fun f d => by
      obtain ⟨_, e⟩ := hco₁ ⟨f, Algebra.mem_top⟩ d
      simpa using e)
    (fun f d => by
      obtain ⟨_, e⟩ := hco₂ ⟨f, Algebra.mem_top⟩ d
      simpa using e)
    (fun b => by rw [hκμ]; exact hv₁ _) hμc
  set S := Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) with hSdef
  have hsub : ∀ g ∈ ((X.C γ).R : Set Ac.K), κ γ g ∈ (S : Set A₁.K) := fun g hg =>
    Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩)
  have T' := T _ _ hsub
  refine ⟨?_, fun i => T'.2 _ (hsc i), hv₁⟩
  intro f hf
  refine hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) (m'.p i').τ (B := S) ?_ f hf
  rintro g (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
  · exact T'.1 g (hkeep g hg)
  · rw [hv₁ a]
    intro d
    classical
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
    · exact S.zero_mem
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
