module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

section ComplementVariablesIndependent

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace TubePoints

theorem complementVarsIndependent : GoodIdealOnSquareExists.ComplementVarsIndependent k := by
  intro A₀ Ac AU ι υ _ _ ic μ iU u N cp κ hc hU hκi hκμ
  classical
  have hrange : κ.fieldRange =
      IntermediateField.adjoin k ((iU.fieldRange : Set AU.K) ∪ u '' Set.range cp) := by
    rw [AlgHom.fieldRange_eq_map, ← hc.gen, IntermediateField.adjoin_map]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, hx | hx, rfl⟩
      · obtain ⟨f, rfl⟩ := hx
        refine IntermediateField.subset_adjoin k _ (Or.inl ?_)
        rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
        exact ⟨f, (hκi f).symm⟩
      · obtain ⟨b, rfl⟩ := hx
        exact IntermediateField.subset_adjoin k _ (Or.inr ⟨cp b, ⟨b, rfl⟩, (hκμ b).symm⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ (hx | ⟨a, ⟨b, rfl⟩, rfl⟩)
      · rw [SetLike.mem_coe, AlgHom.mem_fieldRange] at hx
        obtain ⟨f, rfl⟩ := hx
        exact IntermediateField.subset_adjoin k _ ⟨ic f, Or.inl ⟨f, rfl⟩, hκi f⟩
      · exact IntermediateField.subset_adjoin k _ ⟨μ b, Or.inr ⟨b, rfl⟩, hκμ b⟩
  have hind : AlgebraicIndependent (Algebra.adjoin iU.fieldRange (u '' Set.range cp))
      (fun a : ((Set.range cp)ᶜ : Set υ) => u a) :=
    hU.indep.adjoin_of_disjoint disjoint_compl_right
  have hind2 := IntermediateField.algebraicIndependent_adjoin_iff.mpr hind
  have hL : (IntermediateField.adjoin iU.fieldRange (u '' Set.range cp)).restrictScalars k
      = κ.fieldRange := by
    rw [hrange, IntermediateField.restrictScalars_adjoin]
  have hmem : ∀ x ∈ κ.fieldRange,
      x ∈ IntermediateField.adjoin iU.fieldRange (u '' Set.range cp) := by
    intro x hx
    rw [← hL] at hx
    exact hx
  let f : κ.fieldRange →+* IntermediateField.adjoin iU.fieldRange (u '' Set.range cp) :=
    { toFun := fun x => ⟨x.1, hmem x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨?_, ?_⟩
  · exact AlgebraicIndependent.of_ringHom_of_comp_eq f (RingHom.id AU.K) hind2
      (by intro x y h; have h' := congrArg Subtype.val h; exact Subtype.ext h')
      (RingHom.ext fun _ => rfl)
  · rw [eq_top_iff, ← hU.gen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin k _ (Or.inl ⟨ic f, hκi f⟩)
    · by_cases ha : a ∈ Set.range cp
      · obtain ⟨b, rfl⟩ := ha
        exact IntermediateField.subset_adjoin k _ (Or.inl ⟨μ b, hκμ b⟩)
      · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨a, ha⟩, rfl⟩)

end TubePoints

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end ComplementVariablesIndependent

section GaussPointsOfSquare

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace TubePoints

variable {k}

theorem isFractionSubalgebra_support_of_mem_tube (A : LocalizedFrame k) (η : A.Point) (h : η ∈ A.F.tube A.space) : IsFractionSubalgebra η.R := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := A.F.var
  have hm : η.R ∈ A.F.X := h.1
  rw [hX] at hm
  obtain ⟨B, hB, hR⟩ := Set.mem_iUnion₂.1 hm
  obtain ⟨p, -, hp⟩ := hR
  rw [hp]
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hch B hB).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩

theorem pow_le_of_exp_neg_lt (x : ℝ) (n : ℕ) (hx : x = Real.exp (-1)) (c : ℝ) (h : Real.exp (-(n : ℝ)) < c) : x ^ n ≤ c := by
  rw [hx, ← Real.exp_nat_mul, show (n : ℝ) * -1 = -(n : ℝ) by ring]
  exact h.le

end TubePoints

theorem GoodIdealOnSquareExists.gaussPointsOfSquare_of_gaussPointsOfCubes (hG : GaussExtensionProperties k) (hGC : GaussPointsOfCubes k) : GoodIdealOnSquareExists.GaussPointsOfSquare k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU c r η η' ζ hc hsq hη hcb hrb hη' hζ
  have hπ : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hη.2
  have htη : η ∈ A₀.F.tube A₀.space := hη.1
  have hpos : ∀ x, 0 < Sum.elim r c x := by
    rintro (b | a)
    · exact lt_trans (Real.exp_pos _) (hrb b).1
    · exact lt_trans (Real.exp_pos _) (hcb a).1
  have hVU : IsPureTranscendentalBy iU u := ⟨hsq.cU.indep, hsq.cU.gen⟩
  have hVBU : IsPureTranscendentalBy jU (fun b => jc (μ b)) := ⟨hsq.BU.indep, hsq.BU.gen⟩
  have hVBc : IsPureTranscendentalBy jc (fun a => jU (u a)) := ⟨hsq.Bc.indep, hsq.Bc.gen⟩
  have hVc : IsPureTranscendentalBy ic μ := ⟨hc.indep, hc.gen⟩
  have hcomp : jU.comp iU = jc.comp ic := AlgHom.ext hsq.comm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hGC A₀ AU iU υ u N hsq.cU).2 η η' c htη
      (fun a => ⟨TubePoints.pow_le_of_exp_neg_lt _ _ hπ _ (hcb a).1, (hcb a).2.le⟩) hη').1
  · refine ((hGC A₀ B (jc.comp ic) (ι ⊕ υ) _ (Sum.elim (fun _ => 1) N) hsq.B0).2 η ζ (Sum.elim r c) htη ?_ hζ).1
    rintro (b | a)
    · exact ⟨TubePoints.pow_le_of_exp_neg_lt _ 1 hπ _ (by simpa using (hrb b).1), (hrb b).2.le⟩
    · exact ⟨TubePoints.pow_le_of_exp_neg_lt _ _ hπ _ (hcb a).1, (hcb a).2.le⟩
  · have t1 := hG.trans (i := iU) (i' := jU) (v := u) (v' := fun b => jc (μ b))
      (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r c) (Equiv.sumComm υ ι)
      (η := η) (η' := η') (η'' := ζ) hVU hVBU (fun _ => rfl) (fun _ => rfl) hpos
    rw [hcomp] at t1
    exact (t1.2 hη').2 hζ
  · obtain ⟨ζ', hζ', -⟩ := hG.ex ic μ r η hVc (TubePoints.isFractionSubalgebra_support_of_mem_tube A₀ η htη) (fun b => hpos (Sum.inl b))
    refine ⟨ζ', ((hGC A₀ Ac ic ι μ (fun _ => 1) hc).2 η ζ' r htη
      (fun b => ⟨TubePoints.pow_le_of_exp_neg_lt _ 1 hπ _ (by simpa using (hrb b).1), (hrb b).2.le⟩) hζ').1, hζ', ?_⟩
    have t2 := hG.trans (i := ic) (i' := jc) (v := μ) (v' := fun a => jU (u a))
      (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r c) (Equiv.refl _)
      (η := η) (η' := ζ') (η'' := ζ) hVc hVBc (fun _ => rfl) (fun _ => rfl) hpos
    exact (t2.2 hζ').2 hζ

theorem GoodIdealOnSquareExists.complementVarsIndependent : GoodIdealOnSquareExists.ComplementVarsIndependent k := Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TubePoints.complementVarsIndependent k

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end GaussPointsOfSquare
