module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ToricWallGoodness

@[expose] public section

section IdealProducts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MulIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mulIdeal_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold mulIdeal spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma span_coe_eq (R : Subalgebra k K) (N : Submodule R K) : Submodule.span R (N : Set K) = N :=
  Submodule.span_eq N

lemma mulIdeal_powIdeal_mulIdeal (P T : IdealSheaf k K) (d : ℕ) (R : Subalgebra k K) :
    mulIdeal (powIdeal P d) (mulIdeal P T) R = mulIdeal (powIdeal P (d + 1)) T R := by
  rw [mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, mulIdeal_eq_span_mul]
  unfold powIdeal
  rw [span_coe_eq, span_coe_eq, span_coe_eq, pow_succ, mul_assoc]

lemma mem_mulIdeal_iff_of_spanIn_singleton (P T : IdealSheaf k K) (R : Subalgebra k K) (g : K) (S : Set K)
    (hP : P R = spanIn R {g}) (hT : T R = spanIn R S) (x : K) :
    x ∈ mulIdeal P T R ↔ ∃ t ∈ T R, g * t = x := by
  rw [mulIdeal_eq_span_mul, hP, hT]
  unfold spanIn
  rw [span_coe_eq, span_coe_eq]
  exact Submodule.mem_span_singleton_mul

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MulIdeals

end IdealProducts

section WallTorificationExistence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace MulIdeals
variable {k : Type u} [Field k]

lemma mem_normalizedBlowup_singleton_of_dominates (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hCG : ClosureExtensionOfIdeal k) {K : Type u} [Field K] [Algebra k K]
    {W V : BirationalSpace k K} (P T : IdealSheaf k K) (hW : IsNormalSeparatedVariety W) (hVW : IsOpenIn V W) (hV0 : V.Nonempty)
    (hJ : IsCoherentIdeal V (mulIdeal P T)) {R' R'' : Subalgebra k K} (hR'V : R' ∈ V) (g : K) (hg : P R' = spanIn R' {g})
    (S : Set K) (hS : T R' = spanIn R' S)
    (hR'' : R'' ∈ normalizedBlowup W (extendFromOpen V (mulIdeal P T))) (hdom : Dominates R'' R') : R'' ∈ normalizedBlowup {R'} T := by
  obtain ⟨R0, hR0, j, hj, hj0, A', rfl, hsp, hdom0⟩ := hR''
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.mp hsp).1
  have hR0eq : R0 = R' := hV.dom_eq hW hR0 (hVW.1 hR'V) hloc hdom0 hdom
  rw [hR0eq] at hj hsp
  have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hW hVW hV0
  have hcl : extendFromOpen V (mulIdeal P T) R' = mulIdeal P T R' := (hCG hW hVvar hJ).2.1 R' hR'V
  rw [hcl] at hj hsp
  have hmem := mem_mulIdeal_iff_of_spanIn_singleton P T R' g S hg hS
  obtain ⟨t, ht, rfl⟩ := (hmem j).mp hj
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hj0
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hj0
  have himg : (fun f => f / (g * t)) '' mulIdeal P T R' = (fun f => f / t) '' T R' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t', ht', rfl⟩ := (hmem x).mp hx
      exact ⟨t', ht', (mul_div_mul_left t' t hg0).symm⟩
    · rintro ⟨t', ht', rfl⟩
      exact ⟨g * t', (hmem _).mpr ⟨t', ht', rfl⟩, mul_div_mul_left t' t hg0⟩
  rw [himg] at hsp
  exact ⟨R', rfl, t, ht, ht0, _, rfl, hsp, hdom⟩

end MulIdeals

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallTorification (hExtUp : StrictStableIdealExtends k) (hWO : WallIsOpenInvariant k) (hTS : TorusIdealStableOnWall k) (hTG : GoodUnderToricMapOnWall k)
    (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCG : ClosureExtensionOfIdeal k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WallTorification k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  by_cases hV0 : (wall A B i μ M a b Ξ).Nonempty
  · have hop := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).1
    obtain ⟨-, hSI, -, hCo⟩ := hTS A B i μ N M a b Ξ hc hM ha hb hΞ
    obtain ⟨I, d, hI, hnbl, hpull⟩ := hExtUp B Ξ (wall A B i μ M a b Ξ)
      (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M)) hΞ hop hV0 hSI hCo
    refine ⟨I, d + 1, d.succ_pos, hI, ?_, ?_⟩
    · intro R'' h
      rw [hnbl] at h
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h
      exact ⟨R0, hR0, hdom⟩
    · intro R' hR' hw
      have hRV : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hw⟩
      refine ⟨?_, ?_⟩
      · rw [hpull R' hRV, MulIdeals.mulIdeal_powIdeal_mulIdeal]
      · intro hgood R'' hR'' hdom
        refine hTG A B i μ N M a b Ξ hc hM ha hb hΞ R' hRV hgood R'' ?_
        have hXv : IsNormalSeparatedVariety B.space := B.F.var
        have hΞidl : IsCoherentIdeal B.space Ξ := hΞ.1.1
        have hW := hN.var hXv hΞidl
        obtain ⟨g, hg⟩ := hW.2.2.1 R' hR'
        rw [hnbl] at hR''
        exact MulIdeals.mem_normalizedBlowup_singleton_of_dominates hB hV hCG (pullback B.space Ξ) (torificIdeal i μ M) hW.1 hop hV0 hSI.1 hRV g hg _ rfl hR'' hdom
  · refine ⟨Ξ, 1, one_pos, hΞ, fun R'' h => ⟨R'', h, le_rfl, subset_rfl⟩, ?_⟩
    intro R' hR' hw
    exact absurd ⟨R', hR', hw⟩ hV0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WallTorificationExistence
