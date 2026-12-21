module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
public import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationOfPBasisSubalgebra

@[expose] public section

section FiniteSubalgebraPSpan

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem exists_fg_subalgebra_pSpansWithin_of_le {p : ℕ} [hp : Fact p.Prime] (k F : Type u) [Field k] [Field F] [Algebra k F] [CharP k p]
    [CharP F p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → F) (A S : Subalgebra k F) (j : F)
    (hk : IsFrobeniusFinite p k) (hA : A.FG)
    (hU : ∀ a b : (ι → Fin p) → F, (∀ I, a I ∈ S) → (∀ I, b I ∈ S) →
      ∑ I, pMonomial p t I * a I ^ p = ∑ I, pMonomial p t I * b I ^ p → a = b)
    (ht : ∀ i, t i ∈ A) (hjA : j ∈ A) (hj0 : j ≠ 0)
    (hcond : ∀ a ∈ A, ∃ b : (ι → Fin p) → F, (∀ I, b I ∈ A) ∧ j ^ p * a = ∑ I, pMonomial p t I * b I ^ p)
    (hAS : A ≤ S) (hS : PSpansWithin p (S : Set F) t) :
    ∃ A' : Subalgebra k F, A'.FG ∧ A ≤ A' ∧ A' ≤ S ∧ (∀ x ∈ A', ∃ r : ℕ, j ^ r * x ∈ A) ∧
      PSpansWithin p (A' : Set F) t := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let Q : Submodule A F :=
    { carrier := {x | x ∈ S ∧ j ^ 3 * x ∈ A}
      add_mem' := fun {x y} hx hy => ⟨S.add_mem hx.1 hy.1, by rw [mul_add]; exact A.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨S.zero_mem, by simp⟩
      smul_mem' := fun c x hx => by
        change (c : F) * x ∈ S ∧ j ^ 3 * ((c : F) * x) ∈ A
        refine ⟨S.mul_mem (hAS c.2) hx.1, ?_⟩
        rw [mul_left_comm]
        exact A.mul_mem c.2 hx.2 }
  have hmemQ : ∀ x, x ∈ Q ↔ x ∈ S ∧ j ^ 3 * x ∈ A := fun x => Iff.rfl
  have hQle : Q ≤ Submodule.span A {(j ^ 3)⁻¹} := by
    intro x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨j ^ 3 * x, ((hmemQ x).mp hx).2⟩, ?_⟩
    change j ^ 3 * x * (j ^ 3)⁻¹ = x
    field_simp
  have : IsNoetherian A (Submodule.span A {(j ^ 3)⁻¹}) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton _)
  obtain ⟨G, hG⟩ := Submodule.FG.of_le_of_isNoetherian hQle
  obtain ⟨sA, hsA⟩ := hA
  obtain ⟨sk, hsk⟩ := exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite hk
  let A' : Subalgebra k F := Algebra.adjoin k ((sA : Set F) ∪ (G : Set F))
  have hAA' : A ≤ A' := hsA ▸ Algebra.adjoin_mono Set.subset_union_left
  have hGQ : ∀ g ∈ G, g ∈ Q := fun g hg => hG ▸ Submodule.subset_span hg
  have hsAA : ∀ x ∈ sA, x ∈ A := fun x hx => hsA ▸ Algebra.subset_adjoin hx
  have hQA' : ∀ x ∈ Q, x ∈ A' := by
    intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr hy)
    | zero => exact A'.zero_mem
    | add y z _ _ hy hz => exact A'.add_mem hy hz
    | smul c y _ hy =>
      change (c : F) * y ∈ A'
      exact A'.mul_mem (hAA' c.2) hy
  have hAQ : ∀ a ∈ A, a ∈ Q := fun a ha => ⟨hAS ha, A.mul_mem (A.pow_mem hjA 3) ha⟩
  let Aj : Subalgebra k F :=
    { carrier := {x | ∃ r : ℕ, j ^ r * x ∈ A}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        refine ⟨r + s, ?_⟩
        have := A.mul_mem hr hs
        convert this using 1
        ring
      add_mem' := fun {x y} hx hy => by
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        refine ⟨r + s, ?_⟩
        have := A.add_mem (A.mul_mem (A.pow_mem hjA s) hr) (A.mul_mem (A.pow_mem hjA r) hs)
        convert this using 1
        ring
      one_mem' := ⟨0, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c => ⟨0, by simp⟩ }
  have hA'Aj : A' ≤ Aj := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact ⟨0, by simpa using hsAA x hx⟩
    · exact ⟨3, ((hmemQ x).mp (hGQ x hx)).2⟩
  have hA'S : A' ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hAS (hsAA x hx)
    · exact ((hmemQ x).mp (hGQ x hx)).1
  have hQcomp : ∀ x ∈ Q, HasPBasisComponentsIn p t A' x := by
    intro x hx
    obtain ⟨hxS, hxA⟩ := (hmemQ x).mp hx
    obtain ⟨a, haS, hxa⟩ := hS x hxS
    refine ⟨a, fun I => hQA' _ ⟨haS I, ?_⟩, hxa⟩
    have hy : j ^ (2 * p - 3) * (j ^ 3 * x) ∈ A := A.mul_mem (A.pow_mem hjA _) hxA
    obtain ⟨b, hbA, hb⟩ := hcond _ hy
    have e1 : j ^ p * (j ^ (2 * p - 3) * (j ^ 3 * x)) = ∑ I, pMonomial p t I * (j ^ 3 * a I) ^ p := by
      have : j ^ p * (j ^ (2 * p - 3) * (j ^ 3 * x)) = (j ^ 3) ^ p * x := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_mul]
        congr 2
        omega
      rw [this, hxa, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      ring
    have := hU _ _ (fun I => S.mul_mem (S.pow_mem (hAS hjA) 3) (haS I)) (fun I => hAS (hbA I)) (e1.symm.trans hb)
    rw [congrFun this I]
    exact hbA I
  let T : Subalgebra k F :=
    { carrier := {x | HasPBasisComponentsIn p t A' x}
      mul_mem' := fun {x y} hx hy => hasPBasisComponentsIn_mul t A' (fun i => hAA' (ht i)) hx hy
      add_mem' := fun {x y} hx hy => hasPBasisComponentsIn_add t A' hx hy
      one_mem' := by simpa using hasPBasisComponentsIn_prod_pow t A' (fun i => hAA' (ht i)) 0
      zero_mem' := hasPBasisComponentsIn_zero t A'
      algebraMap_mem' := fun c => by
        obtain ⟨f, hf⟩ := hsk c
        change HasPBasisComponentsIn p t A' (algebraMap k F c)
        rw [hf, map_sum]
        refine hasPBasisComponentsIn_sum t A' _ _ fun i hi => ?_
        rw [map_mul, map_pow, mul_comm]
        exact hasPBasisComponentsIn_mul_pow t A' (hQcomp _ (hAQ _ (A.algebraMap_mem i))) (A'.algebraMap_mem _) }
  have hA'T : A' ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hQcomp x (hAQ x (hsAA x hx))
    · exact hQcomp x (hGQ x hx)
  refine ⟨A', ⟨sA ∪ G, by rw [Finset.coe_union]⟩, hAA', hA'S, fun x hx => hA'Aj hx, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := hA'T hx
  exact ⟨a, ha, hxa⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end FiniteSubalgebraPSpan

section RegularChartInCompletion

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.LocalMonomialization

universe u

variable (p : ℕ) [Fact p.Prime]

theorem existsRegularChartInCompletion : ExistsRegularChartInCompletion.{u} p := by
  intro Ω _ _ w κ₁ hk S d e u W hSreg hdim hu hle hmax hW hb A₀ hA₀ hA₀S htA hres β hβA hβ0 hβ
  classical
  set t : Fin (d + e) → Ω := fun i => ((Fin.append u W i : S) : Ω) with htdef
  have hcoe : ∀ a : (Fin (d + e) → Fin p) → S,
      ((∑ I, pMonomial p (Fin.append u W) I * a I ^ p : S) : Ω) = ∑ I, pMonomial p t I * (a I : Ω) ^ p := by
    intro a
    push_cast
    simp [pMonomial, htdef]
  have hU : ∀ a b : (Fin (d + e) → Fin p) → Ω, (∀ I, a I ∈ S) → (∀ I, b I ∈ S) →
      ∑ I, pMonomial p t I * a I ^ p = ∑ I, pMonomial p t I * b I ^ p → a = b := by
    intro a b ha hb' hab
    let a' : (Fin (d + e) → Fin p) → S := fun I => ⟨a I, ha I⟩
    let b' : (Fin (d + e) → Fin p) → S := fun I => ⟨b I, hb' I⟩
    obtain ⟨c, -, hc⟩ := hb (∑ I, pMonomial p (Fin.append u W) I * a' I ^ p)
    have h1 := hc a' rfl
    have h2 := hc b' (by apply Subtype.ext; rw [hcoe, hcoe]; exact hab)
    funext I
    have := congrArg (fun f => ((f I : S) : Ω)) (h1.trans h2.symm)
    simpa [a', b'] using this
  have hSp : PSpansWithin p (S : Set Ω) t := by
    intro f hf
    obtain ⟨a, ha, -⟩ := hb ⟨f, hf⟩
    refine ⟨fun I => (a I : Ω), fun I => (a I).2, ?_⟩
    have := congrArg Subtype.val ha
    rw [hcoe] at this
    exact this
  obtain ⟨A', hA'fg, hA₀A', hA'S, hA'β, hA'sp⟩ :=
    exists_fg_subalgebra_pSpansWithin_of_le κ₁ Ω t A₀ S β ((isFFinite_iff_isFrobeniusFinite κ₁ p).mp hk) hA₀ hU htA hβA hβ0 hβ hA₀S hSp
  set R : Subalgebra κ₁ Ω := centerSubalgebra w A' with hRdef
  have hR : ∀ x : Ω, x ∈ R ↔ ∃ a ∈ A', ∃ b : S, (b : Ω) ∈ A' ∧ IsUnit b ∧ x = a / b := by
    intro x
    rw [hRdef, mem_centerSubalgebra]
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      refine ⟨g, hg, ⟨h, hA'S hh⟩, hh, ?_, rfl⟩
      by_contra hnu
      have hm : (⟨h, hA'S hh⟩ : S) ∈ maximalIdeal S := (mem_maximalIdeal _).2 hnu
      rw [hmax] at hm
      change w h < 1 at hm
      rw [h1] at hm
      exact lt_irrefl _ hm
    · rintro ⟨a, ha, b, hbA, hbu, rfl⟩
      refine ⟨a, ha, b, hbA, ?_, rfl⟩
      have hnm : b ∉ maximalIdeal S := fun h => (mem_maximalIdeal _).1 h hbu
      rw [hmax] at hnm
      exact le_antisymm (hle b) (not_lt.1 hnm)
  obtain ⟨hRS, hreg, hdimR, hmaxIncl, hmaxSpan, -, -⟩ :=
    exists_le_isRegularLocalRing_localization_maximalIdeal_iff κ₁ Ω A' S R u W hA'fg (fun i => hA₀A' (htA i)) hA'sp hA'S hu hdim hW hR
  have hsurj : ∀ s : S, ∃ r : S, (r : Ω) ∈ R ∧ s - r ∈ maximalIdeal S := by
    intro s
    obtain ⟨a, ha, hsa⟩ := hres s
    have haR : a ∈ R := centerSubalgebra_mono hA₀A' ha
    refine ⟨⟨a, hRS haR⟩, haR, ?_⟩
    rw [hmax]
    exact hsa
  have h2 := localization_mem_iff_mem_adjoin_and_mem regularLocalFormCoeffMemMaximalIdeal κ₁ Ω A' S R u W hA'fg (fun i => hA₀A' (htA i)) hA'sp hA'S hu hdim hW hR hsurj
  refine ⟨A', hA'fg, hA₀A', hA'S, hA'β, R, coe_centerSubalgebra A', hRS, hreg, hdimR, fun f => ?_, hmaxSpan, h2⟩
  rw [hmaxIncl f, hmax]
  rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end RegularChartInCompletion
