module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ApproximationCompletionComparison
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ApproxRingHomToSeries
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ChartCompletionRegular
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisCardinality
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
public import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
public import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationOfPBasisSubalgebra
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.MonomialDenominator

@[expose] public section

section UnitTimesMonomial

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials

universe u

theorem zpow_mem_of_inv_mem {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {a : Ω} (ha : a ∈ S)
    (hai : a⁻¹ ∈ S) (n : ℤ) : a ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact S.pow_mem ha m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact S.pow_mem hai m

theorem isUnitTimesMonomial_of_isUnitMulLaurentMonomial {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {L : IntermediateField κ Ω}
    (S : Subalgebra κ Ω) (R : Subalgebra κ L) {n : ℕ} (x : Fin n → Ω) (x₀ : Fin n → R) (hx : ∀ i, x i ≠ 0)
    (hSunit : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S) (hSle : ∀ s ∈ S, w s ≤ 1)
    (hRL : ∀ f : Ω, f ∈ R.map L.val ↔ f ∈ L ∧ f ∈ S)
    (he : ∀ i, ∃ ε ∈ S, w ε = 1 ∧ ((x₀ i : L) : Ω) = x i * ε) (b : L) (hb : IsUnitMulLaurentMonomial (S : Set Ω) x b) :
    Desingularization.IsUnitTimesMonomial R x₀ b := by
  classical
  obtain ⟨g, hgS, hg0, hgi, a, hba⟩ := hb
  choose ε hεS hε1 hx₀ using he
  have hε0 : ∀ i, ε i ≠ 0 := fun i h => by
    have h1 := hε1 i
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hx₀0 : ∀ i, ((x₀ i : L) : Ω) ≠ 0 := fun i => by
    rw [hx₀ i]
    exact mul_ne_zero (hx i) (hε0 i)
  have hg1 : w g = 1 := by
    apply le_antisymm (hSle g hgS)
    have h1 := hSle _ hgi
    rw [map_inv₀] at h1
    have hpos : 0 < w g := by
      rw [pos_iff_ne_zero]
      exact (map_ne_zero w).2 hg0
    exact (inv_le_one₀ hpos).1 h1
  set E : Ω := g * ∏ i, ε i ^ (-a i) with hE
  have hES : E ∈ S :=
    S.mul_mem hgS (S.prod_mem fun i _ => zpow_mem_of_inv_mem S (hεS i) (hSunit _ (hεS i) (hε1 i)) _)
  have hE0 : E ≠ 0 := mul_ne_zero hg0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hε0 i))
  have hEi : E⁻¹ ∈ S := by
    rw [hE, mul_inv, ← Finset.prod_inv_distrib]
    refine S.mul_mem hgi (S.prod_mem fun i _ => ?_)
    rw [← zpow_neg, neg_neg]
    exact zpow_mem_of_inv_mem S (hεS i) (hSunit _ (hεS i) (hε1 i)) _
  have hE1 : w E = 1 := by
    rw [hE, map_mul, hg1, one_mul, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_zpow₀, hε1 i, one_zpow]
  have hbE : (b : Ω) = E * ∏ i, ((x₀ i : L) : Ω) ^ a i := by
    rw [hba, hE]
    simp_rw [hx₀, mul_zpow]
    rw [Finset.prod_mul_distrib, mul_assoc, ← mul_assoc (∏ i, ε i ^ (-a i)), mul_comm (∏ i, ε i ^ (-a i)),
      mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [← zpow_add₀ (hε0 _), neg_add_cancel, zpow_zero, Finset.prod_const_one, mul_one]
  have hP0 : (∏ i, ((x₀ i : L) : Ω) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx₀0 i)
  have hPL : (∏ i, ((x₀ i : L) : Ω) ^ a i) ∈ L := by
    refine L.prod_mem fun i _ => ?_
    exact IntermediateField.pow_mem L (x₀ i : L).2 (a i)
  have hEL : E ∈ L := by
    have : E = (b : Ω) * (∏ i, ((x₀ i : L) : Ω) ^ a i)⁻¹ := by
      rw [hbE, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    rw [this]
    exact L.mul_mem b.2 (L.inv_mem hPL)
  have hEiL : E⁻¹ ∈ L := L.inv_mem hEL
  exact isUnitTimesMonomial_of_eq_mul_prod x₀ ((hRL E).2 ⟨hEL, hES⟩) hE1 ((hRL _).2 ⟨hEiL, hEi⟩) a b hbE

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end UnitTimesMonomial

section RegularChartInCompletion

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

end RegularChartInCompletion

section DeterminantUnitTimesMonomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {T : Type u} [CommRing T] [IsDomain T]

theorem exists_isUnit_mul_multiset_prod_of_dvd {r : ℕ} (x : Fin r → T) (hx : ∀ i, Prime (x i)) :
    ∀ (m : Multiset (Fin r)) (u d q : T), IsUnit u → d * q = u * (m.map x).prod →
      ∃ (v : T) (m' : Multiset (Fin r)), IsUnit v ∧ d = v * (m'.map x).prod := by
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro u d q hu h
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at h
    exact ⟨d, 0, isUnit_of_mul_isUnit_left (by rw [h]; exact hu), by simp⟩
  | cons i m ih =>
    intro u d q hu h
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    have hdiv : x i ∣ d * q := ⟨u * (m.map x).prod, by rw [h]; ring⟩
    rcases (hx i).dvd_or_dvd hdiv with ⟨d', rfl⟩ | ⟨q', rfl⟩
    · have h' : d' * q = u * (m.map x).prod := by
        apply mul_left_cancel₀ (hx i).ne_zero
        linear_combination h
      obtain ⟨v, m', hv, rfl⟩ := ih u d' q hu h'
      exact ⟨v, i ::ₘ m', hv, by simp only [Multiset.map_cons, Multiset.prod_cons]; ring⟩
    · have h' : d * q' = u * (m.map x).prod := by
        apply mul_left_cancel₀ (hx i).ne_zero
        linear_combination h
      exact ih u d q' hu h'

theorem prod_map_bind_replicate_eq_prod_pow {r : ℕ} (x : Fin r → T) (a : Fin r → ℕ) :
    ((Finset.univ.val.bind fun i => Multiset.replicate (a i) i).map x).prod = ∏ i, x i ^ a i := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem multiset_map_prod_eq_prod_pow_count {r : ℕ} (x : Fin r → T) (m : Multiset (Fin r)) :
    (m.map x).prod = ∏ i, x i ^ m.count i := by
  classical
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Multiset.mem_toFinset] at hi
  rw [Multiset.count_eq_zero_of_notMem hi, pow_zero]

theorem exists_isUnit_mul_prod_pow_of_dvd {r : ℕ} (x : Fin r → T) (hx : ∀ i, Prime (x i)) (u d : T) (hu : IsUnit u)
    (a : Fin r → ℕ) (hd : d ∣ u * ∏ i, x i ^ a i) : ∃ v : T, IsUnit v ∧ ∃ b : Fin r → ℕ, d = v * ∏ i, x i ^ b i := by
  obtain ⟨q, hq⟩ := hd
  rw [← prod_map_bind_replicate_eq_prod_pow] at hq
  obtain ⟨v, m', hv, rfl⟩ := exists_isUnit_mul_multiset_prod_of_dvd x hx _ u d q hu hq.symm
  exact ⟨v, hv, fun i => m'.count i, by rw [multiset_map_prod_eq_prod_pow_count]⟩

end

variable (p : ℕ) [Fact p.Prime]

theorem detIsUnitMulMonomial : DetIsUnitMulMonomial.{u} p := by
  intro T _ _ _ r n x t τ h hx ht hmon hh C hC
  classical
  obtain ⟨g, hg, a, hga⟩ := hmon
  choose c hc using fun J : Fin n → Fin p => hh (pMonomial p t J)
  let M : Matrix (Fin n → Fin p) (Fin n → Fin p) T := Matrix.of fun J I => c J I
  have key : M * C = Matrix.diagonal (fun _ => h) := by
    ext J K
    obtain ⟨b, -, huniq⟩ := ht (h ^ p * pMonomial p t J)
    have e1 : h ^ p * pMonomial p t J = ∑ K, pMonomial p t K * ((M * C) J K) ^ p := by
      rw [hc J]
      simp_rw [hC, Finset.sum_mul, Matrix.mul_apply, sum_pow_char]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      simp only [M, Matrix.of_apply]
      ring
    have e2 : h ^ p * pMonomial p t J = ∑ K, pMonomial p t K * (Matrix.diagonal (fun _ => h) J K) ^ p := by
      rw [Finset.sum_eq_single J]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ
    have := (huniq _ e1).trans (huniq _ e2).symm
    exact congrFun this K
  have hdet : C.det ∣ h ^ Fintype.card (Fin n → Fin p) := by
    refine ⟨M.det, ?_⟩
    rw [mul_comm, ← Matrix.det_mul, key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  rw [hga, mul_pow, ← Finset.prod_pow] at hdet
  simp_rw [← pow_mul] at hdet
  exact exists_isUnit_mul_prod_pow_of_dvd x hx _ _ (hg.pow _) _ hdet

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end DeterminantUnitTimesMonomial

section ChartOfCompletionData

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials

universe u

variable (p : ℕ) [Fact p.Prime]

theorem existsChartOfCompletionData_of_residueLift (hK2 : IsPBasisRegularParamsAppendResidueLift.{u} p) : ExistsChartOfCompletionData.{u} p := by
  intro Ω _ _ _ w hcw κ₁ L₁ hk hL1 hth S r c e x y W hr hxV hxP hSreg hdim hspan hle hmax hWres hb hSCl hRes
    A hAfg hAfr hAle Ψ h0Ψ A₀ hA₀ hAA₀ hA₀S hden hdens ζ hζS hζ1 hζx x₀ y₀ W₀ hx₀A hy₀A hW₀A hx₀ hy₀ hW₀
    N τ hτ hτA j hjA hj0 hjmono hjτ h hhS hhmono hhτ hΨ
  classical
  haveI : CharP S p := RingHom.charP (S.val : S →+* Ω) Subtype.val_injective p
  let x0S : Fin r → S := fun i => ⟨x₀ i, hA₀S (hx₀A i)⟩
  let y0S : Fin c → S := fun i => ⟨y₀ i, hA₀S (hy₀A i)⟩
  let W0S : Fin e → S := fun l => ⟨W₀ l, hA₀S (hW₀A l)⟩
  obtain ⟨hspan0, hres0, hpb0⟩ :=
    regularParams_isPBasis_of_approx_sq hK2 w S x y W hdim hspan hmax hWres hb ζ hζS hζ1 x0S y0S W0S hx₀ hy₀ hW₀
  set t0 : Fin (r + c + e) → S := Fin.append (Fin.append x0S y0S) W0S with ht0def
  have ht0A : ∀ i, ((t0 i : S) : Ω) ∈ A₀ := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [ht0def, Fin.append_left]; exact hx₀A i
      · simp only [ht0def, Fin.append_left, Fin.append_right]; exact hy₀A j
    · simp only [ht0def, Fin.append_right]; exact hW₀A l
  have hx0 : ∀ i, ((x i : S) : Ω) ≠ 0 := fun i h => (hxP i).ne_zero (Subtype.ext h)
  have hunit : ∀ s : S, w (s : Ω) = 1 → IsUnit s := by
    intro s hs
    by_contra hnu
    have hm : s ∈ maximalIdeal S := (mem_maximalIdeal _).2 hnu
    rw [hmax, hs] at hm
    exact lt_irrefl _ hm
  obtain ⟨g, hgS, hg1, a, hga⟩ := hhmono
  have hg0 : g ≠ 0 := fun h => by rw [h, map_zero] at hg1; exact zero_ne_one hg1
  have h0 : h ≠ 0 := by
    rw [hga]
    exact mul_ne_zero hg0 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i))
  have hN : r + c + e = N :=
    card_eq_of_isPBasis_of_subset_valuationClosure w hcw L₁ hL1 hth S hSCl t0 hpb0 τ hτ (fun i => hA₀S (hτA i)) h hhS h0 hhτ
  subst hN
  have hA₀L : ∀ f ∈ A₀, f ∈ L₁ := fun f hf => IsAffineModel.le_toSubalgebra hA₀ hf
  let tL : Fin (r + c + e) → L₁ := fun i => ⟨((t0 i : S) : Ω), hA₀L _ (ht0A i)⟩
  have htb : ∀ f ∈ S, ∃! a : (Fin (r + c + e) → Fin p) → Ω, (∀ I, a I ∈ S) ∧
      f = ∑ I, pMonomial p (fun i => ((tL i : L₁) : Ω)) I * a I ^ p := by
    intro f hf
    obtain ⟨z, hz, -⟩ := hpb0 ⟨f, hf⟩
    refine ⟨fun I => (z I : Ω), ⟨fun I => (z I).2, ?_⟩, fun b hb' => ?_⟩
    · have := congrArg Subtype.val hz
      simpa [pMonomial, tL] using this
    · apply eq_of_sum_pMonomial_mul_pow_eq S t0 hpb0 _ _ hb'.1 (fun I => (z I).2)
      have := congrArg Subtype.val hz
      have e1 : f = ∑ I, pMonomial p (fun i => ((t0 i : S) : Ω)) I * ((z I : S) : Ω) ^ p := by
        simpa [pMonomial] using this
      exact hb'.2.symm.trans e1
  have hCmono : ∀ C : Matrix (Fin (r + c + e) → Fin p) (Fin (r + c + e) → Fin p) Ω, (∀ I J, C I J ∈ S) →
      (∀ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I = ∑ J, pMonomial p (fun i => ((tL i : L₁) : Ω)) J * C I J ^ p) →
      IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) C.det := by
    intro C hCS hC
    let τS : Fin (r + c + e) → S := fun i => ⟨τ i, hA₀S (hτA i)⟩
    let hS' : S := ⟨h, hhS⟩
    have hmonS : ∃ g' : S, IsUnit g' ∧ ∃ a' : Fin r → ℕ, hS' = g' * ∏ i, x i ^ a' i :=
      ⟨⟨g, hgS⟩, hunit _ hg1, a, Subtype.ext (by simp [hS', hga])⟩
    have hhS' : ∀ a0 : S, ∃ cc : (Fin (r + c + e) → Fin p) → S, hS' ^ p * a0 = ∑ I, pMonomial p τS I * cc I ^ p := by
      intro a0
      obtain ⟨c', hc'S, hc'⟩ := hhτ (a0 : Ω) a0.2
      refine ⟨fun I => ⟨c' I, hc'S I⟩, Subtype.ext ?_⟩
      simpa [pMonomial, τS, hS'] using hc'
    let CS : Matrix (Fin (r + c + e) → Fin p) (Fin (r + c + e) → Fin p) S := Matrix.of fun I J => ⟨C I J, hCS I J⟩
    have hCS' : ∀ I, pMonomial p τS I = ∑ J, pMonomial p t0 J * CS I J ^ p := by
      intro I
      apply Subtype.ext
      simpa [pMonomial, τS, CS, tL] using hC I
    obtain ⟨g', hg'u, a', hdet⟩ := detIsUnitMulMonomial p S x t0 τS hS' hxP hpb0 hmonS hhS' CS hCS'
    have hdetC : C.det = ((CS.det : S) : Ω) := by
      have : C = (S.val.toRingHom).mapMatrix CS := by ext I J; rfl
      rw [this, ← RingHom.map_det]; rfl
    refine ⟨(g' : Ω), g'.2, fun h' => hg'u.ne_zero (Subtype.ext h'), ?_, fun i => (a' i : ℤ), ?_⟩
    · obtain ⟨u, hu⟩ := hg'u
      have h1 : ((g' : S) : Ω) * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
        rw [← hu]; exact congrArg Subtype.val u.mul_inv
      rw [← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : Sˣ) : S).2
    · rw [hdetC, hdet]
      simp [zpow_natCast]
  obtain ⟨β, hβA, hβ0, hβmono, hβ⟩ := existsMonomialDenominator p Ω w hcw κ₁ L₁ hk hL1 hth S tL τ (fun i => ((x i : S) : Ω))
    (fun i => ⟨hA₀S (ht0A i), hA₀S (hτA i)⟩) (fun i => (x i).2) hx0 hτ htb A₀ hA₀ hA₀S
    (fun i => ⟨ht0A i, hτA i⟩) j hjA hj0 hjmono hjτ hCmono
  have hpi : IsPIndependent p (residue S ∘ W0S) := by
    intro a0 ha0 I
    obtain ⟨z, -, hz⟩ := hres0 0
    have e1 := hz a0 ha0.symm
    have e2 := hz 0 (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    rw [e1, ← e2]; rfl
  obtain ⟨A', hA'fg, hA₀A', hA'S, hA'β, R, hRc, hRS, hRreg, hRdim, hRmax, hRspan, hRLS⟩ :=
    existsRegularChartInCompletion p Ω w κ₁ hk S (Fin.append x0S y0S) W0S hSreg hdim hspan0 hle hmax hpi hpb0 A₀ hA₀.1
      (fun f hf => hA₀S hf) ht0A hdens β hβA hβ0 hβ
  subst hr
  have hA₀R : ∀ f ∈ A₀, f ∈ R := fun f hf => by
    rw [← SetLike.mem_coe, hRc]
    exact ⟨f, hA₀A' hf, 1, A'.one_mem, by simp, by simp⟩
  have hRctr : R = centerSubalgebra w A' := SetLike.coe_injective (hRc.trans (coe_centerSubalgebra A').symm)
  have hA'L : ∀ f ∈ A', f ∈ L₁ := fun f hf => by
    obtain ⟨n, hn⟩ := hA'β f hf
    have hβL := hA₀L β hβA
    have : f = (β ^ n * f) / β ^ n := by field_simp
    rw [this]
    exact L₁.div_mem (hA₀L _ hn) (pow_mem hβL n)
  have hRL : ∀ f : Ω, f ∈ R ↔ f ∈ L₁ ∧ f ∈ S := by
    intro f
    rw [hRLS]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(IntermediateField.adjoin_le_iff.2 (fun a ha => hA'L a ha)) h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨g', hg', h'', hh'', rfl⟩ := (hA₀.2.2 f).1 h1
      exact div_mem (IntermediateField.subset_adjoin _ _ (hA₀A' hg'))
        (IntermediateField.subset_adjoin _ _ (hA₀A' hh''))
  have hRK : R ≤ L₁.toSubalgebra := fun f hf => ((hRL f).1 hf).1
  set RL : Subalgebra κ₁ L₁ := R.comap L₁.val with hRLdef
  have hmapR : RL.map L₁.val = R := map_comap_val hRK
  have hRLmap : ∀ f : Ω, f ∈ RL.map L₁.val ↔ f ∈ L₁ ∧ f ∈ S := by rw [hmapR]; exact hRL
  let eR : RL ≃ₐ[κ₁] R :=
    (Subalgebra.equivMapOfInjective RL L₁.val val_injective).trans (Subalgebra.equivOfEq _ _ hmapR)
  have hSunit : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S := by
    intro s hs hs1
    obtain ⟨u, hu⟩ := hunit ⟨s, hs⟩ hs1
    have h1 : s * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rw [hu] at this; exact this
    rw [← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : Sˣ) : S).2
  have hSle : ∀ s ∈ S, w s ≤ 1 := fun s hs => hle ⟨s, hs⟩
  have he : ∀ i, ∃ ε ∈ S, w ε = 1 ∧ x₀ i = ((x i : S) : Ω) * ε := by
    intro i
    obtain ⟨z, hzS, hz⟩ := hx₀ i
    refine ⟨1 + ζ * (ζ / ((x i : S) : Ω)) * z, S.add_mem S.one_mem (S.mul_mem (S.mul_mem hζS (hζx i)) hzS),
      ?_, ?_⟩
    · apply Valuation.map_one_add_of_lt
      rw [map_mul, map_mul]
      calc w ζ * w (ζ / ((x i : S) : Ω)) * w z ≤ w ζ * 1 * 1 := by
            gcongr
            · exact hSle _ (hζx i)
            · exact hSle _ hzS
        _ < 1 := by simpa using hζ1
    · rw [hz]; field_simp [hx0 i]
  let x' : Fin (Desingularization.rationalRank (Desingularization.restrict w L₁)) → RL := fun i =>
    ⟨⟨x₀ i, hA₀L _ (hx₀A i)⟩, show x₀ i ∈ R from hA₀R _ (hx₀A i)⟩
  let y' : Fin c → RL := fun i => ⟨⟨y₀ i, hA₀L _ (hy₀A i)⟩, show y₀ i ∈ R from hA₀R _ (hy₀A i)⟩
  have hRle1 : ∀ f : RL, Desingularization.restrict w L₁ f ≤ 1 := fun f => hSle _ (hRS f.2)
  have hdensR : ∀ s : S, ∃ f : RL, w ((s : Ω) - ((f : L₁) : Ω)) < 1 := by
    intro s
    obtain ⟨a0, ha0, hsa⟩ := hdens s
    have haR : a0 ∈ R := by
      rw [← SetLike.mem_coe, hRc]
      obtain ⟨g', hg', h'', hh'', h1, rfl⟩ := ha0
      exact ⟨g', hA₀A' hg', h'', hA₀A' hh'', h1, rfl⟩
    exact ⟨⟨⟨a0, ((hRL a0).1 haR).1⟩, haR⟩, hsa⟩
  obtain ⟨W'', hW''⟩ := hRes RL hRle1 hdensR
  have hreg : IsRegularLocalRing RL := IsRegularLocalRing.of_ringEquiv eR.toRingEquiv.symm
  have hEss : Algebra.EssFiniteType κ₁ RL := by
    refine (Algebra.EssFiniteType.iff_of_algEquiv eR).2 ?_
    rw [hRctr]; exact essFiniteType_centerSubalgebra hA'fg
  have hfr : IsFractionRing RL L₁ := isFractionRing_of_forall_eq_div fun f => by
    by_cases hf0 : f = 0
    · exact ⟨0, RL.zero_mem, 1, RL.one_mem, one_ne_zero, by simp [hf0]⟩
    · obtain ⟨g', hg', h'', hh'', hfe⟩ := (hA₀.2.2 (f : Ω)).1 f.2
      have hh0 : h'' ≠ 0 := fun h0 => hf0 (Subtype.ext (by rw [hfe, h0, div_zero]; rfl))
      refine ⟨⟨g', hA₀L _ hg'⟩, hA₀R _ hg', ⟨h'', hA₀L _ hh''⟩, hA₀R _ hh'',
        fun e0 => hh0 (congrArg Subtype.val e0), Subtype.ext ?_⟩
      simpa using hfe
  have hmaxRL : ∀ f : RL, f ∈ maximalIdeal RL ↔ Desingularization.restrict w L₁ f < 1 := by
    intro f
    have := hRmax (eR.toRingEquiv f)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] at this
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact this
  have hxR : ∀ i, ((Fin.append x0S y0S i : S) : Ω) = (((Fin.append x' y' i : RL) : L₁) : Ω) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; rfl
    · simp only [Fin.append_right]; rfl
  have hsymm : ∀ z : R, (((eR.symm z : RL) : L₁) : Ω) = (z : Ω) := fun z => by
    have := congrArg (fun q : R => (q : Ω)) (eR.apply_symm_apply z)
    exact this
  have hspanRL : Ideal.span (Set.range (Fin.append x' y')) = maximalIdeal RL := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmaxRL _).2 ?_
      have hm : (Fin.append x0S y0S i) ∈ maximalIdeal S := hspan0 ▸ Ideal.subset_span ⟨i, rfl⟩
      rw [hmax, hxR i] at hm
      exact hm
    · intro f hf
      have hfR : eR.toRingEquiv f ∈ maximalIdeal R := (hRmax _).2 ((hmaxRL f).1 hf)
      obtain ⟨cc, hcc⟩ := (hRspan _).1 hfR
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => eR.symm (cc i), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [smul_eq_mul]
      push_cast
      have e1 : (((f : RL) : L₁) : Ω) = ((eR.toRingEquiv f : R) : Ω) := rfl
      rw [e1, hcc]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsymm, hxR i]
  have hdimRL : ringKrullDim RL = ((Desingularization.rationalRank (Desingularization.restrict w L₁) + c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eR.toRingEquiv]; exact hRdim
  have hRM : Desingularization.IsRegularLocalModel (Desingularization.restrict w L₁) RL (Fin.append x' y') :=
    ⟨hreg, hEss, hfr, hRle1, hmaxRL, hspanRL, hdimRL⟩
  have hxI : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L₁) (fun i => (x' i : L₁)) := by
    choose ε hεS hε1 hxε using he
    have hε0 : ∀ i, ε i ≠ 0 := fun i h0 => by
      have h1 := hε1 i; rw [h0, map_zero] at h1; exact zero_ne_one h1
    refine ⟨fun i h0 => ?_, fun a0 ha0 => hxV.2 a0 ?_⟩
    · have h1 : x₀ i = 0 := congrArg Subtype.val h0
      rw [hxε i] at h1
      exact mul_ne_zero (hx0 i) (hε0 i) h1
    · rw [← ha0]
      apply Finset.prod_congr rfl
      intro i _
      show w _ ^ _ = w (x₀ i) ^ _
      rw [hxε i, map_mul, hε1 i, mul_one]
  have hAR : A ≤ RL := fun f hf => hA₀R _ (hAA₀ (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩))
  have hmono : ∀ b0 : L₁, IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) (b0 : Ω) → Desingularization.IsUnitTimesMonomial RL x' b0 :=
    fun b0 hb0 => isUnitTimesMonomial_of_isUnitMulLaurentMonomial S RL (fun i => ((x i : S) : Ω)) x' hx0 hSunit hSle hRLmap he b0 hb0
  have key1 : ∀ g0 ∈ A', ∃ b ∈ A.map L₁.val, b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) b ∧
      g0 * b ∈ A.map L₁.val := by
    intro g0 hg0
    obtain ⟨n, hn⟩ := hA'β g0 hg0
    obtain ⟨b₁, hb₁A, hb₁0, hb₁M, hb₁⟩ := hden _ hn
    obtain ⟨b₂, hb₂A, hb₂0, hb₂M, hb₂⟩ := hden β hβA
    refine ⟨(β * b₂) ^ n * b₁, (A.map L₁.val).mul_mem ((A.map L₁.val).pow_mem hb₂ n) hb₁A,
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero hβ0 hb₂0)) hb₁0,
      isUnitMulLaurentMonomial_mul S _ hx0 (isUnitMulLaurentMonomial_pow S _ hx0 (isUnitMulLaurentMonomial_mul S _ hx0 hβmono hb₂M) n) hb₁M, ?_⟩
    have e1 : g0 * ((β * b₂) ^ n * b₁) = (β ^ n * g0 * b₁) * b₂ ^ n := by ring
    rw [e1]
    exact (A.map L₁.val).mul_mem hb₁ ((A.map L₁.val).pow_mem hb₂A n)
  have keyF : ∀ u : Finset Ω, (∀ g0 ∈ u, g0 ∈ A') → ∃ b ∈ A.map L₁.val, b ≠ 0 ∧
      IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) b ∧ ∀ g0 ∈ u, g0 * b ∈ A.map L₁.val := by
    intro u
    refine Finset.induction_on u (fun _ => ⟨1, one_mem _, one_ne_zero, isUnitMulLaurentMonomial_one S _, by simp⟩) ?_
    intro g0 u _ ih hmem
    obtain ⟨b₁, hb₁A, hb₁0, hb₁M, hb₁⟩ := ih fun g' h' => hmem g' (Finset.mem_insert_of_mem h')
    obtain ⟨b₂, hb₂A, hb₂0, hb₂M, hb₂⟩ := key1 g0 (hmem g0 (Finset.mem_insert_self _ _))
    refine ⟨b₁ * b₂, mul_mem hb₁A hb₂A, mul_ne_zero hb₁0 hb₂0, isUnitMulLaurentMonomial_mul S _ hx0 hb₁M hb₂M,
      fun g' hg' => ?_⟩
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · rw [show g' * (b₁ * b₂) = g' * b₂ * b₁ by ring]; exact mul_mem hb₂ hb₁A
    · rw [show g' * (b₁ * b₂) = g' * b₁ * b₂ by ring]; exact mul_mem (hb₁ g' hg') hb₂A
  obtain ⟨tA, htA⟩ := hA'fg
  have htR : ∀ g0 ∈ tA, g0 ∈ A' := fun g0 hg0 => htA ▸ Algebra.subset_adjoin hg0
  obtain ⟨b, hbA, hb0, hbM, htb'⟩ := keyF tA htR
  obtain ⟨b', hb', rfl⟩ := Subalgebra.mem_map.1 hbA
  have hb0' : ((b' : L₁) : Ω) ≠ 0 := hb0
  let sD : Finset L₁ := (tA.image (· * ((b' : L₁) : Ω))).subtype (· ∈ L₁)
  have hsD : ∀ a ∈ sD, a ∈ A := by
    intro a ha
    rw [Finset.mem_subtype] at ha
    obtain ⟨g0, hg0, hga⟩ := Finset.mem_image.1 ha
    have : ((a : L₁) : Ω) ∈ A.map L₁.val := hga ▸ htb' g0 hg0
    exact coe_mem_map_val_iff.1 this
  set B : Subalgebra κ₁ L₁ := A ⊔ Algebra.adjoin κ₁ ((fun a => a / b') '' (sD : Set L₁)) with hB
  have hBmap : B.map L₁.val ≤ R := by
    refine Subalgebra.map_le.2 (sup_le (fun f hf => hAR hf) (Algebra.adjoin_le ?_))
    rintro _ ⟨a, ha, rfl⟩
    change (((a / b' : L₁)) : Ω) ∈ R
    rw [Finset.mem_coe, Finset.mem_subtype] at ha
    obtain ⟨g0, hg0, hga⟩ := Finset.mem_image.1 ha
    rw [IntermediateField.coe_div, ← hga, mul_div_cancel_right₀ _ hb0']
    rw [← SetLike.mem_coe, hRc]
    exact ⟨g0, htR g0 hg0, 1, A'.one_mem, by simp, by simp⟩
  have hA'le : A' ≤ B.map L₁.val := by
    rw [← htA]
    refine Algebra.adjoin_le fun g0 hg0 => ?_
    have hgK : g0 ∈ L₁ := hA'L g0 (htR g0 hg0)
    have hgbK : g0 * ((b' : L₁) : Ω) ∈ L₁ := L₁.mul_mem hgK b'.2
    have ha : (⟨g0 * ((b' : L₁) : Ω), hgbK⟩ : L₁) ∈ sD :=
      Finset.mem_subtype.2 (Finset.mem_image_of_mem _ hg0)
    have e1 : (((⟨g0 * ((b' : L₁) : Ω), hgbK⟩ : L₁) / b' : L₁) : Ω) = g0 := by
      rw [IntermediateField.coe_div]
      exact mul_div_cancel_right₀ _ hb0'
    rw [← e1]
    exact coe_mem_map_val_iff.2 ((le_sup_right : Algebra.adjoin κ₁ _ ≤ B) (Algebra.subset_adjoin ⟨_, ha, rfl⟩))
  have hctrB : centerSubalgebra w (B.map L₁.val) = R := by
    rw [hRctr]
    apply le_antisymm
    · exact centerSubalgebra_le_of_le_centerSubalgebra (hBmap.trans hRctr.le)
    · exact centerSubalgebra_mono hA'le
  refine ⟨RL, x', ⟨⟨c, y', hRM⟩, hxI, W'', hW''⟩, hAR,
    ⟨sD, b', hsD, hb', hmono b' hbM, fun f hf => hRle1 ⟨f, hBmap (coe_mem_map_val_iff.2 hf)⟩, fun f => ?_⟩,
    fun ψ hψ => ⟨hmono ψ (hΨ ψ hψ).1, fun h1 => hA₀R _ ((hΨ ψ hψ).2 h1)⟩⟩
  rw [exists_div_iff_mem_centerSubalgebra_map, hctrB]
  exact Iff.rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end ChartOfCompletionData

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionResidueBasis

universe u

theorem completionOfPBasisLemmasAndResidueBasis (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CompletionOfPBasisLemmasAndResidueBasis.{u} p :=
  fun _hFP _hPF _hInj _hCC _hRL _hDen hK2 _hL _hLA hCond _hCI hU =>
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.comparisonOfApproxAndCompletion (p := p)
      (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.adicApproxByCenterWithUnitFactors_of_existsApproxRingHomToSeries (p := p) hU.1 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow.existsApproxRingHomToSeries (p := p)))
      (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity.chartCompletionIsRegular (p := p)) hCond (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.existsChartOfCompletionData_of_residueLift (p := p) hK2)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionResidueBasis
