module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartTorusProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionIndex
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Positivity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionLatticeIndex
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ComponentOrderVanishing
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StratumComponents
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SimpleNormalCrossingsMonomialLattice
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTransitivity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionSimpliciality
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionMultiplicity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricPrincipalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan
public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.Data.Pi.Interval
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ComponentsAsChartFacets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MinkowskiWeyl
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionNormalFan
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionCharts

@[expose] public section

section LatticeCoversModulo

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace LatticeReduction

section
variable {C : Type} [Fintype C]

def CoversModulo (Λ : AddSubgroup (C → ℤ)) (a : ℕ) : Prop :=
  ∀ x : C → ℤ, ∃ l ∈ Λ, ∃ y : C → ℤ, x = l + a • y

lemma coversModulo_one (Λ : AddSubgroup (C → ℤ)) : CoversModulo Λ 1 := fun x => ⟨0, Λ.zero_mem, x, by simp⟩

lemma coversModulo_mul {Λ : AddSubgroup (C → ℤ)} {a b : ℕ} (ha : CoversModulo Λ a) (hb : CoversModulo Λ b) : CoversModulo Λ (a * b) := by
  intro x
  obtain ⟨l, hl, y, rfl⟩ := ha x
  obtain ⟨l', hl', z, rfl⟩ := hb y
  refine ⟨l + a • l', Λ.add_mem hl (Λ.nsmul_mem hl' _), z, ?_⟩
  rw [smul_add, smul_smul, add_assoc]

lemma exists_prime_not_coversModulo {Λ : AddSubgroup (C → ℤ)} (hfi : Λ.FiniteIndex) (hne : Λ ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ ¬ CoversModulo Λ p := by
  by_contra h
  push Not at h
  have key : ∀ n : ℕ, n ≠ 0 → CoversModulo Λ n := by
    intro n
    refine Nat.recOnMul (motive := fun n => n ≠ 0 → CoversModulo Λ n) ?_ ?_ ?_ ?_ n
    · intro h0; exact absurd rfl h0
    · intro _; exact coversModulo_one Λ
    · intro p hp _; exact h p hp
    · intro a b ha hb hab
      obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hab
      exact coversModulo_mul (ha ha0) (hb hb0)
  apply hne
  rw [eq_top_iff]
  intro x _
  obtain ⟨l, hl, y, rfl⟩ := key Λ.index hfi.index_ne_zero x
  exact Λ.add_mem hl (Λ.nsmul_index_mem y)

def reduceMod (p : ℕ) : (C → ℤ) →+ (C → ZMod p) where
  toFun x j := (x j : ZMod p)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] lemma reduceMod_apply (p : ℕ) (x : C → ℤ) (j : C) : reduceMod p x j = (x j : ZMod p) := rfl

lemma map_reduceMod_lt_top_of_not_coversModulo {Λ : AddSubgroup (C → ℤ)} {p : ℕ} (h : ¬ CoversModulo Λ p) :
    AddSubgroup.toZModSubmodule p (Λ.map (reduceMod p)) < ⊤ := by
  unfold CoversModulo at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  refine lt_top_iff_ne_top.mpr fun htop => ?_
  have hm : reduceMod p x ∈ AddSubgroup.toZModSubmodule p (Λ.map (reduceMod p)) := htop ▸ Submodule.mem_top
  rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map] at hm
  obtain ⟨l, hl, hlx⟩ := hm
  have hd : ∀ j, (p : ℤ) ∣ x j - l j := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun hlx j
    simp only [reduceMod_apply] at this
    push_cast; rw [this, sub_self]
  refine hx l hl (fun j => (x j - l j) / p) (funext fun j => ?_)
  show x j = l j + p • ((x j - l j) / (p : ℤ))
  rw [nsmul_eq_mul, Int.mul_ediv_cancel' (hd j)]; ring

end

section
variable {C : Type} [Fintype C] [DecidableEq C]

lemma exists_mem_rationalDual_unitBox_of_not_coversModulo {Λ : AddSubgroup (C → ℤ)} {p : ℕ} (hp : p.Prime) (h : ¬ CoversModulo Λ p) :
    ∃ w ∈ rationalDual Λ, w ≠ 0 ∧ ∀ j, 0 ≤ w j ∧ w j < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (map_reduceMod_lt_top_of_not_coversModulo (Λ := Λ) h)
  set u : C → ZMod p := fun i => f (fun j => if i = j then 1 else 0) with hu
  have hfx : ∀ x : C → ZMod p, f x = ∑ i, x i * u i := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; rfl
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨fun j => ((u j).val : ℚ) / p, ?_, ?_, ?_⟩
  · intro l hl
    have hred : f (reduceMod p l) = 0 := by
      have : reduceMod p l ∈ AddSubgroup.toZModSubmodule p (Λ.map (reduceMod p)) := by
        rw [AddSubgroup.mem_toZModSubmodule]; exact AddSubgroup.mem_map_of_mem _ hl
      exact hker this
    rw [hfx] at hred
    set s : ℤ := ∑ i, ((u i).val : ℤ) * l i with hs
    have hsd : (p : ℤ) ∣ s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hs]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      rw [← hred]; simp only [reduceMod_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨t, ht⟩ := hsd
    refine ⟨t, ?_⟩
    have hsq : (s : ℚ) = ∑ i, ((u i).val : ℚ) * (l i : ℚ) := by rw [hs]; push_cast; rfl
    have : ∑ j, ((u j).val : ℚ) / p * (l j : ℚ) = (s : ℚ) / p := by
      rw [hsq, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ht]; push_cast; field_simp
  · intro hw
    apply hf0
    apply LinearMap.ext
    intro x
    rw [hfx, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hw i
    simp only [Pi.zero_apply, div_eq_zero_iff, hpq, or_false, Nat.cast_eq_zero, ZMod.val_eq_zero] at this
    rw [this, mul_zero]
  · intro j
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast ZMod.val_lt (u j)

end

end LatticeReduction

theorem existsNonzeroDualPointInUnitBox : ExistsNonzeroDualPointInUnitBox := by
  intro C _ Λ hfi hne
  classical
  obtain ⟨p, hp, h⟩ := LatticeReduction.exists_prime_not_coversModulo hfi hne
  exact LatticeReduction.exists_mem_rationalDual_unitBox_of_not_coversModulo hp h

namespace LatticeReduction

def restrict {C C' : Type} (g : C' → C) : (C → ℤ) →+ (C' → ℤ) where
  toFun l := l ∘ g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma restrict_apply {C C' : Type} (g : C' → C) (l : C → ℤ) (ξ : C') : restrict g l ξ = l (g ξ) := rfl

end LatticeReduction

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end LatticeCoversModulo

section NormalizedBlowupLogRegular

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace NormalizedBlowupLogRegular
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn R A ⊆ spanIn S A := by
  intro x (hx' : x ∈ Submodule.span R A)
  show x ∈ Submodule.span S A
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span S A).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S A).add_mem hx hy
  | smul r x _ hx => exact (Submodule.span S A).smul_mem (⟨r, h r.2⟩ : S) hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A : Set K} (h : A ⊆ R) : spanIn R A ⊆ R := by
  intro x (hx' : x ∈ Submodule.span R A)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => simpa [Algebra.smul_def] using R.mul_mem r.2 hx

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem liesOver_trans {W W' W'' : BirationalSpace k K} (h1 : LiesOver W W') (h2 : LiesOver W' W'') : LiesOver W W'' := by
  intro R hR
  obtain ⟨R', hR', h⟩ := h1 R hR
  obtain ⟨R'', hR'', h'⟩ := h2 R' hR'
  exact ⟨R'', hR'', dominates_trans h h'⟩

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  simp only [laurentMonomial, Pi.sub_apply, zpow_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  simp only [laurentMonomial]; exact Units.ne_zero _

theorem adjoin_union_le_of_forall_eq_mul (R : Subalgebra k K) {X Y : Set K} (h : ∀ x ∈ X, ∃ u ∈ R, ∃ y ∈ Y, x = u * y) :
    Algebra.adjoin k ((R : Set K) ∪ X) ≤ Algebra.adjoin k ((R : Set K) ∪ Y) := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · obtain ⟨u, hu, y, hy, rfl⟩ := h x hx
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hu)) (Algebra.subset_adjoin (Or.inr hy))

theorem div_mem_of_isUnitIn {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact R.mul_mem hx.1 hy.2.2

theorem normalizedBlowupChart_eq_normalization_adjoin {R : Subalgebra k K} {T : Set K} {s : K} {r : ℕ} (e : Fin r → Kˣ) (a : K → Fin r → ℤ)
    (hsT : s ∈ T) (hu : ∀ t ∈ T, IsUnitIn R (t / laurentMonomial e (a t))) (g : ℕ → K) (n : ℕ) (hg0 : g 0 = s)
    (hgT : ∀ i, g i ∈ T) (hTg : ∀ t ∈ T, ∃ i ∈ Set.Iic n, g i = t) :
    normalizedBlowupChart R T s = GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪
      (fun i => laurentMonomial e (a (g i) - a (g 0))) '' Set.Iic n)) := by
  unfold normalizedBlowupChart
  have hs := hu s hsT
  have hs0 : s ≠ 0 := by intro h; apply hs.2.1; rw [h, zero_div]
  congr 1
  apply le_antisymm
  · apply adjoin_union_le_of_forall_eq_mul
    rintro x ⟨t, ht, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hTg t ht
    have ht' := hu (g i) ht
    refine ⟨(g i / laurentMonomial e (a (g i))) / (s / laurentMonomial e (a s)), div_mem_of_isUnitIn ht' hs, _, ⟨i, hi, rfl⟩, ?_⟩
    simp only [hg0, laurentMonomial_sub]
    have h1 := laurentMonomial_ne_zero e (a (g i))
    have h2 := laurentMonomial_ne_zero e (a s)
    field_simp
  · apply adjoin_union_le_of_forall_eq_mul
    rintro x ⟨i, hi, rfl⟩
    have ht' := hu (g i) (hgT i)
    have hgi : g i ≠ 0 := by intro h; apply ht'.2.1; rw [h, zero_div]
    refine ⟨(s / laurentMonomial e (a s)) / (g i / laurentMonomial e (a (g i))), div_mem_of_isUnitIn hs ht', _, ⟨g i, hgT i, rfl⟩, ?_⟩
    simp only [hg0, laurentMonomial_sub]
    have h1 := laurentMonomial_ne_zero e (a (g i))
    have h2 := laurentMonomial_ne_zero e (a s)
    field_simp

theorem isLogRegular_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k)
    {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K} {J : IdealSheaf k K}
    (hX : IsNormalSeparatedVariety X) (hπ₀ : IsCoherentIdeal X π₀) (hVv : IsNormalSeparatedVariety V) (hVX : LiesOver V X)
    (hgood : ∀ R ∈ V, IsLogRegular (pullback X π₀) R) (hJ : IsCoherentIdeal V J) (hJm : ∀ R ∈ V, IsMonomialIdeal (pullback X π₀) J R)
    {S : Subalgebra k K} (hS : S ∈ normalizedBlowup V J) : IsLogRegular (pullback X π₀) S := by
  classical
  obtain ⟨hNv, hNmod, -, -⟩ := hN.var hVv hJ
  obtain ⟨R, hR, hSR⟩ := hNmod.1 S hS
  obtain ⟨R₀, hR₀, hRR₀⟩ := hVX R hR
  have hptR : IsPoint R := by obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hR; exact ⟨A, hA, hRA⟩
  have hptS : IsPoint S := by obtain ⟨A, hA, hSA, -⟩ := hV.pt hNv hS; exact ⟨A, hA, hSA⟩
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hB.pt hptR
  obtain ⟨hlocS, -⟩ := hB.pt hptS
  have hXo : IsOpenIn X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hπ₀R₀ : π₀ R₀ ⊆ R₀ := (hI.at_pt hXo hπ₀ hR₀).1
  have hpR : pullback X π₀ R = spanIn R (π₀ R₀) := hI.pull_at hX hR₀ hlocR hRR₀
  have hpS : pullback X π₀ S = spanIn S (π₀ R₀) := hI.pull_at hX hR₀ hlocS (dominates_trans hSR hRR₀)
  have h1 : pullback X π₀ R ⊆ R := by
    rw [hpR]; exact spanIn_subset_of_subset (fun x hx => hRR₀.1 (hπ₀R₀ hx))
  have h2 : ∀ f ∈ pullback X π₀ R, f ∈ pullback X π₀ S := by
    intro f hf; rw [hpR] at hf; rw [hpS]; exact spanIn_subset_spanIn_of_le hSR.1 _ hf
  have h3 : pullback X π₀ S ⊆ spanIn S (pullback X π₀ R) := by
    rw [hpS, hpR]; exact Submodule.span_mono Submodule.subset_span
  obtain ⟨T, hTsub, hTfin, hTspan⟩ :=
    hB.fin_span (A := R) (S := J R ∩ monomials (pullback X π₀) R) hnoeth (fun x hx => hx.2.1)
  have hJT : J R = spanIn R T := (hJm R hR).trans hTspan.symm
  obtain ⟨s, hsT, -, hSs⟩ := (hN.at_pt hVv hJ hR hJT).1 ⟨hS, hSR.1⟩
  let C : LogCoordinates R (pullback X π₀ R) := (hgood R hR).some
  have hA : ∀ t : K, ∃ a : Fin C.r → ℤ, t ∈ T → a ∈ C.Q ∧ IsUnitIn R (t / laurentMonomial C.e a) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, hu⟩ := hMonomialDivisorUnitMul K (pullback X π₀) R hptR C t (hTsub ht).2
      exact ⟨a, fun _ => ⟨ha, hu⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose a ha using hA
  obtain ⟨n, f, hf⟩ := hTfin.fin_embedding
  let g : ℕ → K := fun i => if i = 0 then s else if h : i - 1 < n then f ⟨i - 1, h⟩ else s
  have hg0 : g 0 = s := by simp [g]
  have hgT : ∀ i, g i ∈ T := by
    intro i
    by_cases h0 : i = 0
    · simp [g, h0, hsT]
    · by_cases h : i - 1 < n
      · simp only [g, h0, h, if_false, dif_pos]; rw [← hf]; exact Set.mem_range_self _
      · simp [g, h0, h, hsT]
  have hTg : ∀ t ∈ T, ∃ i ∈ Set.Iic n, g i = t := by
    intro t ht
    rw [← hf] at ht
    obtain ⟨j, rfl⟩ := ht
    refine ⟨j.1 + 1, Set.mem_Iic.2 j.2, ?_⟩
    simp [g, j.2]
  have hblc := normalizedBlowupChart_eq_normalization_adjoin C.e a hsT (fun t ht => (ha t ht).2) g n hg0 hgT hTg
  rw [hblc] at hSs
  obtain ⟨C', -⟩ := hLogBlowupPointHasLogCoord K (pullback X π₀) R S hptR hptS h1 h2 h3 C (fun i => a (g i)) n
    (fun i => (ha (g i) (hgT i)).1) hSs
  exact ⟨C'⟩

end NormalizedBlowupLogRegular

universe u

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.NormalizedBlowupLogRegular in
theorem isGoodOver_normalizedBlowup (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K) (J : IdealSheaf k K),
      IsGoodOver X π₀ V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdeal (pullback X π₀) J R) → IsGoodOver X π₀ (normalizedBlowup V J) := by
  intro K _ _ X π₀ V J hGS hJ hJm
  obtain ⟨hX, hπ₀, hVv, hVX, hgood⟩ := hGS
  obtain ⟨hNv, hNmod, -, -⟩ := hN.var hVv hJ
  exact ⟨hX, hπ₀, hNv, liesOver_trans hNmod.1 hVX,
    fun S hS => isLogRegular_of_mem_normalizedBlowup hB hV hI hN hMonomialDivisorUnitMul hLogBlowupPointHasLogCoord hX hπ₀ hVv hVX hgood hJ hJm hS⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end NormalizedBlowupLogRegular

section GlobalToricResolution

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem toricResolution_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) : ToricResolution k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.toricResolution_of_starSubdivision hL hP1 hP2 hC hN hB

theorem toricResolutionPrincipalizing_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) : ToricResolutionPrincipalizing k :=
  SimplicialLogBlowups.toricResolutionPrincipalizing_of_toricResolution (toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB) hL hC hN hB hI

theorem globalToricResolution_of_toricResolution (hT : ToricResolution k) (hM : ModelProperties k) (hVar : VarietyProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k := by
  intro K _ _ j F W V hW hVW hgood
  rcases V.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨∅, ⟨unitIdeal, SimplicialLogBlowups.isCoherentIdeal_unitIdeal ∅, fun R hR => by simp at hR, ?_⟩, fun R hR => by simp at hR,
      fun R hR => by simp at hR⟩
    ext R'
    simp [normalizedBlowup]
  · obtain ⟨hWv, -, hmod, -⟩ := hM.var hW
    have hV : IsNormalSeparatedVariety V := hVar.openVar K V W hWv hVW h
    have hG : IsGoodOver F.X F.π V := ⟨F.var, F.idl, hV, fun R hR => hmod.1 R (hVW.1 hR), hgood⟩
    exact hT K F.X F.π V hG

theorem globalToricResolution_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) (hM : ModelProperties k) (hVar : VarietyProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k :=
  globalToricResolution_of_toricResolution k (toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB) hM hVar

theorem toricResolution_and_principalizing_and_global (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hVar : VarietyProperties k) :
    ToricResolution k ∧ ToricResolutionPrincipalizing k ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k :=
  ⟨toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB, toricResolutionPrincipalizing_of_starSubdivision k hL hP1 hP2 hC hN hB hI,
    globalToricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB hM hVar⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end GlobalToricResolution

section BlowupChartSaturation

section SaturatedAdjoinSubmonoid

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

variable {r : ℕ}

theorem mul_nsmul_add_mem {G : AddSubmonoid (Fin r → ℤ)} {a b : Fin r → ℤ} {n m : ℕ}
    (ha : n • a ∈ G) (hb : m • b ∈ G) : (n * m) • (a + b) ∈ G := by
  rw [smul_add]
  refine G.add_mem ?_ ?_
  · rw [mul_comm n m, mul_smul]; exact G.nsmul_mem ha m
  · rw [mul_smul]; exact G.nsmul_mem hb n

def saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) : AddSubmonoid (Fin r → ℤ) where
  carrier := saturationAdjoin Q Γ j
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨n * m, Nat.mul_pos hn hm, mul_nsmul_add_mem ha hb⟩

theorem le_saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    Q ≤ saturatedAdjoinSubmonoid Q Γ j := fun a ha =>
  ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure (Set.mem_union_left _ ha)⟩

theorem sub_mem_saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) {Γ : Set (Fin r → ℤ)} (j : Fin r → ℤ) {g : Fin r → ℤ}
    (hg : g ∈ Γ) : g - j ∈ saturatedAdjoinSubmonoid Q Γ j :=
  ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_image_of_mem (fun g => g - j) hg))⟩

theorem mem_saturatedAdjoinSubmonoid_of_nsmul_mem (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ saturatedAdjoinSubmonoid Q Γ j → a ∈ saturatedAdjoinSubmonoid Q Γ j := by
  rintro a n hn ⟨m, hm, h⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_smul]; exact h

theorem saturatedAdjoinSubmonoid_fg (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ)
    (hQ : Q.FG) (hΓ : Γ.Finite) : (saturatedAdjoinSubmonoid Q Γ j).FG := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hQ
  have hT : ((S : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ).Finite := S.finite_toSet.union (hΓ.image _)
  set T := hT.toFinset with hTdef
  have hG : AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ) =
      AddSubmonoid.closure (T : Set (Fin r → ℤ)) := by
    rw [hTdef, hT.coe_toFinset, AddSubmonoid.closure_union, AddSubmonoid.closure_union, hS,
      AddSubmonoid.closure_eq]
  let Bd : Fin r → ℤ := fun c => ∑ i : T, |i.1 c|
  let P : Set (Fin r → ℤ) := {y | y ∈ saturationAdjoin Q Γ j ∧ y ∈ Set.Icc (-Bd) Bd}
  have hP : P.Finite := (Set.finite_Icc (-Bd) Bd).subset fun y hy => hy.2
  have hU : ((T : Set (Fin r → ℤ)) ∪ P).Finite := T.finite_toSet.union hP
  refine (AddSubmonoid.fg_iff _).mpr ⟨_, ?_, hU⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    refine Set.union_subset (fun t ht => ⟨1, one_pos, ?_⟩) (fun y hy => hy.1)
    rw [one_smul, hG]; exact AddSubmonoid.subset_closure ht
  · rintro a ⟨n, hn, ha⟩
    rw [hG] at ha
    obtain ⟨κ, hκ⟩ := AddSubmonoid.mem_closure_finset'.mp ha
    set q : T → ℕ := fun i => κ i / n
    set ρ : T → ℕ := fun i => κ i % n
    set y : Fin r → ℤ := a - ∑ i : T, q i • i.1 with hy
    have h1 : ∑ i : T, κ i • i.1 = n • ∑ i : T, q i • i.1 + ∑ i : T, ρ i • i.1 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, ← add_smul, Nat.div_add_mod]
    have hny : n • y = ∑ i : T, ρ i • i.1 := by
      rw [hy, smul_sub, hκ, h1, add_sub_cancel_left]
    have hya : a = ∑ i : T, q i • i.1 + y := by rw [hy, add_sub_cancel]
    rw [hya]
    refine AddSubmonoid.add_mem _ (AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_union_left _ i.2)) _) ?_
    refine AddSubmonoid.subset_closure (Set.mem_union_right _ ⟨⟨n, hn, ?_⟩, ?_⟩)
    · rw [hG, hny]
      exact AddSubmonoid.sum_mem _ fun i _ =>
        AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.2) _
    · have hb : ∀ c, |y c| ≤ Bd c := by
        intro c
        have hc : (n : ℤ) * y c = ∑ i : T, (ρ i : ℤ) * i.1 c := by
          have := congrFun hny c
          simpa [Finset.sum_apply, nsmul_eq_mul] using this
        have h2 : (n : ℤ) * |y c| ≤ (n : ℤ) * Bd c := by
          calc (n : ℤ) * |y c| = |∑ i : T, (ρ i : ℤ) * i.1 c| := by
                rw [← hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
            _ ≤ ∑ i : T, |(ρ i : ℤ) * i.1 c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : T, (n : ℤ) * |i.1 c| := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (ρ i : ℤ))]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact_mod_cast (Nat.mod_lt _ hn).le
            _ = (n : ℤ) * Bd c := by rw [← Finset.mul_sum]
        exact le_of_mul_le_mul_left h2 (by exact_mod_cast hn)
      exact ⟨fun c => by have := abs_le.mp (hb c); simpa using this.1, fun c => (abs_le.mp (hb c)).2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids

end SaturatedAdjoinSubmonoid

section BlowupChartSaturation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  have h : laurentMonomial e (a - b) * laurentMonomial e b = laurentMonomial e a := by rw [← laurentMonomial_add, sub_add_cancel]
  have hb : laurentMonomial e b ≠ 0 := by unfold laurentMonomial; exact Units.ne_zero _
  rw [eq_div_iff hb, h]

theorem laurentMonomial_nsmul (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem isIntegral_of_mem {S : Subalgebra k K} {x : K} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (A := K) (x := ⟨x, hx⟩)

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids
universe u

theorem blowupChartEqAdjoinSaturation (k : Type u) [Field k] (hCS : LogChartSaturatedBaseChange k) : BlowupChartEqAdjoinSaturation k := by
  intro K _ _ π A r c d e Q y W a₀ Γ j hlog hΓ hΓQ hj
  refine ⟨saturatedAdjoinSubmonoid Q Γ j, rfl, saturatedAdjoinSubmonoid_fg Q Γ j hlog.2.1 hΓ, ?_⟩
  set B0 : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / laurentMonomial e j) '' (laurentMonomial e '' Γ)) with hB0
  set B : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ saturatedAdjoinSubmonoid Q Γ j, f = laurentMonomial e a}) with hB
  have hN : IsNormal B := (hCS K π (fun _ => {laurentMonomial e a₀}) A r c d e Q (saturatedAdjoinSubmonoid Q Γ j) y W a₀ hlog (le_saturatedAdjoinSubmonoid _ _ _)
    (saturatedAdjoinSubmonoid_fg Q Γ j hlog.2.1 hΓ) (mem_saturatedAdjoinSubmonoid_of_nsmul_mem _ _ _) (fun _ _ => rfl)).1
  have hB0B : B0 ≤ B := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)) ?_)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨g - j, sub_mem_saturatedAdjoinSubmonoid Q j hg, (laurentMonomial_sub e g j).symm⟩)
  have hQA : ∀ a ∈ Q, laurentMonomial e a ∈ A := by
    intro a ha
    obtain ⟨-, hPA, -⟩ := hlog.2.2.2.2.1
    exact hPA (Set.mem_union_left _ (Set.mem_union_left _ ⟨a, ha, rfl⟩))
  have hclos : ∀ b ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ), laurentMonomial e b ∈ B0 := by
    intro b hb
    induction hb using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨g, hg, rfl⟩
      · exact Algebra.subset_adjoin (Set.mem_union_left _ (hQA x hx))
      · rw [laurentMonomial_sub]
        exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨laurentMonomial e g, Set.mem_image_of_mem _ hg, rfl⟩)
    | zero => rw [laurentMonomial_zero]; exact one_mem _
    | add x y _ _ hx hy => rw [laurentMonomial_add]; exact mul_mem hx hy
  show GlobalPresentations.normalization B0 = B
  apply le_antisymm
  · exact Algebra.adjoin_le fun x hx => hN x (isIntegral_of_le hB0B hx)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx
      exact Algebra.subset_adjoin (isIntegral_of_mem (Algebra.subset_adjoin (Set.mem_union_left _ hx)))
    · rintro _ ⟨a, haM, rfl⟩
      obtain ⟨n, hn, ha⟩ : a ∈ saturationAdjoin Q Γ j := haM
      apply Algebra.subset_adjoin
      have h1 : laurentMonomial e a ^ n ∈ B0 := by rw [← laurentMonomial_nsmul]; exact hclos _ ha
      exact IsIntegral.of_pow hn (isIntegral_of_mem h1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end BlowupChartSaturation

end BlowupChartSaturation

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ToricProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem localToricProperties (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hNoFreeParamsAtMonomialPoint : NoFreeParamsAtMonomialPoint k) (hFP : FaceRadicalIsPrime k)
    (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) : LocalToricProperties k where
  ordF := ord_monomials_mul_div_nonneg_eq_zero_iff k
  fin := components_finite k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.krullProperty k)
  div := div_mem_iff_ord_le_on_components k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.krullProperty k)
  gen := exists_monomial_le_iff_ord_eq_zero_of_le k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) hGC hCG hMonomialDivisorEqUnitMulMonomial
    (LogCharts.LogChartProperties.monomialsMemMono k) hFP
  face := exists_face_stratum_of_mem_monomials k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) hGC hCG hMonomialDivisorEqUnitMulMonomial
    (LogCharts.LogChartProperties.monomialsMemMono k) (LogCharts.LogChartProperties.logChartFaceIsUnitFace k) hFP
  uniq := stratum_eq_of_components_eq k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) hGC hCG hMonomialDivisorEqUnitMulMonomial
    (LogCharts.LogChartProperties.monomialsMemMono k) hNoFreeParamsAtMonomialPoint (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.krullProperty k) hFP
  strata := strata_pullback_finite_of_isGoodOver k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) hGC hCG hMonomialDivisorEqUnitMulMonomial
  snc := isSimpleNormalCrossingsAt_iff_monomialLattice_eq_top k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) hGC hCG hMonomialDivisorEqUnitMulMonomial
    (LogCharts.LogChartProperties.monomialsMemMono k) hNoFreeParamsAtMonomialPoint (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.krullProperty k) (LogCharts.LogChartProperties.logChartFaceIsUnitFace k) hFP hUnitExponentMemUnitFace hSI
  prim := exists_monomialLattice_apply_eq_one k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) hGC hCG hMonomialDivisorEqUnitMulMonomial
    (LogCharts.LogChartProperties.monomialsMemMono k)
  isGoodOver_normalizedBlowup := isGoodOver_normalizedBlowup k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k) hMonomialDivisorEqUnitMulMonomial hLogBlowupPointHasLogCoord

theorem logBlowupTransitive (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hML : TaylorStableIdealMonomial k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) : LogBlowupTransitive k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.logBlowupTransitive k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.closureExtensionOfIdeal k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupCompEqBlowupMul k) hGC
    (LogCharts.LogChartProperties.logChartTaylorMapExistsUnique k) hCS hML hMonomialDivisorEqUnitMulMonomial (LogCharts.LogChartProperties.taylorMapPreservesMonomialDivisors k) (LogCharts.LogChartProperties.monomialsMemMono k)

theorem toricResolution_and_principalizing_of_starSubdivisionCharts (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hNoFreeParamsAtMonomialPoint : NoFreeParamsAtMonomialPoint k)
    (hFP : FaceRadicalIsPrime k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k)
    (hML : TaylorStableIdealMonomial k) (hSD : StarSubdivisionCharts k) : ToricResolution k ∧ ToricResolutionPrincipalizing k ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k :=
  toricResolution_and_principalizing_and_global k (localToricProperties k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord)
    (starSubdivisionShrinksMinNonSimplicial_of_localToric k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k)
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k) (localToricProperties k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord) hSD starSubdivisionFiniteIndexIff)
    (starSubdivisionLowersMultiplicity_of_existsNonzeroDualPoint k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k)
      (localToricProperties k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord) hSD existsNonzeroDualPointInUnitBox starSubdivisionIndexLT)
    (logBlowupTransitive k hGC hCS hML hMonomialDivisorEqUnitMulMonomial) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.modelProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k)

theorem starSubdivisionCharts (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hNoFreeParamsAtMonomialPoint : NoFreeParamsAtMonomialPoint k)
    (hFP : FaceRadicalIsPrime k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k) :
    StarSubdivisionCharts k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.starSubdivisionCharts k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k)
    (localToricProperties k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord) hGC hCG hMonomialDivisorEqUnitMulMonomial
    (componentsEqChartFacets k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k)
      (localToricProperties k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord).localDivisibilityGeneralization hFP
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.krullProperty k) (LogCharts.LogChartProperties.logChartFaceIsUnitFace k) hCG hMonomialDivisorEqUnitMulMonomial hUnitExponentMemUnitFace)
    (LogCharts.LogChartProperties.logChartFaceIsUnitFace k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k) (blowupChartEqAdjoinSaturation k hCS) hCS (starSubdivisionNormalFan_of_farkasLemma farkasLemma)

theorem toricResolution_and_principalizing (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hNoFreeParamsAtMonomialPoint : NoFreeParamsAtMonomialPoint k)
    (hFP : FaceRadicalIsPrime k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k)
    (hML : TaylorStableIdealMonomial k) :
    ToricResolution k ∧ ToricResolutionPrincipalizing k ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k :=
  toricResolution_and_principalizing_of_starSubdivisionCharts k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord hCS hML
    (starSubdivisionCharts k hGC hCG hMonomialDivisorEqUnitMulMonomial hNoFreeParamsAtMonomialPoint hFP hUnitExponentMemUnitFace hSI hLogBlowupPointHasLogCoord hCS)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ToricProperties
