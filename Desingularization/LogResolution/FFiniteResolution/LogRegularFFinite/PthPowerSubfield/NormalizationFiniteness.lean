module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralPowerSpan
public import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

section FrobeniusFiniteSpan

open scoped Pointwise
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.IterateFrobeniusFinite
universe u
open MvPolynomial

theorem iterateFrobenius_finite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (n : ℕ) :
    (iterateFrobenius k (ringExpChar k) n).Finite := by
  induction n with
  | zero =>
    have : iterateFrobenius k (ringExpChar k) 0 = RingHom.id k := by ext x; simp [iterateFrobenius_def]
    rw [this]; exact RingHom.Finite.id k
  | succ n ih =>
    have : iterateFrobenius k (ringExpChar k) (n + 1) =
        (frobenius k (ringExpChar k)).comp (iterateFrobenius k (ringExpChar k) n) := by
      ext x; simp [iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
    rw [this]; exact (Desingularization.LogResolution.FrobeniusFinite.finite).comp ih

theorem exists_finset_eq_sum_range_mul (k : Type u) [Field k] (f : k →+* k) (hf : f.Finite) :
    ∃ S : Finset k, ∀ c : k, ∃ g : k → k, c = ∑ s ∈ S, f (g s) * s := by
  classical
  letI i : Algebra k k := f.toAlgebra
  have hfin : @Module.Finite k k _ _ i.toModule := hf
  obtain ⟨S, hS⟩ := @Module.Finite.fg_top k k _ _ i.toModule hfin
  refine ⟨S, fun c => ?_⟩
  have hc : c ∈ @Submodule.span k k _ _ i.toModule (S : Set k) := by rw [hS]; trivial
  obtain ⟨g, -, hg⟩ := (@Submodule.mem_span_finset k k _ _ i.toModule S c).1 hc
  exact ⟨g, hg.symm⟩

theorem exists_finset_mem_span_range (k : Type u) [Field k] (f : k →+* k) (hf : f.Finite) :
    ∃ S : Finset k, ∀ c : k, c ∈ Submodule.span f.range (S : Set k) := by
  obtain ⟨S, hS⟩ := exists_finset_eq_sum_range_mul k f hf
  refine ⟨S, fun c => ?_⟩
  obtain ⟨g, hg⟩ := hS c
  rw [hg]
  refine Submodule.sum_mem _ fun s hs => ?_
  have e : f (g s) * s = (⟨f (g s), g s, rfl⟩ : f.range) • s := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

theorem exists_finset_subset_span_of_pow_mem_span {k K : Type u} [Field k] [Desingularization.LogResolution.FrobeniusFinite k] [Field K] [Algebra k K] (s : ℕ)
    [Algebra (MvPolynomial (Fin s) k) K] [IsScalarTower k (MvPolynomial (Fin s) k) K]
    (n : ℕ) (G : Finset K) (N : Submodule (MvPolynomial (Fin s) k) K)
    (hN : ∀ x ∈ N, x ^ ringExpChar k ^ n ∈ Submodule.span (MvPolynomial (Fin s) k) (G : Set K)) :
    ∃ Y : Finset K, (Y : Set K) ⊆ N ∧ N ≤ Submodule.span (MvPolynomial (Fin s) k) (Y : Set K) := by
  classical
  set q := ringExpChar k with hqdef
  have hQ : 0 < q ^ n := pow_pos (expChar_pos k q) n
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  have : ExpChar (MvPolynomial (Fin s) k) q :=
    expChar_of_injective_algebraMap (MvPolynomial.C_injective _ _) q
  let φ : MvPolynomial (Fin s) k →+* MvPolynomial (Fin s) k := iterateFrobenius _ q n
  let R0 : Subring (MvPolynomial (Fin s) k) := φ.range
  have hR0pow : ∀ r : R0, ∃ a : MvPolynomial (Fin s) k, (r : MvPolynomial (Fin s) k) = a ^ q ^ n := by
    intro r
    obtain ⟨a, ha⟩ := r.2
    exact ⟨a, by rw [← ha]; simp [φ, iterateFrobenius_def]⟩
  have : IsNoetherianRing R0 := isNoetherianRing_of_surjective (MvPolynomial (Fin s) k) R0 φ.rangeRestrict
    φ.rangeRestrict_surjective
  have hint : ∀ x : MvPolynomial (Fin s) k, IsIntegral R0 x := by
    intro x
    refine ⟨Polynomial.X ^ (q ^ n) - Polynomial.C ⟨φ x, x, rfl⟩, Polynomial.monic_X_pow_sub_C _ hQ.ne', ?_⟩
    simp [φ, iterateFrobenius_def]
    exact sub_self _
  obtain ⟨S, hS⟩ := exists_finset_mem_span_range k _ (iterateFrobenius_finite k n)
  have htop : Algebra.adjoin R0 ((C '' (S : Set k)) ∪ Set.range (X : Fin s → MvPolynomial (Fin s) k)) = ⊤ := by
    suffices h : ∀ p, p ∈ Algebra.adjoin R0 ((C '' (S : Set k)) ∪ Set.range (X : Fin s → MvPolynomial (Fin s) k)) from
      eq_top_iff.2 fun p _ => h p
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc := hS c
      induction hc using Submodule.span_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
      | zero => rw [map_zero]; exact Subalgebra.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
      | smul t x _ hx =>
        obtain ⟨a, ha⟩ := t.2
        have e : C (t • x) = algebraMap R0 (MvPolynomial (Fin s) k) ⟨φ (C a), C a, rfl⟩ * C x := by
          rw [Subring.smul_def, smul_eq_mul, map_mul]
          congr 1
          show C (t : k) = φ (C a)
          rw [← ha]; simp [φ, iterateFrobenius_def]; rfl
        rw [e]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hx
    | add p p' hp hp' => exact Subalgebra.add_mem _ hp hp'
    | mul_X p i hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have hfinset : ((C '' (S : Set k)) ∪ Set.range (X : Fin s → MvPolynomial (Fin s) k)).Finite :=
    (S.finite_toSet.image _).union (Set.finite_range _)
  have : Module.Finite R0 (MvPolynomial (Fin s) k) := by
    refine ⟨?_⟩
    rw [← Algebra.top_toSubmodule, ← htop]
    exact fg_adjoin_of_finite hfinset (fun x _ => hint x)
  have : IsScalarTower R0 (MvPolynomial (Fin s) k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := R0) (M := MvPolynomial (Fin s) k)
  have hM : (Submodule.span (MvPolynomial (Fin s) k) (G : Set K)).restrictScalars R0 =
      Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)) :=
    (Submodule.span_smul_of_span_eq_top hB _).symm
  have hfin : ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)).Finite :=
    B.finite_toSet.smul G.finite_toSet
  have hpow : ∀ r : R0, ∃ a : MvPolynomial (Fin s) k,
      algebraMap R0 K r = algebraMap (MvPolynomial (Fin s) k) K a ^ q ^ n := fun r => by
    obtain ⟨a, ha⟩ := hR0pow r
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R0 (MvPolynomial (Fin s) k) K,
      show algebraMap R0 (MvPolynomial (Fin s) k) r = (r : MvPolynomial (Fin s) k) from rfl, ha, map_pow]
  let W : Submodule R0 K :=
    { carrier := {y | ∃ x ∈ N, y = x ^ q ^ n}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, (add_pow_expChar_pow x y q n).symm⟩
      zero_mem' := ⟨0, N.zero_mem, (zero_pow hQ.ne').symm⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        obtain ⟨a, ha⟩ := hpow r
        refine ⟨a • x, N.smul_mem a hx, ?_⟩
        rw [Algebra.smul_def, Algebra.smul_def, ha, mul_pow] }
  have hWle : W ≤ Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hM]; exact hN x hx
  have hWfg : W.FG := by
    have := isNoetherian_of_fg_of_noetherian
      (Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K))) (Submodule.fg_span hfin)
    exact isNoetherian_submodule.1 this W hWle
  obtain ⟨T0, hT0⟩ := hWfg
  have hT : ∀ t : (T0 : Set K), ∃ x ∈ N, (t : K) = x ^ q ^ n := fun t => by
    have : (t : K) ∈ W := hT0 ▸ Submodule.subset_span t.2
    exact this
  choose f hfN hf using hT
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
    obtain ⟨t, rfl⟩ := hy
    exact hfN t
  · intro x hx
    have hxW : x ^ q ^ n ∈ W := ⟨x, hx, rfl⟩
    rw [← hT0] at hxW
    have key : ∀ z ∈ Submodule.span R0 (T0 : Set K), ∃ w ∈ Submodule.span (MvPolynomial (Fin s) k)
        ((Finset.univ.image f : Finset K) : Set K), z = w ^ q ^ n := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ⟨f ⟨z, hz⟩, Submodule.subset_span (by simp), hf ⟨z, hz⟩⟩
      | zero => exact ⟨0, Submodule.zero_mem _, (zero_pow hQ.ne').symm⟩
      | add z z' _ _ h h' =>
        obtain ⟨w, hw, rfl⟩ := h; obtain ⟨w', hw', rfl⟩ := h'
        exact ⟨w + w', Submodule.add_mem _ hw hw', (add_pow_expChar_pow w w' q n).symm⟩
      | smul r z _ h =>
        obtain ⟨w, hw, rfl⟩ := h; obtain ⟨a, ha⟩ := hpow r
        exact ⟨a • w, Submodule.smul_mem _ a hw, by rw [Algebra.smul_def, Algebra.smul_def, ha, mul_pow]⟩
    obtain ⟨w, hw, hxw⟩ := key _ hxW
    have : x = w := iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using hxw)
    exact this ▸ hw

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.IterateFrobeniusFinite

end FrobeniusFiniteSpan

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite
universe u

namespace NormalizationFinite
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem exists_finset_isIntegral_span_of_fg [Desingularization.LogResolution.FrobeniusFinite k] {A : Subalgebra k K} (hA : A.FG) (hF : IsFractionSubalgebra A) :
    ∃ Y : Finset K, (∀ y ∈ Y, IsIntegral A y) ∧
      ∀ x : K, IsIntegral A x → x ∈ Submodule.span A (Y : Set K) := by
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨s, g, ginj, gfin⟩ := exists_finite_inj_algHom_of_fg k A
  let ι : MvPolynomial (Fin s) k →ₐ[k] K := A.val.comp g
  let _ : Algebra (MvPolynomial (Fin s) k) K := ι.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) K :=
    IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have : IsScalarTower (MvPolynomial (Fin s) k) A K := IsScalarTower.of_algebraMap_eq fun p => rfl
  have : Module.Finite (MvPolynomial (Fin s) k) A := gfin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := inferInstance
  have : FaithfulSMul (MvPolynomial (Fin s) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).2 (Subtype.val_injective.comp ginj)
  have hPA : ∀ x : K, IsIntegral A x ↔ IsIntegral (MvPolynomial (Fin s) k) x :=
    fun x => ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩
  obtain ⟨T, hT⟩ := hA
  have : ExpChar K (ringExpChar k) :=
    expChar_of_injective_algebraMap (algebraMap k K).injective (ringExpChar k)
  have hTA : ∀ z ∈ T, z ∈ A := fun z hz => hT ▸ Algebra.subset_adjoin hz
  have hZ : ∀ z ∈ T, IsIntegral (MvPolynomial (Fin s) k) z := fun z hz =>
    (hPA z).1 (isIntegral_algebraMap (R := A) (x := (⟨z, hTA z hz⟩ : A)))
  have hAle : A ≤ (Algebra.adjoin (MvPolynomial (Fin s) k) (T : Set K)).restrictScalars k :=
    hT ▸ Algebra.adjoin_le Algebra.subset_adjoin
  have hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin (MvPolynomial (Fin s) k) (T : Set K),
      ∃ b ∈ Algebra.adjoin (MvPolynomial (Fin s) k) (T : Set K), x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF x
    exact ⟨a, hAle ha, b, hAle hb, rfl⟩
  obtain ⟨n, G, hG⟩ := exists_pow_mem_span_of_isIntegral (P := MvPolynomial (Fin s) k) (ringExpChar k) T hZ hfr
  obtain ⟨Y, hYN, hNY⟩ := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.IterateFrobeniusFinite.exists_finset_subset_span_of_pow_mem_span (k := k) s n G
    (integralClosure (MvPolynomial (Fin s) k) K).toSubmodule (fun x hx => hG x hx)
  refine ⟨Y, fun y hy => (hPA y).2 (hYN hy), fun x hx => ?_⟩
  exact Submodule.span_le_restrictScalars (MvPolynomial (Fin s) k) A _ (hNY ((hPA x).1 hx))

end NormalizationFinite

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NormalizationFinite in
theorem normalizationFinite_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k := by
  classical
  intro K _ _ A hA hF
  obtain ⟨Y, hYi, hY⟩ := exists_finset_isIntegral_span_of_fg hA hF
  have hAN : A ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A := fun a ha =>
    mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hset : (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A : Set K) = spanIn A (Y : Set K) := by
    ext x
    show x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A ↔ x ∈ Submodule.span A (Y : Set K)
    rw [mem_normalization_iff]
    refine ⟨hY x, fun hx => ?_⟩
    have hle : Submodule.span A (Y : Set K) ≤ (integralClosure A K).toSubmodule :=
      Submodule.span_le.2 (fun y hy => hYi y hy)
    exact hle hx
  obtain ⟨T, hT⟩ := hA
  refine ⟨⟨⟨T ∪ Y, ?_⟩, ?_, ?_⟩, Y, Y.finite_toSet, hset⟩
  · apply le_antisymm
    · rw [Finset.coe_union, Algebra.adjoin_le_iff]
      rintro z (hz | hz)
      · exact hAN (hT ▸ Algebra.subset_adjoin hz)
      · exact mem_normalization_iff.2 (hYi z hz)
    · intro x hx
      have hx' : x ∈ Submodule.span A (Y : Set K) :=
        (show x ∈ spanIn A (Y : Set K) from hset ▸ hx)
      clear hx
      induction hx' using Submodule.span_induction with
      | mem z hz => exact Algebra.subset_adjoin (by simp [hz])
      | zero => exact Subalgebra.zero_mem _
      | add z z' _ _ h h' => exact Subalgebra.add_mem _ h h'
      | smul a z _ h =>
        have ha : (a : K) ∈ Algebra.adjoin k ((T ∪ Y : Finset K) : Set K) := by
          have : (a : K) ∈ Algebra.adjoin k (T : Set K) := hT.symm ▸ a.2
          exact Algebra.adjoin_mono (by simp) this
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ ha h
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hAN ha, b, hAN hb, hb0, rfl⟩
  · intro x hx
    let _ : Algebra A (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
    have : IsScalarTower A (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A) K :=
      IsScalarTower.of_algebraMap_eq fun a => rfl
    have : Algebra.IsIntegral A (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A) := ⟨fun y => by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom A (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A) K)
        Subtype.val_injective]
      exact mem_normalization_iff.1 y.2⟩
    exact mem_normalization_iff.2 (isIntegral_trans x hx)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
