module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.QuotientsOfMonomials
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure

@[expose] public section

section TraceOnStratumMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {R ξ : Subalgebra k K}

theorem mem_spanIn_singleton_iff {S : Subalgebra k L} {x f : L} : f ∈ spanIn S {x} ↔ ∃ s ∈ S, f = s * x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem radicalIn_singleton_subset_of_mem {S : Subalgebra k L} {x y : L} (hxy : x ∈ radicalIn S {y}) : radicalIn S {x} ⊆ radicalIn S {y} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨m, hm⟩ := hxy.2
  obtain ⟨s, hs, e1⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨t, ht, e2⟩ := mem_spanIn_singleton_iff.1 hm
  refine ⟨hf, n * m, mem_spanIn_singleton_iff.2 ⟨s ^ m * t, S.mul_mem (S.pow_mem hs m) ht, ?_⟩⟩
  rw [pow_mul, e1, mul_pow, e2]
  ring

theorem radicalIn_singleton_eq_of_mem {S : Subalgebra k L} {x y : L} (hxy : x ∈ radicalIn S {y}) (hyx : y ∈ radicalIn S {x}) : radicalIn S {x} = radicalIn S {y} :=
  Set.Subset.antisymm (radicalIn_singleton_subset_of_mem hxy) (radicalIn_singleton_subset_of_mem hyx)

theorem prod_pow_eq_prod_pow_sub_mul_prod_pow {ι : Type*} (s : Finset ι) (f : ι → L) (p q : ι → ℕ) (h : ∀ i ∈ s, p i ≤ q i) :
    ∏ i ∈ s, f i ^ q i = (∏ i ∈ s, f i ^ (q i - p i)) * ∏ i ∈ s, f i ^ p i := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_sub_mul_pow _ (h i hi)]

theorem closureIdeal_eq_spanIn_baseUnits_of_nonUnitsIn (hS : RegularParameterProperties k) {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (A : Finset (Fin C.r)) (hA : ∀ i, i ∈ A ↔ (C.e i : K) ∈ nonUnitsIn ξ)
    (hgen : nonUnitsIn ξ = spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K))) :
    closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑(∅ : Finset (Fin C.c))) := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have he := (hS.mem C hR hsnc).1
  obtain ⟨ξ₀, hξ₀, hcl₀, -⟩ := hS.face C hR hsnc A ∅
  have hRξ₀ : R ≤ ξ₀ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ₀
  have hξ₀l : IsLocalSubalgebra ξ₀ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ₀).1
  rw [← hcl₀]
  have h1 : closureIdeal ξ₀ R ⊆ closureIdeal ξ R := by
    rw [hcl₀]
    apply spanIn_subset_closureIdeal hξ
    rintro _ (⟨i, hi, rfl⟩ | ⟨l, hl, -⟩)
    · exact (mem_closureIdeal_iff hRξ).2 ⟨(he i).1, (hA i).1 hi⟩
    · simp at hl
  have hle : ξ ≤ ξ₀ := le_of_closureIdeal_subset hξ hξ₀ h1
  refine (Set.Subset.antisymm h1 ?_).symm
  intro f hf
  obtain ⟨hfR, hfN⟩ := (mem_closureIdeal_iff hRξ).1 hf
  rw [hgen] at hfN
  have hset : nonUnitsIn ξ ∩ Set.range (fun i => (C.e i : K)) ⊆ nonUnitsIn ξ₀ := by
    rintro _ ⟨hN, i, rfl⟩
    have hmem : (C.e i : K) ∈ closureIdeal ξ₀ R := by
      rw [hcl₀]
      exact Submodule.subset_span (Or.inl ⟨i, (hA i).2 hN, rfl⟩)
    exact ((mem_closureIdeal_iff hRξ₀).1 hmem).2
  have hf0 : f ∈ nonUnitsIn ξ₀ := spanIn_subset_nonUnitsIn hξ₀l hset (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_span_of_le hle hfN)
  exact (mem_closureIdeal_iff hRξ₀).2 ⟨hfR, hf0⟩

theorem exists_exponents_isUnitIn_div_prod_baseUnits_pow (hS : RegularParameterProperties k) {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (A : Finset (Fin C.r)) (hA : ∀ i, i ∈ A ↔ (C.e i : K) ∈ nonUnitsIn ξ)
    (hclA : closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑(∅ : Finset (Fin C.c))))
    {φ : K} (hφR : φ ∈ R) (hφu : IsUnitIn ξ φ) (hπ : πR ⊆ radicalIn R {φ})
    (hface : ∀ i, IsUnitIn ξ (C.e i) → ∀ ξ' ∈ spec R, ξ' ≤ ξ → ¬ IsUnitIn ξ' (C.e i) → ¬ IsUnitIn ξ' φ) :
    ∃ a : Fin C.r → ℕ, IsUnitIn R (φ / ∏ i, (C.e i : K) ^ a i) ∧ (∀ i ∈ A, a i = 0) ∧ (∀ i, i ∉ A → 0 < a i) := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have he := (hS.mem C hR hsnc).1
  obtain ⟨a, ha⟩ := hS.mono C hR hsnc φ hφR hφu.2.1 hπ
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hE0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hφE : φ = (φ / ∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by
    field_simp
  have hEξ : IsUnitIn ξ (∏ i, (C.e i : K) ^ a i) := by
    refine isUnitIn_of_mul_isUnitIn ?_ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ ha)
    rw [mul_comm, ← hφE]
    exact hφu
  have h0 : ∀ i ∈ A, a i = 0 := by
    intro i hi
    by_contra hne
    have h1 := hEξ
    rw [Fintype.prod_eq_mul_prod_compl i] at h1
    have h2 : IsUnitIn ξ ((C.e i : K) ^ a i) :=
      Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left h1 (ξ.pow_mem (hRξ (he i).1) _)
        (ξ.prod_mem fun j _ => ξ.pow_mem (hRξ (he j).1) _)
    exact ((hA i).1 hi).2 (isUnitIn_of_pow (hRξ (he i).1) (by omega) h2)
  have hpos : ∀ l, l ∉ A → 0 < a l := by
    intro l hl
    by_contra hz
    have hz : a l = 0 := by omega
    obtain ⟨ξ', hξ', hcl', hu', -, -⟩ := hS.face C hR hsnc (insert l A) ∅
    have hRξ' : R ≤ ξ' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ'
    have hle : ξ' ≤ ξ := by
      apply le_of_closureIdeal_subset hξ' hξ
      rw [hclA]
      apply spanIn_subset_closureIdeal hξ'
      rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, -⟩)
      · rw [hcl']
        exact Submodule.subset_span (Or.inl ⟨i, Finset.mem_insert_of_mem hi, rfl⟩)
      · simp at hj
    have hnu : ¬ IsUnitIn ξ' (C.e l) := by
      have hmem : (C.e l : K) ∈ closureIdeal ξ' R := by
        rw [hcl']
        exact Submodule.subset_span (Or.inl ⟨l, Finset.mem_insert_self l A, rfl⟩)
      exact ((mem_closureIdeal_iff hRξ').1 hmem).2.2
    have hlu : IsUnitIn ξ (C.e l) := by
      by_contra hn
      exact hl ((hA l).2 ⟨hRξ (he l).1, hn⟩)
    apply hface l hlu ξ' hξ' hle hnu
    rw [hφE]
    refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ' ha) (isUnitIn_prod _ _ fun j _ => ?_)
    by_cases hj : j ∈ insert l A
    · have haj : a j = 0 := by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hz
        · exact h0 j hj
      rw [haj, pow_zero]
      exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_one _
    · exact isUnitIn_pow (hu' j hj) _
  exact ⟨a, ha, h0, hpos⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end TraceOnStratumMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
universe u

theorem sncOfTraceOnStratum_of_regularParameterProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hS : RegularParameterProperties k) : SncOfTraceOnStratum k := by
  classical
  intro K K' _ _ _ _ ξ R ρ πR C φ hR hξ hρ hsnc hgen hφR hφu hπ hface
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_isEssentiallyFiniteType hR
  have he := (hS.mem C hR hsnc).1
  let A : Finset (Fin C.r) := Finset.univ.filter (fun i => (C.e i : K) ∈ nonUnitsIn ξ)
  have hA : ∀ i, i ∈ A ↔ (C.e i : K) ∈ nonUnitsIn ξ := fun i => by simp [A]
  have hclA := closureIdeal_eq_spanIn_baseUnits_of_nonUnitsIn hS C hR hsnc hξ A hA hgen
  have hset : nonUnitsIn ξ ∩ Set.range (fun i => (C.e i : K)) =
      (fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑(∅ : Finset (Fin C.c)) := by
    ext w; constructor
    · rintro ⟨hN, i, rfl⟩; left; exact ⟨i, (hA i).2 hN, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨l, hl, -⟩)
      · exact ⟨(hA i).1 hi, i, rfl⟩
      · simp at hl
  obtain ⟨a, ha, ha0, hapos⟩ := exists_exponents_isUnitIn_div_prod_baseUnits_pow hS C hR hsnc hξ A hA hclA hφR hφu hπ hface
  let u : Fin C.r → ξ := fun i => ⟨C.e i, hRξ (he i).1⟩
  have hAu : ∀ i, i ∉ A → IsUnitIn ξ (C.e i) := fun i hi => by
    by_contra hn; exact hi ((hA i).2 ⟨hRξ (he i).1, hn⟩)
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hE0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hwR : (φ : K) / (∏ i, (C.e i : K) ^ a i) ∈ R := ha.1
  let wξ : ξ := ⟨(φ : K) / (∏ i, (C.e i : K) ^ a i), hRξ hwR⟩
  have hφK : (φ : K) = (φ : K) / (∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by field_simp
  have hφeq : φ = wξ * ∏ i, u i ^ a i := by
    apply Subtype.ext; push_cast; exact hφK
  have hAone : ∀ (M : Type u) [CommMonoid M] (f : Fin C.r → M), ∏ i ∈ A, f i ^ a i = 1 := fun M _ f =>
    Finset.prod_eq_one fun i hi => by rw [ha0 i hi, pow_zero]
  have hρφ : ρ φ = ρ wξ * ∏ i ∈ Aᶜ, ρ (u i) ^ a i := by
    rw [hφeq, map_mul, map_prod]; congr 1; simp only [map_pow]
    rw [← Finset.prod_compl_mul_prod A, hAone, mul_one]
  have hwu : IsUnitIn (residueImage ρ R) (ρ wξ) := isUnitIn_restrictResidue hρ hRξ ⟨_, hwR⟩ ha
  have huS : ∀ i, ρ (u i) ∈ residueImage ρ R := fun i => restrictResidue_mem_residueImage hRξ ⟨C.e i, (he i).1⟩
  have hrad : radicalIn (residueImage ρ R) {ρ φ} = radicalIn (residueImage ρ R) {∏ i ∈ Aᶜ, ρ (u i)} := by
    apply radicalIn_singleton_eq_of_mem
    · refine ⟨?_, 1, mem_spanIn_singleton_iff.2 ⟨ρ wξ * ∏ i ∈ Aᶜ, ρ (u i) ^ (a i - 1), ?_, ?_⟩⟩
      · rw [hρφ]
        exact Subalgebra.mul_mem _ hwu.1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (huS i) _)
      · exact Subalgebra.mul_mem _ hwu.1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (huS i) _)
      · rw [pow_one, hρφ, mul_assoc,
          prod_pow_eq_prod_pow_sub_mul_prod_pow Aᶜ (fun i => ρ (u i)) (fun _ => 1) a (fun i hi => hapos i (Finset.mem_compl.1 hi))]
        simp
    · refine ⟨Subalgebra.prod_mem _ fun i _ => huS i, ∑ i, a i,
        mem_spanIn_singleton_iff.2 ⟨(ρ wξ)⁻¹ * ∏ i ∈ Aᶜ, ρ (u i) ^ ((∑ j, a j) - a i), ?_, ?_⟩⟩
      · exact Subalgebra.mul_mem _ hwu.2.2 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (huS i) _)
      · rw [hρφ, ← Finset.prod_pow, prod_pow_eq_prod_pow_sub_mul_prod_pow Aᶜ (fun i => ρ (u i)) a (fun _ => ∑ j, a j)
          (fun i _ => Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))]
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hwu.2.1, one_mul]
  obtain ⟨-, C', σ, hC', hσi, hσr, hC'e⟩ :=
    trdeg_eq_and_exists_logCoordinates_residueImage hS C hR hsnc hξ hρ A ∅ hclA hAu {ρ φ} u (fun i => rfl) hrad
  have hE := isEssentiallyFiniteType_residueImage hR hξ hρ
  refine ⟨by rw [hset]; exact hclA, hS.normal C' hE hC', ⟨C', hC'⟩, ?_⟩
  intro m' hm'
  obtain ⟨hm'S, hm'0, hm'rad⟩ := hm'
  obtain ⟨β, hβ⟩ := hS.mono C' hE hC' m' hm'S hm'0 hm'rad
  obtain ⟨g, hg⟩ := (mem_residueImage_iff hRξ).1 hβ.1
  have hgu : IsUnitIn R (g : K) := isUnitIn_of_isUnitIn_restrictResidue hRl hρ hRξ g (by rw [hg]; exact hβ)
  have hmR : (g : K) * ∏ j, (C.e (σ j) : K) ^ β j ∈ R :=
    R.mul_mem g.2 (R.prod_mem fun j _ => R.pow_mem (he _).1 _)
  have himg : Finset.univ.image σ = Aᶜ := by
    apply Finset.coe_injective; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hσr]
  have hre : ∀ f : Fin C.r → K, ∏ i ∈ Aᶜ, f i = ∏ j, f (σ j) := fun f => by
    rw [← himg, Finset.prod_image (fun x _ y _ h => hσi h)]
  refine ⟨⟨_, hRξ hmR⟩, hmR, ?_, ?_, ?_⟩
  · exact mul_ne_zero hgu.2.1 (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (he0 _))
  · refine hπ.trans (radicalIn_singleton_subset_of_mem ⟨hφR, ∑ j, β j, mem_spanIn_singleton_iff.2 ⟨(φ / ∏ i, (C.e i : K) ^ a i) ^ (∑ j, β j) *
      (g : K)⁻¹ * ∏ j, (C.e (σ j) : K) ^ ((∑ j, β j) * a (σ j) - β j), ?_, ?_⟩⟩)
    · exact R.mul_mem (R.mul_mem (R.pow_mem hwR _) hgu.2.2) (R.prod_mem fun j _ => R.pow_mem (he _).1 _)
    · have hq : ∀ j, β j ≤ (∑ j, β j) * a (σ j) := fun j => by
        have h1 := Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
        have h2 := hapos (σ j) (by
          have : σ j ∈ (↑Aᶜ : Set (Fin C.r)) := by rw [← hσr]; exact ⟨j, rfl⟩
          exact Finset.mem_compl.1 this)
        nlinarith
      have h3 : (φ : K) ^ (∑ j, β j) = (φ / ∏ i, (C.e i : K) ^ a i) ^ (∑ j, β j) *
          ∏ j, (C.e (σ j) : K) ^ ((∑ j, β j) * a (σ j)) := by
        have hsplit : ∏ x, ((C.e x : K) ^ a x) ^ (∑ j, β j) = ∏ j, (C.e (σ j) : K) ^ ((∑ j, β j) * a (σ j)) := by
          rw [← Finset.prod_compl_mul_prod A,
            Finset.prod_eq_one (s := A) (fun i hi => by rw [ha0 i hi, pow_zero, one_pow]), mul_one,
            hre (fun i => ((C.e i : K) ^ a i) ^ (∑ j, β j))]
          apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm]
        conv_lhs => rw [hφK]
        rw [mul_pow, ← Finset.prod_pow, hsplit]
      rw [h3, prod_pow_eq_prod_pow_sub_mul_prod_pow Finset.univ (fun j => (C.e (σ j) : K)) β _ (fun j _ => hq j)]
      field_simp [hgu.2.1]
  · have e1 : (⟨(g : K) * ∏ j, (C.e (σ j) : K) ^ β j, hRξ hmR⟩ : ξ) = ⟨g, hRξ g.2⟩ * ∏ j, u (σ j) ^ β j := by
      apply Subtype.ext; push_cast; rfl
    rw [e1, map_mul, map_prod]
    simp only [map_pow, ← hC'e]
    have e2 : ρ ⟨g, hRξ g.2⟩ = m' / ∏ j, (C'.e j : K') ^ β j := hg
    rw [e2]
    have : (∏ j, (C'.e j : K') ^ β j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C'.e j).ne_zero
    field_simp
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
