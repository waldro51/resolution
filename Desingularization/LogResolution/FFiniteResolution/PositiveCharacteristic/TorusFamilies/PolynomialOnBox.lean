import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension

section RenameVariablesNonUnits

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {K : Type u} [Field K] {σ σ' : Type}

open Classical in
theorem coeff_renameVars (e : σ → σ') (F : MvPowerSeries σ K) (d : σ' →₀ ℕ) :
    coeff d (renameVars e F) = if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d then coeff h.choose F else 0 := by
  rfl

theorem coeff_renameVars_mapDomain {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d) (renameVars e F) = coeff d F := by
  rw [coeff_renameVars, dif_pos ⟨d, rfl⟩]
  exact congrArg (fun d' => coeff d' F)
    (Finsupp.mapDomain_injective he (Exists.choose_spec (⟨d, rfl⟩ : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = Finsupp.mapDomain e d)))

theorem coeff_renameVars_eq_zero_of_not_exists {e : σ → σ'} (F : MvPowerSeries σ K) {d : σ' →₀ ℕ}
    (h : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d) : coeff d (renameVars e F) = 0 := by
  rw [coeff_renameVars, dif_neg h]

theorem renameVars_eq_rename {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) :
    renameVars e F = rename (⟨e, he⟩ : σ ↪ σ') F := by
  ext d
  by_cases h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d
  · obtain ⟨d₀, rfl⟩ := h
    rw [coeff_renameVars_mapDomain he]
    have : Finsupp.mapDomain e d₀ = Finsupp.embDomain (⟨e, he⟩ : σ ↪ σ') d₀ := by
      rw [Finsupp.embDomain_eq_mapDomain]; rfl
    rw [this, coeff_embDomain_rename]
  · rw [coeff_renameVars_eq_zero_of_not_exists F h, coeff_rename_eq_zero]
    rintro ⟨d₀, hd⟩
    exact h ⟨d₀, hd⟩

theorem renameVars_mul {e : σ → σ'} (he : Function.Injective e) (F G : MvPowerSeries σ K) :
    renameVars e (F * G) = renameVars e F * renameVars e G := by
  simp only [renameVars_eq_rename he, map_mul]

theorem renameVars_one {e : σ → σ'} (he : Function.Injective e) : renameVars e (1 : MvPowerSeries σ K) = 1 := by
  simp only [renameVars_eq_rename he, map_one]

theorem renameVars_C {e : σ → σ'} (he : Function.Injective e) (c : K) : renameVars e (C c : MvPowerSeries σ K) = C c := by
  rw [renameVars_eq_rename he, rename_C]

theorem renameVars_X {e : σ → σ'} (he : Function.Injective e) (s : σ) : renameVars e (X s : MvPowerSeries σ K) = X (e s) := by
  rw [renameVars_eq_rename he, rename_X]; rfl

theorem renameVars_pow {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) (n : ℕ) :
    renameVars e (F ^ n) = renameVars e F ^ n := by
  simp only [renameVars_eq_rename he, map_pow]

theorem renameVars_prod {e : σ → σ'} (he : Function.Injective e) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) :
    renameVars e (∏ i ∈ s, F i) = ∏ i ∈ s, renameVars e (F i) := by
  simp only [renameVars_eq_rename he, map_prod]

theorem renameVars_add {e : σ → σ'} (he : Function.Injective e) (F G : MvPowerSeries σ K) :
    renameVars e (F + G) = renameVars e F + renameVars e G := by
  simp only [renameVars_eq_rename he, map_add]

theorem renameVars_sum {e : σ → σ'} (he : Function.Injective e) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) :
    renameVars e (∑ i ∈ s, F i) = ∑ i ∈ s, renameVars e (F i) := by
  simp only [renameVars_eq_rename he, map_sum]

end
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K)

theorem zero_mem_nonUnitsIn : (0 : K) ∈ nonUnitsIn z := ⟨z.zero_mem, fun h => h.2.1 rfl⟩

theorem isUnitIn_or_mem_nonUnitsIn {x : K} (hx : x ∈ z) : IsUnitIn z x ∨ x ∈ nonUnitsIn z := by
  by_cases h : IsUnitIn z x
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

theorem mul_mem_nonUnitsIn {a b : K} (ha : a ∈ z) (hb : b ∈ nonUnitsIn z) : a * b ∈ nonUnitsIn z := by
  refine ⟨z.mul_mem ha hb.1, fun h => hb.2 ⟨hb.1, ?_, ?_⟩⟩
  · rintro rfl; exact h.2.1 (mul_zero a)
  · have ha0 : a ≠ 0 := by rintro rfl; exact h.2.1 (zero_mul b)
    have : b⁻¹ = a * (a * b)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [this]; exact z.mul_mem ha h.2.2

theorem add_mem_nonUnitsIn (hz : IsLocalSubalgebra z) {a b : K} (ha : a ∈ nonUnitsIn z) (hb : b ∈ nonUnitsIn z) : a + b ∈ nonUnitsIn z := by
  refine ⟨z.add_mem ha.1 hb.1, fun h => ?_⟩
  have hu := h.2.2
  have h1 : a * (a + b)⁻¹ ∈ nonUnitsIn z := by rw [mul_comm]; exact mul_mem_nonUnitsIn z hu ha
  have h2 : b * (a + b)⁻¹ ∈ nonUnitsIn z := by rw [mul_comm]; exact mul_mem_nonUnitsIn z hu hb
  have h3 : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by
    have : (a + b) * (a + b)⁻¹ = 1 := mul_inv_cancel₀ h.2.1
    rw [← this]; ring
  rcases hz _ h1.1 with h4 | h4
  · exact h1.2 h4
  · rw [h3] at h4; exact h2.2 h4

theorem sum_mem_nonUnitsIn (hz : IsLocalSubalgebra z) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ nonUnitsIn z) :
    ∑ i ∈ s, f i ∈ nonUnitsIn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_nonUnitsIn z
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact add_mem_nonUnitsIn z hz (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_iff_isUnit (x : z) : IsUnitIn z (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ h0
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have hy' : (x : K) * (y : K) = 1 := by simpa using congrArg Subtype.val hy
    have h0 : (x : K) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hy'; exact zero_ne_one hy'
    refine ⟨x.2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hy']; exact y.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes

end RenameVariablesNonUnits

section DominatingResidueUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K)

theorem isUnitIn_of_residue_ne_zero [IsLocalRing z] (y : z) (h : IsLocalRing.residue z y ≠ 0) : IsUnitIn z (y : K) := by
  rw [isUnitIn_iff_isUnit]
  by_contra hy
  exact h ((IsLocalRing.residue_eq_zero_iff y).mpr ((IsLocalRing.mem_maximalIdeal y).mpr hy))

theorem mem_nonUnitsIn_of_residue_eq_zero [IsLocalRing z] (y : z) (h : IsLocalRing.residue z y = 0) : (y : K) ∈ nonUnitsIn z := by
  refine ⟨y.2, fun hu => ?_⟩
  rw [isUnitIn_iff_isUnit] at hu
  exact (IsLocalRing.mem_maximalIdeal y).mp ((IsLocalRing.residue_eq_zero_iff y).mp h) hu

theorem span_residue_coeffVectors_eq_top [IsLocalRing z] {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → K)
    (hv : ∀ d i, v d i ∈ z)
    (hP : ∀ g : ι → K, (∀ i, g i ∈ z) → (∃ i, IsUnitIn z (g i)) → ∃ d, IsUnitIn z (∑ i, g i * v d i)) :
    Submodule.span (IsLocalRing.ResidueField z)
      (Set.range (fun d i => IsLocalRing.residue z ⟨v d i, hv d i⟩)) = ⊤ := by
  set vb : Δ → ι → IsLocalRing.ResidueField z := fun d i => IsLocalRing.residue z ⟨v d i, hv d i⟩ with hvb
  by_contra hW
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hW)
  set c : ι → IsLocalRing.ResidueField z := fun i => f (fun j => if i = j then 1 else 0) with hc
  have hfx : ∀ x : ι → IsLocalRing.ResidueField z, f x = ∑ i, x i * c i := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [map_sum, map_smul, smul_eq_mul, hc]
  have hex : ∃ i, c i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hf0
    apply LinearMap.ext; intro x
    rw [hfx x]
    simp [hne]
  have hs : ∀ i, ∃ y : z, IsLocalRing.residue z y = c i := fun i => IsLocalRing.residue_surjective (c i)
  choose y hy using hs
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨d, hd⟩ := hP (fun i => (y i : K)) (fun i => (y i).2) ⟨i₀, isUnitIn_of_residue_ne_zero z (y i₀) (by rw [hy]; exact hi₀)⟩
  set s : z := ∑ i, y i * ⟨v d i, hv d i⟩ with hs
  have hsK : (s : K) = ∑ i, (y i : K) * v d i := by
    rw [hs]; push_cast; rfl
  have hres : IsLocalRing.residue z s = 0 := by
    have hmem : vb d ∈ LinearMap.ker f := hWf (Submodule.subset_span ⟨d, rfl⟩)
    rw [LinearMap.mem_ker, hfx] at hmem
    rw [hs, map_sum]
    simp only [map_mul, hy]
    rw [← hmem]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  have := mem_nonUnitsIn_of_residue_eq_zero z s hres
  rw [hsK] at this
  exact this.2 hd

end
section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (φ : K →ₐ[k] K') (z : Subalgebra k K) (z' : Subalgebra k K')

theorem mem_map_iff {x : K} : φ x ∈ z.map φ ↔ x ∈ z := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← (RingHom.injective φ.toRingHom) hxy]
  · intro hx; exact ⟨x, hx, rfl⟩

theorem map_mem_of_dominates (hD : Dominates z' (z.map φ)) {x : K} (hx : x ∈ z) : φ x ∈ z' :=
  hD.1 ((mem_map_iff φ z).mpr hx)

theorem isUnitIn_map_of_dominates (hD : Dominates z' (z.map φ)) {x : K} (hx : IsUnitIn z x) : IsUnitIn z' (φ x) := by
  refine ⟨map_mem_of_dominates φ z z' hD hx.1, ?_, ?_⟩
  · intro h; exact hx.2.1 ((map_eq_zero_iff φ (RingHom.injective φ.toRingHom)).mp h)
  · rw [← map_inv₀]; exact map_mem_of_dominates φ z z' hD hx.2.2

theorem map_mem_nonUnitsIn_of_dominates (hD : Dominates z' (z.map φ)) {x : K} (hx : x ∈ nonUnitsIn z) : φ x ∈ nonUnitsIn z' := by
  apply hD.2
  refine ⟨(mem_map_iff φ z).mpr hx.1, fun h => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl; exact h.2.1 (map_zero φ)
  · have := h.2.2; rw [← map_inv₀] at this; exact (mem_map_iff φ z).mp this

theorem isLocalRing_of_dominates (hD : Dominates z' (z.map φ)) (hz' : IsLocalSubalgebra z') : IsLocalRing z := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff] at ha hb ⊢
  intro hab
  have ha' : (a : K) ∈ nonUnitsIn z := ⟨a.2, fun h => ha ((isUnitIn_iff_isUnit z a).mp h)⟩
  have hb' : (b : K) ∈ nonUnitsIn z := ⟨b.2, fun h => hb ((isUnitIn_iff_isUnit z b).mp h)⟩
  have h1 := add_mem_nonUnitsIn z' hz' (map_mem_nonUnitsIn_of_dominates φ z z' hD ha') (map_mem_nonUnitsIn_of_dominates φ z z' hD hb')
  rw [← map_add] at h1
  have h2 : IsUnitIn z ((a + b : z) : K) := (isUnitIn_iff_isUnit z _).mpr hab
  push_cast at h2
  exact h1.2 (isUnitIn_map_of_dominates φ z z' hD h2)

theorem exists_isUnitIn_sum_mul_map_of_dominates (hD : Dominates z' (z.map φ)) (hz' : IsLocalSubalgebra z') {ι Δ : Type} [Fintype ι] [DecidableEq ι]
    (v : Δ → ι → K) (hv : ∀ d i, v d i ∈ z)
    (hP : ∀ g : ι → K, (∀ i, g i ∈ z) → (∃ i, IsUnitIn z (g i)) → ∃ d, IsUnitIn z (∑ i, g i * v d i))
    (g' : ι → K') (hg' : ∀ i, g' i ∈ z') (hu : ∃ i, IsUnitIn z' (g' i)) :
    ∃ d, IsUnitIn z' (∑ i, g' i * φ (v d i)) := by
  have := isLocalRing_of_dominates φ z z' hD hz'
  obtain ⟨i₀, hi₀⟩ := hu
  by_contra hno
  simp only [not_exists] at hno
  have hsp := span_residue_coeffVectors_eq_top z v hv hP
  have hmem : (fun j => if i₀ = j then (1 : IsLocalRing.ResidueField z) else 0) ∈
      Submodule.span (IsLocalRing.ResidueField z)
        (Set.range (fun d i => IsLocalRing.residue z ⟨v d i, hv d i⟩)) := by
    rw [hsp]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hs : ∀ d, ∃ y : z, IsLocalRing.residue z y = c d := fun d => IsLocalRing.residue_surjective (c d)
  choose y hy using hs
  set S := c.support with hS
  set δ : ι → K := fun i => if i₀ = i then 1 else 0 with hδ
  have hr : ∀ i, (δ i - ∑ d ∈ S, (y d : K) * v d i) ∈ nonUnitsIn z := by
    intro i
    have hci : ∑ d ∈ S, c d * IsLocalRing.residue z ⟨v d i, hv d i⟩ = if i₀ = i then 1 else 0 := by
      have := congrFun hc i
      simpa [Finsupp.sum, Finset.sum_apply] using this
    by_cases h : i₀ = i
    · have := mem_nonUnitsIn_of_residue_eq_zero z (1 - ∑ d ∈ S, y d * ⟨v d i, hv d i⟩) (by
        rw [map_sub, map_one, map_sum]; simp only [map_mul, hy]; rw [hci, if_pos h, sub_self])
      simpa [hδ, h] using this
    · have := mem_nonUnitsIn_of_residue_eq_zero z (0 - ∑ d ∈ S, y d * ⟨v d i, hv d i⟩) (by
        rw [map_sub, map_zero, map_sum]; simp only [map_mul, hy]; rw [hci, if_neg h, sub_self])
      simpa [hδ, h] using this
  have h1 : g' i₀ = ∑ i, g' i * φ (δ i) := by
    rw [Finset.sum_eq_single i₀]
    · simp [hδ]
    · intro b _ hb; simp [hδ, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have h2 : g' i₀ = (∑ i, g' i * φ (δ i - ∑ d ∈ S, (y d : K) * v d i)) +
      ∑ d ∈ S, φ (y d) * ∑ i, g' i * φ (v d i) := by
    rw [h1]
    simp only [map_sub, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := S)]
    have : ∀ i, ∀ d ∈ S, g' i * (φ (y d) * φ (v d i)) = φ (y d) * (g' i * φ (v d i)) := fun _ _ _ => by ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (this i)]
    ring
  have hA : (∑ i, g' i * φ (δ i - ∑ d ∈ S, (y d : K) * v d i)) ∈ nonUnitsIn z' :=
    sum_mem_nonUnitsIn z' hz' _ _ fun i _ => mul_mem_nonUnitsIn z' (hg' i) (map_mem_nonUnitsIn_of_dominates φ z z' hD (hr i))
  have hB : (∑ d ∈ S, φ (y d) * ∑ i, g' i * φ (v d i)) ∈ nonUnitsIn z' := by
    refine sum_mem_nonUnitsIn z' hz' _ _ fun d _ => mul_mem_nonUnitsIn z' (map_mem_of_dominates φ z z' hD (y d).2) ⟨?_, hno d⟩
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hg' i) (map_mem_of_dominates φ z z' hD (hv d i))
  have := add_mem_nonUnitsIn z' hz' hA hB
  rw [← h2] at this
  exact this.2 hi₀

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes

end DominatingResidueUnits

section PolynomialOnBox

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

noncomputable def exponentBox (ρ D : ℕ) : Finset (Fin ρ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin ρ => Finset.range (D + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

theorem mem_exponentBox {ρ D : ℕ} (α : Fin ρ →₀ ℕ) : α ∈ exponentBox ρ D ↔ ∀ i, α i ≤ D := by
  simp only [exponentBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    have := hf i
    show f i ≤ D
    omega
  · intro h
    refine ⟨α, fun i => Nat.lt_succ_of_le (h i), ?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply α

section
variable {K : Type u} [Field K] {σ : Type} {ρ : ℕ}

noncomputable def monomialProduct (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) : MvPowerSeries σ K :=
  ∏ i, F i ^ α i * G i ^ (D - α i)

theorem support_subset_exponentBox_of_degreeOf_le {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : ∀ i, q.degreeOf i ≤ D) : q.support ⊆ exponentBox ρ D := by
  intro α hα
  rw [mem_exponentBox]
  intro i
  exact (MvPolynomial.degreeOf_le_iff.mp (hq i)) α hα

theorem homogenizedSum_eq_sum_exponentBox {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ exponentBox ρ D) (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D F G = ∑ α ∈ exponentBox ρ D, C (q.coeff α) * monomialProduct D F G α := by
  unfold homogenizedSum monomialProduct
  apply Finset.sum_subset hq
  intro α _ hα
  rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul]

theorem coeff_homogenizedSum {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ exponentBox ρ D) (F G : Fin ρ → MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff d (homogenizedSum q D F G) = ∑ a : exponentBox ρ D, q.coeff a.1 * coeff d (monomialProduct D F G a.1) := by
  rw [homogenizedSum_eq_sum_exponentBox hq, map_sum]
  rw [← Finset.sum_coe_sort (exponentBox ρ D)]
  simp only [coeff_C_mul]

noncomputable def polynomialOnBox (D : ℕ) (g : exponentBox ρ D → K) : MvPolynomial (Fin ρ) K :=
  ∑ a : exponentBox ρ D, MvPolynomial.monomial a.1 (g a)

theorem coeff_polynomialOnBox {D : ℕ} (g : exponentBox ρ D → K) (β : Fin ρ →₀ ℕ) :
    (polynomialOnBox D g).coeff β = if h : β ∈ exponentBox ρ D then g ⟨β, h⟩ else 0 := by
  classical
  unfold polynomialOnBox
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'; exact hb (Subtype.ext hb')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro rfl; exact h b.2

theorem coeff_polynomialOnBox_of_mem {D : ℕ} (g : exponentBox ρ D → K) (a : exponentBox ρ D) : (polynomialOnBox D g).coeff a.1 = g a := by
  rw [coeff_polynomialOnBox, dif_pos a.2]

theorem support_polynomialOnBox_subset {D : ℕ} (g : exponentBox ρ D → K) : (polynomialOnBox D g).support ⊆ exponentBox ρ D := by
  intro β hβ
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_polynomialOnBox, dif_neg h] at hβ
  exact hβ rfl

theorem degreeOf_polynomialOnBox_le {D : ℕ} (g : exponentBox ρ D → K) (i : Fin ρ) : (polynomialOnBox D g).degreeOf i ≤ D := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro β hβ
  exact (mem_exponentBox β).mp (support_polynomialOnBox_subset g hβ) i
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d; rw [coeff_mul]; exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_one : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_one]; split_ifs
  · exact z.one_mem
  · exact z.zero_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : HasCoeffsIn (z : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one z
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul z ih hF

theorem hasCoeffsIn_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ (fun G => HasCoeffsIn (z : Set K) G) (fun _ _ ha hb => hasCoeffsIn_mul z ha hb) (hasCoeffsIn_one z) hF

theorem hasCoeffsIn_monomialProduct {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (monomialProduct D F G α) :=
  hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)

end

theorem monomialProduct_map {K K' : Type u} [Field K] [Field K'] (φ : K →+* K') {σ : Type} {ρ D : ℕ}
    (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) :
    monomialProduct D (fun i => MvPowerSeries.map φ (F i)) (fun i => MvPowerSeries.map φ (G i)) α = MvPowerSeries.map φ (monomialProduct D F G α) := by
  unfold monomialProduct
  simp only [map_prod, map_mul, map_pow]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes

end PolynomialOnBox
