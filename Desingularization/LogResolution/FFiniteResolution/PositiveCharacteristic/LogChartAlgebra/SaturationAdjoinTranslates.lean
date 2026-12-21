import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PolyhedralConeDuality
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan

section RationalLinearExtension

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

lemma zsmul_mem_of_nonneg {M : Type*} [AddCommGroup M] {S : AddSubmonoid M} {k : ℤ} {x : M} (hk : 0 ≤ k)
    (hx : x ∈ S) : k • x ∈ S := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [natCast_zsmul]
  exact S.nsmul_mem hx n

def ratLinearExtension {r : ℕ} (u : (Fin r → ℤ) →+ ℚ) : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
  ∑ l, u (Pi.single l 1) • LinearMap.proj l

lemma ratLinearExtension_apply {r : ℕ} (u : (Fin r → ℤ) →+ ℚ) (y : Fin r → ℚ) :
    ratLinearExtension u y = ∑ l, u (Pi.single l 1) * y l := by
  simp [ratLinearExtension]

lemma ratLinearExtension_intCast {r : ℕ} (u : (Fin r → ℤ) →+ ℚ) (x : Fin r → ℤ) :
    ratLinearExtension u (fun l => (x l : ℚ)) = u x := by
  rw [ratLinearExtension_apply]
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : Pi.single l (x l) = (x l) • (Pi.single l (1:ℤ) : Fin r → ℤ) := by
    ext m
    by_cases h : m = l
    · subst h; simp
    · simp [h]
  rw [hs, map_zsmul, zsmul_eq_mul, mul_comm]

lemma exists_pos_nat_mul_eq_intCast {r : ℕ} (y : Fin r → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ z : Fin r → ℤ, ∀ l, (z l : ℚ) = d * y l := by
  classical
  refine ⟨∏ l, (y l).den, Finset.prod_pos fun l _ => (y l).den_pos,
    fun l => (∏ k ∈ Finset.univ.erase l, ((y k).den : ℤ)) * (y l).num, fun l => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun k => (y k).den) (Finset.mem_univ l)]
  push_cast
  rw [← Rat.mul_den_eq_num (y l)]
  ring

lemma exists_nonneg_sum_eq_of_farkasLemma (hF : FarkasLemma) {r : ℕ} {ι : Type} [Fintype ι] (φ : ι → ((Fin r → ℤ) →+ ℤ))
    (u : (Fin r → ℤ) →+ ℚ) (hu : ∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x) :
    ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ ∀ x, u x = ∑ i, c i * (φ i x : ℚ) := by
  classical
  let e := Fintype.equivFin ι
  let φq : ι → (Fin r → ℤ) →+ ℚ := fun i => (Int.castAddHom ℚ).comp (φ i)
  have key : ∀ (v : (Fin r → ℤ) →+ ℚ) (y : Fin r → ℚ) (d : ℕ) (z : Fin r → ℤ), 0 < d →
      (∀ l, (z l : ℚ) = d * y l) → ratLinearExtension v y = v z / d := by
    intro v y d z hd hz
    have hyz : (fun l => (z l : ℚ)) = (d : ℚ) • y := by ext l; simp [hz]
    have h := ratLinearExtension_intCast v z
    rw [hyz, map_smul, smul_eq_mul] at h
    rw [eq_div_iff (by positivity), ← h]
    ring
  obtain ⟨c, hc0, hc⟩ := hF r (Fintype.card ι) (fun k => ratLinearExtension (φq (e.symm k))) (ratLinearExtension u) (by
    intro y hy
    obtain ⟨d, hd, z, hz⟩ := exists_pos_nat_mul_eq_intCast y
    have hdq : (0:ℚ) < d := by exact_mod_cast hd
    have hz' : ∀ i, 0 ≤ φ i z := by
      intro i
      have h1 := hy (e i)
      rw [key _ y d z hd hz] at h1
      simp only [Equiv.symm_apply_apply, φq, AddMonoidHom.coe_comp, Function.comp_apply,
        Int.coe_castAddHom] at h1
      rcases div_nonneg_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h3⟩
      · exact_mod_cast h2
      · exact absurd h3 (not_le.mpr hdq)
    rw [key u y d z hd hz]
    exact div_nonneg (hu z hz') hdq.le)
  refine ⟨fun i => c (e i), fun i => hc0 _, fun x => ?_⟩
  have h := congrArg (fun L => L (fun l => (x l : ℚ))) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ratLinearExtension_intCast, smul_eq_mul] at h
  rw [h, ← e.sum_comp (fun k => c k * φq (e.symm k) x)]
  simp [φq]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

end RationalLinearExtension

section SaturationAdjoinTranslates

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ}

abbrev closureAddTranslates (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    AddSubmonoid (Fin r → ℤ) :=
  AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ)

lemma mem_closureAddTranslates_of_mem {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j a : Fin r → ℤ} (ha : a ∈ Q) :
    a ∈ closureAddTranslates Q Γ j := AddSubmonoid.subset_closure (Or.inl ha)

lemma sub_mem_closureAddTranslates {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j g : Fin r → ℤ} (hg : g ∈ Γ) :
    g - j ∈ closureAddTranslates Q Γ j := AddSubmonoid.subset_closure (Or.inr ⟨g, hg, rfl⟩)

lemma mem_saturationAdjoin_of_mem_closureAddTranslates {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j a : Fin r → ℤ}
    (ha : a ∈ closureAddTranslates Q Γ j) : a ∈ saturationAdjoin Q Γ j := ⟨1, one_pos, by simpa using ha⟩

lemma nonneg_of_mem_saturationAdjoin {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}
    (u : (Fin r → ℤ) →+ ℚ) (hQ : ∀ a ∈ Q, 0 ≤ u a) (hΓ : ∀ g ∈ Γ, 0 ≤ u (g - j)) {x : Fin r → ℤ}
    (hx : x ∈ saturationAdjoin Q Γ j) : 0 ≤ u x := by
  obtain ⟨n, hn, hx⟩ := hx
  have key : ∀ y ∈ closureAddTranslates Q Γ j, 0 ≤ u y := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨g, hg, rfl⟩
      · exact hQ y hy
      · exact hΓ g hg
    | zero => simp
    | add y z _ _ h1 h2 => rw [map_add]; exact add_nonneg h1 h2
  have h := key _ hx
  rw [map_nsmul, nsmul_eq_mul] at h
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  exact (mul_nonneg_iff_of_pos_left hn').mp h

lemma nonneg_int_of_mem_saturationAdjoin {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}
    (u : (Fin r → ℤ) →+ ℤ) (hQ : ∀ a ∈ Q, 0 ≤ u a) (hΓ : ∀ g ∈ Γ, 0 ≤ u (g - j)) {x : Fin r → ℤ}
    (hx : x ∈ saturationAdjoin Q Γ j) : 0 ≤ u x := by
  have := nonneg_of_mem_saturationAdjoin ((Int.castAddHom ℚ).comp u) (fun a ha => by simpa using hQ a ha)
    (fun g hg => by simpa using hΓ g hg) hx
  simpa using this

lemma exists_add_nsmul_mem_of_mem_closureAddTranslates {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ} (hΓQ : Γ ⊆ Q)
    {x : Fin r → ℤ} (hx : x ∈ closureAddTranslates Q Γ j) : ∃ m : ℕ, x + m • j ∈ Q := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨g, hg, rfl⟩
    · exact ⟨0, by simpa using hy⟩
    · exact ⟨1, by simpa using hΓQ hg⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨m1, hm1⟩ := h1
    obtain ⟨m2, hm2⟩ := h2
    refine ⟨m1 + m2, ?_⟩
    have e : y + z + (m1 + m2) • j = (y + m1 • j) + (z + m2 • j) := by rw [add_smul]; abel
    rw [e]
    exact add_mem hm1 hm2

lemma exists_nsmul_add_nsmul_mem_of_mem_saturationAdjoin {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ} (hΓQ : Γ ⊆ Q)
    {x : Fin r → ℤ} (hx : x ∈ saturationAdjoin Q Γ j) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, n • x + m • j ∈ Q := by
  obtain ⟨n, hn, hx⟩ := hx
  exact ⟨n, hn, exists_add_nsmul_mem_of_mem_closureAddTranslates hΓQ hx⟩

lemma nsmul_mem_of_isFace {M F : Set (Fin r → ℤ)} (hF : IsFace M F) {a : Fin r → ℤ} (ha : a ∈ F) (n : ℕ) :
    n • a ∈ F := by
  induction n with
  | zero => simpa using hF.2.1
  | succ n ih => rw [succ_nsmul]; exact hF.2.2.1 _ ih _ ha

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

end SaturationAdjoinTranslates
