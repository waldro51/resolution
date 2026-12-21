module

public import Desingularization.LogResolution.StableChartRefinement.FlowExtension

@[expose] public section

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace CenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω)

theorem le_adjoinTuple : L ≤ adjoinTuple L b := le_sup_left

theorem mem_adjoinTuple (i : Fin m) : b i ∈ adjoinTuple L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ L ⊔ adjoin k (Set.range b)) (subset_adjoin k _ ⟨i, rfl⟩)

def adjoinedGenerator (i : Fin m) : adjoinTuple L b := ⟨b i, mem_adjoinTuple b i⟩

noncomputable def inclusionAdjoin : L →+* adjoinTuple L b := (IntermediateField.inclusion (le_adjoinTuple (L := L) b)).toRingHom

@[simp] theorem coe_inclusionAdjoin (f : L) : ((inclusionAdjoin b f : adjoinTuple L b) : Ω) = f := rfl
@[simp] theorem coe_adjoinedGenerator (i : Fin m) : ((adjoinedGenerator (L := L) b i : adjoinTuple L b) : Ω) = b i := rfl

noncomputable def evalAtGenerators : MvPolynomial (Fin m) L →+* adjoinTuple L b := MvPolynomial.eval₂Hom (inclusionAdjoin b) (adjoinedGenerator b)

variable {b} {r : Fin m → ℝ≥0}

theorem exists_eq_evalAtGenerators_div (x : adjoinTuple L b) : ∃ p q : MvPolynomial (Fin m) L, evalAtGenerators b q ≠ 0 ∧ x = evalAtGenerators b p / evalAtGenerators b q := by
  let F : IntermediateField k Ω :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin m) L, (evalAtGenerators b q : Ω) ≠ 0 ∧ x = (evalAtGenerators b p : Ω) / evalAtGenerators b q}
      mul_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', by simp [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', by
          simp only [map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
          rw [div_add_div _ _ hq hq']⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k L c), 1, by simp, by
          simp [evalAtGenerators]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : (evalAtGenerators b p : Ω) = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hL : L ≤ F := fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [evalAtGenerators]⟩
  have hb : Set.range b ⊆ (F : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [evalAtGenerators]⟩
  have hE : adjoinTuple L b ≤ F := sup_le hL (adjoin_le_iff.2 hb)
  obtain ⟨p, q, hq, hx⟩ := hE x.2
  refine ⟨p, q, fun h => hq (by rw [h]; rfl), Subtype.ext ?_⟩
  rw [hx]; rfl

section
variable (b) (τ : L →ₐ[k] PowerSeries L)

noncomputable abbrev mvPolynomialAlgebra : Algebra (MvPolynomial (Fin m) L) (adjoinTuple L b) := (evalAtGenerators b).toAlgebra

variable {b}

theorem ringHom_ext_adjoinTuple {P : Type*} [CommRing P] {j j' : adjoinTuple L b →+* P}
    (hf : ∀ f : L, j (inclusionAdjoin b f) = j' (inclusionAdjoin b f)) (hb : ∀ i, j (adjoinedGenerator b i) = j' (adjoinedGenerator b i)) : j = j' := by
  have hev : ∀ p, j (evalAtGenerators b p) = j' (evalAtGenerators b p) := by
    have : j.comp (evalAtGenerators b) = j'.comp (evalAtGenerators b) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simpa [evalAtGenerators] using hf a
      · intro i; simpa [evalAtGenerators] using hb i
    exact fun p => RingHom.congr_fun this p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAtGenerators_div x
  have hu' : IsUnit (j' (evalAtGenerators b q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalAtGenerators b q) * j (evalAtGenerators b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalAtGenerators b q) * j' (evalAtGenerators b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact (hu'.mul_left_cancel (h1.trans h2.symm))

end

end CenterSubalgebra
end Desingularization.LogResolution.PushedBall
