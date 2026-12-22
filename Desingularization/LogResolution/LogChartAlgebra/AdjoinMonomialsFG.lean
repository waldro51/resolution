module

public import Desingularization.LogResolution.LogChartAlgebra.LogCharts

@[expose] public section

section MonomialModelRing

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u

section
variable {r : ℕ}

theorem exists_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ b ∈ Q, a + b ∈ Q := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, Q.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨c, hc, hyc⟩ := hy
    exact ⟨b + c, Q.add_mem hb hc, by
      have := Q.add_mem hxb hyc
      convert this using 1; abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    exact ⟨x + b, hxb, by simpa using hb⟩

theorem closure_eq_top_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h : Q ≤ Q') : AddSubgroup.closure (Q' : Set (Fin r → ℤ)) = ⊤ :=
  top_le_iff.1 (hQ ▸ AddSubgroup.closure_mono h)

theorem exists_nsmul_sub_mem_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h : Q ≤ Q') {a₀ : Fin r → ℤ} (ha : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) :
    ∀ a ∈ Q', ∃ n : ℕ, n • a₀ - a ∈ Q' := by
  intro a _
  obtain ⟨b, hb, hab⟩ := exists_add_mem_of_closure_eq_top hQ a
  obtain ⟨n, hn⟩ := ha _ hab
  refine ⟨n, ?_⟩
  have := Q'.add_mem (h hn) (h hb)
  convert this using 1; abel
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

abbrev ModelExponents (r c d : ℕ) := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

abbrev ModelRing (k : Type u) [Field k] (r c d : ℕ) := AddMonoidAlgebra k (ModelExponents r c d)

def supportedSubalgebra (Q' : AddSubmonoid (Fin r → ℤ)) : Subalgebra k (ModelRing k r c d) where
  carrier := {x | ∀ t ∈ x.coeff.support, t.1 ∈ Q'}
  mul_mem' := by
    intro a b ha hb t ht
    classical
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b ht)
    exact Q'.add_mem (ha s hs) (hb s' hs')
  add_mem' := by
    intro a b ha hb t ht
    classical
    rw [AddMonoidAlgebra.coeff_add] at ht
    rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
    · exact ha t h
    · exact hb t h
  algebraMap_mem' := by
    intro a t ht
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul] at ht
    have := AddMonoidAlgebra.support_coeff_one_subset (Finsupp.support_smul ht)
    rw [Finset.mem_zero] at this
    subst this; exact Q'.zero_mem
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

end
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end MonomialModelRing

section SaturatedMonomialSubalgebra

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end SaturatedMonomialSubalgebra

section AdjoinMonomials

open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

def adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})

theorem le_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) : A ≤ adjoinMonomials A e Q' :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem laurentMonomial_mem_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) {Q' : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ}
    (ha : a ∈ Q') : laurentMonomial e a ∈ adjoinMonomials A e Q' :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

theorem monomialSubalgebra_le_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) {Q Q' : AddSubmonoid (Fin r → ℤ)}
    (y : Fin c → K) (W : Fin d → K) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A) :
    monomialSubalgebra (k := k) e Q' y W ≤ adjoinMonomials A e Q' := by
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact laurentMonomial_mem_adjoinMonomials A e ha
  · exact le_adjoinMonomials A e Q' (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  · exact le_adjoinMonomials A e Q' (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end AdjoinMonomials

section IntegralOverEtale

open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K)
    (RingHom.ext fun _ => rfl) hx

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end IntegralOverEtale

section AdjoinMonomialsFG

open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
universe u

namespace SaturatedMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem adjoinMonomials_fg (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (hA : A.FG) (hQ' : Q'.FG) :
    (adjoinMonomials A e Q').FG := by
  classical
  obtain ⟨TA, hTA⟩ := hA
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hQ'
  refine ⟨TA ∪ G.image (laurentMonomial e), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_adjoinMonomials A e Q' (hTA ▸ Algebra.subset_adjoin h)
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      exact laurentMonomial_mem_adjoinMonomials A e (hG ▸ AddSubmonoid.subset_closure hg)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · have hle : A ≤ Algebra.adjoin k (↑(TA ∪ G.image (laurentMonomial e)) : Set K) := by
        rw [← hTA]; exact Algebra.adjoin_mono (by intro z hz; simp [hz])
      exact hle hx
    · rw [← hG] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem g hg => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      | zero => rw [laurentMonomial_zero]; exact Subalgebra.one_mem _
      | add a b _ _ ha hb => rw [laurentMonomial_add]; exact Subalgebra.mul_mem _ ha hb

end SaturatedMonomials
end Desingularization.LogResolution.BirationalAlgebra.LogCharts

end AdjoinMonomialsFG
