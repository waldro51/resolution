module

public import Desingularization.LogResolution.PurelyInseparableApproximation.PrimeTateSpan
public import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation

@[expose] public section

section PthPowersLinearIndependence

universe u
namespace Desingularization.LogResolution.DeckTransformations.PthPowers

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]

def pthPowers (p : ℕ) [Fact p.Prime] [CharP E p] (L : Subfield E) : Subfield E :=
  L.map (@frobenius E _ p (ExpChar.prime Fact.out))

lemma mem_pthPowers {L : Subfield E} {x : E} : x ∈ pthPowers p L ↔ ∃ l ∈ L, l ^ p = x := by
  simp [pthPowers, Subfield.mem_map, frobenius_def]

lemma pow_mem_pthPowers {L : Subfield E} {l : E} (hl : l ∈ L) : l ^ p ∈ pthPowers p L := mem_pthPowers.2 ⟨l, hl, rfl⟩

lemma mul_pow_mem_span_pthPowers {L : Subfield E} {ι : Type*} [Fintype ι] (e : ι → E) (t : E) {g : E}
    (hg : g ∈ Submodule.span L (Set.range e)) :
    t * g ^ p ∈ Submodule.span (pthPowers p L) (Set.range fun k => t * e k ^ p) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hg
  have key : t * (∑ i, c i • e i) ^ p =
      ∑ i, (⟨(c i : E) ^ p, pow_mem_pthPowers (c i).2⟩ : pthPowers p L) • (t * e i ^ p) := by
    simp only [Subfield.smul_def, smul_eq_mul]
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]; ring
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma linearIndependent_pthPowers_mul_mul {L : Subfield E} {α ι : Type*} [Fintype α] [Fintype ι] (M : α → E) (hM : ∀ a, M a ∈ L)
    (hMi : ∀ ρ : α → E, (∀ a, ρ a ∈ L) → ∑ a, M a * ρ a ^ p = 0 → ∀ a, ρ a = 0)
    (e : ι → E) (he : LinearIndependent L e) (t : E) (ht : t ≠ 0) :
    LinearIndependent (pthPowers p L) fun x : α × ι => t * (M x.1 * e x.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  choose lam hlam hlamE using fun y => (mem_pthPowers (p := p)).1 (g y).2
  simp only [Subfield.smul_def, ← hlamE, smul_eq_mul] at hg
  have hsum : t * ∑ k, (∑ a, M a * lam (a, k) ^ p) * e k =
      ∑ y : α × ι, lam y ^ p * (t * (M y.1 * e y.2)) := by
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hg] at hsum
  have h1 : ∑ k, (∑ a, M a * lam (a, k) ^ p) * e k = 0 :=
    (mul_eq_zero.1 hsum).resolve_left ht
  have hmem : ∀ k, ∑ a, M a * lam (a, k) ^ p ∈ L := fun k =>
    L.sum_mem fun a _ => L.mul_mem (hM a) (L.pow_mem (hlam _) p)
  have h2 := (Fintype.linearIndependent_iff.1 he) (fun k => ⟨_, hmem k⟩)
    (by simpa [Subfield.smul_def] using h1) x.2
  have h3 : ∑ a, M a * lam (a, x.2) ^ p = 0 := by simpa using congrArg Subtype.val h2
  have h4 := hMi (fun a => lam (a, x.2)) (fun a => hlam _) h3 x.1
  apply Subtype.ext
  simp only [ZeroMemClass.coe_zero]
  rw [← hlamE x]
  simp [h4, hp.out.ne_zero]

lemma false_of_linearIndependent_prod_subset_span {K : Subfield E} {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] (α0 : α)
    [Nonempty ι] (v : α × ι → E) (hv : LinearIndependent K v) (N : {β // β ≠ α0} × ι → E)
    (hs : ∀ x, v x ∈ Submodule.span K (Set.range N)) : False := by
  classical
  have h1 := linearIndependent_le_span' v hv (Set.range N) (by rintro _ ⟨x, rfl⟩; exact hs x)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h1
  have h2 : Fintype.card (Set.range N) ≤ Fintype.card ({β // β ≠ α0} × ι) := by
    convert Fintype.card_range_le N
  have h3 : Fintype.card {β // β ≠ α0} < Fintype.card α :=
    Fintype.card_subtype_lt (p := fun β => β ≠ α0) (x := α0) (by simp)
  have h4 : Fintype.card ({β // β ≠ α0} × ι) < Fintype.card (α × ι) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_lt_mul_of_pos_right h3 Fintype.card_pos
  omega

end

end Desingularization.LogResolution.DeckTransformations.PthPowers

end PthPowersLinearIndependence

universe u
namespace Desingularization.LogResolution.DeckTransformations.PthPowers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.TateSubring

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) (ρ : (Fin j → Fin p) × (Fin m → Fin p) → E)
    (hρ : ∀ α, ρ α ∈ Subfield.closure (tateSubring (K' := K') hG.1 : Set E))
    (h0 : ∑ α, basisVarMonomial u w α * ρ α ^ p = 0) (α : (Fin j → Fin p) × (Fin m → Fin p)) : ρ α = 0 := by
  have := norm_le_of_mem_closure_tateSubring_of_norm_sum_le hO hG hρ le_rfl (by rw [h0, norm_zero, zero_pow hp.out.ne_zero]) α
  exact norm_le_zero_iff.1 this

lemma memTateAlgebra_basisVarMonomial (hw : ∀ k, ‖w k‖ ≤ 1) (α : (Fin j → Fin p) × (Fin m → Fin p)) : Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w (basisVarMonomial u w α) := by
  unfold basisVarMonomial basisMonomial
  exact memTateAlgebra_mul hw (memTateAlgebra_prod hw _ _ fun i _ => memTateAlgebra_pow hw (memTateAlgebra_of_mem (u i).2) _)
    (memTateAlgebra_prod hw _ _ fun k _ => memTateAlgebra_pow hw ⟨1, memTateAlgebra_variable k⟩ _)

end

end Desingularization.LogResolution.DeckTransformations.PthPowers

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.TateSubring Desingularization.LogResolution.DeckTransformations.PthPowers

theorem pBasisMonomialsIndependent {p : ℕ} [hp : Fact p.Prime] : PBasisMonomialsIndependent.{u} p := by
  intro E _ _ _ _ K' A j m s u w y b hK hO hG hTA hbA hyA hspan hgen c hcA hrel
  classical
  by_contra hc0
  obtain ⟨I0, hI0⟩ := Function.ne_iff.1 hc0
  obtain ⟨J0, hJ0⟩ := Function.ne_iff.1 hI0
  set α0 : (Fin j → Fin p) × (Fin m → Fin p) := (I0, J0)
  let My : (Fin j → Fin p) × (Fin m → Fin p) → E := fun γ => evalMonomial (fun i => (u i : E)) γ.1 * evalMonomial y γ.2
  let cc : (Fin j → Fin p) × (Fin m → Fin p) → E := fun γ => c γ.1 γ.2
  have hrel' : ∑ γ, My γ * cc γ ^ p = 0 := by rw [Fintype.sum_prod_type]; exact hrel
  have ha : cc α0 ≠ 0 := hJ0
  have haA : cc α0 ∈ A := hcA I0 J0
  have hw := hG.1
  set L0 := Subfield.closure (tateSubring (K' := K') hw : Set E) with hL0
  have hTA' : ∀ z, Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w z → z ∈ A := fun z ⟨ρ, h⟩ => hTA z ρ h
  obtain ⟨S, hSsub, hSspan, hSind⟩ := exists_linearIndependent L0 (Set.range b)
  haveI : Fintype S := ((Set.finite_range b).subset hSsub).fintype
  have hAspan : ∀ z ∈ A, z ∈ Submodule.span L0 (Set.range (Subtype.val : S → E)) := by
    intro z hz
    rw [Subtype.range_coe, hSspan]
    obtain ⟨d, hd, rfl⟩ := hspan z hz
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem (Submodule.span L0 (Set.range b)) (⟨d i, mem_closure_tateSubring_of_memTateAlgebra hw (hd i)⟩ : L0)
      (Submodule.subset_span ⟨i, rfl⟩)
    simpa [Subfield.smul_def] using this
  haveI hne : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := hAspan 1 A.one_mem
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hv := linearIndependent_pthPowers_mul_mul (p := p) (L := L0) (basisVarMonomial u w) (fun α => mem_closure_tateSubring_of_memTateAlgebra hw (memTateAlgebra_basisVarMonomial hw α)) (Desingularization.LogResolution.DeckTransformations.PthPowers.eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero hO hG)
    (Subtype.val : S → E) hSind (cc α0 ^ p) (pow_ne_zero _ ha)
  let N : {β // β ≠ α0} × S → E := fun x => My x.1 * (x.2 : E) ^ p
  refine false_of_linearIndependent_prod_subset_span α0 _ hv N ?_
  rintro ⟨β, k⟩
  have hkA : (k : E) ∈ A := by
    obtain ⟨i, hi⟩ := hSsub k.2
    rw [← hi]; exact hbA i
  obtain ⟨d, hdA, hz⟩ := hgen (basisVarMonomial u w β * k) (A.mul_mem (hTA' _ (memTateAlgebra_basisVarMonomial hw β)) hkA)
  let dd : (Fin j → Fin p) × (Fin m → Fin p) → E := fun γ => d γ.1 γ.2
  have hz' : basisVarMonomial u w β * k = ∑ γ, My γ * dd γ ^ p := by rw [hz, Fintype.sum_prod_type]
  have e1 : ∀ γ, My γ * (cc α0 * dd γ - cc γ * dd α0) ^ p =
      cc α0 ^ p * (My γ * dd γ ^ p) - dd α0 ^ p * (My γ * cc γ ^ p) := by
    intro γ; rw [sub_pow_char, mul_pow, mul_pow]; ring
  have key : cc α0 ^ p * (basisVarMonomial u w β * k) =
      ∑ γ ∈ Finset.univ.erase α0, My γ * (cc α0 * dd γ - cc γ * dd α0) ^ p := by
    rw [Finset.sum_erase _ (by rw [mul_comm (cc α0) (dd α0), sub_self, zero_pow hp.out.ne_zero, mul_zero])]
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrel', mul_zero, sub_zero, hz']
  show cc α0 ^ p * (basisVarMonomial u w β * k) ∈ _
  rw [key]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : γ ≠ α0 := Finset.ne_of_mem_erase hγ
  have hg := hAspan _ (A.sub_mem (A.mul_mem haA (hdA γ.1 γ.2)) (A.mul_mem (hcA γ.1 γ.2) (hdA I0 J0)))
  have := mul_pow_mem_span_pthPowers (p := p) (Subtype.val : S → E) (My γ) hg
  exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨(⟨γ, hγ'⟩, k'), rfl⟩) this

end Desingularization.LogResolution.DeckTransformations
