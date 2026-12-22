module

public import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
public import Desingularization.HahnEmbedding.LinearDisjointClosure
public import Mathlib.RingTheory.LinearDisjoint

@[expose] public section

section LinearIndepWithCoeffsIn

open Algebra Set TensorProduct Cardinal

namespace Desingularization.AbsorbingWords.AlgebraicClosureMatroid

universe v

theorem exists_algEquiv_eRk_image_union_eq_add {K κ : Type v} [Field K] [Field κ] [Algebra K κ] [IsAlgClosed κ]
    (hinf : ¬ (algebraicMatroid K κ).IsRkFinite univ) {B C : Set κ}
    (fB : (algebraicMatroid K κ).IsRkFinite B) (fC : (algebraicMatroid K κ).IsRkFinite C) :
    ∃ σ : κ ≃ₐ[K] κ,
      (algebraicMatroid K κ).eRk (σ '' C ∪ B) = (algebraicMatroid K κ).eRk (σ '' C) + (algebraicMatroid K κ).eRk B := by
  obtain ⟨c, hc⟩ := (algebraicMatroid K κ).exists_isBasis C
  obtain ⟨b, hb⟩ := (algebraicMatroid K κ).exists_isBasis B
  obtain ⟨β, hβ, hbβ⟩ := hb.indep.subset_isBasis_of_subset (subset_univ b)
  have hβi : β.Infinite := fun h => hinf (hβ.isBasis'.isRkFinite_of_finite h)
  have hd : (β \ b).Infinite := hβi.sdiff (fB.finite_of_isBasis hb)
  have cf : Finite c := (fC.finite_of_isBasis hc).to_subtype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat c
  let y' : c → β := fun x => ⟨hd.natEmbedding _ (n x), (hd.natEmbedding _ (n x)).2.1⟩
  have hy' : Function.Injective y' := fun a b h =>
    hn ((hd.natEmbedding _).injective (Subtype.ext (congrArg (fun z : β => (z : κ)) h)))
  let y : c → κ := fun x => y' x
  have hy : AlgebraicIndependent K y :=
    (AlgebraicIndependent.matroid_indep_iff.mp hβ.indep).comp y' hy'
  have hx : AlgebraicIndependent K ((↑) : c → κ) :=
    AlgebraicIndependent.matroid_indep_iff.mp hc.indep
  have ht : trdeg K (MvPolynomial c K) < ℵ₀ := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq ht (MvPolynomial.aeval ((↑) : c → κ)) (MvPolynomial.aeval y) hx hy
  have hσ' : ∀ x : c, σ x = y x := fun x => by simpa using hσ (MvPolynomial.X x)
  have hsub : σ '' c ⊆ β \ b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ' ⟨x, hx⟩]
    exact (hd.natEmbedding _ (n ⟨x, hx⟩)).2
  have hB := isBasis_image_of_injective σ.toAlgHom σ.injective hc
  refine ⟨σ, eRk_union_eq_add_of_closure_eq _ hB.closure_eq_closure.symm hb.closure_eq_closure.symm ?_⟩
  have hi : (algebraicMatroid K κ).Indep (σ '' c ∪ b) :=
    hβ.indep.subset (union_subset (hsub.trans sdiff_subset) hbβ)
  have hdis : Disjoint (σ '' c) b := disjoint_sdiff_left.mono_left hsub
  have := hB.indep.eRk_eq_encard
  exact hi.eRk_eq_encard.trans ((encard_union_eq hdis).trans
    (congrArg₂ (· + ·) this.symm hb.indep.eRk_eq_encard.symm))

section
variable {κ ι : Type*} [Field κ]

def LinearIndepWithCoeffsIn (S : Set κ) (m : ι → κ) (J : Set ι) : Prop :=
  ∀ c : ι →₀ κ, (∀ i, c i ≠ 0 → i ∈ J) → (∀ i, c i ∈ S) →
    Finsupp.linearCombination κ m c = 0 → c = 0

theorem linearCombination_mapRange_algebraMap {F : Type*} [CommRing F] [Algebra F κ] (m : ι → κ) (l : ι →₀ F) :
    Finsupp.linearCombination κ m (l.mapRange (algebraMap F κ) (map_zero _)) =
      Finsupp.linearCombination F m l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Algebra.smul_def]

theorem linearIndepOn_iff_linearIndepWithCoeffsIn {F : Type*} [CommRing F] [Algebra F κ] (hF : Function.Injective (algebraMap F κ))
    (m : ι → κ) (J : Set ι) : LinearIndepOn F m J ↔ LinearIndepWithCoeffsIn (range (algebraMap F κ)) m J := by
  rw [linearIndepOn_iff]
  constructor
  · intro h c hJ hS hc
    choose g hg using hS
    let l : ι →₀ F := Finsupp.onFinset c.support g (fun i hi => by
      rw [Finsupp.mem_support_iff, ← hg]; exact fun h => hi (hF (by simpa using h)))
    have hl : c = l.mapRange (algebraMap F κ) (map_zero _) := by ext i; simp [l, hg]
    have : l = 0 := by
      refine h l (fun i hi => hJ i ?_) (by rw [← linearCombination_mapRange_algebraMap, ← hl, hc])
      have : g i ≠ 0 := by simpa [l] using hi
      rw [← hg]; exact fun h => this (hF (by simpa using h))
    rw [hl, this]; simp
  · intro h l hl h0
    have := h (l.mapRange (algebraMap F κ) (map_zero _)) (fun i hi => hl (by
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h; simp [h] at hi)) (fun i => ⟨l i, by simp⟩) (by rw [linearCombination_mapRange_algebraMap, h0])
    ext i
    exact hF (by simpa using DFunLike.congr_fun this i)

theorem LinearIndepWithCoeffsIn.mono {S T : Set κ} {m : ι → κ} {J J' : Set ι} (h : LinearIndepWithCoeffsIn T m J') (hS : S ⊆ T)
    (hJ : J ⊆ J') : LinearIndepWithCoeffsIn S m J :=
  fun c h1 h2 h3 => h c (fun i hi => hJ (h1 i hi)) (fun i => hS (h2 i)) h3

theorem exists_linearCombination_eq_zero_coeff_eq_one {A : Subfield κ} {m : ι → κ} {J : Set ι} {i : ι} (hJ : LinearIndepWithCoeffsIn A m J)
    (h : ¬ LinearIndepWithCoeffsIn A m (insert i J)) : ∃ c : ι →₀ κ, (∀ j, c j ≠ 0 → j ∈ insert i J) ∧
      (∀ j, c j ∈ A) ∧ Finsupp.linearCombination κ m c = 0 ∧ c i = 1 := by
  simp only [LinearIndepWithCoeffsIn, not_forall] at h
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hi : c i ≠ 0 := fun h0 => h4 (hJ c (fun j hj => (h1 j hj).resolve_left
    (fun e => hj (e ▸ h0))) h2 h3)
  refine ⟨(c i)⁻¹ • c, fun j hj => h1 j (fun h => hj (by simp [h])), fun j => ?_, ?_, ?_⟩
  · exact A.mul_mem (A.inv_mem (h2 i)) (h2 j)
  · rw [map_smul, h3, smul_zero]
  · simp [hi]

theorem linearIndepWithCoeffsIn_of_inter {A B D : Subfield κ} (hA : A ≤ D) (hB : B ≤ D) (m : ι → κ)
    (dA : ∀ J, LinearIndepWithCoeffsIn A m J → LinearIndepWithCoeffsIn D m J) (dB : ∀ J, LinearIndepWithCoeffsIn B m J → LinearIndepWithCoeffsIn D m J)
    (h : LinearIndepWithCoeffsIn ((A : Set κ) ∩ B) m univ) : LinearIndepWithCoeffsIn D m univ := by
  have br : ∀ J, LinearIndepOn D m J ↔ LinearIndepWithCoeffsIn D m J := fun J => by
    rw [linearIndepOn_iff_linearIndepWithCoeffsIn Subtype.val_injective]
    have : range (algebraMap D κ) = D := Subtype.range_coe
    rw [this]
  obtain ⟨J, hJ, hmax⟩ := exists_maximal_linearIndepOn' D m
  rw [br] at hJ
  refine hJ.mono subset_rfl fun i _ => ?_
  by_contra hi
  have hn : ¬ LinearIndepWithCoeffsIn D m (insert i J) := fun h' =>
    hi (hmax _ (subset_insert _ _) ((br _).mpr h') ▸ mem_insert i J)
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_linearCombination_eq_zero_coeff_eq_one (hJ.mono hA subset_rfl) (fun h' => hn (dA _ h'))
  obtain ⟨d, d1, d2, d3, d4⟩ := exists_linearCombination_eq_zero_coeff_eq_one (hJ.mono hB subset_rfl) (fun h' => hn (dB _ h'))
  have hcd : c - d = 0 := by
    refine hJ _ (fun j hj => ?_) (fun j => D.sub_mem (hA (c2 j)) (hB (d2 j)))
      (by rw [map_sub, c3, d3, sub_zero])
    have hji : j ≠ i := by rintro rfl; simp [c4, d4] at hj
    by_cases h0 : c j = 0
    · exact (d1 j (fun h => hj (by simp [h, h0]))).resolve_left hji
    · exact (c1 j h0).resolve_left hji
  have e : c = d := sub_eq_zero.mp hcd
  have := h c (fun _ _ => mem_univ _) (fun j => ⟨c2 j, e ▸ d2 j⟩) c3
  simp [this] at c4

theorem linearIndepWithCoeffsIn_of_eRk_union_eq_add {K : Type*} [Field K] [Algebra K κ] [IsAlgClosed K] {C D : Set κ}
    (fC : (algebraicMatroid K κ).IsRkFinite C) (hDRkFinite : (algebraicMatroid K κ).IsRkFinite D)
    (h : (algebraicMatroid K κ).eRk (D ∪ C) = (algebraicMatroid K κ).eRk D + (algebraicMatroid K κ).eRk C) (m : ι → κ)
    (hm : ∀ i, m i ∈ adjoin K C) (J : Set ι) (hJ : LinearIndepWithCoeffsIn (range (algebraMap K κ)) m J) :
    LinearIndepWithCoeffsIn D m J := by
  have hf : (algebraicMatroid K κ).closure (range (adjoin K D).val) = (algebraicMatroid K κ).closure D := by
    rw [← closure_adjoin D]; simp
  have hg : (algebraicMatroid K κ).closure (range (adjoin K C).val) = (algebraicMatroid K κ).closure C := by
    rw [← closure_adjoin C]; simp
  have i1 := productMap_injective _ _ Subtype.val_injective Subtype.val_injective
    (isRkFinite_of_closure_eq _ hf hDRkFinite) (isRkFinite_of_closure_eq _ hg fC) (eRk_union_eq_add_of_closure_eq _ hf hg h)
  have ld : (adjoin K D).LinearDisjoint (adjoin K C) :=
    Subalgebra.linearDisjoint_iff_injective.mpr i1
  rw [← linearIndepOn_iff_linearIndepWithCoeffsIn (algebraMap K κ).injective] at hJ
  have h1 : LinearIndependent K (fun j : J => (⟨m j, hm j⟩ : adjoin K C)) :=
    LinearIndependent.of_comp (adjoin K C).val.toLinearMap hJ
  have h2 : LinearIndepOn (adjoin K D) m J := ld.linearIndependent_right_of_flat h1
  rw [linearIndepOn_iff_linearIndepWithCoeffsIn Subtype.val_injective] at h2
  exact h2.mono (fun x hx => ⟨⟨x, subset_adjoin hx⟩, rfl⟩) subset_rfl

theorem algebraicIndependent_iff_linearIndepWithCoeffsIn {K : Type*} [Field K] [Algebra K κ] (x : ι → κ) :
    AlgebraicIndependent K x ↔ LinearIndepWithCoeffsIn (range (algebraMap K κ))
      (fun s : ι →₀ ℕ => s.prod fun i n => x i ^ n) univ := by
  rw [← linearIndepOn_iff_linearIndepWithCoeffsIn (algebraMap K κ).injective, linearIndepOn_univ_iff]
  have e : (fun s : ι →₀ ℕ => s.prod fun i n => x i ^ n) =
      (MvPolynomial.aeval (R := K) x).toLinearMap ∘ MvPolynomial.basisMonomials ι K := by
    ext s; simp [MvPolynomial.aeval_monomial]
  rw [e]
  refine ⟨fun h => (MvPolynomial.basisMonomials ι K).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  exact (MvPolynomial.aeval (R := K) x).toLinearMap.injective_of_linearIndependent
    (MvPolynomial.basisMonomials ι K).span_eq h

end

end Desingularization.AbsorbingWords.AlgebraicClosureMatroid

end LinearIndepWithCoeffsIn

open Algebra Set Pointwise

namespace Desingularization.AbsorbingWords.AlgebraicClosureMatroid

universe u v
variable {κ₀ : Type u} {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]

noncomputable def closureField (κ₀ : Type u) {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]
    (A : Set κ) : IntermediateField κ₀ κ :=
  (closureSubalgebra κ₀ A).toIntermediateField fun x hx => by
    rw [← SetLike.mem_coe, coe_closureSubalgebra, mem_closure_iff_isAlgebraic_adjoin] at hx ⊢
    exact hx.inv

theorem coe_closureField (A : Set κ) : (closureField κ₀ A : Set κ) = (algebraicMatroid κ₀ κ).closure A := coe_closureSubalgebra A

theorem range_algebraMap_closureField (A : Set κ) : range (algebraMap (closureField κ₀ A) κ) = (algebraicMatroid κ₀ κ).closure A :=
  Subtype.range_coe.trans (coe_closureField A)

theorem closure_closureField (A s : Set κ) :
    (algebraicMatroid (closureField κ₀ A) κ).closure s = (algebraicMatroid κ₀ κ).closure (A ∪ s) := by
  rw [closure_eq_closure_union_range_algebraMap (K := κ₀), range_algebraMap_closureField, Matroid.closure_union_closure_left_eq]

theorem eRk_union_eq_add_eRk_closureField (A s : Set κ) :
    (algebraicMatroid κ₀ κ).eRk (A ∪ s) = (algebraicMatroid κ₀ κ).eRk A + (algebraicMatroid (closureField κ₀ A) κ).eRk s :=
  eRk_union_eq_eRk_add_of_closure_eq _ _ rfl rfl A (closure_closureField A) s

instance instIsAlgClosedClosureField [IsAlgClosed κ] (A : Set κ) : IsAlgClosed (closureField κ₀ A) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero κ p
    (Polynomial.degree_pos_of_irreducible hp).ne'
  have h1 : IsAlgebraic (closureField κ₀ A) x := ⟨p, hp.ne_zero, hx⟩
  have h2 : x ∈ (algebraicMatroid (closureField κ₀ A) κ).closure ∅ :=
    mem_closure_iff_isAlgebraic_adjoin.mpr (h1.extendScalars (algebraMap (closureField κ₀ A) _).injective)
  rw [closure_closureField, union_empty, ← coe_closureField] at h2
  refine ⟨⟨x, h2⟩, (algebraMap (closureField κ₀ A) κ).injective ?_⟩
  rw [map_zero, ← hx, ← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply]
  rfl

theorem isRkFinite_closureField_iff {A s : Set κ} (hA : (algebraicMatroid κ₀ κ).IsRkFinite A) :
    (algebraicMatroid (closureField κ₀ A) κ).IsRkFinite s ↔ (algebraicMatroid κ₀ κ).IsRkFinite (A ∪ s) := by
  rw [← Matroid.eRk_ne_top_iff] at hA ⊢
  rw [← Matroid.eRk_ne_top_iff, eRk_union_eq_add_eRk_closureField]
  simp [hA]

theorem indepOver_iff_eRk_closureField {A B C : Set κ} (hA : (algebraicMatroid κ₀ κ).IsRkFinite A) :
    IndepOver (algebraicMatroid κ₀ κ) C A B ↔ (algebraicMatroid (closureField κ₀ A) κ).eRk (C ∪ B) =
      (algebraicMatroid (closureField κ₀ A) κ).eRk C + (algebraicMatroid (closureField κ₀ A) κ).eRk B := by
  rw [← Matroid.eRk_ne_top_iff] at hA
  rw [IndepOver, union_comm C A, union_assoc, eRk_union_eq_add_eRk_closureField A, eRk_union_eq_add_eRk_closureField A, eRk_union_eq_add_eRk_closureField A]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hA
  rw [← ha]
  generalize (algebraicMatroid (closureField κ₀ A) κ).eRk (C ∪ B) = x
  generalize (algebraicMatroid (closureField κ₀ A) κ).eRk C = y
  generalize (algebraicMatroid (closureField κ₀ A) κ).eRk B = z
  have e1 : (a : ℕ∞) + x + a = (a + a : ℕ) + x := by push_cast; ring
  have e2 : (a : ℕ∞) + y + (a + z) = (a + a : ℕ) + (y + z) := by push_cast; ring
  rw [e1, e2]
  exact (ENat.add_right_injective_of_ne_top (ENat.coe_ne_top _)).eq_iff

theorem indepOver_inter_of_isFiniteRankFlat [IsAlgClosed κ] (A B D C : Set κ) (hA : IsFiniteRankFlat (algebraicMatroid κ₀ κ) A) (hB : IsFiniteRankFlat (algebraicMatroid κ₀ κ) B)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hDRkFinite : (algebraicMatroid κ₀ κ).IsRkFinite D) (fC : (algebraicMatroid κ₀ κ).IsRkFinite C)
    (iA : IndepOver (algebraicMatroid κ₀ κ) C A D) (iB : IndepOver (algebraicMatroid κ₀ κ) C B D) : IndepOver (algebraicMatroid κ₀ κ) C (A ∩ B) D := by
  have fE : (algebraicMatroid κ₀ κ).IsRkFinite (A ∩ B) := hA.2.subset inter_subset_left
  have hE : (algebraicMatroid κ₀ κ).closure (A ∩ B) = A ∩ B := subset_antisymm
    (subset_inter (((algebraicMatroid κ₀ κ).closure_subset_closure inter_subset_left).trans hA.1.closure.le)
      (((algebraicMatroid κ₀ κ).closure_subset_closure inter_subset_right).trans hB.1.closure.le))
    ((algebraicMatroid κ₀ κ).subset_closure _)
  obtain ⟨w, hw⟩ := (algebraicMatroid (closureField κ₀ (A ∩ B)) κ).exists_isBasis C
  have dom : ∀ A : Set κ, IsFiniteRankFlat (algebraicMatroid κ₀ κ) A → A ⊆ D → IndepOver (algebraicMatroid κ₀ κ) C A D → ∀ J,
      LinearIndepWithCoeffsIn (closureField κ₀ A) (fun s : w →₀ ℕ => s.prod fun i n => (i : κ) ^ n) J →
      LinearIndepWithCoeffsIn (closureField κ₀ D) (fun s : w →₀ ℕ => s.prod fun i n => (i : κ) ^ n) J := by
    intro A hA hAD iA J hJ
    rw [indepOver_iff_eRk_closureField hA.2, union_comm, add_comm] at iA
    have hc : (algebraicMatroid (closureField κ₀ A) κ).closure (closureField κ₀ D) = (algebraicMatroid (closureField κ₀ A) κ).closure D := by
      rw [closure_closureField, closure_closureField, coe_closureField, Matroid.closure_union_closure_right_eq]
    refine linearIndepWithCoeffsIn_of_eRk_union_eq_add (K := closureField κ₀ A) ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union fC))
      (isRkFinite_of_closure_eq _ hc ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union hDRkFinite))) (eRk_union_eq_add_of_closure_eq _ hc rfl iA) _
      (fun s => ?_) J (by rwa [range_algebraMap_closureField, ← coe_closureField])
    exact prod_mem fun i _ => pow_mem (subset_adjoin (hw.subset i.2)) _
  have h1 := (algebraicIndependent_iff_linearIndepWithCoeffsIn _).mp (AlgebraicIndependent.matroid_indep_iff.mp hw.indep)
  rw [range_algebraMap_closureField, hE] at h1
  have le : ∀ A : Set κ, A ⊆ D → (closureField κ₀ A).toSubfield ≤ (closureField κ₀ D).toSubfield := by
    intro A h x hx
    have : x ∈ (closureField κ₀ A : Set κ) := hx
    change x ∈ (closureField κ₀ D : Set κ)
    rw [coe_closureField] at this ⊢
    exact (algebraicMatroid κ₀ κ).closure_subset_closure h this
  have h2 := linearIndepWithCoeffsIn_of_inter (le A hAD) (le B hBD) _ (dom A hA hAD iA) (dom B hB hBD iB) (by
    change LinearIndepWithCoeffsIn ((closureField κ₀ A : Set κ) ∩ (closureField κ₀ B : Set κ)) _ _
    rw [coe_closureField, coe_closureField, hA.1.closure, hB.1.closure]
    exact h1)
  have h3 : (algebraicMatroid (closureField κ₀ D) κ).Indep w := by
    refine AlgebraicIndependent.matroid_indep_iff.mpr ((algebraicIndependent_iff_linearIndepWithCoeffsIn _).mpr ?_)
    rw [range_algebraMap_closureField, ← coe_closureField]
    exact h2
  have hED : A ∩ B ⊆ D := inter_subset_left.trans hAD
  have h4 : (algebraicMatroid (closureField κ₀ D) κ).IsBasis w C := by
    refine h3.isBasis_of_subset_of_subset_closure hw.subset (hw.subset_closure.trans ?_)
    rw [closure_closureField, closure_closureField]
    exact (algebraicMatroid κ₀ κ).closure_subset_closure (union_subset_union_left _ hED)
  rw [IndepOver, union_assoc, union_eq_self_of_subset_left hED, union_comm C, union_comm C, eRk_union_eq_add_eRk_closureField,
    eRk_union_eq_add_eRk_closureField, ← h4.encard_eq_eRk, ← hw.encard_eq_eRk]
  ring

end Desingularization.AbsorbingWords.AlgebraicClosureMatroid

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

theorem algebraicMatroidGeometry : AlgebraicMatroidGeometry.{u, v} := by
  intro κ₀ κ _ _ _ _ hinf
  refine ⟨rfl, fun σ S => eRk_image_of_injective σ.toAlgHom σ.injective S, fun σ S => closure_image_algEquiv σ S,
    fun A B C fA fB fC => ?_, fun A B C σ hA fB fC hσ i1 i2 => ?_, indepOver_inter_of_isFiniteRankFlat⟩
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_eRk_image_union_eq_add (K := closureField κ₀ A) (κ := κ)
      (fun h => hinf (((isRkFinite_closureField_iff fA).mp h).subset subset_union_right))
      ((isRkFinite_closureField_iff fA).mpr (fA.union fB)) ((isRkFinite_closureField_iff fA).mpr (fA.union fC))
    refine ⟨σ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).mpr fun y hy => ?_,
      (indepOver_iff_eRk_closureField fA).mpr hσ⟩
    have : y ∈ (closureField κ₀ A : Set κ) := by
      rw [coe_closureField]; exact (algebraicMatroid κ₀ κ).subset_closure _ (subset_univ _) hy
    exact σ.commutes ⟨y, this⟩
  · have hA' : (closureField κ₀ A : Set κ) = A := (coe_closureField A).trans hA.1.closure
    let σ' : κ ≃ₐ[closureField κ₀ A] κ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x =>
      (mem_fixingSubgroup_iff _).mp hσ x (hA'.le x.2)
    rw [indepOver_iff_eRk_closureField hA.2, union_comm, add_comm] at i1 i2
    obtain ⟨τ, h1, h2⟩ := exists_algEquiv_eqOn_of_eRk_union_eq_add σ' ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union fB))
      ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union fC)) i1 i2
    refine ⟨τ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).mpr ?_, h2⟩
    rintro y (hy | hy)
    · exact τ.commutes ⟨y, show y ∈ (closureField κ₀ A : Set κ) from hA'.symm ▸ hy⟩
    · exact h1 y hy

end Desingularization.AbsorbingWords
