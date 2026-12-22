module

public import Desingularization.LogResolution.UniformizationStates.SeparableRootInAdjoin

@[expose] public section

section ResidueMvPolyIndependence

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable def residueFamily (s : Fin e → Ω) : Fin e → residueField Ω := fun i => residue (s i)

def IsResidueMvPolyIndependent (K₀ : Subfield Ω) (s : Fin e → Ω) {f : ℕ} (b : Fin f → residueField Ω) : Prop :=
  ∀ P : Fin f → MvPolynomial (Fin e) (residueSubfield K₀),
    ∑ i, MvPolynomial.aeval (residueFamily s) (P i) * b i = 0 → ∀ i, P i = 0

theorem aeval_C_inv_mul (c : K₀) (a : MvPolynomial (Fin e) K₀) :
    MvPolynomial.aeval s (MvPolynomial.C c⁻¹ * a) = ((c : Ω))⁻¹ * MvPolynomial.aeval s a := by
  rw [map_mul, MvPolynomial.aeval_C]; rfl

variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG hs1 in
theorem norm_coeff_le_norm_sum_mul_aeval_of_isResidueMvPolyIndependent {f : ℕ} (y : Fin f → Ω) (hy1 : ∀ i, ‖y i‖ ≤ 1) (hb : IsResidueMvPolyIndependent K₀ s (fun i => residue (y i)))
    (a : Fin f → MvPolynomial (Fin e) K₀) (i : Fin f) (I : Fin e →₀ ℕ) :
    ‖(((a i).coeff I : K₀) : Ω)‖ ≤ ‖∑ j, y j * MvPolynomial.aeval s (a j)‖ := by
  classical
  set T := (Finset.univ : Finset (Fin f)).sigma (fun j => (a j).support)
  by_cases hT : T.Nonempty
  swap
  · have : ((a i).coeff I : K₀) = 0 := by
      by_contra h0
      exact hT ⟨⟨i, I⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 h0⟩⟩
    rw [this]; simp
  obtain ⟨⟨i0, I0⟩, hmem, hmax⟩ := T.exists_max_image (fun p => ‖(((a p.1).coeff p.2 : K₀) : Ω)‖) hT
  have hc0 : (a i0).coeff I0 ≠ 0 := MvPolynomial.mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
  set c := (a i0).coeff I0
  have hcΩ : (c : Ω) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcn : 0 < ‖(c : Ω)‖ := norm_pos_iff.2 hcΩ
  have hle : ∀ j J, ‖(((a j).coeff J : K₀) : Ω)‖ ≤ ‖(c : Ω)‖ := by
    intro j J
    by_cases hJ : (a j).coeff J = 0
    · rw [hJ]; simp
    · exact hmax ⟨j, J⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hJ⟩)
  set a' : Fin f → MvPolynomial (Fin e) K₀ := fun j => MvPolynomial.C c⁻¹ * a j
  have hcoef : ∀ j J, (((a' j).coeff J : K₀) : Ω) = (c : Ω)⁻¹ * (((a j).coeff J : K₀) : Ω) := by
    intro j J; simp [a', MvPolynomial.coeff_C_mul]
  have ha'1 : ∀ j, NormCoeffLeOne K₀ (a' j) := by
    intro j J; rw [hcoef, norm_mul, norm_inv, inv_mul_le_iff₀ hcn, mul_one]; exact hle j J
  have hred0 : coeffReduction K₀ (a' i0) ≠ 0 := by
    intro h0
    have := congrArg (fun P => AddMonoidAlgebra.coeff P I0) h0
    simp only [coeff_coeffReduction, MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
    have h1 : (((a' i0).coeff I0 : K₀) : Ω) = 1 := by rw [hcoef]; exact inv_mul_cancel₀ hcΩ
    have := congrArg Subtype.val this
    rw [coe_subfieldResidue K₀ (by rw [h1]; simp), h1, residue_one] at this
    exact one_ne_zero this
  set S := ∑ j, y j * MvPolynomial.aeval s (a' j)
  have hterm : ∀ j, ‖y j * MvPolynomial.aeval s (a' j)‖ ≤ 1 := fun j => by
    rw [norm_mul]; exact mul_le_one₀ (hy1 j) (norm_nonneg _) (norm_aeval_le_one K₀ hs1 (ha'1 j))
  have hS1 : ‖S‖ ≤ 1 := norm_sum_le_one _ _ fun j _ => hterm j
  have hresS : residue S = ∑ j, MvPolynomial.aeval (residueFamily s) (coeffReduction K₀ (a' j)) * residue (y j) := by
    rw [residue_sum _ _ fun j _ => hterm j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [residue_mul (hy1 j) (norm_aeval_le_one K₀ hs1 (ha'1 j)), residue_aeval K₀ hs1 (ha'1 j), mul_comm]; rfl
  have hSn : ‖S‖ = 1 := by
    refine norm_eq_one_of_residue_ne_zero hS1 fun h0 => hred0 ?_
    rw [hresS] at h0
    exact hb _ h0 i0
  have hsum : ∑ j, y j * MvPolynomial.aeval s (a j) = (c : Ω) * S := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a', aeval_C_inv_mul]; field_simp
  rw [hsum, norm_mul, hSn, mul_one]; exact hle i I

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}
variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG hs1 in
theorem linearIndependent_of_isResidueMvPolyIndependent {f : ℕ} (y : Fin f → Ω) (hy1 : ∀ i, ‖y i‖ ≤ 1) (hb : IsResidueMvPolyIndependent K₀ s (fun i => residue (y i))) :
    LinearIndependent (closureAdjoinRange K₀ s) y := by
  classical
  set Kc := closureAdjoinRange K₀ s
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push_neg at hne
  obtain ⟨i1, hi1⟩ := hne
  obtain ⟨i0, -, hmax⟩ := (Finset.univ : Finset (Fin f)).exists_max_image
    (fun i => ‖((g i : Kc) : Ω)‖) ⟨i1, Finset.mem_univ _⟩
  have hi1' : ((g i1 : Kc) : Ω) ≠ 0 := fun h => hi1 (Subtype.ext h)
  have hg0 : ((g i0 : Kc) : Ω) ≠ 0 := by
    intro h
    have := hmax i1 (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact hi1' (norm_le_zero_iff.1 this)
  set c : Fin f → Ω := fun i => ((g i : Kc) : Ω) / ((g i0 : Kc) : Ω)
  have hcK : ∀ i, c i ∈ Kc := fun i => Kc.div_mem (g i).2 (g i0).2
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    simp only [c]; rw [norm_div, div_le_one (norm_pos_iff.2 hg0)]; exact hmax i (Finset.mem_univ _)
  have hci0 : c i0 = 1 := div_self hg0
  have hsum : ∑ i, c i * y i = 0 := by
    have : ∑ i, c i * y i = ((g i0 : Kc) : Ω)⁻¹ * ∑ i, g i • y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c]; rw [subfield_smul_eq_mul (K₀ := Kc)]; ring
    rw [this, hg, mul_zero]
  choose a h ha hh hhn hrel using fun i => exists_residue_mul_eq_of_mem_closureAdjoinRange hG hs1 (hcK i) (hc1 i)
  have hterm : ∀ i, ‖c i * y i‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hc1 i) (norm_nonneg _) (hy1 i)
  have hres0 : ∑ i, residue (c i) * residue (y i) = 0 := by
    have := congrArg residue hsum
    rw [residue_sum _ _ fun i _ => hterm i, residue_zero] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => (residue_mul (hc1 i) (hy1 i)).symm
  set H := ∏ j, residue (MvPolynomial.aeval s (h j))
  set P : Fin f → MvPolynomial (Fin e) (residueSubfield K₀) :=
    fun i => coeffReduction K₀ (a i) * ∏ j ∈ Finset.univ.erase i, coeffReduction K₀ (h j)
  have haevP : ∀ i, MvPolynomial.aeval (residueFamily s) (P i) =
      residue (MvPolynomial.aeval s (a i)) * ∏ j ∈ Finset.univ.erase i, residue (MvPolynomial.aeval s (h j)) := by
    intro i
    simp only [P, map_mul, map_prod]
    rw [residue_aeval K₀ hs1 (ha i)]
    congr 1
    exact Finset.prod_congr rfl fun j _ => (residue_aeval K₀ hs1 (hh j)).symm
  have hkey : ∀ i, residue (c i) * H =
      residue (MvPolynomial.aeval s (a i)) * ∏ j ∈ Finset.univ.erase i, residue (MvPolynomial.aeval s (h j)) := by
    intro i
    rw [← hrel i, mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => residue (MvPolynomial.aeval s (h j)))
      (Finset.mem_univ i)]
  have hzero : ∑ i, MvPolynomial.aeval (residueFamily s) (P i) * residue (y i) = 0 := by
    have : ∑ i, MvPolynomial.aeval (residueFamily s) (P i) * residue (y i) = H * ∑ i, residue (c i) * residue (y i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [haevP, ← hkey]; ring
    rw [this, hres0, mul_zero]
  have hP0 := hb P hzero i0
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => residue_ne_zero (hhn j)
  have : MvPolynomial.aeval (residueFamily s) (P i0) = H := by
    rw [haevP, ← hkey, hci0, residue_one, one_mul]
  rw [hP0, map_zero] at this
  exact hH this.symm

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end ResidueMvPolyIndependence

section MvPolyIndependence

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

section
variable {Λ : Type u} [Field Λ] (κ : Subfield Λ) {e : ℕ} (σ : Fin e → Λ)

def IsMvPolyIndependent {f : ℕ} (b : Fin f → Λ) : Prop :=
  ∀ P : Fin f → MvPolynomial (Fin e) κ, ∑ i, MvPolynomial.aeval σ (P i) * b i = 0 → ∀ i, P i = 0

theorem aeval_eq_sum_coeff_mul_prod_pow (P : MvPolynomial (Fin e) κ) :
    MvPolynomial.aeval σ P = ∑ I ∈ P.support, ((P.coeff I : κ) : Λ) * I.prod fun k d => σ k ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.aeval_monomial]; rfl

theorem exists_mul_mem_span_monomialExponentsLE_mul (p : ℕ) (hInt : CoordinateDegreeBoundOfIntegral.{u} p) [CharP Λ p] (Lsub : Subfield Λ) (hκL : κ ≤ Lsub)
    (hσ : ∀ i, σ i ∈ Lsub) {j : ℕ} (u : Fin j → Λ) (hu : ∀ i, u i ∈ κ)
    (hspan : ∀ x ∈ κ, ∃ c : (Fin j → Fin p) → Λ, (∀ I, c I ∈ κ) ∧
      x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → Λ, (∀ I, c I ∈ κ) →
      ∑ I, (∏ i, u i ^ (I i : ℕ)) * c I ^ p = 0 → ∀ I, c I = 0)
    (hinj : ∀ P : MvPolynomial (Fin e) κ, MvPolynomial.aeval σ P = 0 → P = 0)
    (N0 : ℕ) (hbound : ∀ (f : ℕ) (b : Fin f → Λ), (∀ i, b i ∈ Lsub) → IsMvPolyIndependent κ σ b → f ≤ N0) :
    ∃ (f : ℕ) (b : Fin f → Λ), (∀ i, b i ∈ Lsub) ∧ IsMvPolyIndependent κ σ b ∧ ∃ (Δ : Λ) (C : ℕ), Δ ≠ 0 ∧
      ∀ (m : ℕ) (x : Λ), x ∈ Lsub → ∀ g : Polynomial (MvPolynomial (Fin e) κ), g.Monic →
        g.eval₂ (MvPolynomial.aeval σ).toRingHom x = 0 →
        (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) →
        Δ * x ∈ Submodule.span κ (Set.range (fun q : (monomialExponentsLE e (m + C)) × Fin f =>
          ((q.1 : Fin e →₀ ℕ).prod fun k d => σ k ^ d) * b q.2)) := by
  classical
  haveI : CharP κ p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff Λ p x, ← map_natCast κ.subtype x]
    exact (map_eq_zero_iff κ.subtype Subtype.val_injective).symm⟩
  let incl : κ →+* Lsub := Subfield.inclusion hκL
  let ψL : MvPolynomial (Fin e) κ →+* Lsub := MvPolynomial.eval₂Hom incl (fun i => ⟨σ i, hσ i⟩)
  letI : Algebra (MvPolynomial (Fin e) κ) Lsub := ψL.toAlgebra
  have hψ : ∀ P, ((ψL P : Lsub) : Λ) = MvPolynomial.aeval σ P := by
    intro P
    rw [MvPolynomial.aeval_def]
    change Lsub.subtype (MvPolynomial.eval₂ incl _ P) = _
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have hsmul : ∀ (P : MvPolynomial (Fin e) κ) (x : Lsub),
      ((P • x : Lsub) : Λ) = MvPolynomial.aeval σ P * x := by
    intro P x; rw [Algebra.smul_def, Subfield.coe_mul, ← hψ]; rfl
  let Q : ℕ → Prop := fun f => ∃ b : Fin f → Λ, (∀ i, b i ∈ Lsub) ∧ IsMvPolyIndependent κ σ b
  have hQ0 : Q 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  set f := Nat.findGreatest Q N0
  obtain ⟨b, hbL, hbI⟩ : Q f := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hmax : ¬ Q (f + 1) := by
    intro hQ
    by_cases hle : f + 1 ≤ N0
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self f) hle hQ
    · obtain ⟨b', hb'L, hb'I⟩ := hQ; exact hle (hbound _ b' hb'L hb'I)
  let uκ : Fin j → κ := fun i => ⟨u i, hu i⟩
  have hsp' : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, evalMonomial uκ I * c I ^ p := by
    intro x
    obtain ⟨c, hcκ, hx⟩ := hspan x x.2
    refine ⟨fun I => ⟨c I, hcκ I⟩, Subtype.ext ?_⟩
    rw [hx]; simp [evalMonomial, uκ]
  have hind' : ∀ c : (Fin j → Fin p) → κ, ∑ I, evalMonomial uκ I * c I ^ p = 0 → c = 0 := by
    intro c hc
    have h1 := congrArg κ.subtype hc
    simp only [evalMonomial, uκ, map_sum, map_mul, map_prod, map_pow, map_zero, Subfield.coe_subtype] at h1
    funext I
    exact Subtype.ext (hind (fun I => c I) (fun I => (c I).2) h1 I)
  have hinjL : Function.Injective (algebraMap (MvPolynomial (Fin e) κ) Lsub) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply hinj
    rw [← hψ]; exact congrArg Subtype.val hP
  let bL : Fin f → Lsub := fun i => ⟨b i, hbL i⟩
  have hbLI : LinearIndependent (MvPolynomial (Fin e) κ) bL := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply hbI g
    have := congrArg Lsub.subtype hg
    simp only [map_sum, map_zero, Subfield.coe_subtype] at this
    simpa [hsmul, bL] using this
  have hrep : ∀ x : Lsub, ∃ (d : MvPolynomial (Fin e) κ) (c : Fin f → MvPolynomial (Fin e) κ),
      d ≠ 0 ∧ d • x = ∑ i, c i • bL i := by
    intro x
    have hnot : ¬ IsMvPolyIndependent κ σ (Fin.snoc (α := fun _ => Λ) b (x : Λ)) := fun h =>
      hmax ⟨Fin.snoc (α := fun _ => Λ) b (x : Λ), fun i => Fin.lastCases (by simp [x.2])
        (fun i => by simp [hbL i]) i, h⟩
    unfold IsMvPolyIndependent at hnot
    push_neg at hnot
    obtain ⟨P, hP, i, hi⟩ := hnot
    rw [Fin.sum_univ_castSucc] at hP
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hP
    have hlast : P (Fin.last f) ≠ 0 := by
      intro h0
      apply hi
      rw [h0, map_zero, zero_mul, add_zero] at hP
      have := hbI (fun k => P (Fin.castSucc k)) hP
      exact Fin.lastCases h0 (fun k => this k) i
    refine ⟨-P (Fin.last f), fun k => P (Fin.castSucc k), neg_ne_zero.2 hlast, Subtype.ext ?_⟩
    have e1 := hsmul (-P (Fin.last f)) x
    have e2 : ((∑ k, P (Fin.castSucc k) • bL k : Lsub) : Λ) = ∑ k, MvPolynomial.aeval σ (P (Fin.castSucc k)) * b k := by
      have := map_sum Lsub.subtype (fun k => P (Fin.castSucc k) • bL k) Finset.univ
      simp only [Subfield.coe_subtype] at this
      rw [this]; exact Finset.sum_congr rfl fun k _ => hsmul _ _
    rw [e1, e2, map_neg]
    linear_combination (-1 : Λ) * hP
  obtain ⟨Δ, C, hΔ, hΔp⟩ := hInt κ j uκ hsp' hind' e f Lsub bL hinjL hbLI hrep
  refine ⟨f, b, hbL, hbI, MvPolynomial.aeval σ Δ, C, fun h0 => hΔ (hinj _ h0), ?_⟩
  intro m x hx g hgm hgx hgd
  have hcoe : ∀ y : Lsub, ((Polynomial.aeval y g : Lsub) : Λ) =
      g.eval₂ (MvPolynomial.aeval σ).toRingHom (y : Λ) := by
    intro y
    rw [Polynomial.aeval_def]
    change Lsub.subtype (g.eval₂ (algebraMap _ Lsub) y) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun P => by
      simp only [RingHom.coe_comp, Function.comp_apply, Subfield.coe_subtype]
      rw [RingHom.algebraMap_toAlgebra]; exact hψ _
  have hax : Polynomial.aeval (⟨x, hx⟩ : Lsub) g = 0 := Subtype.ext (by rw [hcoe]; exact hgx)
  obtain ⟨c, hcd, hc⟩ := hΔp m ⟨x, hx⟩ g hgm hax hgd
  have hc' : MvPolynomial.aeval σ Δ * x = ∑ i, MvPolynomial.aeval σ (c i) * b i := by
    have := congrArg Lsub.subtype hc
    simp only [map_sum, Subfield.coe_subtype] at this
    rw [hsmul] at this
    rw [this]; exact Finset.sum_congr rfl fun k _ => hsmul _ _
  rw [hc']
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [aeval_eq_sum_coeff_mul_prod_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hIm : I ∈ monomialExponentsLE e (m + C) :=
    mem_monomialExponentsLE.2 ((MvPolynomial.le_totalDegree hI).trans (hcd i))
  have : (((c i).coeff I : κ) : Λ) * (I.prod fun k d => σ k ^ d) * b i =
      ((c i).coeff I) • ((((⟨I, hIm⟩ : monomialExponentsLE e (m + C)) : Fin e →₀ ℕ).prod fun k d => σ k ^ d) * b i) := by
    change _ = (((c i).coeff I : κ) : Λ) * _; ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨I, hIm⟩, i), rfl⟩)

end

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end MvPolyIndependence

section MonomialSpanFamily

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable def evalIntoClosure (K₀ : Subfield Ω) (s : Fin e → Ω) : MvPolynomial (Fin e) K₀ →+* closureAdjoinRange K₀ s :=
  MvPolynomial.eval₂Hom (Subfield.inclusion le_closureAdjoinRange) (fun i => ⟨s i, apply_mem_closureAdjoinRange i⟩)

theorem coe_evalIntoClosure (a : MvPolynomial (Fin e) K₀) : ((evalIntoClosure K₀ s a : closureAdjoinRange K₀ s) : Ω) = MvPolynomial.aeval s a := by
  rw [MvPolynomial.aeval_def]
  change (closureAdjoinRange K₀ s).subtype (MvPolynomial.eval₂ _ _ a) = _
  rw [MvPolynomial.eval₂_comp_left]; rfl

theorem algebraMap_comp_evalIntoClosure : (algebraMap (closureAdjoinRange K₀ s) Ω).comp (evalIntoClosure K₀ s) = (MvPolynomial.aeval s).toRingHom :=
  RingHom.ext fun a => coe_evalIntoClosure a

noncomputable def monomialSpanFamily (s : Fin e → Ω) (t : Ω) (m n : ℕ) : (monomialExponentsLE e m) × Fin n → Ω :=
  fun q => ((q.1 : Fin e →₀ ℕ).prod fun k d => s k ^ d) * t ^ (q.2 : ℕ)

theorem adjoin_root_eq_adjoin_and_linearIndependent_pow [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    {θ t : Ω} {G : Polynomial (MvPolynomial (Fin e) K₀)} (hGm : G.Monic)
    (hGn : G.natDegree = (minpoly (closureAdjoinRange K₀ s) θ).natDegree)
    (ht : (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0) (hθt : θ ∈ (closureAdjoinRange K₀ s)⟮t⟯)
    (hθ : IsIntegral (closureAdjoinRange K₀ s) θ) :
    (closureAdjoinRange K₀ s)⟮t⟯ = (closureAdjoinRange K₀ s)⟮θ⟯ ∧ IsIntegral (closureAdjoinRange K₀ s) t ∧
      LinearIndependent (closureAdjoinRange K₀ s) (fun k : Fin G.natDegree => t ^ (k : ℕ)) := by
  set Kc := closureAdjoinRange K₀ s
  letI := nontriviallyNormedFieldOfExistsOneLtNorm Kc (exists_one_lt_norm_mem_closureAdjoinRange honto)
  haveI : CompleteSpace Kc := isClosed_closureAdjoinRange.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  set P := G.map (evalIntoClosure K₀ s)
  have hPm : P.Monic := hGm.map _
  have hPn : P.natDegree = G.natDegree := hGm.natDegree_map _
  have hPt : aeval t P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, algebraMap_comp_evalIntoClosure]; exact ht
  obtain ⟨h1, h2⟩ := adjoin_simple_eq_of_mem hθ P hPm (by rw [hPn, hGn]) hPt hθt
  have hti : IsIntegral Kc t := ⟨P, hPm, by rw [← aeval_def]; exact hPt⟩
  refine ⟨h1, hti, ?_⟩
  have hdeg : (minpoly Kc t).natDegree = G.natDegree := h2.trans hGn.symm
  have hli := (linearIndependent_pow (K := Kc) t).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  have he : (fun k : Fin G.natDegree => t ^ (k : ℕ)) =
      (fun i : Fin (minpoly Kc t).natDegree => t ^ (i : ℕ)) ∘ Fin.cast hdeg.symm := by
    funext k; simp
  rw [he]; exact hli

theorem linearIndependent_monomialSpanFamily (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    {t : Ω} {n : ℕ} (hγ : LinearIndependent (closureAdjoinRange K₀ s) (fun k : Fin n => t ^ (k : ℕ))) (m : ℕ) :
    LinearIndependent K₀ (monomialSpanFamily s t m n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  set a : Fin n → MvPolynomial (Fin e) K₀ :=
    fun i => ∑ I : monomialExponentsLE e m, MvPolynomial.monomial (I : Fin e →₀ ℕ) (c (I, i))
  have hcoef : ∀ i (I : monomialExponentsLE e m), (a i).coeff I = c (I, i) := by
    intro i I
    simp only [a, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; rw [if_neg]; exact fun h => hJ (Subtype.ext h)
    · simp
  have hsum : ∑ i : Fin n, (evalIntoClosure K₀ s (a i)) • t ^ (i : ℕ) = 0 := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subfield_smul_eq_mul (K₀ := closureAdjoinRange K₀ s), coe_evalIntoClosure, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, subfield_smul_eq_mul, monomialSpanFamily]
    rw [Finsupp.prod]
    change (c (I, i) : Ω) * _ * _ = (c (I, i) : Ω) * _
    ring
  have h0 := Fintype.linearIndependent_iff.1 hγ _ hsum q.2
  have h1 : MvPolynomial.aeval s (a q.2) = 0 := by rw [← coe_evalIntoClosure, h0]; rfl
  have h2 := ApproximateSpan.norm_coeff_le_norm_aeval hG (a q.2) q.1
  rw [h1, norm_zero, hcoef] at h2
  exact Subtype.ext (norm_le_zero_iff.1 h2)

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end MonomialSpanFamily

section MonicResidueRoot

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

theorem map_sum_smul_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (a : Fin n → R) (T : Matrix (Fin n) (Fin n) R) :
    (∑ i : Fin n, a i • T ^ (i : ℕ)).map φ = ∑ i : Fin n, φ (a i) • (T.map φ) ^ (i : ℕ) := by
  have h := map_sum φ.mapMatrix (fun i : Fin n => a i • T ^ (i : ℕ)) Finset.univ
  rw [RingHom.mapMatrix_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, ← Matrix.map_pow]
  ext j k; simp [Matrix.map_apply]

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem mem_adjoin_and_exists_monic_residue_root_of_norm_eq_one [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1)
    {t : Ω} {G : Polynomial (MvPolynomial (Fin e) K₀)} (hGm : G.Monic) (hn0 : 0 < G.natDegree)
    (ht : (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0)
    (hγ : LinearIndependent (closureAdjoinRange K₀ s) (fun k : Fin G.natDegree => t ^ (k : ℕ)))
    (hti : IsIntegral (closureAdjoinRange K₀ s) t) {cG : ℕ} (hcG : ∀ k, (G.coeff k).totalDegree ≤ cG) {m : ℕ}
    (y : Ω) (hy : y ∈ Submodule.span K₀ (Set.range (monomialSpanFamily s t m G.natDegree))) (hy1 : ‖y‖ = 1) :
    y ∈ (closureAdjoinRange K₀ s)⟮t⟯ ∧ ∃ g : Polynomial (MvPolynomial (Fin e) (residueSubfield K₀)), g.Monic ∧
      g.eval₂ (MvPolynomial.aeval (residueFamily s)).toRingHom (residue y) = 0 ∧
      ∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * (m + G.natDegree * cG) := by
  classical
  set n := G.natDegree with hn
  set Kc := closureAdjoinRange K₀ s
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₀).1 hy
  set a : Fin n → MvPolynomial (Fin e) K₀ :=
    fun i => ∑ I : monomialExponentsLE e m, MvPolynomial.monomial (I : Fin e →₀ ℕ) (c (I, i))
  have ha_deg : ∀ i, (a i).totalDegree ≤ m := by
    intro i
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun I _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (mem_monomialExponentsLE.1 I.2)
  set φ : MvPolynomial (Fin e) K₀ →+* Ω := (MvPolynomial.aeval s).toRingHom
  have hy' : y = ∑ i : Fin n, φ (a i) * t ^ (i : ℕ) := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, subfield_smul_eq_mul (K₀ := K₀), monomialSpanFamily, Finsupp.prod]
    change _ = (c (I, i) : Ω) * _ * _
    ring
  set γ : Fin n → Ω := fun k => t ^ (k : ℕ)
  set T := companionMatrix G n
  set A := ∑ i : Fin n, a i • T ^ (i : ℕ)
  have hT : (T.map φ) *ᵥ γ = t • γ := map_companionMatrix_mulVec_pow_eq_smul φ hGm rfl t ht
  have hA : (A.map φ) *ᵥ γ = y • γ := by
    rw [map_sum_smul_pow, sum_mulVec, hy', Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, pow_mulVec_eq_smul _ γ t hT, smul_smul]
  set A₀ := A.map (evalIntoClosure K₀ s)
  have hAA : A₀.map (algebraMap Kc Ω) = A.map φ := by
    rw [Matrix.map_map]; congr 1; exact congrArg DFunLike.coe (algebraMap_comp_evalIntoClosure (K₀ := K₀) (s := s))
  have hymem : y ∈ Kc⟮t⟯ := by
    rw [hy']
    refine sum_mem fun i _ => mul_mem ?_ (pow_mem (mem_adjoin_simple_self Kc t) _)
    have : φ (a i) = algebraMap Kc Ω (evalIntoClosure K₀ s (a i)) := (coe_evalIntoClosure (a i)).symm
    rw [this]; exact IntermediateField.algebraMap_mem (Kc⟮t⟯) _
  haveI := IntermediateField.adjoin.finiteDimensional hti
  have hyi : IsIntegral Kc y := by
    have : IsIntegral Kc (⟨y, hymem⟩ : Kc⟮t⟯) := Algebra.IsIntegral.isIntegral _
    exact (isIntegral_algHom_iff (Kc⟮t⟯).val Subtype.val_injective).2 this
  letI := nontriviallyNormedFieldOfExistsOneLtNorm Kc (exists_one_lt_norm_mem_closureAdjoinRange honto)
  haveI : CompleteSpace Kc := isClosed_closureAdjoinRange.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  have hcoef1 := norm_charpoly_coeff_le_one (K := Kc) A₀ γ hγ y hyi hy1.le (by rw [hAA]; exact hA)
  rw [hAA, Matrix.charpoly_map] at hcoef1
  set χ := A.charpoly
  have hχ1 : ∀ i, NormCoeffLeOne K₀ (χ.coeff i) := by
    intro i I
    have := hcoef1 i
    rw [coeff_map] at this
    exact (ApproximateSpan.norm_coeff_le_norm_aeval hG _ I).trans this
  have hCH : (χ.map φ).eval y = 0 := by
    have h0 := aeval_mulVec_eq_smul (R := Ω) (A.map φ) γ y hA (A.map φ).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h0
    have := congrFun h0 ⟨0, hn0⟩
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, γ, pow_zero, mul_one] at this
    rw [coe_aeval_eq_eval] at this
    exact this.symm
  have hχm : χ.Monic := Matrix.charpoly_monic A
  have hχn : χ.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hχdeg : ∀ i, (χ.coeff i).totalDegree ≤ (n - i) * (m + n * cG) :=
    totalDegree_charpoly_coeff_le A (fun j k => totalDegree_sum_smul_pow_le T (totalDegree_companionMatrix_le G n cG hcG) a ha_deg j k)
  have hev : y ^ n + ∑ i : Fin n, φ (χ.coeff i) * y ^ (i : ℕ) = 0 := by
    rw [← hCH, eval_eq_sum_range, hχm.natDegree_map, hχn, Finset.sum_range_succ, coeff_map,
      ← hχn, hχm.coeff_natDegree, map_one, one_mul, hχn, add_comm]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => φ (χ.coeff i) * y ^ i) n]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_map]
  have hyp : ∀ k : ℕ, ‖y ^ k‖ ≤ 1 := fun k => by rw [norm_pow, hy1, one_pow]
  have hφ1 : ∀ i, ‖φ (χ.coeff i)‖ ≤ 1 := fun i => norm_aeval_le_one K₀ hs1 (hχ1 i)
  have hterm : ∀ i : Fin n, ‖φ (χ.coeff i) * y ^ (i : ℕ)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hφ1 i) (norm_nonneg _) (hyp i)
  refine ⟨hymem, X ^ n + ∑ i : Fin n, C (coeffReduction K₀ (χ.coeff i)) * X ^ (i : ℕ), monic_X_pow_add_sum_C_mul_X_pow n _, ?_, ?_⟩
  · rw [eval₂_eq_eval_map, eval_map_X_pow_add_sum_C_mul_X_pow]
    have h1 := congrArg residue hev
    rw [residue_zero, residue_add (hyp n) (norm_sum_le_one _ _ fun i _ => hterm i), residue_pow hy1.le,
      residue_sum _ _ fun i _ => hterm i] at h1
    rw [← h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hφ1 i) (hyp i), residue_pow hy1.le]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ]
    rw [residue_aeval K₀ hs1 (hχ1 i)]; rfl
  · intro i
    rw [natDegree_X_pow_add_sum_C_mul_X_pow, coeff_X_pow_add_sum_C_mul_X_pow]
    by_cases hin : i = n
    · subst hin; simp
    · rw [if_neg hin, zero_add]
      split_ifs with hlt
      · exact (totalDegree_coeffReduction_le K₀ _).trans (hχdeg i)
      · simp

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end MonicResidueRoot

section ResidueMonomialRelations

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem residueSubfield_mono {S T : Subfield Ω} (h : S ≤ T) : residueSubfield S ≤ residueSubfield T := by
  rintro _ ⟨x, hx, h1, rfl⟩
  exact ⟨x, h hx, h1, rfl⟩

theorem exists_residue_sum_prod_pow_mul_pow_eq (p : ℕ) {K₀ : Subfield Ω} {j : ℕ} (u : Fin j → Ω) (hu : ∀ i, u i ∈ K₀)
    (hu1 : ∀ i, ‖u i‖ ≤ 1) (hp : 0 < p)
    (hpb1 : ∀ x ∈ K₀, ∃ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) ∧
      x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p)
    (hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p‖) :
    ∀ x ∈ residueSubfield K₀, ∃ c : (Fin j → Fin p) → residueField Ω, (∀ I, c I ∈ residueSubfield K₀) ∧
      x = ∑ I, (∏ i, residue (u i) ^ (I i : ℕ)) * c I ^ p := by
  rintro _ ⟨x, hx, hx1, rfl⟩
  obtain ⟨a, haK, hxa⟩ := hpb1 x hx
  have ha1 : ∀ I, ‖a I‖ ≤ 1 := fun I => by
    have h1 := hpb2 a haK I
    rw [← hxa] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 (h1.trans hx1)
  have hm1 : ∀ I : Fin j → Fin p, ‖∏ i, u i ^ (I i : ℕ)‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i)
  have ht1 : ∀ I : Fin j → Fin p, ‖(∏ i, u i ^ (I i : ℕ)) * a I ^ p‖ ≤ 1 := fun I => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hm1 I) (by positivity) (pow_le_one₀ (norm_nonneg _) (ha1 I))
  refine ⟨fun I => residue (a I), fun I => residue_mem_residueSubfield (haK I) (ha1 I), ?_⟩
  rw [hxa, residue_sum _ _ fun I _ => ht1 I]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residue_mul (hm1 I) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha1 I)),
    residue_pow (ha1 I),
    residue_prod _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i)]
  congr 1
  exact Finset.prod_congr rfl fun i _ => residue_pow (hu1 i) _

theorem eq_zero_of_residue_sum_prod_pow_mul_pow_eq_zero (p : ℕ) {K₀ : Subfield Ω} {j : ℕ} (u : Fin j → Ω)
    (hu1 : ∀ i, ‖u i‖ ≤ 1) (hp : 0 < p)
    (hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p‖) :
    ∀ c : (Fin j → Fin p) → residueField Ω, (∀ I, c I ∈ residueSubfield K₀) →
      ∑ I, (∏ i, residue (u i) ^ (I i : ℕ)) * c I ^ p = 0 → ∀ I, c I = 0 := by
  intro c hc hsum J
  choose a haK ha1 hac using hc
  have hm1 : ∀ I : Fin j → Fin p, ‖∏ i, u i ^ (I i : ℕ)‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i)
  have ht1 : ∀ I : Fin j → Fin p, ‖(∏ i, u i ^ (I i : ℕ)) * a I ^ p‖ ≤ 1 := fun I => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hm1 I) (by positivity) (pow_le_one₀ (norm_nonneg _) (ha1 I))
  have hres : residue (∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p) = 0 := by
    rw [residue_sum _ _ fun I _ => ht1 I, ← hsum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [residue_mul (hm1 I) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha1 I)),
      residue_pow (ha1 I),
      residue_prod _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i),
      hac I]
    congr 1
    exact Finset.prod_congr rfl fun i _ => residue_pow (hu1 i) _
  have hlt := (residue_eq_zero_iff (norm_sum_le_one _ _ fun I _ => ht1 I)).1 hres
  have h2 := (hpb2 a haK J).trans_lt hlt
  have h3 : ‖a J‖ < 1 := by
    by_contra h
    push_neg at h
    have := one_le_pow₀ (n := p) h
    linarith
  rw [← hac J]
  exact (residue_eq_zero_iff (ha1 J)).2 h3

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end ResidueMonomialRelations

section ResiduallyIndependentBasis

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem card_le_natDegree_minpoly_of_isResidueMvPolyIndependent [CompleteSpace Ω] [IsAlgClosed Ω]
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) {θ : Ω} (hint : IsIntegral (closureAdjoinRange K₀ s) θ) {f : ℕ} (z : Fin f → Ω)
    (hz : ∀ i, z i ∈ (closureAdjoinRange K₀ s)⟮θ⟯) (hz1 : ∀ i, ‖z i‖ ≤ 1) (hb : IsResidueMvPolyIndependent K₀ s (fun i => residue (z i))) :
    f ≤ (minpoly (closureAdjoinRange K₀ s) θ).natDegree := by
  set Kc := closureAdjoinRange K₀ s
  have hli := linearIndependent_of_isResidueMvPolyIndependent hG hs1 z hz1 hb
  let z' : Fin f → Kc⟮θ⟯ := fun i => ⟨z i, hz i⟩
  have hli' : LinearIndependent Kc z' := by
    apply LinearIndependent.of_comp (Kc⟮θ⟯).val.toLinearMap
    exact hli
  haveI := IntermediateField.adjoin.finiteDimensional hint
  have := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin, IntermediateField.adjoin.finrank hint] at this
  exact this

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem charP_residueField (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] : CharP (residueField Ω) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : (p : unitBall Ω) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal Ω)) p, h0, map_zero]

theorem exists_residually_independent_basis_adjoin_of_isSeparable (p : ℕ) [Fact p.Prime] (hInt : CoordinateDegreeBoundOfIntegral.{u} p) [CompleteSpace Ω] [IsAlgClosed Ω]
    [CharP Ω p] (hsph : Desingularization.AbsorbingWords.SphericallyComplete K₀) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    {j : ℕ} (u : Fin j → Ω) (hu : ∀ i, u i ∈ K₀) (hu1 : ∀ i, ‖u i‖ ≤ 1)
    (hpb1 : ∀ x ∈ K₀, ∃ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) ∧
      x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p)
    (hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p‖)
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) {θ : Ω} (hsep : IsSeparable (closureAdjoinRange K₀ s) θ) :
    ∃ (f : ℕ) (z : Fin f → Ω), (∀ i, z i ∈ (closureAdjoinRange K₀ s)⟮θ⟯ ∧ ‖z i‖ = 1) ∧
      ∀ y : Fin f → Ω, (∀ i, y i ∈ (closureAdjoinRange K₀ s)⟮θ⟯ ∧ ‖y i - z i‖ < 1) →
        (∀ (a : Fin f → MvPolynomial (Fin e) K₀) i I,
          ‖(((a i).coeff I : K₀) : Ω)‖ ≤ ‖∑ k, y k * MvPolynomial.aeval s (a k)‖) ∧
        ∀ x ∈ (closureAdjoinRange K₀ s)⟮θ⟯, ∃ c : Fin f → closureAdjoinRange K₀ s, x = ∑ i, (c i : Ω) * y i := by
  classical
  haveI := charP_residueField (Ω := Ω) p
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set Kc := closureAdjoinRange K₀ s
  have hint : IsIntegral Kc θ := hsep.isIntegral
  obtain ⟨G, t, hGm, hGn, ht, hθt⟩ := exists_monic_root_mem_adjoin_of_isSeparable honto hG hs1 hsep
  obtain ⟨hKt, hti, hγ⟩ := adjoin_root_eq_adjoin_and_linearIndependent_pow honto hGm hGn ht hθt hint
  set n := G.natDegree with hn
  have hn0 : 0 < n := by rw [hGn]; exact minpoly.natDegree_pos hint
  set cG := G.support.sup fun k => (G.coeff k).totalDegree
  have hcG : ∀ k, (G.coeff k).totalDegree ≤ cG := by
    intro k
    by_cases hk : k ∈ G.support
    · exact Finset.le_sup (f := fun k => (G.coeff k).totalDegree) hk
    · rw [notMem_support_iff.1 hk]; simp
  set adjoinThetaSubfield : Subfield Ω := (Kc⟮θ⟯).toSubfield
  have hK0T : K₀ ≤ adjoinThetaSubfield := fun x hx => IntermediateField.algebraMap_mem (Kc⟮θ⟯) (⟨x, le_closureAdjoinRange hx⟩ : Kc)
  have hσ : ∀ i, residueFamily s i ∈ residueSubfield adjoinThetaSubfield := fun i =>
    residue_mem_residueSubfield (IntermediateField.algebraMap_mem (Kc⟮θ⟯) (⟨s i, apply_mem_closureAdjoinRange i⟩ : Kc)) (hs1 i)
  have hbound : ∀ (f : ℕ) (b : Fin f → residueField Ω), (∀ i, b i ∈ residueSubfield adjoinThetaSubfield) →
      IsMvPolyIndependent (residueSubfield K₀) (residueFamily s) b → f ≤ n := by
    intro f b hb hbI
    choose z hzT hz1 hzb using hb
    have := card_le_natDegree_minpoly_of_isResidueMvPolyIndependent hG hs1 hint z hzT hz1 (by
      have : (fun i => residue (z i)) = b := funext hzb
      rw [this]; exact hbI)
    rw [hGn]; exact this
  obtain ⟨f, b, hbL, hbI, Δ, C, hΔ, hΔp⟩ := exists_mul_mem_span_monomialExponentsLE_mul (residueSubfield K₀) (residueFamily s) p hInt (residueSubfield adjoinThetaSubfield)
    (residueSubfield_mono hK0T) hσ (fun i => residue (u i)) (fun i => residue_mem_residueSubfield (hu i) (hu1 i))
    (exists_residue_sum_prod_pow_mul_pow_eq p u hu hu1 hp0 hpb1 hpb2) (eq_zero_of_residue_sum_prod_pow_mul_pow_eq_zero p u hu1 hp0 hpb2)
    (eq_zero_of_aeval_residue_eq_zero K₀ hs1 (fun a I => ApproximateSpan.norm_coeff_le_norm_aeval hG a I)) n hbound
  have hfn : f ≤ n := hbound f b hbL hbI
  have hcount : ∀ m, n * (monomialExponentsLE e m).card ≤ f * (monomialExponentsLE e (m + (n * cG + C))).card := by
    intro m
    set w := monomialSpanFamily s t m n
    have hw := linearIndependent_monomialSpanFamily hG hγ m
    let E := Fintype.equivFin (monomialExponentsLE e m × Fin n)
    set D := Fintype.card (monomialExponentsLE e m × Fin n)
    have hw' : LinearIndependent K₀ (w ∘ E.symm) := hw.comp _ E.symm.injective
    obtain ⟨yv, hyv1, hyvo, hyvs⟩ := exists_isOrthonormalFamily_norm_eq_one_mem_span hsph honto D (w ∘ E.symm) hw'
    have hrange : Set.range (w ∘ E.symm) = Set.range w := E.symm.surjective.range_comp w
    have hry := linearIndependent_residue_of_isOrthonormalFamily hyvo (fun k => (hyv1 k).le)
    have hmem : ∀ k, Δ * residue (yv k) ∈ Submodule.span (residueSubfield K₀) (Set.range
        (fun q : (monomialExponentsLE e (m + n * cG + C)) × Fin f =>
          ((q.1 : Fin e →₀ ℕ).prod fun k d => residueFamily s k ^ d) * b q.2)) := by
      intro k
      have hyk : yv k ∈ Submodule.span K₀ (Set.range (monomialSpanFamily s t m G.natDegree)) := by
        have := hyvs k; rw [hrange] at this; exact this
      obtain ⟨hyKt, g, hgm, hgev, hgdeg⟩ := mem_adjoin_and_exists_monic_residue_root_of_norm_eq_one honto hG hs1 hGm hn0 ht hγ hti hcG (yv k) hyk (hyv1 k)
      have hx : residue (yv k) ∈ residueSubfield adjoinThetaSubfield := residue_mem_residueSubfield (by show yv k ∈ Kc⟮θ⟯; rw [← hKt]; exact hyKt) (hyv1 k).le
      exact hΔp (m + n * cG) _ hx g hgm hgev hgdeg
    have hc := card_le_of_mul_mem_span (residueSubfield K₀) _ Δ hΔ _ hry hmem
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
    have hD : D = (monomialExponentsLE e m).card * n := by simp [D, Fintype.card_prod]
    rw [hD] at hc
    rw [← add_assoc, mul_comm n, mul_comm f]; exact hc
  have hnf : n ≤ f := le_of_polynomial_growth n f (n * cG + C) e (fun m => (monomialExponentsLE e m).card) (one_le_card_monomialExponentsLE_zero e)
    (card_monomialExponentsLE_le e) hcount
  have hfeq : f = n := le_antisymm hfn hnf
  choose z hzT hz1 hzb using hbL
  have hb0 : ∀ i, b i ≠ 0 := by
    intro i h0
    have := hbI (fun k => if k = i then 1 else 0) (by
      rw [Finset.sum_eq_single i]
      · simp [h0]
      · intro k _ hk; simp [hk]
      · simp) i
    simp at this
  have hzn : ∀ i, ‖z i‖ = 1 := fun i => norm_eq_one_of_residue_ne_zero (hz1 i) (by rw [hzb]; exact hb0 i)
  refine ⟨f, z, fun i => ⟨hzT i, hzn i⟩, fun y hy => ?_⟩
  have hy1 : ∀ i, ‖y i‖ ≤ 1 := fun i => by
    have : y i = (y i - z i) + z i := by ring
    rw [this]; exact (norm_add_le_max _ _).trans (max_le (hy i).2.le (hz1 i))
  have hyb : (fun i => residue (y i)) = b := funext fun i => by
    rw [← hzb i]; exact (residue_eq_residue_iff (hy1 i) (hz1 i)).2 (hy i).2
  have hMPI : IsResidueMvPolyIndependent K₀ s (fun i => residue (y i)) := by rw [hyb]; exact hbI
  refine ⟨fun a i I => norm_coeff_le_norm_sum_mul_aeval_of_isResidueMvPolyIndependent hG hs1 y hy1 hMPI a i I, fun x hx => ?_⟩
  have hli := linearIndependent_of_isResidueMvPolyIndependent hG hs1 y hy1 hMPI
  let y' : Fin f → Kc⟮θ⟯ := fun i => ⟨y i, (hy i).1⟩
  have hli' : LinearIndependent Kc y' := LinearIndependent.of_comp (Kc⟮θ⟯).val.toLinearMap hli
  haveI := IntermediateField.adjoin.finiteDimensional hint
  have hspan := hli'.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, IntermediateField.adjoin.finrank hint, hfeq, hGn])
  have hxm : (⟨x, hx⟩ : Kc⟮θ⟯) ∈ Submodule.span Kc (Set.range y') := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 hxm
  refine ⟨c, ?_⟩
  have := congrArg (Kc⟮θ⟯).val hc
  rw [map_sum] at this
  have h2 : (Kc⟮θ⟯).val ⟨x, hx⟩ = x := rfl
  rw [h2] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; rfl

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end ResiduallyIndependentBasis

open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

theorem sphericallyComplete_of_isometry_of_surjective {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (g : A → B)
    (hg : ∀ x y, dist (g x) (g y) = dist x y) (hs : Function.Surjective g)
    (hA : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete B := by
  intro S hne hpair
  set S' : Set (A × ℝ) := {q | (g q.1, q.2) ∈ S}
  obtain ⟨⟨b, r⟩, hbr⟩ := hne
  obtain ⟨a, rfl⟩ := hs b
  have hne' : S'.Nonempty := ⟨(a, r), hbr⟩
  have hpair' : ∀ q1 ∈ S', ∀ q2 ∈ S',
      (Metric.closedBall q1.1 q1.2 ∩ Metric.closedBall q2.1 q2.2).Nonempty := by
    intro q1 h1 q2 h2
    obtain ⟨c, hc1, hc2⟩ := hpair _ h1 _ h2
    obtain ⟨a', rfl⟩ := hs c
    refine ⟨a', ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hg]; exact hc1
    · rw [Metric.mem_closedBall, ← hg]; exact hc2
  obtain ⟨x, hx⟩ := hA S' hne' hpair'
  refine ⟨g x, ?_⟩
  rw [Set.mem_iInter₂] at hx ⊢
  rintro ⟨b', r'⟩ hq
  obtain ⟨a', rfl⟩ := hs b'
  have h := hx (a', r') hq
  rw [Metric.mem_closedBall] at h ⊢
  rw [hg]; exact h

variable {M : Type u} [NormedField M] {Ω : Type u} [NormedField Ω] (ι : M →+* Ω)

attribute [local instance] Classical.propDecidable

noncomputable def pullbackPolynomial {e : ℕ} (K : Subfield M) (G : MvPolynomial (Fin e) Ω) : MvPolynomial (Fin e) M :=
  ∑ I ∈ G.support, MvPolynomial.monomial I
    (if h : G.coeff I ∈ K.map ι then (Subfield.mem_map.1 h).choose else 0)

theorem coeff_pullbackPolynomial_mem_and_map_eq {e : ℕ} (K : Subfield M) (G : MvPolynomial (Fin e) Ω) (hGK : ∀ I, G.coeff I ∈ K.map ι) :
    (∀ I, (pullbackPolynomial ι K G).coeff I ∈ K) ∧ MvPolynomial.map ι (pullbackPolynomial ι K G) = G := by
  classical
  have hc : ∀ I, (pullbackPolynomial ι K G).coeff I =
      if I ∈ G.support then (Subfield.mem_map.1 (hGK I)).choose else 0 := by
    intro I
    simp only [pullbackPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp_all
  refine ⟨fun I => ?_, MvPolynomial.ext _ _ fun I => ?_⟩
  · rw [hc]; split_ifs
    · exact (Subfield.mem_map.1 (hGK I)).choose_spec.1
    · exact K.zero_mem
  · rw [MvPolynomial.coeff_map, hc]
    split_ifs with h
    · exact (Subfield.mem_map.1 (hGK I)).choose_spec.2
    · rw [map_zero]; exact (MvPolynomial.notMem_support_iff.1 h).symm

theorem eval_map_eq_apply_eval {e : ℕ} (s : Fin e → M) (G : MvPolynomial (Fin e) M) :
    MvPolynomial.eval (fun i => ι (s i)) (MvPolynomial.map ι G) = ι (MvPolynomial.eval s G) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
