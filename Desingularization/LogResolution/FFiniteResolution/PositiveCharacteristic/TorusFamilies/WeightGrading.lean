module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Basic
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

section TranscendentalPowers

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerWeightGradings

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem eq_zero_of_sum_eq_zero_of_iSupIndep {ι : Type*} [DecidableEq ι] {p : ι → Submodule k K} (hp : iSupIndep p)
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, w i ∈ p i) (h0 : ∑ i ∈ s, w i = 0) :
    ∀ i ∈ s, w i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h0
    have hrest : ∑ i ∈ s, w i ∈ ⨆ (j) (_ : j ≠ a), p j := by
      refine Submodule.sum_mem _ (fun j hj => ?_)
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hja (hw j (Finset.mem_insert_of_mem hj)))
    have hwa : w a = -∑ i ∈ s, w i := eq_neg_of_add_eq_zero_left h0
    have ha0 : w a = 0 := by
      have h1 : w a ∈ ⨆ (j) (_ : j ≠ a), p j := by rw [hwa]; exact Submodule.neg_mem _ hrest
      exact (Submodule.disjoint_def.1 (hp a)) _ (hw a (Finset.mem_insert_self a s)) h1
    have hs0 : ∑ i ∈ s, w i = 0 := by rw [ha0, zero_add] at h0; exact h0
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ha0
    · exact ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)) hs0 i hi

theorem mul_mem_iSup_of_mul_mem {ι : Type*} [Add ι] {p : ι → Submodule k K}
    (hmul : ∀ l l' x y, x ∈ p l → y ∈ p l' → x * y ∈ p (l + l')) :
    ∀ x y, x ∈ ⨆ l, p l → y ∈ ⨆ l, p l → x * y ∈ ⨆ l, p l := by
  intro x y hx hy
  induction hx using Submodule.iSup_induction' with
  | mem l x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem l' y hy => exact Submodule.mem_iSup_of_mem (l + l') (hmul l l' x y hx hy)
    | zero => simp
    | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | zero => simp
  | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'

theorem exists_div_eq_of_subset_subfieldClosure (S : Subalgebra k K) (T : Set K) (hT : IntermediateField.adjoin k T = ⊤)
    (hTS : T ⊆ Subfield.closure (S : Set K)) :
    ∀ x : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b := by
  intro x
  let E : IntermediateField k K := (Subfield.closure (S : Set K)).toIntermediateField (fun r => by
    apply Subfield.subset_closure
    exact S.algebraMap_mem r)
  have hx : x ∈ E := by
    have : IntermediateField.adjoin k T ≤ E := IntermediateField.adjoin_le_iff.2 hTS
    exact this (hT ▸ IntermediateField.mem_top)
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hcl : ∀ w ∈ Subring.closure (S : Set K), w ∈ S := fun w hw =>
    (Subring.closure_le (t := S.toSubring)).2 (fun u hu => hu) hw
  by_cases hz0 : z = 0
  · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [hz0]⟩
  · exact ⟨y, hcl y hy, z, hcl z hz, hz0, rfl⟩
end

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem linearIndependent_zpow_of_transcendental (μ : K) (hμ : Transcendental F μ) : LinearIndependent F (fun n : ℤ => μ ^ n) := by
  classical
  have hμ0 : μ ≠ 0 := fun h => hμ (h ▸ isAlgebraic_zero)
  rw [linearIndependent_iff']
  intro s g hg i hi
  let m : ℕ := ∑ j ∈ s, j.natAbs
  have hm : ∀ j ∈ s, 0 ≤ j + m := by
    intro j hj
    have : (j.natAbs : ℤ) ≤ m := by
      exact_mod_cast Finset.single_le_sum (f := fun j : ℤ => j.natAbs) (fun _ _ => Nat.zero_le _) hj
    omega
  let φ : ℤ → ℕ := fun j => (j + m).toNat
  have hφ : ∀ j ∈ s, ((φ j : ℕ) : ℤ) = j + m := fun j hj => Int.toNat_of_nonneg (hm j hj)
  let P : Polynomial F := ∑ j ∈ s, Polynomial.monomial (φ j) (g j)
  have hP : Polynomial.aeval μ P = 0 := by
    have : Polynomial.aeval μ P = μ ^ (m : ℤ) * ∑ j ∈ s, g j • μ ^ j := by
      simp only [P, map_sum, Polynomial.aeval_monomial, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Algebra.smul_def, ← zpow_natCast, hφ j hj, zpow_add₀ hμ0]
      ring
    rw [this, hg, mul_zero]
  have hP0 : P = 0 := by
    by_contra hne
    exact hμ ⟨P, hne, hP⟩
  have hc := congrArg (fun q => AddMonoidAlgebra.coeff q (φ i)) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j hj hji
    have : φ j ≠ φ i := by
      intro h
      have h2 := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [hφ j hj, hφ i hi] at h2
      exact hji (by omega)
    simp [this]
  · intro h; exact absurd hi h
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerWeightGradings

end TranscendentalPowers

section PowerWeightGrading

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerWeightGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem exists_div_eq_iSup_of_subset_subfieldClosure {ι : Type*} [AddZeroClass ι] (p : ι → Submodule k K) (h1 : (1 : K) ∈ p 0)
    (hmul : ∀ l l' x y, x ∈ p l → y ∈ p l' → x * y ∈ p (l + l')) (T : Set K)
    (hT : IntermediateField.adjoin k T = ⊤)
    (hTS : T ⊆ Subfield.closure (((⨆ l, p l).toSubalgebra (Submodule.mem_iSup_of_mem 0 h1)
      (mul_mem_iSup_of_mul_mem hmul)) : Set K)) :
    ∀ x : K, ∃ a ∈ ⨆ l, p l, ∃ b ∈ ⨆ l, p l, b ≠ 0 ∧ x = a / b :=
  exists_div_eq_of_subset_subfieldClosure _ T hT hTS

theorem iSupIndep_restrictScalars {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {ι : Type*} {p : ι → Submodule F K} (hp : iSupIndep p) :
    iSupIndep (fun j => (p j).restrictScalars k) := by
  intro j
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (l) (_ : l ≠ j), (p l).restrictScalars k) ≤ (⨆ (l) (_ : l ≠ j), p l).restrictScalars k :=
    iSup₂_le fun l hl => Submodule.restrictScalars_mono k (le_iSup₂ (f := fun l (_ : l ≠ j) => p l) l hl)
  exact (Submodule.disjoint_def.1 (hp j)) x hx (hle hx')
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def powWeightPiece (i : K →ₐ[k] K') (μ : K') (n : ℤ) : Submodule k K' :=
  (Submodule.span i.fieldRange {μ ^ n}).restrictScalars k

theorem mem_powWeightPiece_iff (i : K →ₐ[k] K') (μ : K') (n : ℤ) (x : K') : x ∈ powWeightPiece i μ n ↔ HasWeight i μ n x := by
  unfold powWeightPiece HasWeight
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 a.2
    exact ⟨g, by rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hg]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨i g, AlgHom.mem_fieldRange.2 ⟨g, rfl⟩⟩, ?_⟩
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

variable (i : K →ₐ[k] K') (μ : K')

theorem mul_mem_powWeightPiece (hμ0 : μ ≠ 0) (a b : ℤ) (x y : K') (hx : x ∈ powWeightPiece i μ a) (hy : y ∈ powWeightPiece i μ b) :
    x * y ∈ powWeightPiece i μ (a + b) := by
  rw [mem_powWeightPiece_iff] at *
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ0]; ring⟩

theorem inv_mem_powWeightPiece (a : ℤ) (x : K') (hx : x ∈ powWeightPiece i μ a) : x⁻¹ ∈ powWeightPiece i μ (-a) := by
  rw [mem_powWeightPiece_iff] at *
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem one_mem_powWeightPiece : (1 : K') ∈ powWeightPiece i μ 0 := by
  rw [mem_powWeightPiece_iff]; exact ⟨1, by simp⟩

theorem iSupIndep_powWeightPiece (hμ : Transcendental i.fieldRange μ) : iSupIndep (powWeightPiece i μ) :=
  iSupIndep_restrictScalars (linearIndependent_zpow_of_transcendental μ hμ).iSupIndep_span_singleton

theorem ne_zero_of_transcendental (hμ : Transcendental i.fieldRange μ) : μ ≠ 0 := fun h => hμ (h ▸ isAlgebraic_zero)

noncomputable def powGrading (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) : TorusGrading k K' 1 where
  pc l := powWeightPiece i μ (l 0)
  one := one_mem_powWeightPiece i μ
  mul l l' x y hx hy := mul_mem_powWeightPiece i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy
  inv l x hx := inv_mem_powWeightPiece i μ _ x hx
  indep := (iSupIndep_powWeightPiece i μ hμ).comp (f := fun l : Fin 1 → ℤ => l 0) (fun l l' h => funext fun j => by
    rw [Subsingleton.elim j 0]; exact h)
  frac := by
    refine exists_div_eq_iSup_of_subset_subfieldClosure (fun l : Fin 1 → ℤ => powWeightPiece i μ (l 0)) (one_mem_powWeightPiece i μ)
      (fun l l' x y hx hy => mul_mem_powWeightPiece i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy) _ hgen ?_
    rintro x hx
    apply Subfield.subset_closure
    rcases hx with ⟨g, rfl⟩ | ⟨_, rfl⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 0) ?_
      rw [mem_powWeightPiece_iff]; exact ⟨g, by simp⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 1) ?_
      rw [mem_powWeightPiece_iff]; exact ⟨1, by simp⟩

theorem powGrading_component (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) (l : Fin 1 → ℤ) :
    ((powGrading i μ hμ hgen).pc l : Set K') = {x | HasWeight i μ (l 0) x} := by
  ext x; exact mem_powWeightPiece_iff i μ (l 0) x
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerWeightGradings

end PowerWeightGrading

section WeightComponents

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerWeightGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_hasWeight_of_mem_component (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) (hc : IsCubeOneVariable A B i μ N)
    (L : Fin B.j → ℤ) (x : B.K) (hx : x ∈ B.F.G.pc L) : ∃ e : ℤ, HasWeight i μ e x := by
  classical
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hμ0 : μ ≠ 0 := ne_zero_of_transcendental i μ hμ
  obtain ⟨σ, hσ⟩ := hc.wt
  set b0 : Fin B.j := σ.symm (Sum.inr ()) with hb0
  let V : (Fin B.j → ℤ) → Submodule k B.K := fun M => B.F.G.pc M ⊓ powWeightPiece i μ (M b0)
  have hVmul : ∀ M M' x y, x ∈ V M → y ∈ V M' → x * y ∈ V (M + M') := fun M M' x y hx hy =>
    ⟨B.F.G.mul M M' x y hx.1 hy.1, mul_mem_powWeightPiece i μ hμ0 _ _ x y hx.2 hy.2⟩
  have hV1 : (1 : B.K) ∈ V 0 := ⟨B.F.G.one, one_mem_powWeightPiece i μ⟩
  have gens : ∀ l (e : ℤ) f, f ∈ A.F.G.pc l →
      i f * μ ^ e ∈ V (fun b => Sum.elim l (fun _ : Unit => e) (σ b)) := by
    intro l e f hf
    have h := hσ l (fun _ => e) f hf
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    refine ⟨h, (mem_powWeightPiece_iff i μ _ _).2 ⟨f, ?_⟩⟩
    simp [hb0]
  have hiW : ∀ c ∈ ⨆ l, A.F.G.pc l, i c ∈ ⨆ M, V M := by
    intro c hc
    induction hc using Submodule.iSup_induction' with
    | mem l c hc => exact Submodule.mem_iSup_of_mem _ (by simpa using gens l 0 c hc)
    | zero => simp
    | add c c' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  have hfr := exists_div_eq_iSup_of_subset_subfieldClosure V hV1 hVmul _ hc.gen (by
    rintro _ (⟨g, rfl⟩ | ⟨_, rfl⟩)
    · obtain ⟨c, hc, d, hd, -, rfl⟩ := A.F.G.frac g
      rw [map_div₀]
      exact Subfield.div_mem _ (Subfield.subset_closure (hiW c hc))
        (Subfield.subset_closure (hiW d hd))
    · exact Subfield.subset_closure
        (Submodule.mem_iSup_of_mem _ (by simpa using gens 0 1 1 A.F.G.one)))
  obtain ⟨y, hy, z, hz, hz0, hxyz⟩ := hfr x
  have hxz : x * z = y := by rw [hxyz, div_mul_cancel₀ _ hz0]
  obtain ⟨zf, hzf, hzs⟩ := (Submodule.mem_iSup_iff_exists_finsupp V z).1 hz
  obtain ⟨yf, hyf, hys⟩ := (Submodule.mem_iSup_iff_exists_finsupp V y).1 hy
  let u : Finset (Fin B.j → ℤ) := zf.support ∪ yf.support.image (fun N => N - L)
  have hw : ∀ M ∈ u, x * zf M - yf (L + M) ∈ B.F.G.pc (L + M) := fun M _ =>
    Submodule.sub_mem _ (B.F.G.mul L M x _ hx (hzf M).1) (hyf (L + M)).1
  have hzu : ∑ M ∈ u, zf M = z := by
    rw [← hzs, Finsupp.sum]
    symm
    refine Finset.sum_subset Finset.subset_union_left (fun M _ hM => ?_)
    simpa using hM
  have hyu : ∑ M ∈ u, yf (L + M) = y := by
    rw [← hys, Finsupp.sum]
    have h1 : ∑ M ∈ yf.support.image (fun N => N - L), yf (L + M) = ∑ N ∈ yf.support, yf N := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      exact Finset.sum_congr rfl (fun N _ => by rw [add_sub_cancel])
    rw [← h1]
    symm
    refine Finset.sum_subset Finset.subset_union_right (fun M _ hM => ?_)
    by_contra hne
    apply hM
    refine Finset.mem_image.2 ⟨L + M, Finsupp.mem_support_iff.2 hne, by simp⟩
  have hsum : ∑ M ∈ u, (x * zf M - yf (L + M)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzu, hyu, hxz, sub_self]
  have hind := eq_zero_of_sum_eq_zero_of_iSupIndep (p := fun M => B.F.G.pc (L + M))
    (B.F.G.indep.comp (f := fun M => L + M) (add_right_injective L)) u _ hw hsum
  obtain ⟨M0, hM0⟩ : zf.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    apply hz0
    rw [← hzs, hne, Finsupp.sum_zero_index]
  have hzM0 : zf M0 ≠ 0 := Finsupp.mem_support_iff.1 hM0
  have heq : x * zf M0 = yf (L + M0) := sub_eq_zero.1 (hind M0 (Finset.mem_union_left _ hM0))
  have h1 : x * zf M0 ∈ powWeightPiece i μ ((L + M0) b0) := heq ▸ (hyf (L + M0)).2
  have h2 := inv_mem_powWeightPiece i μ _ _ (hzf M0).2
  have h3 := mul_mem_powWeightPiece i μ hμ0 _ _ _ _ h1 h2
  rw [mul_assoc, mul_inv_cancel₀ hzM0, mul_one] at h3
  have he : (L + M0) b0 + -M0 b0 = L b0 := by simp
  rw [he, mem_powWeightPiece_iff] at h3
  exact ⟨_, h3⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerWeightGradings

end WeightComponents

section WeightGrading

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem weightGradingExists : WeightGradingExists k := by
  intro A B i μ N hc
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  refine ⟨PowerWeightGradings.powGrading i μ hμ hc.gen, PowerWeightGradings.powGrading_component i μ hμ hc.gen, ?_⟩
  intro L x hx
  exact PowerWeightGradings.exists_hasWeight_of_mem_component A B i μ N hc L x hx
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WeightGrading
