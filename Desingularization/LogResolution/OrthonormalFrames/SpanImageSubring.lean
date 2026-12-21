module

public import Desingularization.LogResolution.OrthonormalFrames.SpanRangeSubring
public import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation

@[expose] public section

section ClosedGeneratedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ}

def closedGeneratedSubring (T : UltrametricSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma isClosed_closedGeneratedSubring (T : UltrametricSetting p η n n' j) : IsClosed (closedGeneratedSubring T : Set P) :=
  Subring.isClosed_topologicalClosure _

lemma mem_closedGeneratedSubring_of_mem_coeffField (T : UltrametricSetting p η n n' j) : ∀ c ∈ T.K', c ∈ closedGeneratedSubring T := fun c hc =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hc))

variable [CompleteSpace P] [CharP P p]

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end ClosedGeneratedSubring

section SpanImageSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {M : ℕ}

lemma norm_ofPolynomial_sum_C_mul_X_le (c : Fin M → F) {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ∀ a, ‖c a‖ ≤ ρ) :
    ‖(ofPolynomial (∑ a, MvPolynomial.C (c a) * MvPolynomial.X a) : TateAlgebra (Fin M) F)‖ ≤ ρ := by
  classical
  rw [norm_eq_supNorm, toSeries_ofPolynomial]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun I => ?_
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
  split_ifs
  · rw [mul_one]; exact hc a
  · rw [mul_zero, norm_zero]; exact hρ

lemma eval₂_sum_C_mul_X {E : Type u} [CommRing E] (ι : F →+* E) (x : Fin M → E) (c : Fin M → F) :
    MvPolynomial.eval₂ ι x (∑ a, MvPolynomial.C (c a) * MvPolynomial.X a) = ∑ a, ι (c a) * x a := by
  simp [MvPolynomial.eval₂_sum]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma exists_mvPolynomial_bounded_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (z : P) (hz : z ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    ∃ Q : MvPolynomial (Fin M) T.K', MvPolynomial.eval₂ T.K'.subtype
      (fun a => ∑ l, A a l * η (h l)) Q = z ∧ ‖(ofPolynomial Q : TateAlgebra (Fin M) T.K')‖ ≤ ‖z‖ := by
  obtain ⟨c, hc, rfl⟩ := exists_bounded_coords_of_isOrthonormalFlagBasis T hOrthonormalFlag z hz
  refine ⟨∑ a, MvPolynomial.C (⟨c a, (hc a).1⟩ : T.K') * MvPolynomial.X a, ?_, ?_⟩
  · rw [eval₂_sum_C_mul_X]; rfl
  · exact norm_ofPolynomial_sum_C_mul_X_le _ (norm_nonneg _) fun a => (hc a).2

def spanImageSubring (T : UltrametricSetting p η n n' j) (S : Subring K) : Subring P where
  carrier := Submodule.span T.K' (η '' S)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g', hg', rfl⟩ := hy
        exact Submodule.subset_span ⟨g * g', S.mul_mem hg hg', map_mul η g g'⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, S.one_mem, map_one η⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  neg_mem' := Submodule.neg_mem _

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end SpanImageSubring
