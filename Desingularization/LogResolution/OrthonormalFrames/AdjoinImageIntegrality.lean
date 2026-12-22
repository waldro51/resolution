module

public import Desingularization.LogResolution.OrthonormalFrames.InSpanOfImage

@[expose] public section

section OrthonormalFamily

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

def MonomialsOrthonormal (L : FieldTower S₀ hj w₀ E) {s : ℕ} (y : Fin s → E.Q) : Prop :=
  ∀ G : MvPolynomial (Fin s) E.Q, (∀ I, G.coeff I ∈ L.K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖

def HasOrthonormalFamily (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) (s : ℕ) : Prop :=
  ∃ y : Fin s → E.Q, (∀ l, InSpanOfImage L M (y l)) ∧ (∀ l, ‖y l‖ ≤ 1) ∧ MonomialsOrthonormal L y

theorem hasOrthonormalFamily_zero : HasOrthonormalFamily L M 0 := by
  refine ⟨Fin.elim0, fun l => l.elim0, fun l => l.elim0, fun G _ I => ?_⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  rw [MvPolynomial.eval_eq]
  by_cases h0 : G.coeff 0 = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hs : G.support = {0} := by
    ext x; rw [Subsingleton.elim x 0]; simp [h0]
  rw [hs, Finset.sum_singleton]; simp

noncomputable abbrev residueSubfield (L : FieldTower S₀ hj w₀ E) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := residueFieldOfImage L.K'.subtype

theorem isAlgebraic_residue_of_not_hasOrthonormalFamily_succ {s : ℕ} {y : Fin s → E.Q}
    (hAI : AlgebraicIndependent (residueSubfield L) (fun l => residue (y l)))
    (hon : ∀ y' : Fin (s + 1) → E.Q, (∀ l, ‖y' l‖ ≤ 1) →
      AlgebraicIndependent (residueSubfield L) (fun l => residue (y' l)) → MonomialsOrthonormal L y')
    (hyW : ∀ l, InSpanOfImage L M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hmax : ¬ HasOrthonormalFamily L M (s + 1))
    {z : E.Q} (hz : InSpanOfImage L M z) (hz1 : ‖z‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueSubfield L) (Set.range fun l => residue (y l))) (residue z) := by
  by_contra hT
  apply hmax
  have h2 : AlgebraicIndependent (residueSubfield L) (fun o : Option (Fin s) => o.elim (residue z) fun l => residue (y l)) :=
    AlgebraicIndependent.option_iff.2 ⟨hAI, hT⟩
  set y' : Fin (s + 1) → E.Q := Fin.snoc y z
  have hres : (fun l => residue (y' l)) =
      (fun o : Option (Fin s) => o.elim (residue z) fun l => residue (y l)) ∘ finSuccEquiv' (Fin.last s) := by
    funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [y', finSuccEquiv'_at]
    · simp [y', finSuccEquiv'_last_apply_castSucc]
  have h3 : AlgebraicIndependent (residueSubfield L) (fun l => residue (y' l)) := by
    rw [hres]; exact h2.comp _ (finSuccEquiv' (Fin.last s)).injective
  have hy' : ∀ l, ‖y' l‖ ≤ 1 := fun l => Fin.lastCases (by simpa [y'] using hz1)
    (fun i => by simpa [y'] using hy i) l
  refine ⟨y', fun l => Fin.lastCases (by simpa [y'] using hz) (fun i => by simpa [y'] using hyW i) l,
    hy', hon y' hy' h3⟩
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end OrthonormalFamily

section AdjoinImageIntegrality

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

theorem residue_sum {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {ι' : Type*} (s : Finset ι')
    (f : ι' → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self a s))
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
          fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

noncomputable abbrev adjoinImage (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) : Subalgebra L.K' E.Q :=
  Algebra.adjoin L.K' (Set.range fun g : M => L.η g)

theorem inSpanOfImage_of_mem_adjoinImage {x : E.Q} (hx : x ∈ adjoinImage L M) : InSpanOfImage L M x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact InSpanOfImage.pointEmbedding g
  | algebraMap c => exact InSpanOfImage.of_mem_baseField c.2
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem isIntegral_adjoinImage_of_mem_firstVarsField {a : E.Q} (ha : a ∈ L.Kj) : IsIntegral (adjoinImage L M) a := by
  obtain ⟨f, hf, hfK, hfa⟩ := exists_eval_eq_zero_of_mem_firstVarsField a ha
  obtain ⟨f₀, hf₀⟩ : f ∈ lifts (algebraMap L.K' E.Q) :=
    (lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, hfK i⟩, rfl⟩
  have halg : IsAlgebraic L.K' a := by
    refine ⟨f₀, fun h0 => hf ?_, ?_⟩
    · rw [← hf₀]; simp [h0]
    · rw [aeval_def, eval₂_eq_eval_map]
      have : f₀.map (algebraMap L.K' E.Q) = f := hf₀
      rw [this, hfa]
  exact (isAlgebraic_iff_isIntegral.1 halg).tower_top

theorem isIntegral_adjoinImage_sum_mul_pointEmbedding {r : ℕ} (A : Fin r → E.Q) (hA : ∀ l, A l ∈ L.Kj) (g : Fin r → M) :
    IsIntegral (adjoinImage L M) (∑ l, A l * L.η (g l)) :=
  IsIntegral.sum _ fun l _ => (isIntegral_adjoinImage_of_mem_firstVarsField (hA l)).mul
    (by
      have : L.η (g l) = algebraMap (adjoinImage L M) E.Q ⟨L.η (g l), Algebra.subset_adjoin ⟨g l, rfl⟩⟩ := rfl
      rw [this]; exact isIntegral_algebraMap)

theorem isAlgebraic_residue_of_isIntegral (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} {y : Fin s → E.Q}
    (hW : ∀ z, InSpanOfImage L M z → ‖z‖ ≤ 1 →
      IsAlgebraic (Algebra.adjoin (residueSubfield L) (Set.range fun l => residue (y l))) (residue z))
    {v : E.Q} (hint : IsIntegral (adjoinImage L M) v) (hv1 : ‖v‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueSubfield L) (Set.range fun l => residue (y l))) (residue v) := by
  classical
  obtain ⟨f, hmon, hf⟩ := hint
  set d := f.natDegree
  let w : Fin (d + 1) → E.Q := fun i => (f.coeff i : E.Q)
  have hne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := Finset.univ_nonempty
  set μ := Finset.univ.sup' hne (fun i => ‖w i‖) with hμ
  have hwd : ‖w (Fin.last d)‖ = 1 := by
    simp only [w, Fin.val_last]; rw [hmon.coeff_natDegree]; simp
  have hμ1 : 1 ≤ μ := hwd ▸ Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ _)
  obtain ⟨c, hcK, hc⟩ := hv μ (by linarith)
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hc; linarith
  let u : Fin (d + 1) → E.Q := fun i => c⁻¹ * w i
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    simp only [u, norm_mul, norm_inv, hc]
    rw [inv_mul_le_iff₀ (by linarith)]; simpa using Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ i)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖w i‖)
  have hu0 : ‖u i0‖ = 1 := by
    simp only [u, norm_mul, norm_inv, hc, ← hi0, ← hμ]; field_simp
  have huW : ∀ i, InSpanOfImage L M (u i) := fun i => InSpanOfImage.baseField_mul (L.K'.inv_mem hcK) (inSpanOfImage_of_mem_adjoinImage (f.coeff i).2)
  have hsum : ∑ i : Fin (d + 1), u i * v ^ (i : ℕ) = 0 := by
    have h1 : ∑ i : Fin (d + 1), w i * v ^ (i : ℕ) = 0 := by
      rw [← hf, eval₂_eq_sum_range, Finset.sum_range (fun i => algebraMap (adjoinImage L M) E.Q (f.coeff i) * v ^ i)]
      rfl
    simp only [u, mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  have hres : ∑ i : Fin (d + 1), residue (u i) * residue v ^ (i : ℕ) = 0 := by
    have hn : ∀ i, ‖u i * v ^ (i : ℕ)‖ ≤ 1 := fun i => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (hu1 i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hv1)
    rw [← residue_zero, ← hsum, residue_sum _ _ fun i _ => hn i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hu1 i) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1), residue_pow hv1]
  set s' : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := Set.range (fun l => residue (y l)) ∪ Set.range (fun i => residue (u i))
  have hmem : ∀ i, residue (u i) ∈ Algebra.adjoin (residueSubfield L) s' := fun i =>
    Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  let Pa : (Algebra.adjoin (residueSubfield L) s')[X] := ∑ i : Fin (d + 1), C ⟨residue (u i), hmem i⟩ * X ^ (i : ℕ)
  have hPa : Pa ≠ 0 := by
    intro h0
    have := congrArg (fun f => AddMonoidAlgebra.coeff f (i0 : ℕ)) h0
    simp only [Pa, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun k _ hk => if_neg (fun h => hk (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    have h2 : residue (u i0) = 0 := congrArg Subtype.val this
    rw [residue_eq_zero_iff (hu1 i0), hu0] at h2
    exact lt_irrefl _ h2
  have halg : IsAlgebraic (Algebra.adjoin (residueSubfield L) s') (residue v) := by
    refine ⟨Pa, hPa, ?_⟩
    simp only [Pa, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    exact hres
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun x hx => ?_) halg
  rcases hx.1 with ⟨l, rfl⟩ | ⟨i, rfl⟩
  · exact absurd ⟨l, rfl⟩ hx.2
  · exact hW _ (huW i) (hu1 i)
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end AdjoinImageIntegrality
