module

public import Desingularization.LogResolution.OrthonormalFrames.SeriesEvaluationSubring

@[expose] public section

section BoundedPointExtension

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m : ℕ}

def IsBoundedPointExtending (i : P →+* Q) (K' : Subfield P) (A : Subring P) (hKA : ∀ x ∈ K', x ∈ A)
    (w : Fin m → P) (hwA : ∀ l, w l ∈ A) (ω : Fin m → Q) (χ : A →+* Q) : Prop :=
  (∀ a, ‖χ a‖ ≤ ‖(a : P)‖) ∧ (∀ x (hx : x ∈ K'), χ ⟨x, hKA x hx⟩ = i x) ∧
    ∀ l, χ ⟨w l, hwA l⟩ = ω l

lemma isBoundedPointExtending_apply_evalTsum {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {χ : A →+* Q} (hχ : IsBoundedPointExtending i K' A hKA w hwA ω χ)
    {c : MvPowerSeries (Fin m) P} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K')
    (h : Desingularization.NonarchimedeanAnalysis.evalTsum w c ∈ A) : χ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, h⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i c) := by
  have key := map_evalTsum_of_mem_subring hAc χ hχ.1 hw hwA hc (fun I => hKA _ (hcK I))
  rw [show (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, h⟩ : A) = ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, evalTsum_mem_of_isClosed hAc hw hwA hc (fun I => hKA _ (hcK I))⟩
    from rfl, key]
  congr 1
  · funext l
    exact hχ.2.2 l
  · ext I
    rw [coeff_mapSubringCoeffs, coeff_map]
    exact hχ.2.1 _ (hcK I)

lemma apply_eq_evalTsum_of_memTateAlgebra {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {χ : A →+* Q} (hχ : IsBoundedPointExtending i K' A hKA w hwA ω χ) {ρ : ℝ} {y : P}
    (hy : MemTateAlgebra K' w ρ y) (h : y ∈ A) :
    χ ⟨y, h⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (Classical.choose hy)) := by
  obtain ⟨hc, hcK, he⟩ := Classical.choose_spec hy
  have h' : Desingularization.NonarchimedeanAnalysis.evalTsum w (Classical.choose hy) ∈ A := by
    rw [he]
    exact h
  rw [show (⟨y, h⟩ : A) = ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (Classical.choose hy), h'⟩ from Subtype.ext he.symm]
  exact isBoundedPointExtending_apply_evalTsum hAc hw hχ hc (fun I => (hcK I).1) h'

lemma ringHom_ext_of_apply_basis_eq {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {s : ℕ} {b : Fin s → P} (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    {χ₁ χ₂ : A →+* Q} (h₁ : IsBoundedPointExtending i K' A hKA w hwA ω χ₁) (h₂ : IsBoundedPointExtending i K' A hKA w hwA ω χ₂)
    (hb : ∀ j, χ₁ ⟨b j, hbA j⟩ = χ₂ ⟨b j, hbA j⟩) : χ₁ = χ₂ := by
  ext ⟨a, ha⟩
  obtain ⟨c, hc, hac⟩ := hspan a ha
  have hcA : ∀ j, c j ∈ A := fun j => by
    obtain ⟨hr, hK, he⟩ := Classical.choose_spec (hc j)
    exact he ▸ evalTsum_mem_of_isClosed hAc hw hwA hr (fun I => hKA _ (hK I).1)
  have e : (⟨a, ha⟩ : A) = ∑ j, (⟨c j, hcA j⟩ : A) * ⟨b j, hbA j⟩ := by
    apply Subtype.ext
    simp [hac]
  rw [e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hb j, apply_eq_evalTsum_of_memTateAlgebra hAc hw h₁ (hc j), apply_eq_evalTsum_of_memTateAlgebra hAc hw h₂ (hc j)]

end

section
open Polynomial
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m : ℕ}

noncomputable def evalCoeffPolynomial (i : P →+* Q) (ω : Fin m → Q) (d : ℕ)
    (mk : ℕ → MvPowerSeries (Fin m) P) : Q[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk k))) * Polynomial.X ^ k

lemma evalCoeffPolynomial_ne_zero (i : P →+* Q) (ω : Fin m → Q) {d : ℕ} {mk : ℕ → MvPowerSeries (Fin m) P}
    (h : mk d = 1) : evalCoeffPolynomial i ω d mk ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => Polynomial.coeff p d) h0
  simp [evalCoeffPolynomial, h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one] at hc

lemma isRoot_evalCoeffPolynomial_apply {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {χ : A →+* Q} (hχ : IsBoundedPointExtending i K' A hKA w hwA ω χ) {y : P} (hyA : y ∈ A)
    {d : ℕ} {mk : ℕ → MvPowerSeries (Fin m) P}
    (hmk : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1)
    (hrel : ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * y ^ j = 0) :
    (evalCoeffPolynomial i ω d mk).IsRoot (χ ⟨y, hyA⟩) := by
  have he : ∀ k, Desingularization.NonarchimedeanAnalysis.evalTsum w (mk k) ∈ A := fun k =>
    evalTsum_mem_of_isClosed hAc hw hwA (hmk k).1 (fun I => hKA _ ((hmk k).2 I).1)
  have e : (∑ k ∈ Finset.range (d + 1), (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk k), he k⟩ : A) * ⟨y, hyA⟩ ^ k) = 0 := by
    apply Subtype.ext
    simpa using hrel
  have hs := congrArg χ e
  rw [map_sum, map_zero] at hs
  simp only [map_mul, map_pow] at hs
  show Polynomial.eval _ _ = 0
  simp only [evalCoeffPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [isBoundedPointExtending_apply_evalTsum hAc hw hχ (hmk k).1 (fun I => ((hmk k).2 I).1)]

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end BoundedPointExtension

section SeparatingBoundedPoints

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_mem_unitBall_separating_boundedPoints {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m s : ℕ}
    (i : P →+* Q) (K' : Subfield P) (A : Subring P) (hAc : IsClosed (A : Set P))
    (hKA : ∀ x ∈ K', x ∈ A) (hK'onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (w : Fin m → P) (hwA : ∀ l, w l ∈ A) (hw : ∀ l, ‖w l‖ ≤ 1)
    (b : Fin s → P) (hbA : ∀ j, b j ∈ A) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (hμ : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ (d : ℕ) (mk : ℕ → MvPowerSeries (Fin m) P),
      (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧ mk d = 1 ∧
      ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * y ^ j = 0)
    (ω : Fin m → Q) :
    ∃ (y : P) (hy : y ∈ A), ‖y‖ ≤ 1 ∧ ∀ χ₁ χ₂ : A →+* Q,
      (∀ a, ‖χ₁ a‖ ≤ ‖(a : P)‖) → (∀ a, ‖χ₂ a‖ ≤ ‖(a : P)‖) →
      (∀ x (hx : x ∈ K'), χ₁ ⟨x, hKA x hx⟩ = i x) → (∀ x (hx : x ∈ K'), χ₂ ⟨x, hKA x hx⟩ = i x) →
      (∀ l, χ₁ ⟨w l, hwA l⟩ = ω l) → (∀ l, χ₂ ⟨w l, hwA l⟩ = ω l) →
      χ₁ ⟨y, hy⟩ = χ₂ ⟨y, hy⟩ → χ₁ = χ₂ := by
  classical
  choose d mk hmk hmk1 hrel using fun j => hμ (b j) (hbA j) (hb j)
  set V : Set (Fin s → Q) := Set.pi Set.univ (fun j => {x | (evalCoeffPolynomial i ω (d j) (mk j)).IsRoot x})
    with hV
  have hVf : V.Finite :=
    Set.Finite.pi fun j => Polynomial.finite_setOfPred_isRoot (evalCoeffPolynomial_ne_zero i ω (hmk1 j))
  let D : (Fin s → Q) → (Fin s → Q) → Polynomial Q := fun u u' =>
    ∑ j, Polynomial.C (u j - u' j) * Polynomial.X ^ (j : ℕ)
  have hD : ∀ u u', u ≠ u' → D u u' ≠ 0 := by
    intro u u' hne h0
    apply hne; funext j
    have := congrArg (fun p => Polynomial.coeff p (j : ℕ)) h0
    simp only [D, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Polynomial.coeff_zero] at this
    simpa [sub_eq_zero] using this
  set B : Set Q := ⋃ u ∈ V, ⋃ u' ∈ V, {x | u ≠ u' ∧ (D u u').IsRoot x} with hB
  have hBf : B.Finite := hVf.biUnion fun u _ => hVf.biUnion fun u' _ => by
    by_cases h : u = u'
    · simp [h]
    · exact (Polynomial.finite_setOfPred_isRoot (hD u u' h)).subset fun x hx => hx.2
  have hSinf : {x : P | x ∈ K' ∧ ‖x‖ ≤ 1}.Infinite := by
    intro hS
    apply Set.Icc_infinite (zero_lt_one' ℝ)
    refine (hS.image (fun x : P => ‖x‖)).subset ?_
    rintro r ⟨h0, h1⟩
    obtain ⟨x, hx, hxr⟩ := hK'onto r h0
    exact ⟨x, ⟨hx, hxr ▸ h1⟩, hxr⟩
  have hiS := hSinf.image i.injective.injOn
  obtain ⟨_, ⟨t, ⟨htK, ht1⟩, rfl⟩, htB⟩ := (hiS.sdiff hBf).nonempty
  have htA := hKA t htK
  have hyA : ∑ j : Fin s, t ^ (j : ℕ) * b j ∈ A :=
    A.sum_mem fun j _ => A.mul_mem (A.pow_mem htA _) (hbA j)
  refine ⟨∑ j : Fin s, t ^ (j : ℕ) * b j, hyA, ?_, ?_⟩
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ht1) (norm_nonneg _) (hb j)
  · intro χ₁ χ₂ a1 a2 k1 k2 w1 w2 hy
    have g1 : IsBoundedPointExtending i K' A hKA w hwA ω χ₁ := ⟨a1, k1, w1⟩
    have g2 : IsBoundedPointExtending i K' A hKA w hwA ω χ₂ := ⟨a2, k2, w2⟩
    have hv : ∀ χ, IsBoundedPointExtending i K' A hKA w hwA ω χ → (fun j => χ ⟨b j, hbA j⟩) ∈ V :=
      fun χ hχ j _ => isRoot_evalCoeffPolynomial_apply hAc hw hχ (hbA j) (hmk j) (hrel j)
    have hval : ∀ χ : A →+* Q, IsBoundedPointExtending i K' A hKA w hwA ω χ → ∀ h,
        χ ⟨∑ j : Fin s, t ^ (j : ℕ) * b j, h⟩ = ∑ j : Fin s, i t ^ (j : ℕ) * χ ⟨b j, hbA j⟩ := by
      intro χ hχ h
      have e : (⟨∑ j : Fin s, t ^ (j : ℕ) * b j, h⟩ : A) =
          ∑ j : Fin s, (⟨t, htA⟩ : A) ^ (j : ℕ) * ⟨b j, hbA j⟩ := by
        apply Subtype.ext; simp
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hχ.2.1 t htK]
    have hvv : (fun j => χ₁ ⟨b j, hbA j⟩) = (fun j => χ₂ ⟨b j, hbA j⟩) := by
      by_contra hne
      apply htB
      refine Set.mem_biUnion (hv χ₁ g1) (Set.mem_biUnion (hv χ₂ g2) ⟨hne, ?_⟩)
      show Polynomial.eval _ _ = 0
      have := congrArg₂ (· - ·) (hval χ₁ g1 hyA) (hval χ₂ g2 hyA)
      simp only [hy, sub_self] at this
      simp only [D, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact ringHom_ext_of_apply_basis_eq hAc hw hbA hspan g1 g2 fun j => congrFun hvv j

end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end SeparatingBoundedPoints
