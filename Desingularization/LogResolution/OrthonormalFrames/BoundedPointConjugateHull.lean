module

public import Desingularization.LogResolution.OrthonormalFrames.IntegralPointsOfRoots
public import Desingularization.LogResolution.OrthonormalFrames.SeriesEvaluationSubring
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
public import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap

@[expose] public section

section SeparatingBoundedPoints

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
  have hc := congrArg (fun p => AddMonoidAlgebra.coeff p d) h0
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
    have := congrArg (fun p => AddMonoidAlgebra.coeff p (j : ℕ)) h0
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

end SeparatingBoundedPoints

section RestrictTaylorHom

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : SettingWithHull p η n n' j m) (E : BigIsometricExtension k P)
  (A : Subring P) (hA : (A : Set P) = T.toUltrametricSetting.adjoinRangeClosure)
  (hadd : ∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y) (hmul : ∀ x y, T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y)
  (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = MvPowerSeries.C x.1)
  (hAK : ∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK)
  (hRr : ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x))

include hA in
lemma mem_adjoinRangeClosure (a : A) : (a : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := by
  rw [← hA]
  exact a.2

def toAmbientField (a : A) : T.KK := ⟨a, hAK _ (mem_adjoinRangeClosure T A hA a)⟩

include hadd hmul hK in
noncomputable def mapRestrictTaylorHom : A →+* TateAlgebra m E.Q where
  toFun a := ⟨map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK a)),
    isRestricted_map _ E.iso (hRr _ (mem_adjoinRangeClosure T A hA a))⟩
  map_one' := by
    apply Subtype.ext
    have h1 : T.restrictTaylor (toAmbientField T A hA hAK 1) = MvPowerSeries.C 1 := hK _ T.K'.one_mem
    show map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK 1)) = 1
    rw [h1, map_C, map_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    show map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK (a * b))) =
      map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK a)) * map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK b))
    rw [← map_mul, ← hmul]; rfl
  map_zero' := by
    apply Subtype.ext
    have h0 : T.restrictTaylor (toAmbientField T A hA hAK 0) = MvPowerSeries.C 0 := hK _ T.K'.zero_mem
    show map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK 0)) = 0
    rw [h0, map_C, map_zero, map_zero]
  map_add' a b := by
    apply Subtype.ext
    show map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK (a + b))) =
      map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK a)) + map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK b))
    rw [← map_add, ← hadd]; rfl

lemma mapRestrictTaylorHom_coe (a : A) : ((mapRestrictTaylorHom T E A hA hadd hmul hK hAK hRr a : TateAlgebra m E.Q) : MvPowerSeries (Fin m) E.Q) =
    map (E.i : P →+* E.Q) (T.restrictTaylor (toAmbientField T A hA hAK a)) := rfl

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end RestrictTaylorHom

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

theorem boundedPointIsConjugateHullPoint_of_hasTateFiniteness {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFT : HasTateFiniteness k p) (hRootOfMinpolyConjugate : MinpolyRootConjugate.{u} p) (hMT : MinpolyCoeffMemTate.{u}) (hMI : MinpolyCoeffMemTateDescent.{u} p)
    (hBoundedSeriesField : CompletedBoundedSeriesFieldExists.{u} p) : BoundedPointIsConjugateHullPoint k p := by
  intro K P _ _ _ _ _ η n n' j m T A hA E χ hχ hχK
  obtain ⟨hRring, hRb, hRK, hRAK, hRr⟩ :=
    restrictionIsometricRingHom_of_existsUniqueTaylorMap (k := k) (FiberSystems.existsUniqueTaylorMap (p := p)) K P η n n' j m T
  obtain ⟨D⟩ := hFT K P η n n' j m T E
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hac : IsAlgClosed E.Q := E.big.ac
  set i : P →+* E.Q := (E.i : P →+* E.Q) with hi_def
  have hi : ∀ x, ‖i x‖ = ‖x‖ := E.iso
  have hAc : IsClosed (A : Set P) := by rw [hA]; exact isClosed_closure
  have hKA : ∀ x ∈ T.K', x ∈ A := fun x hx => by
    show x ∈ (A : Set P); rw [hA]; exact subset_closure (Subring.subset_closure (Or.inl hx))
  set ψ := mapRestrictTaylorHom T E A hA (fun x y => (hRring x y).1) (fun x y => (hRring x y).2) hRK hRAK hRr
    with hψdef
  have hψ : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm ((ψ a : TateAlgebra m E.Q) : MvPowerSeries (Fin m) E.Q) = ‖(a : P)‖ := fun a => by
    rw [mapRestrictTaylorHom_coe, supNorm_map _ hi, (hRb _).2.2]; rfl
  have hψK : ∀ x (hx : x ∈ T.K'), ψ ⟨x, hKA x hx⟩ = algebraMap E.Q (TateAlgebra m E.Q) (i x) := by
    intro x hx; apply Subtype.ext
    rw [mapRestrictTaylorHom_coe, coe_algebraMap, hRK _ hx, map_C]; rfl
  set w : Fin m → P := fun l => (D.w l : P) with hw_def
  have hwA : ∀ l, w l ∈ A := fun l => by show _ ∈ (A : Set P); rw [hA]; exact D.w_mem l
  have hw : ∀ l, ‖w l‖ ≤ 1 := D.gauss.1
  have htau : basisSeries ψ hwA = fun l => map i (T.restrictTaylor (D.w l)) := rfl
  have hgE : ∀ (G : MvPolynomial (Fin m) E.Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G) :=
    fun G I => by rw [htau]; exact D.gaussE G I
  set b' : Fin D.s' → TateAlgebra m E.Q := fun j => ⟨D.b' j, (D.b'_mem j).1⟩ with hb'_def
  have hb' : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b' j : MvPowerSeries (Fin m) E.Q) ≤ 1 := fun j => (D.b'_mem j).2
  have hspanE : ∀ f : TateAlgebra m E.Q, ∃ c : Fin D.s' → TateAlgebra m E.Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) E.Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) E.Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b' j := by
    intro f
    obtain ⟨c, hc, hfc⟩ := D.spanE f f.2
    refine ⟨fun j => ⟨c j, (hc j).1⟩, fun j => (hc j).2, Subtype.ext ?_⟩
    refine hfc.trans ?_
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, coe_compHom, hb'_def, htau]
    rfl
  have hbA : ∀ j, D.b j ∈ A := fun j => by show _ ∈ (A : Set P); rw [hA]; exact (D.b_mem j).1
  have hb : ∀ j, ‖D.b j‖ ≤ 1 := fun j => (D.b_mem j).2
  have hspan : ∀ y ∈ A, ∃ c : Fin D.s → P, (∀ j, MemTateAlgebra T.K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * D.b j :=
    fun y hy => D.span y (by rw [← hA]; exact hy)
  have hcard : Cardinal.mk T.K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (s := (T.K' : Set P)) (t := (T.KK : Set P)) T.le₂)
      T.small.1
  have hK'onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr; exact ⟨x, T.le₁ hx, hxr⟩
  have horth : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Fin.elim0 : Fin 0 → E.Q) := by
    refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => Fin.elim0 m⟩⟩
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
      refine ⟨fun _ => y, ?_⟩
      rw [Fintype.sum_unique]; simp [hy]
    · rw [Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul, norm_pow]
      exact (congrArg (fun t => ‖a t‖ ^ p) (Subsingleton.elim _ _)).le
  obtain ⟨H, _, _, _, O, ζ, zz, hO, hζ, hz, hdense, -⟩ := hBoundedSeriesField E.Q (Fin m) (Fin 0) Fin.elim0 horth
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hG := isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE
  have hμ : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ (d : ℕ) (mk : ℕ → MvPowerSeries (Fin m) P),
      (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ T.K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧ mk d = 1 ∧
      ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * y ^ j = 0 := by
    intro y hyA hy1
    obtain ⟨mk, hmk, hev⟩ := exists_minpoly_coeff_eq_evalTsum_restricted i hi hO ζ hζ hKA ψ hψ hψK hwA hMT hMI hac E.big.sph E.big.onto
      T.sph hcard T.small.2 hAc hw D.b hbA hspan hgE b' hb' hspanE ⟨y, hyA⟩ hy1
    have hint := isIntegral_of_isAlgebraic _ (isAlgebraic_evalMapRestrictTaylorHom i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw D.b hbA hspan ⟨y, hyA⟩)
    refine ⟨_, mk, hmk, ?_, sum_evalTsum_mul_pow_eq_zero i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw ⟨y, hyA⟩ mk hmk hev⟩
    refine eq_one_of_evalTsum_map_eq_one (hO := hO) (ζ := ζ) (hζ := hζ) (ψ := ψ) (hwA := hwA) ((carrierEmbedding hO ζ).comp i) hG
      (fun x => ⟨i x, rfl⟩) (fun x => by rw [RingHom.comp_apply, norm_carrierEmbedding hO ζ hζ, hi])
      (hmk _).1 ?_
    rw [hev, (minpoly.monic hint).coeff_natDegree]; rfl
  set ω : Fin m → E.Q := fun l => χ ⟨w l, hwA l⟩ with hω_def
  have hω : ∀ l, ‖ω l‖ ≤ 1 := fun l => (hχ _).trans (hw l)
  obtain ⟨y₀, hy₀A, hy₀1, hsep⟩ :=
    exists_mem_unitBall_separating_boundedPoints i T.K' A hAc hKA hK'onto w hwA hw D.b hbA hb hspan hμ ω
  set y₀' : A := ⟨y₀, hy₀A⟩ with hy₀'
  obtain ⟨mk, hmk, hev⟩ := exists_minpoly_coeff_eq_evalTsum_restricted i hi hO ζ hζ hKA ψ hψ hψK hwA hMT hMI hac E.big.sph E.big.onto
    T.sph hcard T.small.2 hAc hw D.b hbA hspan hgE b' hb' hspanE y₀' hy₀1
  have hrelP := sum_evalTsum_mul_pow_eq_zero i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw y₀' mk hmk hev
  have hmemE : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) ∈ A := fun j =>
    evalTsum_mem_of_isClosed hAc hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)
  have hχe : ∀ j, χ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmemE j⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk j)) := by
    intro j
    rw [map_evalTsum_of_mem_subring hAc χ hχ hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)]
    congr 1
    ext I
    rw [coeff_mapSubringCoeffs, coeff_map]
    exact hχK _ ((hmk j).2 I).1
  set d := (minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := T.K')) (evalMapRestrictTaylorHom hO ζ ψ y₀')).natDegree with hd
  have hroot : ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk j)) * (χ y₀') ^ j = 0 := by
    have hA0 : (∑ j ∈ Finset.range (d + 1), (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmemE j⟩ : A) * y₀' ^ j) = 0 :=
      Subtype.ext (by simpa using hrelP)
    have := congrArg χ hA0
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hχe]
  obtain ⟨σ₀, hσn, hσK, z, hz1, hzτ, hzY⟩ := exists_ringEquiv_point_evalTsum_eq_of_isRoot i hi hO ζ hζ hKA ψ hψ hψK hwA hMT hRootOfMinpolyConjugate hac
    E.big.sph E.big.onto T.sph hcard T.small.2 hAc hw D.b hbA hspan hgE b' hb' hspanE y₀' hy₀1 mk
    hmk hev ω hω (χ y₀') hroot
  set χ' : A →+* E.Q := (σ₀ : E.Q →+* E.Q).comp ((FiberSystems.TranslationComposition.evalTateRingHom z hz1).comp ψ) with hχ'_def
  have hχ'a : ∀ a, χ' a = σ₀ (Desingularization.NonarchimedeanAnalysis.evalTsum z ((ψ a : TateAlgebra m E.Q) : MvPowerSeries (Fin m) E.Q)) := fun a => rfl
  have hχeq : χ = χ' := by
    refine hsep χ χ' hχ (fun a => ?_) (fun x hx => hχK ⟨x, hKA x hx⟩ hx) (fun x hx => ?_)
      (fun l => rfl) (fun l => ?_) ?_
    · rw [hχ'a, hσn]
      exact (FiberSystems.TranslationComposition.norm_evalTsum_le hz1 (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (ψ a).2)).trans (hψ a).le
    · rw [hχ'a, hψK x hx, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hσK x hx]
    · rw [hχ'a]
      have := hzτ l
      rw [basisSeries] at this
      rw [this, RingEquiv.apply_symm_apply]
    · rw [hχ'a, hzY, RingEquiv.apply_symm_apply]
  have hk : ∀ c : k, σ₀ (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    have h1 : algebraMap k E.Q c = i (algebraMap k P c) := (E.i.commutes c).symm
    rw [h1, hσK _ (T.le₁ (T.P₀_k c))]
  refine ⟨AlgEquiv.ofCommutes (e := σ₀) hk, ⟨fun x => hσn x, ?_⟩, z, hz1, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hσK x hx
  · intro y x hxy
    rw [hχeq, hχ'a]
    show σ₀ _ = σ₀ _
    congr 2
    rw [mapRestrictTaylorHom_coe]
    congr 2
    exact Subtype.ext hxy.symm

end Desingularization.LogResolution.DeckTransformations
