module

public import Desingularization.LogResolution.SphericallyCompleteFields.IsometricEmbeddingPair

@[expose] public section

section LiftedEquationError

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {m : ℕ}

noncomputable def liftedEquationError (Mx : Matrix (Fin m) (Fin m) M) (χ : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))
    (Q : IsometricEmbeddingPair M K1) (x : M) : Q.Ω :=
  Q.ι₁ x - Q.ι₂ x - evalLiftedCoeffs K1 himm Q.ι₁ χ (entries (embeddingRatioMatrix K1 Mx Q))

theorem tendsto_rescaled_liftedEquationError_zero (p : ℕ) [Fact p.Prime] [CharP M p] (hCone : RescaledUltralimitExists.{u})
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    {nT : ℕ} (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (c : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hchar : ∀ l, T.IsCharacter (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      MemUnitriangularStabilizer (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R) (frameReduction Mx I) g → aeval (entries g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ limitSubringOfSubfield K1 RM πM)
    (ha' : A.map πM * h ∈ T.points KM)
    (xs : Fin r → RM) (hxs : ∀ l, πM (xs l) = aeval (entries (A.map πM * h)) (χ l))
    (Xs : RM) (hXs : πM Xs = evalAdditivePolynomial p d α fun l => aeval (entries (A.map πM * h)) (χ l))
    (P : ℕ → IsometricEmbeddingPair M K1) :
    (∀ l, Tendsto (fun n => ‖liftedEquationError K1 himm Mx (χ l) (P n) ((xs l : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0)) ∧
    Tendsto (fun n => ‖(P n).ι₁ ((Xs : ℕ → M) n) - (P n).ι₂ ((Xs : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0) := by
  classical
  let H : ℕ → Type u := fun n => (P n).Ω
  obtain ⟨KP, nfP, umP, RP, πP, hsurj, hmem, hlim⟩ := hCone H t U htpos
  let hcP : ScaledUltralimitData H t U KP RP πP := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  let ι₁ : ∀ n, M →+* H n := fun n => (P n).ι₁
  let ι₂ : ∀ n, M →+* H n := fun n => (P n).ι₂
  have hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖ := fun n x => (P n).iso₁ x
  have hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖ := fun n x => (P n).iso₂ x
  have hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x := fun n x hx => (P n).ag x hx
  have hτb : ∀ a l n, ‖embeddingRatioMatrix K1 Mx (P n) a l‖ ≤ Real.exp (0 * t n) := fun a l n => by
    rw [zero_mul, Real.exp_zero]; exact norm_embeddingRatioMatrix_apply_le_one K1 Mx hMt hMd happ (P n) a l
  let τs : Matrix (Fin m) (Fin m) RP := fun a l =>
    ofBound hcP (fun n => embeddingRatioMatrix K1 Mx (P n) a l) 0 (hτb a l)
  have hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹ := fun n => by
    ext a l; rfl
  have hS := memUnitriangularStabilizer_frameReduction_ratio K1 himm hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd hMK I hIK hIb τs hτ
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KP := (residueFieldHom hcP ι₁ hι₁).toAlgebra
  have hφ2 : ∀ k, residueFieldHom hcP ι₂ hι₂ k = residueFieldHom hcP ι₁ hι₁ k := fun k =>
    (residueFieldHom_eq_of_eqOn_subfield hcP K1 himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  let j₁ : KM →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField M] KP :=
    { toRingHom := limitFieldHom hcM hcP ι₁ hι₁
      commutes' := fun k => by
        show limitFieldHom hcM hcP ι₁ hι₁ (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k) = residueFieldHom hcP ι₁ hι₁ k
        rw [halgM, limitFieldHom_residueFieldHom_id] }
  let j₂ : KM →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField M] KP :=
    { toRingHom := limitFieldHom hcM hcP ι₂ hι₂
      commutes' := fun k => by
        show limitFieldHom hcM hcP ι₂ hι₂ (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k) = residueFieldHom hcP ι₁ hι₁ k
        rw [halgM, limitFieldHom_residueFieldHom_id, hφ2] }
  have hCP : CharP KP p := by
    have := charP_normResidueField (E := M) p
    exact charP_of_injective_ringHom (residueFieldHom hcP ι₁ hι₁).injective p
  have hh12 : h.map (limitFieldHom hcM hcP ι₁ hι₁) = h.map (limitFieldHom hcM hcP ι₂ hι₂) := by
    ext a l; exact limitFieldHom_eq_of_eqOn_subfield K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag (hh a l)
  have hmv := map_limitFieldHom_eq_ratio_mul K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd Ms hMsK hMsd A hA τs hτ
  have hτa : (A.map πM * h).map j₁ = τs.map πP * (A.map πM * h).map j₂ := by
    show (A.map πM * h).map (limitFieldHom hcM hcP ι₁ hι₁) =
      τs.map πP * (A.map πM * h).map (limitFieldHom hcM hcP ι₂ hι₂)
    rw [Matrix.map_mul, Matrix.map_mul, hh12, ← Matrix.mul_assoc, hmv]
  obtain ⟨E1, E2⟩ := evalAdditivePolynomial_character_eq_of_ratio_mem_stabilizer p T (frameReduction Mx I) c χ d α hchar (hstab KP) (hsplit KP) j₁ j₂ _ ha'
    (τs.map πP) hτa hS
  refine ⟨fun l => ?_, ?_⟩
  · have e := E1 l
    rw [← hxs l] at e
    change limitFieldHom hcM hcP ι₁ hι₁ (πM (xs l)) = eval₂ (residueFieldHom hcP ι₁ hι₁)
      (fun z => πP (τs z.1 z.2)) (χ l) + limitFieldHom hcM hcP ι₂ hι₂ (πM (xs l)) at e
    rw [limitFieldHom_apply_proj, limitFieldHom_apply_proj, eval₂_residueFieldHom_eq_evalLiftedCoeffsSeq K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)] at e
    let z : RP := componentwiseSeqHom hcM hcP ι₁ hι₁ (xs l) - componentwiseSeqHom hcM hcP ι₂ hι₂ (xs l) -
      evalLiftedCoeffsSeq K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)
    have hz : πP z = 0 := by
      simp only [z, map_sub, e]; ring
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    congr 2
    show evalRingHom RP n z = _
    simp only [z, map_sub, evalRingHom_componentwiseSeqHom, evalRingHom_evalLiftedCoeffsSeq, liftedEquationError]
    rfl
  · have e := E2
    rw [← hXs] at e
    change limitFieldHom hcM hcP ι₁ hι₁ (πM Xs) = limitFieldHom hcM hcP ι₂ hι₂ (πM Xs) at e
    rw [limitFieldHom_apply_proj, limitFieldHom_apply_proj] at e
    let z : RP := componentwiseSeqHom hcM hcP ι₁ hι₁ Xs - componentwiseSeqHom hcM hcP ι₂ hι₂ Xs
    have hz : πP z = 0 := by simp only [z, map_sub, e, sub_self]
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    rfl

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end LiftedEquationError

section UltrafilterExpBounds

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma exp_neg_lt_rpow_of_exp_lt {x C τ : ℝ} (hτ : 0 < τ) (h : Real.exp (-C * τ) < x) :
    Real.exp (-C) < x ^ (1 / τ) := by
  have h0 : 0 ≤ Real.exp (-C * τ) := (Real.exp_pos _).le
  have key := Real.rpow_lt_rpow h0 h (by positivity : 0 < 1 / τ)
  rwa [← Real.exp_mul, mul_assoc, mul_one_div_cancel hτ.ne', mul_one] at key

theorem setOf_forall_le_exp_mem_ultrafilter {ι : Type} [Finite ι] {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n)
    (e : ι → ∀ n, IsometricEmbeddingPair M K1 → ℝ)
    (hT : ∀ P : ℕ → IsometricEmbeddingPair M K1, ∀ i, Tendsto (fun n => e i n (P n) ^ (1 / t n)) U (𝓝 0))
    (C : ℝ) : {n | ∀ Q : IsometricEmbeddingPair M K1, ∀ i, e i n Q ≤ Real.exp (-C * t n)} ∈ U := by
  classical
  set S := {n | ∀ Q : IsometricEmbeddingPair M K1, ∀ i, e i n Q ≤ Real.exp (-C * t n)} with hSdef
  by_contra hS
  rcases isEmpty_or_nonempty ι with hι | hι
  · apply hS
    have hSu : S = Set.univ := by
      ext n
      simp only [hSdef, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro Q i
      exact isEmptyElim i
    rw [hSu]
    exact Filter.univ_mem
  have hSc : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.2 hS
  have hbad : ∀ n, n ∉ S → ∃ Q : IsometricEmbeddingPair M K1, ∃ i, Real.exp (-C * t n) < e i n Q := by
    intro n hn
    simp only [hSdef, Set.mem_setOf_eq, not_forall, not_le] at hn
    exact hn
  let P : ℕ → IsometricEmbeddingPair M K1 := fun n =>
    if h : n ∈ S then IsometricEmbeddingPair.id K1 else (hbad n h).choose
  obtain ⟨i, hi⟩ := exists_setOf_mem_ultrafilter_of_finite U (fun n i => n ∈ S ∨ Real.exp (-C * t n) < e i n (P n))
    (fun n => by
      by_cases h : n ∈ S
      · obtain ⟨i⟩ := hι
        exact ⟨i, Or.inl h⟩
      · obtain ⟨i, hi⟩ := (hbad n h).choose_spec
        refine ⟨i, Or.inr ?_⟩
        simp only [P, dif_neg h]
        exact hi)
  have hU : {n | Real.exp (-C * t n) < e i n (P n)} ∈ U := by
    filter_upwards [hi, hSc] with n h1 h2
    exact h1.resolve_left h2
  have hev := (tendsto_order.1 (hT P i)).2 _ (Real.exp_pos (-C))
  obtain ⟨n, h1, h2⟩ := (Filter.Eventually.and hev hU).exists
  exact absurd (exp_neg_lt_rpow_of_exp_lt (htpos n) h2) (not_lt.2 h1.le)

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end UltrafilterExpBounds

section AdditiveSystemBounds

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)

lemma norm_sub_le_max_norm {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (a b : Ω) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem exists_mem_norm_sub_le_of_forall_embeddingPair_le (p : ℕ) [CharP M p] (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) {j : ℕ} (z : Fin j → K1)
    (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M))) (a : M) {r r' : ℝ} (h0 : 0 ≤ r)
    (hlt : r < r') (hall : ∀ Q : IsometricEmbeddingPair M K1, ‖Q.ι₁ a - Q.ι₂ a‖ ≤ r) : ∃ c ∈ K1, ‖a - c‖ ≤ r' :=
  hPairInvariance M K1 j z hz1 hz2 a r r' h0 hlt fun Ω _ _ ι₁ ι₂ hiso hag =>
    hall (IsometricEmbeddingPair.mk Ω ι₁ ι₂ (fun x => (hiso x).1) (fun x => (hiso x).2) hag)

lemma exists_bound_lt_one {r : ℕ} (f : Fin r → ℝ) (hf : ∀ l, f l < 1) (b : ℝ) (hb : b < 1) :
    ∃ θ : ℝ, θ < 1 ∧ b ≤ θ ∧ ∀ l, f l ≤ θ := by
  rcases isEmpty_or_nonempty (Fin r) with h | h
  · exact ⟨b, hb, le_rfl, fun l => isEmptyElim l⟩
  · obtain ⟨l₁, hl₁⟩ := Finite.exists_max f
    exact ⟨max b (f l₁), max_lt hb (hf l₁), le_max_left _ _,
      fun l => (hl₁ l).trans (le_max_right _ _)⟩

lemma norm_firstEmbedding_sub_secondEmbedding_le (Q : IsometricEmbeddingPair M K1) {x c : M} (hc : c ∈ K1) : ‖Q.ι₁ x - Q.ι₂ x‖ ≤ ‖x - c‖ := by
  have h : Q.ι₁ x - Q.ι₂ x = Q.ι₁ (x - c) - Q.ι₂ (x - c) := by
    rw [map_sub, map_sub, Q.ag c hc]; ring
  rw [h]
  refine (norm_sub_le_max_norm _ _).trans (max_le ?_ ?_)
  · rw [Q.iso₁]
  · rw [Q.iso₂]

noncomputable def additiveSystemEvalLifted (p : ℕ) {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M) (x : Fin r → M) : M :=
  additiveSystemEval p (RingHom.id M) d (fun l i (_ : Fin 1) => ((residueLift K1 himm (α l i) : normValuationSubring M) : M)) x 0

theorem exists_lt_one_forall_norm_evalLiftedCoeffs_le (p : ℕ) [Fact p.Prime] [CharP M p] (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) (hNW : DistLtOneOfAdditiveSystem p K1)
    {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {m r : ℕ} (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hA : IsAnisotropicPrincipalPart p d α) (x : Fin r → M) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hgood : ∀ Q : IsometricEmbeddingPair M K1, (∀ l, ‖liftedEquationError K1 himm Mx (χ l) Q (x l)‖ ≤ ε) ∧
      ‖Q.ι₁ (additiveSystemEvalLifted K1 himm p d α x) - Q.ι₂ (additiveSystemEvalLifted K1 himm p d α x)‖ ≤ ε) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ (Q : IsometricEmbeddingPair M K1) l,
      ‖evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q))‖ ≤ θ := by
  have hev1 : ∀ (Q : IsometricEmbeddingPair M K1) l, ‖evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q))‖ ≤ 1 :=
    fun Q l => norm_evalLiftedCoeffs_le_one K1 himm Q.ι₁ Q.iso₁ (χ l) _ fun i => norm_embeddingRatioMatrix_apply_le_one K1 Mx hMt hMd happ Q _ _
  have hsplit : ∀ (Q : IsometricEmbeddingPair M K1) l, Q.ι₁ (x l) - Q.ι₂ (x l) =
      liftedEquationError K1 himm Mx (χ l) Q (x l) + evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q)) := by
    intro Q l; simp only [liftedEquationError]; ring
  have hdd1 : ∀ l, distToSubfield (x l) K1 ≤ 1 := fun l => distToSubfield_le_of_forall_lt fun r' hr' => by
    refine exists_mem_norm_sub_le_of_forall_embeddingPair_le K1 p hPairInvariance z hz1 hz2 (x l) zero_le_one hr' fun Q => ?_
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (((hgood Q).1 l).trans hε.le) (hev1 Q l))
  have hdd2 : distToSubfield (additiveSystemEvalLifted K1 himm p d α x) K1 < 1 := by
    obtain ⟨c, hc, hle⟩ := exists_mem_norm_sub_le_of_forall_embeddingPair_le K1 p hPairInvariance z hz1 hz2 (additiveSystemEvalLifted K1 himm p d α x) hε0
      (by linarith : ε < (ε + 1) / 2) fun Q => (hgood Q).2
    exact lt_of_le_of_lt (distToSubfield_le_of_mem hc hle) (by linarith)
  have hnw := hNW r 1 d (fun l i _ => ((residueLift K1 himm (α l i) : normValuationSubring M) : M))
    (fun l i b => ⟨residueLift_mem K1 himm _, norm_residueLift_le_one K1 himm _⟩)
    (fun y l₀ => ⟨0, norm_pow_le_norm_sum_of_isAnisotropicPrincipalPart p P0 perf onto d α hA (fun l => residueLift K1 himm (α l (d l)))
      (fun l => residue_residueLift K1 himm _) y l₀⟩) x hdd1 (fun b => by
        have hb : b = 0 := Subsingleton.elim _ _
        subst hb; exact hdd2)
  choose c hc hlt using fun l => exists_mem_norm_sub_lt_of_distToSubfield_lt (hnw l)
  obtain ⟨θ, hθ1, hεθ, hθ⟩ := exists_bound_lt_one (fun l => ‖x l - c l‖) hlt ε hε
  refine ⟨θ, hθ1, fun Q l => ?_⟩
  have heq : evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q)) =
      (Q.ι₁ (x l) - Q.ι₂ (x l)) - liftedEquationError K1 himm Mx (χ l) Q (x l) := by
    rw [hsplit]; ring
  rw [heq]
  exact (norm_sub_le_max_norm _ _).trans (max_le ((norm_firstEmbedding_sub_secondEmbedding_le K1 Q (hc l)).trans (hθ l))
    (((hgood Q).1 l).trans hεθ))

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end AdditiveSystemBounds

section LimitSubringMembership

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma exp_neg_mul_le_one {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 < τ) : Real.exp (-k * τ) ≤ 1 := by
  exact Real.exp_le_one_iff.2 (by nlinarith)

theorem mem_limitSubringOfSubfield_of_norm_embedding_sub_le (p : ℕ) [CharP M p] (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) {j : ℕ} (z : Fin j → K1)
    (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) (x : RM) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (S : ℕ → Set ℕ) (hS : ∀ C, S C ∈ U)
    (hmove : ∀ (C : ℕ) n, n ∈ S C → ∀ Q : IsometricEmbeddingPair M K1,
      ‖Q.ι₁ ((x : ℕ → M) n) - Q.ι₂ ((x : ℕ → M) n)‖ ≤ max θ (Real.exp (-(C : ℝ) * t n))) :
    πM x ∈ limitSubringOfSubfield K1 RM πM := by
  classical
  set θ' := (1 + θ) / 2 with hθ'
  have hθ'1 : θ' < 1 := by linarith
  have hθθ' : θ < θ' := by linarith
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun C => n ∈ S C) n
  have hkS : ∀ n, k n ≠ 0 → n ∈ S (k n) := fun n hk =>
    Nat.findGreatest_of_ne_zero (P := fun C => n ∈ S C) (n := n) (m := k n) rfl hk
  have hy : ∀ n, ∃ y ∈ K1, ‖y‖ ≤ max ‖(x : ℕ → M) n‖ 1 ∧ (k n ≠ 0 →
      ‖(x : ℕ → M) n - y‖ ≤ max θ' (Real.exp (-((k n : ℝ) - 1) * t n))) := by
    intro n
    by_cases hk : k n = 0
    · exact ⟨0, K1.zero_mem, by simp, fun h => absurd hk h⟩
    have hk1 : (1 : ℝ) ≤ k n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have hlt : max θ (Real.exp (-(k n : ℝ) * t n)) <
        max θ' (Real.exp (-((k n : ℝ) - 1) * t n)) := by
      refine max_lt (lt_max_of_lt_left hθθ') (lt_max_of_lt_right ?_)
      exact Real.exp_lt_exp.2 (by nlinarith [hcM.tpos n])
    obtain ⟨y, hyK, hle⟩ := exists_mem_norm_sub_le_of_forall_embeddingPair_le K1 p hPairInvariance z hz1 hz2 _ (le_max_of_le_left hθ0) hlt
      (hmove (k n) n (hkS n hk))
    have hle1 : ‖(x : ℕ → M) n - y‖ ≤ 1 :=
      hle.trans (max_le hθ'1.le (exp_neg_mul_le_one (by linarith) (hcM.tpos n)))
    refine ⟨y, hyK, ?_, fun _ => hle⟩
    have : y = (x : ℕ → M) n - ((x : ℕ → M) n - y) := by ring
    rw [this]
    exact (norm_sub_le_max_norm _ _).trans (max_le_max le_rfl hle1)
  choose y hyK hyb hyc using hy
  obtain ⟨C₀, hC₀⟩ := (hcM.mem (x : ℕ → M)).1 x.2
  have hyB : ∀ n, ‖y n‖ ≤ Real.exp (|C₀| * t n) := fun n =>
    (hyb n).trans (max_le ((hC₀ n).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hcM.tpos n).le)))
      (Real.one_le_exp (mul_nonneg (abs_nonneg _) (hcM.tpos n).le)))
  let ys : RM := ofBound hcM y _ hyB
  have hys : ys ∈ seqSubringOfSubfield K1 RM := fun n => hyK n
  refine ⟨ys, hys, ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Real.exp (-(K : ℝ)) ≤ ε := by
    refine ⟨⌈-Real.log ε⌉₊, ?_⟩
    calc Real.exp (-(⌈-Real.log ε⌉₊ : ℝ)) ≤ Real.exp (Real.log ε) :=
          Real.exp_le_exp.2 (by linarith [Nat.le_ceil (-Real.log ε)])
      _ = ε := Real.exp_log hε
  have hθt : Tendsto (fun n => θ' ^ (1 / t n)) U (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one θ' (by linarith) hθ'1).comp
      (tendsto_one_div_atTop hcM.tpos hcM.t0)
  have hev1 := (tendsto_order.1 hθt).2 ε hε
  refine le_of_tendsto (hcM.lim (ys - x)) ?_
  filter_upwards [hev1, hS (K + 1), hUc (K + 1)] with n h1 h2 h3
  have hkn : K + 1 ≤ k n := Nat.le_findGreatest h3 h2
  have hk0 : k n ≠ 0 := by omega
  have hd := hyc n hk0
  have htn := hcM.tpos n
  have hnorm : ‖((ys - x : RM) : ℕ → M) n‖ = ‖(x : ℕ → M) n - y n‖ := by
    rw [norm_sub_rev]; rfl
  rw [hnorm]
  have hKk : (K : ℝ) ≤ (k n : ℝ) - 1 := by
    have : ((K + 1 : ℕ) : ℝ) ≤ k n := by exact_mod_cast hkn
    push_cast at this; linarith
  rcases le_max_iff.1 hd with h | h
  · exact (Real.rpow_le_rpow (norm_nonneg _) h (by positivity)).trans h1.le
  · have h' : ‖(x : ℕ → M) n - y n‖ ≤ Real.exp (-(K : ℝ) * t n) :=
      h.trans (Real.exp_le_exp.2 (by nlinarith))
    refine (Real.rpow_le_rpow (norm_nonneg _) h' (by positivity)).trans ?_
    rw [← Real.exp_mul, mul_assoc, mul_one_div_cancel htn.ne', mul_one]
    exact hK

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end LimitSubringMembership

section CharacterLimitSubring

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem aeval_character_mem_limitSubringOfSubfield (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : RescaledUltralimitExists.{u}) (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p)
    (hNW : DistLtOneOfAdditiveSystem p K1) {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    {nT : ℕ} (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (c : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hAn : IsAnisotropicPrincipalPart p d α) (hchar : ∀ l, T.IsCharacter (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      MemUnitriangularStabilizer (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R) (frameReduction Mx I) g → aeval (entries g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ limitSubringOfSubfield K1 RM πM)
    (ha' : A.map πM * h ∈ T.points KM) :
    ∀ l, aeval (entries (A.map πM * h)) (χ l) ∈ limitSubringOfSubfield K1 RM πM := by
  classical
  choose xs hxs using fun l => hcM.surj (aeval (entries (A.map πM * h)) (χ l))
  let Xs : RM := ∑ l, ∑ i ∈ Finset.range (d l + 1),
    valuationSubringHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) (residueLift K1 himm (α l i)) * xs l ^ p ^ i
  have hXs : πM Xs = evalAdditivePolynomial p d α fun l => aeval (entries (A.map πM * h)) (χ l) := by
    simp only [Xs, evalAdditivePolynomial, map_sum, map_mul, map_pow, hxs, halgM, residueFieldHom_eq_proj_residueLift hcM K1 himm]
  have hXn : ∀ n, (Xs : ℕ → M) n = additiveSystemEvalLifted K1 himm p d α (fun l => (xs l : ℕ → M) n) := by
    intro n
    show evalRingHom RM n Xs = _
    simp only [Xs, map_sum, map_mul, map_pow, evalRingHom_valuationSubringHom, additiveSystemEvalLifted, additiveSystemEval, RingHom.id_apply]
    rfl
  have hT := fun P => tendsto_rescaled_liftedEquationError_zero K1 himm p hCone htpos ht0 hcM halgM Mx hMt hMd hMK I hIK hIb happ
    Ms hMsK hMsd A hA T c χ d α hchar hstab hsplit h hh ha' xs hxs Xs hXs P
  let e : Option (Fin r) → ℕ → IsometricEmbeddingPair M K1 → ℝ := fun i n Q => match i with
    | some l => ‖liftedEquationError K1 himm Mx (χ l) Q ((xs l : ℕ → M) n)‖
    | none => ‖Q.ι₁ ((Xs : ℕ → M) n) - Q.ι₂ ((Xs : ℕ → M) n)‖
  have hTe : ∀ P : ℕ → IsometricEmbeddingPair M K1, ∀ i, Tendsto (fun n => e i n (P n) ^ (1 / t n)) U (𝓝 0) := by
    intro P i
    cases i with
    | none => exact (hT P).2
    | some l => exact (hT P).1 l
  have hgood := fun C : ℝ => setOf_forall_le_exp_mem_ultrafilter K1 htpos e hTe C
  obtain ⟨n₀, hn₀⟩ := Ultrafilter.nonempty_of_mem (hgood 1)
  have hε1 : Real.exp (-1 * t n₀) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [htpos n₀] : -1 * t n₀ < 0)).trans_eq Real.exp_zero
  obtain ⟨θ, hθ1, hθ⟩ := exists_lt_one_forall_norm_evalLiftedCoeffs_le K1 himm p hPairInvariance hNW z hz1 hz2 P0 perf onto Mx hMt hMd happ χ d α
    hAn (fun l => (xs l : ℕ → M) n₀) (Real.exp_pos _).le hε1
    (fun Q => ⟨fun l => hn₀ Q (some l), by rw [← hXn]; exact hn₀ Q none⟩)
  intro l
  rw [← hxs l]
  refine mem_limitSubringOfSubfield_of_norm_embedding_sub_le K1 p hPairInvariance z hz1 hz2 hUc hcM (xs l) (le_max_right θ 0) (max_lt hθ1 one_pos)
    (fun C => {n | ∀ Q i, e i n Q ≤ Real.exp (-(C : ℝ) * t n)}) (fun C => hgood C) ?_
  intro C n hn Q
  have hs : Q.ι₁ ((xs l : ℕ → M) n) - Q.ι₂ ((xs l : ℕ → M) n) =
      liftedEquationError K1 himm Mx (χ l) Q ((xs l : ℕ → M) n) +
        evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q)) := by
    simp only [liftedEquationError]; ring
  rw [hs]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hn Q (some l)).trans (le_max_right _ _)
  · exact (hθ Q l).trans ((le_max_left θ 0).trans (le_max_left _ _))

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end CharacterLimitSubring

section FrameReductionUnitriangular

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {κ : Type u} [Field κ] {m : ℕ}

lemma eq_one_of_mem_points_of_zero_coords (T : UnipotentCoordinateTower κ m 0) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) : g = 1 := by
  obtain ⟨x, rfl⟩ := hg
  have hx : x = fun i => Algebra.ofId κ R ((0 : Fin 0 → κ) i) := funext fun i => i.elim0
  have h0 := T.zero
  ext a l
  show aeval x (T.S a l) = (1 : Matrix (Fin m) (Fin m) R) a l
  have h1 := congrFun (congrFun h0 a) l
  rw [Matrix.map_apply] at h1
  rw [hx, ← algHom_aeval, h1]
  by_cases h : a = l
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma aeval_mem_subring {R : Type u} [CommRing R] [Algebra κ R] (S' : Subring R)
    (hk : ∀ k, algebraMap κ R k ∈ S') {σ : Type*} (x : σ → R) (hx : ∀ i, x i ∈ S')
    (f : MvPolynomial σ κ) : aeval x f ∈ S' := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add f g hf hg => rw [map_add]; exact S'.add_mem hf hg
  | mul_X f i hf => rw [map_mul, aeval_X]; exact S'.mul_mem hf (hx i)

lemma isLowerUnitriangular_matrix_map_aeval {n : ℕ} (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) : IsLowerUnitriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [Matrix.map_apply, T.ut.1 a], fun a l h => by
    simp [Matrix.map_apply, T.ut.2 a l h]⟩

lemma coord_aeval_entries_matrix_map {n : ℕ} (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) (i : Fin n) : aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have : entries (T.S.map (aeval x)) = fun z => aeval x (entries T.S z) := rfl
  rw [this, ← algHom_aeval, T.retr i, aeval_X]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma totalDegreeBounded_frameReduction (M : Matrix (Fin m) (Fin m) E) (hMt : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (I : Set (MvPolynomial (Fin m) E)) (hIb : TotalDegreeBounded I) : TotalDegreeBounded (frameReduction M I) := by
  have hfd := finiteDimensional_comap_linearSubst_span M hMt hMd I hIb
  obtain ⟨d, G, β, hGV, hGc, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ hfd le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGc s)
  exact Desingularization.LogResolution.AdditivePolynomials.PivotBasis.totalDegreeBounded_frameReduction M I G Gt β hGt fun Q hQ => hGsp Q hQ

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end FrameReductionUnitriangular

section WoundUnitriangularSolution

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_isLowerUnitriangular_mul_eq_one_of_isWound (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : RescaledUltralimitExists.{u}) (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) (hNW : DistLtOneOfAdditiveSystem p K1) (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u})
    (hCharVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u}) (hExistsCharacterSplitting : CharacterSplitsAnisotropically.{u} p)
    {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    (hW : IsWound (frameReduction Mx I)) :
    ∀ (nT : ℕ) (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (h : Matrix (Fin m) (Fin m) KM), IsLowerUnitriangular h →
      EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h → A.map πM * h ∈ T.points KM →
      ∃ h' : Matrix (Fin m) (Fin m) KM, IsLowerUnitriangular h' ∧ EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h' ∧ A.map πM * h' = 1 := by
  haveI := charP_normResidueField (E := M) p
  obtain ⟨mo, hmo⟩ := hUnitriangularTowers.1 m
  have hJb := totalDegreeBounded_frameReduction Mx hMt hMd I hIb
  have hk : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k ∈ limitSubringOfSubfield K1 RM πM := fun k => by
    rw [halgM]; exact residueFieldHom_id_mem_limitSubringOfSubfield K1 hcM himm k
  intro nT
  induction nT using Nat.strong_induction_on with
  | _ nT ih =>
  intro T h hUT hS ha'
  rcases Nat.eq_zero_or_pos nT with h0 | hpos
  · subst h0
    exact ⟨h, hUT, hS, eq_one_of_mem_points_of_zero_coords T ha'⟩
  obtain ⟨c, hcc, hcne, hstab, -⟩ := hCharVanishingOnStabilizer (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T (frameReduction Mx I) mo hmo hpos hJb hW
  obtain ⟨r, e, T', d, α, hr, hre, hAn, hchars, hIm⟩ := hExistsCharacterSplitting (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T c hcc hcne
  let χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M) := fun l => T'.ξ (Fin.castAdd e l)
  have hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l) :=
    fun R _ _ g hg => (hIm R).2 g hg
  have hxi := aeval_character_mem_limitSubringOfSubfield K1 himm p hCone hPairInvariance hNW z hz1 hz2 P0 perf onto htpos ht0 hUc hcM halgM Mx
    hMt hMd hMK I hIK hIb happ Ms hMsK hMsd A hA T c χ d α hAn hchars hstab hsplit h hS ha'
  set a' := A.map πM * h with ha'def
  let x : Fin (r + e) → KM := Fin.append (fun l => aeval (entries a') (χ l)) (fun _ => 0)
  have hx : ∀ i, x i ∈ limitSubringOfSubfield K1 RM πM := by
    intro i
    induction i using Fin.addCases with
    | left l => simp only [x, Fin.append_left]; exact hxi l
    | right k => simp only [x, Fin.append_right]; exact (limitSubringOfSubfield K1 RM πM).zero_mem
  let s := T'.S.map (aeval x)
  have hsT' : s ∈ T'.points KM := ⟨x, rfl⟩
  have hsUT : IsLowerUnitriangular s := isLowerUnitriangular_matrix_map_aeval T' x
  have hsS : EntriesMemSubring (limitSubringOfSubfield K1 RM πM) s := fun a l => aeval_mem_subring _ hk x hx _
  have hχs : ∀ l, aeval (entries s) (χ l) = aeval (entries a') (χ l) := fun l => by
    simp only [s, χ]; rw [coord_aeval_entries_matrix_map]; simp only [x, Fin.append_left]; rfl
  obtain ⟨g', hg'T', hsg'⟩ := exists_mul_eq_one_of_mem_points T' hsT'
  have hg'inv : g' = s⁻¹ := (Matrix.inv_eq_right_inv hsg').symm
  have ha'T' : a' ∈ T'.points KM := by rw [(hIm KM).1]; exact ha'
  have ha''T' : a' * s⁻¹ ∈ T'.points KM := by rw [← hg'inv]; exact mul_mem_points T' ha'T' hg'T'
  have hsu : IsUnit s.det := by rw [det_eq_one_of_isLowerUnitriangular hsUT]; exact isUnit_one
  have ha'eq : a' = a' * s⁻¹ * s := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
  have hχ0 : ∀ l, aeval (entries (a' * s⁻¹)) (χ l) = 0 := fun l => by
    have h1 : a' * s⁻¹ ∈ T.points KM := by rw [← (hIm KM).1]; exact ha''T'
    have h2 : s ∈ T.points KM := by rw [← (hIm KM).1]; exact hsT'
    have := hchars l KM (a' * s⁻¹) h1 s h2
    rw [← ha'eq, hχs l] at this
    linear_combination -this
  obtain ⟨T'', hT''⟩ := hUnitriangularTowers.2.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m r e T'
  have ha''T'' : a' * s⁻¹ ∈ T''.points KM := by rw [hT'' KM]; exact ⟨ha''T', hχ0⟩
  have hlt : e < nT := by omega
  refine ih e hlt T'' (h * s⁻¹) (isLowerUnitriangular_mul hUT (isLowerUnitriangular_inv hsUT)) (entriesMemSubring_mul hS (entriesMemSubring_inv hsUT hsS)) ?_
  rw [← Matrix.mul_assoc]; exact ha''T''

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end WoundUnitriangularSolution

section WoundLowerTriangularFrame

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_isLowerTriangularOver_isFrameDistLE_one (Mx Ms hs : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hF : IsLowerTriangularOver K1 (fun a => Mx a a) Ms) (hhs : IsLowerUnitriangular hs) (hhK : ∀ a l, hs a l ∈ K1)
    (hclose : ∀ a l, ‖(Mx * Ms⁻¹ * hs - 1) a l‖ < 1) :
    ∃ M', IsLowerTriangularOver K1 (fun a => Mx a a) M' ∧ IsFrameDistLE M' Mx 1 := by
  obtain ⟨hd, htri, hK⟩ := hF
  have hMsd : ∀ a, Ms a a ≠ 0 := fun a => by rw [hd]; exact hMd a
  have hdMs : Ms.det ≠ 0 := det_ne_zero_of_isLowerTriangular htri hMsd
  have hu1 : IsLowerUnitriangular (Mx * Ms⁻¹) := isLowerUnitriangular_mul_inv_of_diag_eq hMt htri (fun a => (hd a).symm) hMsd
  set B := Mx * Ms⁻¹ * hs with hB
  have hBUT : IsLowerUnitriangular B := isLowerUnitriangular_mul hu1 hhs
  have hBle : ∀ a l, ‖B a l‖ ≤ 1 := fun a l => by
    have : B a l = (B - 1) a l + (1 : Matrix (Fin m) (Fin m) M) a l := by simp
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hclose a l).le ?_)
    by_cases h : a = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have hinvK : EntriesMemSubring K1.toSubring hs⁻¹ := entriesMemSubring_inv hhs fun a l => hhK a l
  have hu : IsUnit hs.det := by rw [det_eq_one_of_isLowerUnitriangular hhs]; exact isUnit_one
  refine ⟨hs⁻¹ * Ms, ⟨fun a => ?_, isLowerTriangular_mul (isLowerUnitriangular_inv hhs).2 htri, fun a l => ?_⟩, fun a l => ⟨?_, ?_⟩⟩
  · rw [mul_apply_diag_of_isLowerTriangular (isLowerUnitriangular_inv hhs).2 htri, (isLowerUnitriangular_inv hhs).1, one_mul, hd]
  · exact entriesMemSubring_mul hinvK (fun a l => hK a l) a l
  · have : hs⁻¹ * Ms * Mx⁻¹ = B⁻¹ := by
      rw [hB, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.2 hdMs), Matrix.mul_assoc]
    rw [this]; exact norm_inv_apply_le_one hBUT hBle a l
  · have : Mx * (hs⁻¹ * Ms)⁻¹ = B := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, hB, Matrix.mul_assoc]
    rw [this]; exact hBle a l

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end WoundLowerTriangularFrame

section WoundFrameDescent

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

theorem woundFrameDescentImmediate_of_characterSplits {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) (hCharVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u})
    (hExistsCharacterSplitting : CharacterSplitsAnisotropically.{u} p) (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) : WoundFrameDescentImmediate.{u} p := by
  intro M _ _ _ _ F K1 z hK1c hPK hBK hzu hz himm hNW hW happ
  classical
  have hMt : IsLowerTriangular F.M := F.tri
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hMK : ∀ a, F.M a a ∈ K1 := fun a => hPK (F.diag a).1
  have hIK : ∀ P ∈ F.I, ∀ α, P.coeff α ∈ K1 := fun P hP α => hBK (F.rat P hP α)
  have hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)) := by
    have : (fun s => (z s : M)) = F.u := funext hzu
    rw [this]; exact F.opb
  have happ' : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin F.m) (Fin F.m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * F.M⁻¹) a l‖ ≤ ρ ∧ ‖(F.M * M'⁻¹) a l‖ ≤ ρ := by
    intro ρ hρ
    obtain ⟨M', ⟨hd, htri, hK⟩, hW'⟩ := happ ρ hρ
    exact ⟨M', hK, det_ne_zero_of_isLowerTriangular htri (fun a => by rw [hd]; exact hMd a), hW'⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have ht0 : Tendsto t U (𝓝 0) := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => (htpos n).le) (fun n => le_rfl)
  have hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U := fun K =>
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (Filter.mem_atTop K)
  obtain ⟨KM, nfM, umM, RM, πM, hsurj, hmem, hlim⟩ := rescaledUltralimitExists (fun _ : ℕ => M) t U htpos
  let hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM := (residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl)).toAlgebra
  have halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k =
      residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k := fun k => rfl
  choose Ms hMs using fun n => happ (Real.exp (t n))
    (lt_of_eq_of_lt Real.exp_zero.symm (Real.exp_lt_exp.2 (htpos n)))
  have hMsK : ∀ n a l, Ms n a l ∈ K1 := fun n => (hMs n).1.2.2
  have hMsd' : ∀ n a, Ms n a a ≠ 0 := fun n a => by rw [(hMs n).1.1]; exact hMd a
  have hMsd : ∀ n, (Ms n).det ≠ 0 := fun n => det_ne_zero_of_isLowerTriangular (hMs n).1.2.1 (hMsd' n)
  have hAb : ∀ a l n, ‖(F.M * (Ms n)⁻¹) a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul]; exact ((hMs n).2 a l).2
  let A : Matrix (Fin F.m) (Fin F.m) RM := fun a l =>
    ofBound hcM (fun n => (F.M * (Ms n)⁻¹) a l) 1 (hAb a l)
  have hA : ∀ n, A.map (evalRingHom RM n) = F.M * (Ms n)⁻¹ := fun n => by ext a l; rfl
  have hAUT : ∀ n, IsLowerUnitriangular (F.M * (Ms n)⁻¹) := fun n =>
    isLowerUnitriangular_mul_inv_of_diag_eq hMt (hMs n).1.2.1 (fun a => ((hMs n).1.1 a).symm) (hMsd' n)
  have haUT : IsLowerUnitriangular (A.map πM) := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have : A a a = 1 := ext_evalRingHom fun n => (hAUT n).1 a
      simp [Matrix.map_apply, this]
    · have : A a l = 0 := ext_evalRingHom fun n => (hAUT n).2 a l hal
      simp [Matrix.map_apply, this]
  obtain ⟨nT, T0, hT0⟩ := hUnitriangularTowers.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) F.m
  have ha0 : A.map πM * 1 ∈ T0.points KM := by rw [Matrix.mul_one, hT0]; exact haUT
  obtain ⟨h', hUT', hS', hinv⟩ := exists_isLowerUnitriangular_mul_eq_one_of_isWound K1 himm p rescaledUltralimitExists hPairInvariance hNW hUnitriangularTowers hCharVanishingOnStabilizer hExistsCharacterSplitting z hz hz2
    F.P F.perf F.onto htpos ht0 hUc hcM halgM F.M hMt hMd hMK F.I hIK F.deg happ' Ms hMsK hMsd
    A hA hW nT T0 1 isLowerUnitriangular_one (entriesMemSubring_one _) ha0
  have hS'' := fun a l => (Subring.mem_map).1 (hS' a l)
  choose y hy hyπ using hS''
  let hsR : Matrix (Fin F.m) (Fin F.m) RM := fun a l =>
    if a = l then 1 else if a < l then 0 else y a l
  have hsRe : ∀ a l, hsR a l = if a = l then 1 else if a < l then 0 else y a l := fun a l => rfl
  have hh' : hsR.map πM = h' := by
    ext a l
    rw [Matrix.map_apply, hsRe]
    split_ifs with h1 h2
    · subst h1; rw [map_one, hUT'.1]
    · rw [map_zero, hUT'.2 a l h2]
    · exact hyπ a l
  have hprod : (A * hsR - 1).map πM = 0 := by
    have := map_sub πM.mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hh', hinv, sub_self]
  have hev : ∀ a l, ∀ᶠ n in (U : Filter ℕ), ‖(((A * hsR - 1) a l : RM) : ℕ → M) n‖ < 1 := by
    intro a l
    have h0 : πM ((A * hsR - 1) a l) = 0 := congrFun (congrFun hprod a) l
    have hl := hcM.lim ((A * hsR - 1) a l)
    rw [h0, norm_zero] at hl
    filter_upwards [(tendsto_order.1 hl).2 1 one_pos] with n hn
    by_contra hge
    rw [not_lt] at hge
    have := Real.one_le_rpow hge (by have := htpos n; positivity : (0 : ℝ) ≤ 1 / t n)
    linarith
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hev a)).exists
  let hs : Matrix (Fin F.m) (Fin F.m) M := hsR.map (evalRingHom RM n)
  have hmap : (A * hsR - 1).map (evalRingHom RM n) = F.M * (Ms n)⁻¹ * hs - 1 := by
    have := map_sub (evalRingHom RM n).mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hA n]
  have hclose : ∀ a l, ‖(F.M * (Ms n)⁻¹ * hs - 1) a l‖ < 1 := fun a l => by
    rw [← hmap]; exact hn a l
  have hhsUT : IsLowerUnitriangular hs := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show evalRingHom RM n (hsR a a) = 1
      rw [hsRe, if_pos rfl, map_one]
    · show evalRingHom RM n (hsR a l) = 0
      rw [hsRe, if_neg hal.ne, if_pos hal, map_zero]
  have hhsK : ∀ a l, hs a l ∈ K1 := fun a l => by
    show evalRingHom RM n (hsR a l) ∈ K1
    rw [hsRe]
    split_ifs
    · rw [map_one]; exact K1.one_mem
    · rw [map_zero]; exact K1.zero_mem
    · exact hy a l n
  exact exists_isLowerTriangularOver_isFrameDistLE_one K1 F.M (Ms n) hs hMt hMd (hMs n).1 hhsUT hhsK hclose

end Desingularization.LogResolution.AdditivePolynomials

end WoundFrameDescent
