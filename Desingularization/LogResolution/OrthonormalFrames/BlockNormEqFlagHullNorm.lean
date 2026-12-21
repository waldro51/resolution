module

public import Desingularization.LogResolution.OrthonormalFrames.RestrictToFiber
public import Desingularization.LogResolution.UniformizationStates.BestApproximation

@[expose] public section

section SphericallyCompleteOrthogonalBasis

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace FiberBlockNorm

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M]

lemma mul_mem_span_subfield (K' : Subfield M) (c : K') {x : M} {S : Set M}
    (hx : x ∈ Submodule.span K' S) : (c : M) * x ∈ Submodule.span K' S := by
  have h := Submodule.smul_mem _ c hx
  rw [Algebra.smul_def] at h
  exact h

theorem exists_orthogonal_basis_of_sphericallyComplete (K' : Subfield M) (hK : Desingularization.AbsorbingWords.SphericallyComplete K') : ∀ (r : ℕ) (v : Fin r → M),
    ∃ (r₀ : ℕ) (σ : Fin r₀ → Fin r) (e : Fin r₀ → M), (∀ i, e i ≠ 0) ∧
      (∀ (μ : Fin r₀ → K') i, ‖(μ i : M)‖ * ‖e i‖ ≤ ‖∑ i', (μ i' : M) * e i'‖) ∧
      (∀ i, e i ∈ Submodule.span K' (Set.range (v ∘ σ))) ∧
      ∀ s, v s ∈ Submodule.span K' (Set.range e) := by
  intro r
  induction r with
  | zero =>
    intro v
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i => i.elim0,
      fun s => s.elim0⟩
  | succ r ih =>
    intro v
    obtain ⟨r₀, σ, e, hne, horth, hspe, hspv⟩ := ih (fun s => v (Fin.castSucc s))
    obtain ⟨c, hc⟩ := existsBestApproximation M K' hK 1 r₀ (fun i _ => e i) (fun _ => v (Fin.last r))
    have hc' : ∀ c' : Fin r₀ → K', ‖v (Fin.last r) - ∑ i, (c i : M) * e i‖ ≤
        ‖v (Fin.last r) - ∑ i, (c' i : M) * e i‖ := by
      intro c'
      have h := hc c'
      have key : ∀ c'' : Fin r₀ → K', ((fun _ : Fin 1 => v (Fin.last r)) -
          ∑ i, (c'' i : M) • (fun _ : Fin 1 => e i)) =
            fun _ => v (Fin.last r) - ∑ i, (c'' i : M) * e i := by
        intro c''; funext x; simp [Finset.sum_apply]
      rw [key, key, pi_norm_const, pi_norm_const] at h
      exact h
    set e' := v (Fin.last r) - ∑ i, (c i : M) * e i with he'
    have hsum_mem : ∀ (T : Set M), (∀ i, e i ∈ Submodule.span K' T) →
        ∑ i, (c i : M) * e i ∈ Submodule.span K' T := fun T hT =>
      Submodule.sum_mem _ fun i _ => mul_mem_span_subfield K' (c i) (hT i)
    by_cases h0 : e' = 0
    · refine ⟨r₀, Fin.castSucc ∘ σ, e, hne, horth, fun i => hspe i, fun s => ?_⟩
      refine Fin.lastCases ?_ (fun s' => hspv s') s
      have hv : v (Fin.last r) = ∑ i, (c i : M) * e i := sub_eq_zero.1 h0
      rw [hv]
      exact hsum_mem _ fun i => Submodule.subset_span ⟨i, rfl⟩
    · let σ'' : Fin (r₀ + 1) → Fin (r + 1) := Fin.snoc (fun i => Fin.castSucc (σ i)) (Fin.last r)
      let e'' : Fin (r₀ + 1) → M := Fin.snoc e e'
      have hσc : ∀ i, σ'' (Fin.castSucc i) = Fin.castSucc (σ i) := fun i => by simp [σ'']
      have hσl : σ'' (Fin.last r₀) = Fin.last r := by simp [σ'']
      have hec : ∀ i, e'' (Fin.castSucc i) = e i := fun i => by simp [e'']
      have hel : e'' (Fin.last r₀) = e' := by simp [e'']
      have hmono : Submodule.span K' (Set.range ((fun s => v (Fin.castSucc s)) ∘ σ)) ≤
          Submodule.span K' (Set.range (v ∘ σ'')) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castSucc l, by simp [hσc]⟩
      have hmono2 : Submodule.span K' (Set.range e) ≤ Submodule.span K' (Set.range e'') := by
        refine Submodule.span_mono ?_
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castSucc l, hec l⟩
      have he'mem : e' ∈ Submodule.span K' (Set.range (v ∘ σ'')) := by
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last r₀, by simp [hσl]⟩) ?_
        exact hsum_mem _ fun i => hmono (hspe i)
      refine ⟨r₀ + 1, σ'', e'', ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hel]; exact h0
        · rw [hec]; exact hne i'
      · intro μ i
        have hsplit : ∑ i', (μ i' : M) * e'' i' =
            (∑ i', (μ (Fin.castSucc i') : M) * e i') + (μ (Fin.last r₀) : M) * e' := by
          rw [Fin.sum_univ_castSucc]; simp only [hec, hel]
        rw [hsplit]
        set S0 := ∑ i', (μ (Fin.castSucc i') : M) * e i' with hS0
        have ht : ‖(μ (Fin.last r₀) : M)‖ * ‖e'‖ ≤ ‖S0 + (μ (Fin.last r₀) : M) * e'‖ := by
          by_cases hμ : (μ (Fin.last r₀) : M) = 0
          · rw [hμ, norm_zero, zero_mul]; exact norm_nonneg _
          · let c' : Fin r₀ → K' := fun i => c i - μ (Fin.castSucc i) / μ (Fin.last r₀)
            have key : S0 + (μ (Fin.last r₀) : M) * e' =
                (μ (Fin.last r₀) : M) * (v (Fin.last r) - ∑ i, (c' i : M) * e i) := by
              have hh : ∀ i, (μ (Fin.last r₀) : M) * (((μ (Fin.castSucc i) : M) /
                  (μ (Fin.last r₀) : M)) * e i) = (μ (Fin.castSucc i) : M) * e i := fun i => by
                field_simp
              simp only [c', Subfield.coe_sub, Subfield.coe_div, sub_mul, Finset.sum_sub_distrib,
                mul_sub, he', hS0]
              rw [Finset.mul_sum (s := Finset.univ) (f := fun i => (μ (Fin.castSucc i) : M) /
                (μ (Fin.last r₀) : M) * e i)]
              simp only [hh]
              ring
            rw [key, norm_mul]
            exact mul_le_mul_of_nonneg_left (hc' c') (norm_nonneg _)
        have hS : ‖S0‖ ≤ ‖S0 + (μ (Fin.last r₀) : M) * e'‖ := by
          have hdec : S0 = (S0 + (μ (Fin.last r₀) : M) * e') + -((μ (Fin.last r₀) : M) * e') := by
            ring
          rw [hdec]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [← hdec]
          · rw [norm_neg, norm_mul, ← hdec]; exact ht
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hel]; exact ht
        · rw [hec]; exact (horth (fun i => μ (Fin.castSucc i)) i').trans hS
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hel]; exact he'mem
        · rw [hec]; exact hmono (hspe i')
      · intro s
        refine Fin.lastCases ?_ (fun s' => hmono2 (hspv s')) s
        have hv : v (Fin.last r) = e' + ∑ i, (c i : M) * e i := by rw [he']; ring
        rw [hv]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨Fin.last r₀, hel⟩) ?_
        exact hsum_mem _ fun i => Submodule.subset_span ⟨Fin.castSucc i, hec i⟩
end

end FiberBlockNorm
end Desingularization.LogResolution.DeckTransformations

end SphericallyCompleteOrthogonalBasis

section TaylorCompletedFiberRestriction

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace FiberBlockNorm

lemma subfield_smul_eq_mul {M : Type u} [Field M] (K' : Subfield M) (c : K') (x : M) :
    c • x = (c : M) * x := by
  rw [Algebra.smul_def]; rfl

lemma map_smul_eq_smul_map {σ : Type} {R S : Type u} [CommRing R] [CommRing S] (ι : R →+* S) (c : R)
    (f : MvPowerSeries σ R) : map ι (c • f) = ι c • map ι f := by
  ext I; simp [coeff_map]

lemma sum_smul_sum_eq_sum_prod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m r : ℕ}
    (y : Fin m → R) (A : Fin m → Fin r → R) (f : Fin r → M) :
    ∑ b, y b • ∑ l, A b l • f l = ∑ q : Fin m × Fin r, (y q.1 * A q.1 q.2) • f q.2 := by
  rw [Fintype.sum_prod_type]; simp [Finset.smul_sum, smul_smul]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ)

theorem supNorm_sum_map_expansion_eq_restrictToFiber {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (ι : P →+* Q)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) {ι' : Type*} [Fintype ι'] (c : ι' → Q) (h : ι' → Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map ι (Y.Hj.ex (h s))) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map ι (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
  obtain ⟨e, Ψ, ⟨c₀, hc₀, hc₀0, hc₀Ψ⟩, hΨ⟩ := Y.Hj_over
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨σ', hσa, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hc₀
  have hσ0 : ∀ l, constantCoeff (σ' l) = 0 := fun l => by
    have := congrArg constantCoeff (h1 l)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc₀0, constantCoeff_subst_of_constantCoeff_eq_zero hc₀0] at this
    rw [this]; simp
  have hτQ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι (c₀ l)) ∧ constantCoeff (map ι (c₀ l)) = 0 := fun l =>
    ⟨fun I => by rw [coeff_map, hι]; exact (hc₀.1 l).1 I, by rw [constantCoeff_map, hc₀0, map_zero]⟩
  have hσQ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι (σ' l)) ∧ constantCoeff (map ι (σ' l)) = 0 := fun l =>
    ⟨fun I => by rw [coeff_map, hι]; exact (hσa.1 l).1 I, by rw [constantCoeff_map, hσ0, map_zero]⟩
  have hinv : ∀ l, subst (fun l => map ι (σ' l)) (map ι (c₀ l)) = X l := fun l => by
    rw [← map_subst (hasSubst_of_constantCoeff_zero hσ0), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0, h2, map_X]
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • map ι (Y.Hj.ex (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_map ι hι (hasBoundedCoeffs_of_isRestricted (Y.Hj.restr _)))
  have hsub : subst (fun l => map ι (c₀ l)) (∑ s, c s • map ι (Y.Hj.ex (h s))) =
      ∑ s, c s • map ι (Ψ (h s)) := by
    have hs : HasSubst (fun l => map ι (c₀ l)) :=
      hasSubst_of_constantCoeff_zero fun l => (hτQ l).2
    rw [← MvPowerSeries.substAlgHom_apply hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, MvPowerSeries.substAlgHom_apply, ← map_subst (hasSubst_of_constantCoeff_zero hc₀0), hc₀Ψ]
  rw [← supNorm_subst_eq_of_inverse hτQ hσQ hinv hbd, hsub]
  refine supNorm_congr_equiv e fun I => ?_
  simp [map_sum, coeff_map, hΨ]

theorem restrictToFiber_taylorCompleted_sum
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {ι' : Type*} [Fintype ι'] (c : ι' → P) (hc : ∀ s, c s ∈ Y.Kj) (y : ι' → Y.KKj)
    (hx : ∑ s, c s * (y s : P) ∈ Y.KKj) :
    restrictToFiber (j := j) (Y.tayj ⟨_, hx⟩) = ∑ s, c s • restrictToFiber (j := j) (Y.tayj (y s)) := by
  have e1 : (⟨∑ s, c s * (y s : P), hx⟩ : Y.KKj) =
      ∑ s, (⟨c s, Y.Kj_le (hc s)⟩ : Y.KKj) * y s := by
    apply Subtype.ext; simp
  rw [e1, map_sum, restrictToFiber_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, restrictToFiber_mul_of_varsSubset _ _ (hOnly _ (hc s)), Y.tayj_c]

theorem supNorm_restrictToFiber_taylorCompleted (x : Y.KKj) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiber (j := j) (Y.tayj x)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (Y.tayj x)) = ‖(x : P)‖ := by
  have hb : ∀ I, ‖coeff I (restrictToFiber (j := j) (Y.tayj x))‖ ≤ ‖(x : P)‖ := fun I => by
    rw [coeff_restrictToFiber]; exact Y.tayj_le x _
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiber (j := j) (Y.tayj x)) := ⟨_, hb⟩
  refine ⟨hbd, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hb) ?_⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd 0
  rwa [coeff_restrictToFiber, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, Y.tayj_c] at this

theorem blockNorm_eq_supNorm_sum_restrictToFiber (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S') {r : ℕ}
    (c : Fin r → E.Q) (h' : Fin r → S'.M) (h : Fin r → Y.S.M)
    (hh : ∀ s, ((h' s : S'.M) : K) = h s) :
    blockNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
  unfold blockNorm
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiberAt_zero, hBC.2 (h s) (h' s) (hh s), restrictToFiber_map]

end

end FiberBlockNorm
end Desingularization.LogResolution.DeckTransformations

end TaylorCompletedFiberRestriction

section BlockNormIsometry

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace FiberBlockNorm

lemma supNorm_sum_map_coeff_eq_of_orthonormal {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}
    (G : Fin m → MvPowerSeries σ Q) (hGb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (G i) ≤ 1)
    (hGo : ∀ (d : Fin m → Q) i, ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • G i')) (g : Q → Q)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (d : Fin m → Q) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ i, g (d i) • G i) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ i, d i • G i) :=
  le_antisymm
    (supNorm_sum_smul_le _ _ _ hGb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun i => by rw [hg]; exact hGo d i)
    (supNorm_sum_smul_le _ _ _ hGb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun i => by rw [← hg]; exact hGo (fun i => g (d i)) i)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ)

theorem blockNorm_apply_isometry_eq (hΦ : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h)
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S')
    (γ : E.Q ≃ₐ[k] E.Q) (hγ : IsIsometryFixing (E.i '' Y.Kj) γ) {r : ℕ} (c : Fin r → E.Q)
    (h' : Fin r → S'.M) :
    blockNorm S' hj 0 (fun s => γ (c s)) h' = blockNorm S' hj 0 c h' := by
  classical
  have hmem : ∀ h' : S'.M, ((h' : K)) ∈ Y.S.M := fun h' => hBC.1 ▸ h'.2
  obtain ⟨hh, hhd⟩ : ∃ hh : Fin r → Y.S.M, ∀ s, ((h' s : S'.M) : K) = hh s :=
    ⟨fun s => ⟨h' s, hmem _⟩, fun s => rfl⟩
  rw [blockNorm_eq_supNorm_sum_restrictToFiber Y E S' hBC _ h' hh hhd, blockNorm_eq_supNorm_sum_restrictToFiber Y E S' hBC _ h' hh hhd]
  have hΦx : ∀ h : Y.S.M, η h ∈ Y.KKj := fun h => (hΦ h).1
  have hKj : Y.T.K' ≤ Y.Kj := by rw [Y.Kj_eq]; exact le_sup_left
  obtain ⟨r₀, σ, e, hne, horth, hspe, hspv⟩ := exists_orthogonal_basis_of_sphericallyComplete Y.Kj Y.Kj_sph r (fun s => η (hh s))
  have hπ : ∀ i, ∃ π : P, π ∈ Y.Kj ∧ ‖π‖ = ‖e i‖⁻¹ := fun i => by
    obtain ⟨x, hx, hxn⟩ := Y.T.P₀_onto ‖e i‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
    exact ⟨x, hKj (Y.T.le₁ hx), hxn⟩
  choose π hπK hπn using hπ
  have hπe : ∀ i, ‖π i‖ * ‖e i‖ = 1 := fun i => by
    rw [hπn, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne i))]
  have hπ0 : ∀ i, π i ≠ 0 := fun i h0 => by
    have := hπe i; rw [h0, norm_zero, zero_mul] at this; exact zero_ne_one this
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun Y.Kj).1 (hspe i)
  choose b hb using fun s => (Submodule.mem_span_range_iff_exists_fun Y.Kj).1 (hspv s)
  obtain ⟨A, hAx⟩ : ∃ A : Matrix (Fin r₀) (Fin r₀) Y.Kj,
      ∀ i, ∑ l, (A i l : P) * η (hh (σ l)) = π i * e i := by
    refine ⟨fun i l => ⟨π i, hπK i⟩ * a i l, fun i => ?_⟩
    rw [← ha i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [subfield_smul_eq_mul, Function.comp, Subfield.coe_mul]; ring
  have hcart := Y.hull_matrix_compatible r₀ (fun l => hh (σ l)) A (fun y i => by
    have := horth (fun b => y b * ⟨π b, hπK b⟩) i
    simp only [Subfield.coe_mul] at this
    have e2 : ∑ b, (y b : P) * ∑ l, (A b l : P) * η (hh (σ l)) = ∑ b, (y b : P) * π b * e b := by
      refine Finset.sum_congr rfl fun b _ => ?_; rw [hAx, mul_assoc]
    rw [e2]
    calc ‖y i‖ = ‖(y i : P)‖ * (‖π i‖ * ‖e i‖) := by rw [hπe, mul_one]; rfl
      _ = ‖(y i : P) * π i‖ * ‖e i‖ := by rw [norm_mul, mul_assoc]
      _ ≤ _ := this)
  obtain ⟨F, hF⟩ : ∃ F : Fin r₀ → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P,
      ∀ i, F i = ∑ l, (A i l : P) • restrictToFiber (j := j) (Y.S.Φ (hh (σ l))) := ⟨_, fun i => rfl⟩
  have hxmem : ∀ i, ∑ l, (A i l : P) * ((⟨η (hh (σ l)), hΦx _⟩ : Y.KKj) : P) ∈ Y.KKj :=
    fun i => sum_mem fun l _ => mul_mem (Y.Kj_le (A i l).2) (hΦx _)
  have hFt : ∀ i, F i = restrictToFiber (j := j) (Y.tayj ⟨_, hxmem i⟩) := fun i => by
    rw [restrictToFiber_taylorCompleted_sum Y hOnly _ (fun l => (A i l).2) _ (hxmem i), hF]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hΦ _).2]
  have hFb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ 1 := fun i => by
    rw [hFt]
    obtain ⟨h1, h2⟩ := supNorm_restrictToFiber_taylorCompleted Y ⟨_, hxmem i⟩
    refine ⟨h1, le_of_eq ?_⟩
    rw [h2]
    show ‖∑ l, (A i l : P) * η (hh (σ l))‖ = 1
    rw [hAx, norm_mul, hπe]
  have hFo : ∀ (y : Fin r₀ → P) i, ‖y i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', y i' • F i') := fun y i => by
    have eH : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : P) • Y.Hj.ex (hh (σ l))) =
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • F b) := by
      have := supNorm_sum_map_expansion_eq_restrictToFiber Y (RingHom.id P) (fun x => rfl)
        (fun q : Fin r₀ × Fin r₀ => y q.1 * A q.1 q.2) (fun q => hh (σ q.2))
      simp only [map_id, RingHom.id_apply] at this
      simp only [hF]
      rw [sum_smul_sum_eq_sum_prod y (fun b l => (A b l : P)), sum_smul_sum_eq_sum_prod y (fun b l => (A b l : P))]
      exact this
    rw [← eH]; exact hcart y i
  have hrel : ∀ s, restrictToFiber (j := j) (Y.S.Φ (hh s)) = ∑ i, ((b s i : P) * (π i)⁻¹) • F i := by
    intro s
    have hv : η (hh s) = ∑ i, ((b s i : P) * (π i)⁻¹) * ((⟨_, hxmem i⟩ : Y.KKj) : P) := by
      rw [← hb s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [subfield_smul_eq_mul]
      show _ = _ * (∑ l, (A i l : P) * η (hh (σ l)))
      rw [hAx]; field_simp [hπ0 i]
    have hcm : ∀ i, (b s i : P) * (π i)⁻¹ ∈ Y.Kj := fun i => mul_mem (b s i).2 (inv_mem (hπK i))
    have hx2 : ∑ i, ((b s i : P) * (π i)⁻¹) * ((⟨_, hxmem i⟩ : Y.KKj) : P) ∈ Y.KKj :=
      hv ▸ hΦx (hh s)
    have e3 : (⟨η (hh s), hΦx _⟩ : Y.KKj) = ⟨_, hx2⟩ := Subtype.ext hv
    calc restrictToFiber (j := j) (Y.S.Φ (hh s)) = restrictToFiber (j := j) (Y.tayj ⟨η (hh s), hΦx _⟩) := by
          rw [(hΦ _).2]
      _ = restrictToFiber (j := j) (Y.tayj ⟨_, hx2⟩) := by rw [e3]
      _ = _ := restrictToFiber_taylorCompleted_sum Y hOnly _ hcm _ hx2
      _ = _ := by simp only [hFt]
  have hcomb : ∀ c' : Fin r → E.Q,
      ∑ s, c' s • map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (hh s))) =
        ∑ i, (∑ s, c' s * (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹)) •
          map (E.i : P →+* E.Q) (F i) := by
    intro c'
    simp only [hrel, map_sum, map_smul_eq_smul_map, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hcomb, hcomb]
  have hγB : ∀ s i, γ ((E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹)) =
      (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹) := fun s i =>
    hγ.2 _ ⟨_, mul_mem (b s i).2 (inv_mem (hπK i)), rfl⟩
  have hd : ∀ i, ∑ s, γ (c s) * (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹) =
      γ (∑ s, c s * (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹)) := by
    intro i; rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_; rw [map_mul γ, hγB]
  simp only [hd]
  refine supNorm_sum_map_coeff_eq_of_orthonormal (fun i => map (E.i : P →+* E.Q) (F i)) (fun i => ⟨hasBoundedCoeffs_map _ E.iso (hFb i).1,
    by rw [supNorm_map (E.i : P →+* E.Q) (fun x => E.iso x)]; exact (hFb i).2⟩)
    (fun d i => norm_le_supNorm_sum_map_of_orthonormal (E.i : P →+* E.Q) E.iso F hFb hFo d i) γ hγ.1 _

end

end FiberBlockNorm
end Desingularization.LogResolution.DeckTransformations

end BlockNormIsometry

section BlockNormEqFlagHullNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberBlockNorm

theorem blockNormEqFlagHullNorm_of_taylorMapsCompatible {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : QuotientKind) (hT : TaylorMapsCompatible k p κ) : BlockNormEqFlagHullNorm k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hs Y hsF heF hkap
  obtain ⟨-, hΦ, hOnly, -⟩ := hT K P v G η n t s e' j hj hη hF hs Y hsF heF hkap
  intro E S' hBC
  have hmem : ∀ h' : S'.M, ((h' : K)) ∈ Y.S.M := fun h' => hBC.1 ▸ h'.2
  have hΦx : ∀ h : Y.S.M, η h ∈ Y.KKj := fun h => (hΦ h).1
  refine ⟨?_, ?_, ?_⟩
  · intro r c h h' hh
    rw [blockNorm_eq_supNorm_sum_restrictToFiber Y E S' hBC c h' h (fun s => hh s),
      supNorm_sum_map_expansion_eq_restrictToFiber Y (E.i : P →+* E.Q) (fun x => E.iso x)]
  · intro r c h' hc
    obtain ⟨hh, hhd⟩ : ∃ hh : Fin r → Y.S.M, ∀ s, ((h' s : S'.M) : K) = hh s :=
      ⟨fun s => ⟨h' s, hmem _⟩, fun s => rfl⟩
    rw [blockNorm_eq_supNorm_sum_restrictToFiber Y E S' hBC _ h' hh hhd]
    have hx : ∑ s, c s * ((⟨η (hh s), hΦx _⟩ : Y.KKj) : P) ∈ Y.KKj :=
      sum_mem fun s _ => mul_mem (Y.Kj_le (hc s)) (hΦx _)
    have e1 : ∑ s, E.i (c s) • map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (hh s))) =
        map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.tayj ⟨_, hx⟩)) := by
      rw [restrictToFiber_taylorCompleted_sum Y hOnly c hc (fun s => ⟨η (hh s), hΦx _⟩) hx, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_eq_smul_map, (hΦ _).2]
      rfl
    rw [e1, supNorm_map (E.i : P →+* E.Q) (fun x => E.iso x), (supNorm_restrictToFiber_taylorCompleted Y _).2]
    simp only [hhd]
  · intro γ hγ r c h'
    exact blockNorm_apply_isometry_eq Y hΦ hOnly E S' hBC γ hγ c h'

end Desingularization.LogResolution.DeckTransformations

end BlockNormEqFlagHullNorm
