module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Desingularization.LogResolution.AdditivePolynomials.TaylorProperties

@[expose] public section

section PointEmbeddingExpansion

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma pointEmbedding_mem_completedFirstVarsField (Y : TaylorData L) (h : Y.S.M) : L.η h ∈ L.KKj := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  have hx := L.ξ_L ⟨h, hm⟩ ⟨S₀.Φ ⟨h, hm⟩, (L.O_eq _).2 ⟨_, S₀.vc.contr ⟨h, hm⟩⟩⟩ rfl
  rw [← hx]
  exact L.O_le _

theorem flagTaylor_pointEmbedding [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) : Y.tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ = Y.S.Φ h := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  let h₀ : S₀.M := ⟨h, hm⟩
  let f : L.O := ⟨S₀.Φ h₀, (L.O_eq _).2 ⟨_, S₀.vc.contr h₀⟩⟩
  have hf : L.ξ f = L.η h := L.ξ_L h₀ f rfl
  let ξ' : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hxf : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ : L.KKj) = ξ' f :=
    Subtype.ext (by show L.η h = L.ξ f; exact hf.symm)
  ext I
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.LogResolution.DeckTransformations.hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := hasBoundedCoeffs_hasseDeriv I ((L.O_eq _).1 f.2)
  have hT := coeff_taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξ')
    (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
    (fun m hm => by
      have hξ : ξ' ⟨X m, hm⟩ = L.εj m := Subtype.ext ((L.εj_eq m ⟨X m, hm⟩ rfl).symm)
      rw [RingHom.comp_apply, hξ, Y.tayj_ε, ← (L.εj_eq m ⟨X m, hm⟩ rfl)])
    hroot f I ((L.O_eq _).2 hb)
  rw [hxf, ← RingHom.comp_apply, hT]
  exact (Y.Φ_eq h₀ h I ⟨_, (L.O_eq _).2 hb⟩ rfl rfl).symm

theorem subst_inl_expansion_eq_subst_coordChange [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) :
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Y.Φ h) = subst Y.c (Y.S.Φ h) := by
  rw [← Y.taylor_pointEmbedding, ← flagTaylor_pointEmbedding hroot Y h]
  exact Y.taylor_eq_subst_coordChange ⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ (Y.L_le h)

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end PointEmbeddingExpansion

section LinearSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma exists_eq_single_of_degree_eq_one {σ : Type} (F : σ →₀ ℕ) (h : F.degree = 1) : ∃ b, F = Finsupp.single b 1 := by
  classical
  have hne : F ≠ 0 := by rintro rfl; simp at h
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hne
  refine ⟨b, ?_⟩
  have hdeg : F.degree = ∑ i ∈ F.support, F i := rfl
  have hle : F b ≤ F.degree := by
    rw [hdeg]
    exact Finset.single_le_sum (f := fun m => F m) (fun _ _ => Nat.zero_le _) hb
  have hb1 : F b = 1 := by have := Finsupp.mem_support_iff.1 hb; omega
  ext m
  by_cases hm : m = b
  · subst hm; simp [hb1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    by_contra hc
    have h2 : F b + F m ≤ F.degree := by
      rw [hdeg, ← Finset.sum_pair (f := fun m => F m) (Ne.symm hm)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact hb
        · exact Finsupp.mem_support_iff.2 hc) (fun _ _ _ => Nat.zero_le _)
    omega

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {R : Type u} [NormedField R]

lemma hasOrderAtLeast_finsuppProd_pow (d : ℕ) (γ : σ → MvPowerSeries τ R) (hγ : ∀ b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast d (γ b)) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (d * I.degree) (I.prod fun s e => γ s ^ e) := by
  classical
  have hdeg : I.degree = ∑ i ∈ I.support, I i := rfl
  rw [Finsupp.prod, hdeg, Finset.mul_sum]
  induction I.support using Finset.induction_on with
  | empty => simpa using (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 0 (1 : MvPowerSeries τ R))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((hγ a).pow (I a)).mul ih

theorem eq_zero_of_subst_eq_C_of_det_ne_zero [Finite τ] (F : σ → MvPowerSeries σ R) (γ : σ → MvPowerSeries τ R)
    (h0 : ∀ b, constantCoeff (γ b) = 0) (hF : ∀ a, subst γ (F a) = C (constantCoeff (F a)))
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).det ≠ 0) : γ = 0 := by
  classical
  have hs : HasSubst γ := hasSubst_of_constantCoeff_zero h0
  have key : ∀ d, 1 ≤ d → ∀ b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast d (γ b) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · intro b K hK
        have : K = 0 := by
          have : K.degree = 0 := by omega
          exact (Finsupp.degree_eq_zero_iff K).1 this
        rw [this, coeff_zero_eq_constantCoeff_apply, h0]
      · have ihd := ih hdpos
        have hK : ∀ K : τ →₀ ℕ, K.degree = d → ∀ b, coeff K (γ b) = 0 := by
          intro K hKd
          have hK0 : K ≠ 0 := by rintro rfl; simp at hKd; omega
          have hlin : ∀ a, ∑ b, coeff (Finsupp.single b 1) (F a) * coeff K (γ b) = 0 := by
            intro a
            have e := congrArg (coeff K) (hF a)
            rw [coeff_C, if_neg hK0, coeff_subst hs] at e
            rw [← e]
            rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun b => Finsupp.single b 1)]
            · rw [Finset.sum_image (fun b _ b' _ h => by
                simpa using (Finsupp.single_left_inj (one_ne_zero)).1 h)]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp [Finsupp.prod_single_index, smul_eq_mul]
            · intro I hI
              rw [Function.mem_support] at hI
              simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
              rcases Nat.lt_or_ge I.degree 2 with h2 | h2
              · rcases Nat.lt_or_ge I.degree 1 with h1 | h1
                · exfalso; apply hI
                  have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
                  subst this
                  simp [coeff_one, hK0]
                · obtain ⟨b, hb⟩ := exists_eq_single_of_degree_eq_one I (by omega)
                  exact ⟨b, hb.symm⟩
              · exfalso; apply hI
                have := hasOrderAtLeast_finsuppProd_pow d γ ihd I K (by nlinarith)
                rw [this, smul_zero]
          have hmv : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).mulVec
              (fun b => coeff K (γ b)) = 0 := by
            ext a; simpa [Matrix.mulVec, dotProduct] using hlin a
          have := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
          intro b; exact congrFun this b
        intro b K hKlt
        rcases Nat.lt_or_ge K.degree d with h | h
        · exact ihd b K h
        · exact hK K (by omega) b
  funext b
  ext K
  rw [Pi.zero_apply, map_zero]
  exact key (K.degree + 1) (by omega) b K (by omega)

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end LinearSubstitution
