module

public import Desingularization.LogResolution.OrthonormalFrames.BoundedSeriesSubalgebra

@[expose] public section

section NormEvalFarFromRoots

open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] {σ : Type} [LinearOrder σ]
  [Finite σ] {Kj : Subfield Q} (KKj : Subfield Q) (ζ : {f : MvPowerSeries σ Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → KKj)
  (hadd : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
  (hmul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
  (hC : ∀ (c : Kj) f, f.1 = C c → (ζ f : Q) = c)

include hadd hmul hC in
theorem one_le_norm_eval_div_boundedSeriesAlgHom (hiso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) (F : Polynomial Kj) (hm : F.Monic)
    (hroot : ∀ z ∈ (F.map Kj.subtype).roots, ∀ c ∈ Kj, 1 ≤ ‖z - c‖) (a b : boundedSeriesSubalgebra (σ := σ) Kj)
    (hb : ‖boundedSeriesAlgHom KKj ζ hadd hmul hC b‖ = 1) :
    1 ≤ ‖(F.map Kj.subtype).eval (boundedSeriesAlgHom KKj ζ hadd hmul hC a / boundedSeriesAlgHom KKj ζ hadd hmul hC b)‖ := by
  set z := boundedSeriesAlgHom KKj ζ hadd hmul hC
  set Fq := F.map Kj.subtype
  set d := F.natDegree
  have hd : Fq.natDegree = d := Polynomial.natDegree_map _
  have hb0 : z b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    exact zero_ne_one hb
  set H : boundedSeriesSubalgebra (σ := σ) Kj := MvPolynomial.aeval ![a, b] (F.homogenize d)
  have e1 : z H = Fq.eval (z a / z b) * (z b) ^ d := by
    have h1 : z H = MvPolynomial.aeval ![z a, z b] (F.homogenize d) := by
      have := MvPolynomial.comp_aeval_apply (R := Kj) z (f := ![a, b]) (F.homogenize d)
      show z (MvPolynomial.aeval ![a, b] (F.homogenize d)) = _
      have hx : (fun i => z (![a, b] i)) = ![z a, z b] := by
        funext i
        fin_cases i <;> rfl
      rw [this, hx]
    rw [h1, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, ← Polynomial.homogenize_map]
    have := Polynomial.eval_homogenize (p := F.map (algebraMap Kj Q)) (n := d)
      (by rw [Polynomial.natDegree_map]) ![z a, z b] (by simpa using hb0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this]
    simp only [Fq, Polynomial.eval_map]
    rfl
  have e2 : ‖z H‖ = Desingularization.NonarchimedeanAnalysis.supNorm (H : MvPowerSeries σ Kj) := by
    rw [boundedSeriesAlgHom_apply]
    exact hiso _
  have e3 : (MvPowerSeries.map Kj.subtype (H : MvPowerSeries σ Kj)) =
      (Fq.roots.map fun w => MvPowerSeries.map Kj.subtype a.1 -
        MvPowerSeries.C w * MvPowerSeries.map Kj.subtype b.1).prod := by
    rw [coe_aeval_boundedSeriesSubalgebra]
    have : (fun i => ((![a, b] i : boundedSeriesSubalgebra (σ := σ) Kj) : MvPowerSeries σ Kj)) = ![a.1, b.1] := by
      funext i
      fin_cases i <;> rfl
    rw [this, map_subtype_aeval_homogenize, ← hd, aeval_homogenize_eq_prod_roots Fq (hm.map _)]
  have hbs : Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map Kj.subtype b.1) = 1 := by
    rw [supNorm_map_subtype, ← hiso ⟨b.1, b.2⟩]
    exact hb
  have e4 := (hasBoundedCoeffs_and_one_le_supNorm_prod _ _ (hasBoundedCoeffs_map_subtype a.2) (hasBoundedCoeffs_map_subtype b.2) hbs Fq.roots fun w hw => by
    exact supNorm_map_le_supNorm_sub_C_mul w (hroot w hw) a.1 b.1 a.2 b.2).2
  rw [← e3, supNorm_map_subtype, ← e2, e1, norm_mul, norm_pow, hb, one_pow, mul_one] at e4
  exact e4

include hadd hmul hC in
theorem one_le_norm_eval_of_forall_root_far (hiso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) (hfull : ∀ r : ℝ, 0 < r → ∃ c ∈ Kj, ‖c‖ = r)
    (hdense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e)
    (F : Polynomial Kj) (hm : F.Monic) (hF : ∀ i, ‖F.coeff i‖ ≤ 1)
    (hroot : ∀ z ∈ (F.map Kj.subtype).roots, ∀ c ∈ Kj, 1 ≤ ‖z - c‖) (y : Q) (hy : y ∈ KKj)
    (hy1 : ‖y‖ ≤ 1) : 1 ≤ ‖(F.map Kj.subtype).eval y‖ := by
  set z := boundedSeriesAlgHom KKj ζ hadd hmul hC
  obtain ⟨f, g, hfg⟩ := hdense ⟨y, hy⟩ 1 one_pos
  have hfg' : ‖y - (ζ f : Q) / ζ g‖ < 1 := by simpa using hfg
  have key : ∃ a b : boundedSeriesSubalgebra (σ := σ) Kj, ‖y - z a / z b‖ < 1 ∧ ‖z b‖ = 1 := by
    by_cases hg : (ζ g : Q) = 0
    · refine ⟨0, 1, ?_, by simp⟩
      simpa [hg] using hfg'
    obtain ⟨c, hcK, hc⟩ := hfull ‖(ζ g : Q)‖⁻¹ (by positivity)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      exact (inv_ne_zero (norm_ne_zero_iff.2 hg)) hc.symm
    refine ⟨algebraMap Kj _ ⟨c, hcK⟩ * ⟨f.1, f.2⟩, algebraMap Kj _ ⟨c, hcK⟩ * ⟨g.1, g.2⟩, ?_, ?_⟩
    · rw [map_mul, map_mul, AlgHom.commutes, boundedSeriesAlgHom_apply, boundedSeriesAlgHom_apply]
      have : (algebraMap Kj Q ⟨c, hcK⟩) = c := rfl
      rw [this, mul_div_mul_left _ _ hc0]
      exact hfg'
    · rw [map_mul, AlgHom.commutes, boundedSeriesAlgHom_apply, norm_mul]
      have : (algebraMap Kj Q ⟨c, hcK⟩) = c := rfl
      rw [this, hc]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)
  obtain ⟨a, b, hab, hb⟩ := key
  have hw : ‖z a / z b‖ ≤ 1 := by
    have : z a / z b = y - (y - z a / z b) := by ring
    rw [this]
    exact norm_sub_le_of_norm_le hy1 hab.le
  have h1 := one_le_norm_eval_div_boundedSeriesAlgHom KKj ζ hadd hmul hC hiso F hm hroot a b hb
  have hFq : ∀ i, ‖(F.map Kj.subtype).coeff i‖ ≤ 1 := fun i => by
    rw [Polynomial.coeff_map]
    exact hF i
  have h2 := norm_eval_sub_eval_le _ hFq hy1 hw
  by_contra hlt
  push_neg at hlt
  have : (F.map Kj.subtype).eval (z a / z b) =
      (F.map Kj.subtype).eval y - ((F.map Kj.subtype).eval y - (F.map Kj.subtype).eval (z a / z b)) := by
    ring
  rw [this] at h1
  exact absurd h1 (not_le.2 (by
    rw [sub_eq_add_neg]
    exact norm_add_lt_of_norm_lt hlt (by rw [norm_neg]; exact lt_of_le_of_lt h2 hab)))

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

end NormEvalFarFromRoots

section NormEvalLowerBound

open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] {σ : Type} [LinearOrder σ]
  [Finite σ] {Kj : Subfield Q} (KKj : Subfield Q) (ζ : {f : MvPowerSeries σ Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → KKj)
  (hadd : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
  (hmul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
  (hC : ∀ (c : Kj) f, f.1 = C c → (ζ f : Q) = c)
  (hiso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) (hfull : ∀ r : ℝ, 0 < r → ∃ c ∈ Kj, ‖c‖ = r)
  (hdense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e)

omit [IsAlgClosed Q] [LinearOrder σ] [Finite σ] in
lemma eval_map_subtype (F : Polynomial Kj) (c : Kj) : (F.map Kj.subtype).eval (c : Q) = ((F.eval c : Kj) : Q) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Kj.subtype c

include hadd hmul hC hiso hfull hdense in
theorem one_le_norm_eval_of_forall_one_le_norm_eval (F : Polynomial Kj) (hm : F.Monic) (hF : ∀ i, ‖F.coeff i‖ ≤ 1)
    (hno : ∀ c : Kj, ‖c‖ ≤ 1 → 1 ≤ ‖F.eval c‖) (y : Q) (hy : y ∈ KKj) (hy1 : ‖y‖ ≤ 1) :
    1 ≤ ‖(F.map Kj.subtype).eval y‖ := by
  have hFq : ∀ i, ‖(F.map Kj.subtype).coeff i‖ ≤ 1 := fun i => by
    rw [Polynomial.coeff_map]; exact hF i
  refine one_le_norm_eval_of_forall_root_far KKj ζ hadd hmul hC hiso hfull hdense F hm hF ?_ y hy hy1
  intro z hz c hc
  by_contra hlt
  push Not at hlt
  have hz0 : (F.map Kj.subtype).eval z = 0 := (Polynomial.mem_roots'.1 hz).2
  have hz1 : ‖z‖ ≤ 1 := norm_le_one_of_isRoot_monic _ (hm.map _) hFq hz0
  have hc1 : ‖c‖ ≤ 1 := by
    have : c = z - (z - c) := by ring
    rw [this]; exact norm_sub_le_of_norm_le hz1 hlt.le
  have h1 := hno ⟨c, hc⟩ hc1
  have h2 := norm_eval_sub_eval_le _ hFq hc1 hz1
  have e : (F.map Kj.subtype).eval c = ((F.eval ⟨c, hc⟩ : Kj) : Q) := eval_map_subtype F ⟨c, hc⟩
  rw [hz0, sub_zero, e] at h2
  have : ‖c - z‖ < 1 := by rw [← norm_neg, neg_sub]; exact hlt
  exact absurd (lt_of_le_of_lt h2 this) (not_lt.2 h1)

include hadd hmul hC hiso hfull hdense in
theorem exists_norm_sub_lt_one_of_norm_eval_lt_one : ∀ (d : ℕ) (F : Polynomial Kj), F.Monic → F.natDegree = d → (∀ i, ‖F.coeff i‖ ≤ 1) →
    ∀ y ∈ KKj, ‖y‖ ≤ 1 → ‖(F.map Kj.subtype).eval y‖ < 1 → ∃ c ∈ Kj, ‖y - c‖ < 1 := by
  intro d
  induction d with
  | zero =>
    intro F hm hd hF y hy hy1 hlt
    exfalso
    rw [Polynomial.eq_one_of_monic_natDegree_zero hm hd] at hlt
    simp at hlt
  | succ d ih =>
    intro F hm hd hF y hy hy1 hlt
    by_cases hex : ∃ c : Kj, ‖c‖ ≤ 1 ∧ ‖F.eval c‖ < 1
    · obtain ⟨c, hc1, hcF⟩ := hex
      by_cases hyc : ‖y - c‖ < 1
      · exact ⟨c, c.2, hyc⟩
      have hc1' : ‖(c : Q)‖ ≤ 1 := hc1
      have hyc1 : ‖y - (c : Q)‖ = 1 := le_antisymm (norm_sub_le_of_norm_le hy1 hc1') (not_lt.1 hyc)
      have hq : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
      set G := F /ₘ (Polynomial.X - Polynomial.C c) with hGdef
      have hdeg : (Polynomial.X - Polynomial.C c).degree ≤ F.degree := by
        rw [Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hm.ne_zero, hd]
        exact_mod_cast (by omega : 1 ≤ d + 1)
      have hGm : G.Monic := by
        have := Polynomial.leadingCoeff_divByMonic_of_monic hq hdeg
        rw [Polynomial.Monic, hGdef, this, hm.leadingCoeff]
      have hGd : G.natDegree = d := by
        rw [hGdef, Polynomial.natDegree_divByMonic _ hq, Polynomial.natDegree_X_sub_C, hd]; simp
      have hG : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => by
        rw [hGdef, Polynomial.coeff_divByMonic_X_sub_C]
        refine norm_sum_le_of_norm_le _ _ zero_le_one fun l _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hc1) (norm_nonneg _) (hF l)
      have hdec : F = (Polynomial.X - Polynomial.C c) * G + Polynomial.C (F.eval c) := by
        have := Polynomial.modByMonic_add_div F (Polynomial.X - Polynomial.C c)
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, ← hGdef] at this
        rw [add_comm]; exact this.symm
      have hev : (F.map Kj.subtype).eval y =
          (y - c) * (G.map Kj.subtype).eval y + ((F.eval c : Kj) : Q) := by
        conv_lhs => rw [hdec]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        rfl
      have hGy : ‖(G.map Kj.subtype).eval y‖ < 1 := by
        have : (G.map Kj.subtype).eval y * (y - c) = (F.map Kj.subtype).eval y - ((F.eval c : Kj) : Q) := by
          rw [hev]; ring
        have h2 := congrArg norm this
        rw [norm_mul, hyc1, mul_one] at h2
        rw [h2, sub_eq_add_neg]
        exact norm_add_lt_of_norm_lt hlt (by rw [norm_neg]; exact hcF)
      exact ih G hGm hGd hG y hy hy1 hGy
    · push Not at hex
      exact absurd hlt (not_lt.2 (one_le_norm_eval_of_forall_one_le_norm_eval KKj ζ hadd hmul hC hiso hfull hdense F hm hF hex y hy hy1))

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

end NormEvalLowerBound
