module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
public import Desingularization.LogResolution.OrthonormalFrames.ExpansionNormBound
public import Desingularization.LogResolution.OrthonormalFrames.OrthonormalTaylorExpansion
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
public import Desingularization.LogResolution.OrthonormalFrames.GluePoint
public import Desingularization.LogResolution.AdditivePolynomials.TaylorHasseDeriv

@[expose] public section

section BoundedSeriesSubmodule

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberSeries Desingularization.FiniteGeneration.UltrametricBestApproximation

section
variable {F V : Type*} [NormedField F] [IsUltrametricDist F] [AddCommGroup V] [Module F V]
  {N : V → ℝ}

theorem exists_orthonormal_span_of_sphericallyComplete (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (hdef : ∀ x, N x = 0 → x = 0)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete F) (hval : ∀ d : ℝ, 0 < d → ∃ μ : F, ‖μ‖ = d) :
    ∀ (r : ℕ) (x : Fin r → V), ∃ (m : ℕ) (z : Fin m → V),
      (∀ b, x b ∈ Submodule.span F (Set.range z)) ∧ (∀ i, N (z i) ≤ 1) ∧
      ∀ (d : Fin m → F) i, ‖d i‖ ≤ N (∑ i, d i • z i) := by
  intro r
  induction r with
  | zero => intro x; exact ⟨0, Fin.elim0, fun b => b.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ r ih =>
    intro x
    obtain ⟨m, z', hxz', hz'1, hz'on⟩ := ih (fun i => x (Fin.castSucc i))
    obtain ⟨c, hc⟩ := Desingularization.FiniteGeneration.UltrametricBestApproximation.exists_best_approximation_span hadd hsmul hsph z' hz'1 hz'on (x (Fin.last r))
    set u := x (Fin.last r) - ∑ i, c i • z' i with hu
    have hsum_mem : ∀ c' : Fin m → F, ∑ i, c' i • z' i ∈ Submodule.span F (Set.range z') :=
      fun c' => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    by_cases hN : N u = 0
    · refine ⟨m, z', fun b => ?_, hz'1, hz'on⟩
      refine Fin.lastCases ?_ (fun b => ?_) b
      · have h0 := hdef u hN
        rw [hu, sub_eq_zero] at h0
        rw [h0]; exact hsum_mem c
      · exact hxz' b
    have hNu0 : 0 < N u := lt_of_le_of_ne (Desingularization.FiniteGeneration.UltrametricBestApproximation.apply_nonneg hadd hsmul u) (Ne.symm hN)
    obtain ⟨μ, hμ⟩ := hval (N u)⁻¹ (inv_pos.2 hNu0)
    have hμ0 : μ ≠ 0 := by
      intro h; rw [h, norm_zero] at hμ; exact (inv_pos.2 hNu0).ne' hμ.symm
    have hsub : Set.range z' ⊆ Set.range (Fin.snoc (α := fun _ => V) z' (μ • u)) := by
      rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, Fin.snoc_castSucc _ _ _⟩
    refine ⟨m + 1, Fin.snoc (α := fun _ => V) z' (μ • u), ?_, ?_, ?_⟩
    · intro b
      refine Fin.lastCases ?_ (fun b => ?_) b
      · have e : x (Fin.last r) = μ⁻¹ • (μ • u) + ∑ i, c i • z' i := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, hu, sub_add_cancel]
        rw [e]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Fin.last m, Fin.snoc_last _ _⟩)) ?_
        exact Submodule.span_mono hsub (hsum_mem c)
      · exact Submodule.span_mono hsub (hxz' b)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, hsmul, hμ, inv_mul_cancel₀ hNu0.ne']
      · rw [Fin.snoc_castSucc]; exact hz'1 i
    · intro d i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      set s := ∑ i : Fin m, d (Fin.castSucc i) • z' i with hs
      set t := d (Fin.last m) • μ • u with ht
      have hNt : N t = ‖d (Fin.last m)‖ := by
        rw [ht, hsmul, hsmul, hμ, inv_mul_cancel₀ hNu0.ne', mul_one]
      have hNormLastLe : ‖d (Fin.last m)‖ ≤ N (s + t) := by
        by_cases hd : d (Fin.last m) = 0
        · rw [hd, norm_zero]; exact Desingularization.FiniteGeneration.UltrametricBestApproximation.apply_nonneg hadd hsmul _
        · have hl : d (Fin.last m) * μ ≠ 0 := mul_ne_zero hd hμ0
          have hst : s + t = (d (Fin.last m) * μ) • (x (Fin.last r) -
              ∑ i, (c i - (d (Fin.last m) * μ)⁻¹ * d (Fin.castSucc i)) • z' i) := by
            have e1 : (d (Fin.last m) * μ) • ∑ i, (c i - (d (Fin.last m) * μ)⁻¹ * d (Fin.castSucc i)) • z' i
                = (d (Fin.last m) * μ) • ∑ i, c i • z' i - s := by
              rw [Finset.smul_sum, Finset.smul_sum, hs, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, smul_smul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hl, one_mul, sub_smul]
            rw [smul_sub, e1, ht, hu, smul_sub, smul_sub, smul_smul, smul_smul]
            abel
          rw [hst, hsmul, norm_mul, hμ]
          calc ‖d (Fin.last m)‖ = ‖d (Fin.last m)‖ * (N u)⁻¹ * N u := by
                field_simp
            _ ≤ ‖d (Fin.last m)‖ * (N u)⁻¹ * N (x (Fin.last r) -
                ∑ i, (c i - (d (Fin.last m) * μ)⁻¹ * d (Fin.castSucc i)) • z' i) :=
                mul_le_mul_of_nonneg_left (hc _) (by positivity)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hNormLastLe
      · calc ‖d (Fin.castSucc i)‖ ≤ N s := hz'on (fun i => d (Fin.castSucc i)) i
          _ ≤ N (s + t) := by
            have h1 := Desingularization.FiniteGeneration.UltrametricBestApproximation.apply_sub_le_max hadd hsmul (s + t) t
            rw [add_sub_cancel_right] at h1
            exact h1.trans (max_le le_rfl (hNt ▸ hNormLastLe))
end

def boundedSeriesSubmodule (F : Type u) [NormedField F] [IsUltrametricDist F] (σ : Type) :
    Submodule F (MvPowerSeries σ F) where
  carrier := {f | HasBoundedCoeffs f}
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  smul_mem' c _ hf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c hf

section
variable {F Q : Type u} [NormedField F] [IsUltrametricDist F] [NormedField Q] [IsUltrametricDist Q]
  {σ : Type}

lemma norm_le_of_forall_norm_sum_mul_map_coeff_le (Ψ : F →+* Q) (hΨ : ∀ x, ‖Ψ x‖ = ‖x‖) {m : ℕ} (z : Fin m → MvPowerSeries σ F)
    (hz : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (z i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (z i) ≤ 1)
    (horth : ∀ (d : Fin m → F) i, ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • z i'))
    (y : Fin m → Q) {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : ∀ I, ‖∑ i, y i * Ψ (coeff I (z i))‖ ≤ ρ)
    (i : Fin m) : ‖y i‖ ≤ ρ := by
  classical
  have hr : ∀ (c : Fin m → F) i (ε : ℝ), 0 < ε →
      ∃ I : σ →₀ ℕ, ‖c i‖ ≤ ‖∑ i', c i' * coeff I (z i')‖ + ε := by
    intro c i ε hε
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', c i' • z i') :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hz i').1
    obtain ⟨I, hI⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hbd (c := Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', c i' • z i') - ε) (by linarith)
    refine ⟨I, ?_⟩
    have e : coeff I (∑ i', c i' • z i') = ∑ i', c i' * coeff I (z i') := by
      simp [map_sum]
    rw [e] at hI
    linarith [horth c i]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨θ, h0, h1, hθ⟩ := HasseDerivativeBounds.exists_pos_lt_one_lt_mul_pow_add m (norm_nonneg (y i)) hε
  obtain ⟨f, hf⟩ := HasseDerivativeBounds.exists_pow_le_norm_det m (fun (I : σ →₀ ℕ) i => coeff I (z i)) hr θ h0 h1
  let Nm : Matrix (Fin m) (Fin m) Q := Ψ.mapMatrix (Matrix.of fun l i => coeff (f l) (z i))
  have hNm : ∀ l i, Nm l i = Ψ (coeff (f l) (z i)) := fun _ _ => rfl
  have hdet : ‖Nm.det‖ = ‖Matrix.det (Matrix.of fun l i => coeff (f l) (z i))‖ := by
    rw [← RingHom.map_det, hΨ]
  have hent : ∀ l i, ‖Nm l i‖ ≤ 1 := by
    intro l i
    rw [hNm, hΨ]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hz i).1 _).trans (hz i).2
  have hcr := HasseDerivativeBounds.norm_det_mul_norm_le_of_norm_sum_mul_le Nm hent y i hρ fun l => by
    simp only [hNm]; exact hy (f l)
  rw [hdet] at hcr
  have h2 : θ ^ m * ‖y i‖ ≤ ‖Matrix.det (Matrix.of fun l i => coeff (f l) (z i))‖ * ‖y i‖ :=
    mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  nlinarith [mul_comm (θ ^ m) ‖y i‖]
end

section
variable {P : Type u} [NormedField P] {σ : Type} [Fintype σ]

lemma hasseDeriv_hasseDeriv_of_disjoint (K L : σ →₀ ℕ) (hKL : ∀ t, K t = 0 ∨ L t = 0) (f : MvPowerSeries σ P) :
    hasseDeriv K (hasseDeriv L f) = hasseDeriv (K + L) f := by
  ext C
  show (∏ s, ((C s + K s).choose (K s) : P)) * ((∏ s, (((C + K) s + L s).choose (L s) : P)) *
      coeff (C + K + L) f) = (∏ s, ((C s + (K + L) s).choose ((K + L) s) : P)) * coeff (C + (K + L)) f
  rw [← mul_assoc, ← Finset.prod_mul_distrib, add_assoc]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rcases hKL s with h | h <;> simp [h]

lemma monomialEval_zero_of_ne_zero (I : σ →₀ ℕ) (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
  classical
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  apply Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 (by simpa using hm))
  simp only [Pi.zero_apply]
  exact zero_pow (by simpa using hm)

lemma evalTsum_zero (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero_of_ne_zero I hI, mul_zero])]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, coeff_zero_eq_constantCoeff_apply]
end

end Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks

end BoundedSeriesSubmodule

section HasseDerivativeNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberSeries Desingularization.FiniteGeneration.UltrametricBestApproximation

variable {F Q : Type u} [NormedField F] [IsUltrametricDist F] [NormedField Q] [IsUltrametricDist Q]
  {σ : Type} [Fintype σ]

lemma apply_sum_smul_eq_sum_map_mul (Z : {f : MvPowerSeries σ F // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → Q)
    (hadd : ∀ f g h, h.1 = f.1 + g.1 → Z h = Z f + Z g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → Z h = Z f * Z g)
    (Ψ : F →+* Q) (hC : ∀ (c : F) f, f.1 = C c → Z f = Ψ c)
    {ι : Type*} (s : Finset ι) (c : ι → F) (g : ι → MvPowerSeries σ F) (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g i))
    (G : {f : MvPowerSeries σ F // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) (hG : G.1 = ∑ i ∈ s, c i • g i) :
    Z G = ∑ i ∈ s, Ψ (c i) * Z ⟨g i, hg i⟩ := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    rw [Finset.sum_empty]
    rw [hC 0 G (by rw [hG, Finset.sum_empty, map_zero]), map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hG ⊢
    let g1 : {f : MvPowerSeries σ F // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨c a • g a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hg a)⟩
    let g2 : {f : MvPowerSeries σ F // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
      ⟨∑ i ∈ s, c i • g i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hg i)⟩
    let gc : {f : MvPowerSeries σ F // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨C (c a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
    have h1 := hadd g1 g2 G hG
    have h2 := hmul gc ⟨g a, hg a⟩ g1 (by show c a • g a = C (c a) * g a; rw [smul_eq_C_mul])
    have h3 := hC (c a) gc rfl
    rw [h1, h2, h3, ih g2 rfl]

theorem norm_sum_hasseDeriv_le_iff_norm_sum_coeff_le (hT : Desingularization.LogResolution.DeckTransformations.OrthonormalTaylorExpansion.{u}) (hsph : Desingularization.AbsorbingWords.SphericallyComplete F)
    (hval : ∀ d : ℝ, 0 < d → ∃ μ : F, ‖μ‖ = d)
    (Z : {f : MvPowerSeries σ F // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → Q)
    (hadd : ∀ f g h, h.1 = f.1 + g.1 → Z h = Z f + Z g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → Z h = Z f * Z g) (hiso : ∀ f, ‖Z f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1)
    (Ψ : F →+* Q) (hΨ : ∀ x, ‖Ψ x‖ = ‖x‖) (hC : ∀ (c : F) f, f.1 = C c → Z f = Ψ c)
    {r : ℕ} (φ : Fin r → MvPowerSeries σ F) (hφ : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (φ s)) (c : Fin r → Q) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (∀ J, ‖∑ s, c s * Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφ s)⟩‖ ≤ ρ) ↔
      ∀ I, ‖∑ s, c s * Ψ (coeff I (φ s))‖ ≤ ρ := by
  classical
  let x : Fin r → boundedSeriesSubmodule F σ := fun s => ⟨φ s, hφ s⟩
  let N : boundedSeriesSubmodule F σ → ℝ := fun v => Desingularization.NonarchimedeanAnalysis.supNorm (v : MvPowerSeries σ F)
  have hNadd : ∀ v w : boundedSeriesSubmodule F σ, N (v + w) ≤ max (N v) (N w) := fun v w => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le v.2 w.2
  have hNsmul : ∀ (a : F) (v : boundedSeriesSubmodule F σ), N (a • v) = ‖a‖ * N v := fun a v => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul a v.2
  have hNdef : ∀ v : boundedSeriesSubmodule F σ, N v = 0 → v = 0 := fun v h =>
    Subtype.ext ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_zero_iff v.2).1 h)
  obtain ⟨m, zv, hspan, hz1, hzon⟩ := exists_orthonormal_span_of_sphericallyComplete hNadd hNsmul hNdef hsph hval r x
  let z : Fin m → MvPowerSeries σ F := fun i => (zv i : MvPowerSeries σ F)
  have hzb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (z i) := fun i => (zv i).2
  have hcoe : ∀ d : Fin m → F,
      ((∑ i, d i • zv i : boundedSeriesSubmodule F σ) : MvPowerSeries σ F) = ∑ i, d i • z i := by
    intro d; simp [z]
  have horth : ∀ (d : Fin m → F) i, ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • z i') := by
    intro d i; rw [← hcoe]; exact hzon d i
  choose B hB using fun s => (Submodule.mem_span_range_iff_exists_fun F).1 (hspan s)
  have hφz : ∀ s, φ s = ∑ b, B s b • z b := by
    intro s
    have := congrArg (fun v : boundedSeriesSubmodule F σ => (v : MvPowerSeries σ F)) (hB s)
    rw [hcoe] at this
    exact this.symm
  let y : Fin m → Q := fun b => ∑ s, c s * Ψ (B s b)
  have hI : ∀ I, ∑ s, c s * Ψ (coeff I (φ s)) = ∑ b, y b * Ψ (coeff I (z b)) := by
    intro I
    simp only [hφz, map_sum, coeff_smul, map_mul, Finset.mul_sum, y, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  have hJ : ∀ J, ∑ s, c s * Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφ s)⟩ =
      ∑ b, y b * Z ⟨hasseDeriv J (z b), hasBoundedCoeffs_hasseDeriv J (hzb b)⟩ := by
    intro J
    have e : ∀ s, Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφ s)⟩ =
        ∑ b, Ψ (B s b) * Z ⟨hasseDeriv J (z b), hasBoundedCoeffs_hasseDeriv J (hzb b)⟩ := by
      intro s
      refine apply_sum_smul_eq_sum_map_mul Z hadd hmul Ψ hC Finset.univ (B s) (fun b => hasseDeriv J (z b))
        (fun b => hasBoundedCoeffs_hasseDeriv J (hzb b)) _ ?_
      show hasseDeriv J (φ s) = _
      rw [hφz s, hasseDeriv_sum_smul]
    simp only [e, Finset.mul_sum, y, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hent1 : ∀ I b, ‖Ψ (coeff I (z b))‖ ≤ 1 := fun I b => by
    rw [hΨ]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hzb b) I).trans (hz1 b)
  have hent2 : ∀ J b, ‖Z ⟨hasseDeriv J (z b), hasBoundedCoeffs_hasseDeriv J (hzb b)⟩‖ ≤ 1 := fun J b => by
    rw [hiso]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun K => HasseDerivativeBounds.norm_coeff_hasseDeriv_le_one _ _ fun I =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hzb b) I).trans (hz1 b)
  have hup : ∀ (e : Fin m → Q), (∀ b, ‖e b‖ ≤ 1) → (∀ b, ‖y b‖ ≤ ρ) →
      ‖∑ b, y b * e b‖ ≤ ρ := by
    intro e he hy
    refine norm_sum_le_of_forall_le_of_nonneg _ _ hρ fun b _ => ?_
    rw [norm_mul]
    calc ‖y b‖ * ‖e b‖ ≤ ρ * 1 := mul_le_mul (hy b) (he b) (norm_nonneg _) hρ
      _ = ρ := mul_one ρ
  constructor
  · intro h
    have hy : ∀ b, ‖y b‖ ≤ ρ := by
      intro b
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨J, hJ'⟩ := hT F Q σ m z Z hadd hmul hiso (fun i => ⟨hzb i, hz1 i⟩) horth
        (fun i I => ⟨hasseDeriv I (z i), hasBoundedCoeffs_hasseDeriv I (hzb i)⟩) (fun _ _ => rfl) y b ε hε
      have := h J
      rw [hJ] at this
      linarith
    intro I; rw [hI]; exact hup _ (fun b => hent1 I b) hy
  · intro h
    have hy : ∀ b, ‖y b‖ ≤ ρ := fun b =>
      norm_le_of_forall_norm_sum_mul_map_coeff_le Ψ hΨ z (fun i => ⟨hzb i, hz1 i⟩) horth y hρ
        (fun I => by rw [← hI]; exact h I) b
    intro J; rw [hJ]; exact hup _ (fun b => hent2 J b) hy

end Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks

end HasseDerivativeNorm

section BlockNormEqCoeffNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberSeries Desingularization.FiniteGeneration.UltrametricBestApproximation Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks

theorem blockNormEqCoeffNorm_of_orthonormalTaylorExpansion {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : Desingularization.LogResolution.DeckTransformations.OrthonormalTaylorExpansion.{u}) : BlockNormEqCoeffNorm k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hcard hH3 hst E L Y E' S'' hBC a ha r c h h₀ f hh₀ hf
    ρ hρ
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  set i' : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hi'def
  have hi' : ∀ x, ‖i' x‖ = ‖x‖ := E'.iso
  let a' : Fin n → E'.Q := fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0
  have ha' : ∀ m, ‖a' m‖ < 1 := by
    intro m; simp only [a']; split_ifs
    · exact ha _
    · simp
  let T : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q := (MvPowerSeries.map i').comp Y.tayj
  have hTc : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖ := by
    intro x I
    simp only [T, RingHom.comp_apply, coeff_map, hi']
    exact Y.tayj_le x I
  have hTb : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x) := fun x => ⟨‖x‖, hTc x⟩
  let Xe : L.KKj →+* E'.Q := RestrictTaylor.evalRingHom T hTb a' ha'
  have hXle : ∀ x, ‖Xe x‖ ≤ ‖x‖ := by
    intro x
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha' m).le) _ (hTb x)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hTc x))
  have hXiso : ∀ x, ‖Xe x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, norm_zero, norm_zero]
    refine le_antisymm (hXle x) ?_
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : ‖Xe x‖ * ‖Xe x⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, norm_one]
    have h2 := hXle x⁻¹
    rw [norm_inv] at h2
    have h3 : 1 ≤ ‖Xe x‖ * ‖x‖⁻¹ := h1 ▸ mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at h3
    exact h3
  let Ψ : L.Kj →+* E'.Q := Xe.comp (Subfield.inclusion L.Kj_le)
  have hΨ : ∀ x, ‖Ψ x‖ = ‖x‖ := fun x => hXiso _
  let Z : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → E'.Q := fun f => Xe (L.ζ f)
  have hZadd : ∀ f g h, h.1 = f.1 + g.1 → Z h = Z f + Z g := by
    intro f g h hh; simp only [Z]; rw [L.ζ_add f g h hh, map_add]
  have hZmul : ∀ f g h, h.1 = f.1 * g.1 → Z h = Z f * Z g := by
    intro f g h hh; simp only [Z]; rw [L.ζ_mul f g h hh, map_mul]
  have hZiso : ∀ f, ‖Z f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1 := fun f => (hXiso _).trans (L.ζ_iso f)
  have hZC : ∀ (c : L.Kj) f, f.1 = C c → Z f = Ψ c := by
    intro c f hfc
    simp only [Z, Ψ, RingHom.comp_apply]
    congr 1
    exact Subtype.ext (L.ζ_C c f hfc)
  have hval : ∀ d : ℝ, 0 < d → ∃ μ : L.Kj, ‖μ‖ = d := by
    intro d hd
    obtain ⟨x, hx⟩ := hP.onto d hd.le
    have hmem : E.i x ∈ L.Kj := by
      rw [L.Kj_eq]; exact (le_sup_left : L.K' ≤ L.K' ⊔ _) (L.le₁ x)
    exact ⟨⟨E.i x, hmem⟩, (E.iso x).trans hx⟩
  let g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun s => S.Φ (h₀ s)
  have hgb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s) := fun s => ⟨_, fun I => S.vc.contr (h₀ s) I⟩
  let φ : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj := fun s => fiberSeries L (g s)
  have hφb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (φ s) := fun s => hasBoundedCoeffs_fiberSeries L (hgb s)
  have key := norm_sum_hasseDeriv_le_iff_norm_sum_coeff_le hT L.Kj_sph hval Z hZadd hZmul hZiso Ψ hΨ hZC φ hφb c hρ
  have hR : ∀ I s, Y.taylorPoint E' a (f I s) = Ψ (coeff I (φ s)) := by
    intro I s
    have e : (⟨L.ξ (f I s), L.O_le _⟩ : L.KKj) = Subfield.inclusion L.Kj_le (coeff I (φ s)) :=
      Subtype.ext (coeff_fiberSeries L I (f I s) (hf I s)).symm
    simp only [TaylorData.taylorPoint, Ψ, RingHom.comp_apply]
    rw [← e]
    rfl
  let ξK : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hroot : ∀ x : P, ∃ y, y ^ p = x := by
    have := hP.ac
    intro x
    exact IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have htay : ∀ (G : L.O) (Kx : Fin n →₀ ℕ) (hh : hasseDeriv Kx (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O),
      coeff Kx (Y.tayj (ξK G)) = L.ξ ⟨_, hh⟩ := by
    intro G Kx hh
    refine AnalyticFrames.RootComponentDecomposition.coeff_taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξK) (fun G => Y.tayj_c _)
      (fun m hm => ?_) hroot G Kx hh
    have e : ξK ⟨X m, hm⟩ = L.εj m := Subtype.ext (L.εj_eq m ⟨X m, hm⟩ rfl).symm
    rw [RingHom.comp_apply, e, Y.tayj_ε, L.εj_eq m ⟨X m, hm⟩ rfl]
  have hΦb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S''.Φ (h s)) := fun s => ⟨_, fun I => S''.vc.contr (h s) I⟩
  have hL : ∀ J s, Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (S''.Φ (h s)) J) = Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφb s)⟩ := by
    intro J s
    let G : L.O := ⟨hasseDeriv (Finsupp.mapDomain Subtype.val J) (g s), (L.O_eq _).2 (hasBoundedCoeffs_hasseDeriv _ (hgb s))⟩
    have hz : L.ζ ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφb s)⟩ = ξK G :=
      Subtype.ext (boundedSeriesEmbedding_hasseDeriv_fiberSeries L (hgb s) J (hasBoundedCoeffs_hasseDeriv J (hφb s)) G rfl)
    have hF'b : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T (ξK G)) := hTb _
    have hev : Z ⟨hasseDeriv J (φ s), hasBoundedCoeffs_hasseDeriv J (hφb s)⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (T (ξK G)) 0) := by
      simp only [Z, hz]
      show Desingularization.NonarchimedeanAnalysis.evalTsum a' (T (ξK G)) = _
      have h1 := NormDetectingFibers.evalTsum_fiberAt hj (b := (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → E'.Q)) ha (fun _ => by simp) hF'b
      have h2 : NormDetectingFibers.gluePoint a (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → E'.Q) = a' := rfl
      rw [h2] at h1
      rw [← h1, Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
      rfl
    rw [hev]
    congr 1
    ext B
    have hY : ((h s : K)) ∈ Y.S.M := hBC.1 ▸ (h s).2
    have hΦ := hBC.2 ⟨_, hY⟩ (h s) rfl
    rw [AnalyticFrames.BlockHomogeneity.coeff_fiberCoeff, AnalyticFrames.BlockHomogeneity.coeff_fiberCoeff, Finsupp.mapDomain_zero, add_zero, hΦ]
    simp only [T, RingHom.comp_apply, coeff_map]
    congr 1
    have hdisj : ∀ t, (Finsupp.mapDomain (Fin.castLE hj) B) t = 0 ∨
        (Finsupp.mapDomain Subtype.val J) t = 0 := by
      intro t
      by_cases ht : (t : ℕ) < j
      · right
        exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t', rfl⟩; exact absurd t'.2 (by omega))
      · left
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨m, rfl⟩
        exact ht (by simp [Fin.val_castLE, m.2])
    have hh : hasseDeriv (Finsupp.mapDomain (Fin.castLE hj) B) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := by
      rw [L.O_eq]; exact hasBoundedCoeffs_hasseDeriv _ ((L.O_eq _).1 G.2)
    rw [htay G _ hh]
    have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv (Finsupp.mapDomain (Fin.castLE hj) B + Finsupp.mapDomain Subtype.val J) (g s)) :=
      hasBoundedCoeffs_hasseDeriv _ (hgb s)
    rw [Y.Φ_eq (h₀ s) ⟨_, hY⟩ _ ⟨_, (L.O_eq _).2 hb2⟩ (hh₀ s).symm rfl]
    congr 1
    apply Subtype.ext
    show hasseDeriv _ (g s) = hasseDeriv _ (hasseDeriv _ (g s))
    exact (hasseDeriv_hasseDeriv_of_disjoint _ _ hdisj _).symm
  have hbsum : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj a (S''.Φ (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (NormDetectingFibers.hasBoundedCoeffs_fiberAt hj ha (hΦb s))
  have hcoeffB : ∀ J, coeff J (∑ s, c s • restrictToFiberAt hj a (S''.Φ (h s))) =
      ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (S''.Φ (h s)) J) := by
    intro J; simp only [map_sum, coeff_smul]; rfl
  have hblk : blockNorm S'' hj a c h ≤ ρ ↔ ∀ J, ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj (S''.Φ (h s)) J)‖ ≤ ρ := by
    show Desingularization.NonarchimedeanAnalysis.supNorm _ ≤ ρ ↔ _
    constructor
    · intro hle J; rw [← hcoeffB]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbsum J).trans hle
    · intro H; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun J => by rw [hcoeffB]; exact H J
  rw [hblk]
  simp only [hL, hR]
  exact key

end Desingularization.LogResolution.DeckTransformations

end BlockNormEqCoeffNorm
