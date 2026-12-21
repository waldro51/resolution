import Desingularization.LogResolution.IsometricExtensions.FrobeniusRootComponents

section ContractingPolydiscSupNorm

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

lemma norm_finsum_le {ι : Type*} (g : ι → Q) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖g i‖ ≤ C) :
    ‖∑ᶠ i, g i‖ ≤ C := by
  classical
  by_cases hf : (Function.support g).Finite
  · rw [finsum_eq_sum g hf]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i
  · rw [finsum_of_infinite_support hf, norm_zero]
    exact hC

theorem coeffNormLe_subst {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffNormLeOne (τ l))
    (h0 : ∀ l, constantCoeff (τ l) = 0) {f : MvPowerSeries (Fin m) Q} {C : ℝ} (hC : 0 ≤ C)
    (hf : CoeffNormLe C f) : CoeffNormLe C (subst τ f) := by
  intro e
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0)]
  refine norm_finsum_le _ hC fun d => ?_
  rw [smul_eq_mul, norm_mul]
  have hd : CoeffNormLe 1 (d.prod fun s e => τ s ^ e) := by
    unfold Finsupp.prod
    exact coeffNormLe_prod _ _ fun s _ => CoeffNormLe.pow (hτ s) _
  calc _ ≤ C * 1 := mul_le_mul (hf d) (hd e) (norm_nonneg _) hC
    _ = C := mul_one C

theorem subst_sum_smul {τ : Fin m → MvPowerSeries (Fin m) Q} (h0 : ∀ l, constantCoeff (τ l) = 0)
    {r : ℕ} (c : Fin r → Q) (f : Fin r → MvPowerSeries (Fin m) Q) :
    subst τ (∑ s, c s • f s) = ∑ s, c s • subst τ (f s) := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_sum]
  simp only [map_smul]

end

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {m : ℕ}

lemma hasBoundedCoeffs_sum_smul_of_isContractingPolydisc {B : IntermediateField k L} {η : L →ₐ[k] Q} {Φ : L →ₐ[k] MvPowerSeries (Fin m) Q}
    (hc : IsContractingPolydisc B η Φ) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Φ (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hc.contr (h s)⟩

theorem supNorm_sum_smul_le_of_isFiberSystem {B : IntermediateField k L} {y : Fin m → L} {η₁ : L →ₐ[k] Q}
    {Φ₁ Φ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q} (h1 : IsFiberSystem B y η₁ Φ₁) (h2 : IsContractingPolydisc B η₁ Φ₂)
    {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₂ (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₁ (h s)) := by
  obtain ⟨τ, hτ, hΦ⟩ := h1.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Φ₂
    (by simpa using h2)
  have heq : ∑ s, c s • Φ₂ (h s) = subst τ (∑ s, c s • Φ₁ (h s)) := by
    rw [subst_sum_smul (fun l => (hτ l).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s)]
    congr 2
  rw [heq]
  have hb := hasBoundedCoeffs_sum_smul_of_isContractingPolydisc h1.ctr c h
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (coeffNormLe_subst (fun l => (hτ l).1) (fun l => (hτ l).2)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb))

theorem supNorm_sum_smul_eq_of_isFiberSystem {B : IntermediateField k L} {y : Fin m → L} {η₁ : L →ₐ[k] Q}
    {Φ₁ Φ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q} (h1 : IsFiberSystem B y η₁ Φ₁) (h2 : IsFiberSystem B y η₁ Φ₂)
    {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₂ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ₁ (h s)) :=
  le_antisymm (supNorm_sum_smul_le_of_isFiberSystem h1 h2.ctr c h) (supNorm_sum_smul_le_of_isFiberSystem h2 h1.ctr c h)

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end ContractingPolydiscSupNorm

section OrthonormalTaylorSum

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [PerfectRing P p] {m : ℕ} {O : Subalgebra P (MvPowerSeries (Fin m) P)}
  {E : Type u} [Field E] [CharP E p]

omit [IsUltrametricDist P] in
include p in
theorem apply_algebraMap_eq_C (ψ : O →+* E) (tay : E →+* MvPowerSeries (Fin m) E)
    (htc : ∀ x, constantCoeff (tay x) = x) (c : P) :
    tay (ψ (algebraMap P O c)) = C (ψ (algebraMap P O c)) := by
  classical
  ext J
  by_cases hJ0 : J = 0
  · subst hJ0
    rw [coeff_zero_eq_constantCoeff_apply, htc, coeff_zero_C]
  · set N := ∑ l, J l
    have hJ : ∀ l, J l < p ^ N := fun l =>
      lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    have hc : algebraMap P O c =
        (algebraMap P O ((iterateFrobeniusEquiv P p N).symm c)) ^ p ^ N := by
      rw [← map_pow, iterateFrobeniusEquiv_symm_pow]
    rw [hc, map_pow, coeff_apply_pow_char_pow_eq_zero tay N _ J hJ0 hJ, coeff_C, if_neg hJ0]

include p in
lemma exists_forall_lt_pow {d : ℕ} (I : Fin d → (Fin m →₀ ℕ)) : ∃ N : ℕ, ∀ a l, I a l < p ^ N := by
  refine ⟨∑ a, ∑ l, I a l, fun a l =>
    lt_of_le_of_lt ?_ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)⟩
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun a => ∑ l, I a l) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a))

end

section
variable {E : Type u} [NormedField E] {p : ℕ}

lemma isOrthonormalPBasis_comp {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
    {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (e : σ' ≃ σ) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (u ∘ e) := by
  classical
  let F : (σ' → Fin p) ≃ (σ → Fin p) := e.arrowCongr (Equiv.refl _)
  have hprod : ∀ I' : σ' → Fin p,
      ∏ m', (u ∘ e) m' ^ (I' m' : ℕ) = ∏ m, u m ^ ((F I') m : ℕ) := by
    intro I'
    rw [← Equiv.prod_comp e (fun m => u m ^ ((F I') m : ℕ))]
    refine Finset.prod_congr rfl fun m' _ => ?_
    simp [F, Equiv.arrowCongr_apply]
  have hsum : ∀ a : (σ → Fin p) → E,
      ∑ I', (∏ m', (u ∘ e) m' ^ (I' m' : ℕ)) * a (F I') ^ p =
      ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p := by
    intro a
    simp_rw [hprod]
    exact Equiv.sum_comp F (fun I => (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
  refine ⟨fun x => ?_, fun a' J' => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 x
    exact ⟨fun I' => a (F I'), by rw [ha, hsum]⟩
  · obtain ⟨h1, h2⟩ := hu.2 (fun I => a' (F.symm I)) (F J')
    refine ⟨?_, fun m' => h2 (e m')⟩
    have := hsum (fun I => a' (F.symm I))
    simp only [Equiv.symm_apply_apply] at this h1
    rw [this]
    exact h1

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

noncomputable def taylorSumFinZero (tay : E →+* MvPowerSeries (Fin m) E) :
    E →+* MvPowerSeries (Fin m ⊕ Fin 0) E :=
  (rename (R := E) (Sum.inl : Fin m → Fin m ⊕ Fin 0)).toRingHom.comp tay

lemma coeff_mapDomain_inl_taylorSumFinZero (tay : E →+* MvPowerSeries (Fin m) E) (x : E) (I : Fin m →₀ ℕ) :
    coeff (Finsupp.mapDomain Sum.inl I) (taylorSumFinZero tay x) = coeff I (tay x) := by
  have := coeff_embDomain_rename (R := E)
    (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin 0) (tay x) I
  rw [Finsupp.embDomain_eq_mapDomain] at this
  exact this

lemma isTaylorMap_taylorSumFinZero (u : Fin m → E) (tay : E →+* MvPowerSeries (Fin m) E)
    (htc : ∀ x, constantCoeff (tay x) = x) (htu : ∀ l, tay (u l) = C (u l) + X l)
    (htl : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) :
    IsTaylorMap (Sum.elim u (Fin.elim0 : Fin 0 → E)) (taylorSumFinZero tay) where
  const x := by simp [taylorSumFinZero, constantCoeff_rename, htc]
  gen j := by
    rcases j with l | j
    · simp [taylorSumFinZero, htu, rename_X]
    · exact j.elim0
  le x J := by
    simp only [taylorSumFinZero, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [coeff_rename]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun I _ => htl x I

end

section
variable {Q : Type u} [NormedField Q] {σ : Type}

lemma supNorm_map_of_isometry (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries σ Q) :
    Desingularization.NonarchimedeanAnalysis.supNorm (map g f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  simp [Desingularization.NonarchimedeanAnalysis.supNorm, coeff_map, hg]

variable [IsUltrametricDist Q]

theorem supNorm_sum_smul_eq_of_orthonormal {d : ℕ} (w₁ w₂ : Fin d → MvPowerSeries σ Q)
    (h₁ : ∀ b J, ‖coeff J (w₁ b)‖ ≤ 1) (h₂ : ∀ b J, ‖coeff J (w₂ b)‖ ≤ 1)
    (o₁ : ∀ (c : Fin d → Q) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w₁ b')‖)
    (o₂ : ∀ (c : Fin d → Q) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w₂ b')‖)
    (c : Fin d → Q) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • w₁ b) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • w₂ b) := by
  have key : ∀ (v w : Fin d → MvPowerSeries σ Q), (∀ b J, ‖coeff J (v b)‖ ≤ 1) →
      (∀ b J, ‖coeff J (w b)‖ ≤ 1) →
      (∀ (c : Fin d → Q) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w b')‖) →
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • v b) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • w b) := by
    intro v w hv hw ow
    have hbw : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ b, c b • w b) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨1, hw b⟩
    have hcb : ∀ b, ‖c b‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • w b) := fun b => by
      obtain ⟨J, hJ⟩ := ow c b
      exact hJ.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbw J)
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) ?_
    refine coeffNormLe_sum _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) _ fun b _ => ?_
    exact ((show CoeffNormLe 1 (v b) from hv b).smul (c b)).mono (by rw [mul_one]; exact hcb b)
  exact le_antisymm (key w₁ w₂ h₁ h₂ o₂) (key w₂ w₁ h₂ h₁ o₁)

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end OrthonormalTaylorSum
