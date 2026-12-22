module

public import Desingularization.LogResolution.ContractionFlows.PthPowerSubalgebra
public import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.ContractionFlows.FinitePBasisDimension

@[expose] public section

section RadicialSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralNoConstant (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop := ∀ i, CoeffNormLeOne (c i) ∧ constantCoeff (c i) = 0

lemma IsIntegralNoConstant.isAdmissibleSubst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c :=
  fun i => ⟨(h i).1, by rw [(h i).2, norm_zero]⟩

lemma IsIntegralNoConstant.hasSubst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) : HasSubst c :=
  hasSubst_of_constantCoeff_zero fun i => (h i).2

lemma IsIntegralNoConstant.hasBoundedCoeffs_subst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c g) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst fun i => (h i).2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp h.isAdmissibleSubst le_rfl zero_le_one hg

lemma IsIntegralNoConstant.hasIntegralCoeffs_subst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst c g) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst fun i => (h i).2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp h.isAdmissibleSubst le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le hg))

lemma IsIntegralNoConstant.comp {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h1 : IsIntegralNoConstant c₁) (h2 : IsIntegralNoConstant c₂) :
    IsIntegralNoConstant fun i => subst c₂ (c₁ i) :=
  fun i => ⟨h2.hasIntegralCoeffs_subst (h1 i).1, constantCoeff_subst_eq_zero h2.hasSubst (fun l => (h2 l).2) (h1 i).2⟩

lemma IsIntegralNoConstant.subst_subst {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h1 : IsIntegralNoConstant c₁) (h2 : IsIntegralNoConstant c₂) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst c₂ (subst c₁ g) = subst (fun i => subst c₂ (c₁ i)) g :=
  subst_comp_subst_apply h1.hasSubst h2.hasSubst g

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := fun I => by
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)) I
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf
  have h4 : Desingularization.NonarchimedeanAnalysis.supNorm g ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg
  nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g]

lemma IsIntegralNoConstant.subst_sum_mul {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) {ι : Type*} (s : Finset ι)
    (a b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : subst c (∑ i ∈ s, a i * b i) = ∑ i ∈ s, subst c (a i) * subst c (b i) := by
  rw [← coe_substAlgHom h.hasSubst, map_sum]
  simp only [map_mul]

lemma isRadicialSubst_X (p : ℕ) : IsRadicialSubst p (fun i => X i : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := by
  have hX : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, subst (fun i => X i : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) g = g := fun g => by
    rw [subst_self]; rfl
  refine ⟨⟨fun i => ⟨fun I => ?_, constantCoeff_X i⟩, fun g _ I => ⟨I, by rw [hX]⟩⟩,
    ⟨0, fun f hf => ⟨f, hf, by rw [hX]; simp⟩⟩, 1, fun _ => 1, fun _ => fun I => ?_,
    fun f hf => ⟨fun _ => f, fun _ => hf, by simp [hX]⟩, fun a _ i => ?_⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp
  · simp only [hX, mul_one, Finset.univ_unique, Finset.sum_singleton]
    rw [Subsingleton.elim i default]

variable {p : ℕ}

theorem isRadicialSubst_comp {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h1 : IsRadicialSubst p c₁) (h2 : IsRadicialSubst p c₂) :
    IsRadicialSubst p (fun i => subst c₂ (c₁ i)) := by
  obtain ⟨⟨g1, cw1⟩, ⟨e1, he1⟩, d1, bas1, hb1i, hb1e, hb1n⟩ := h1
  obtain ⟨⟨g2, cw2⟩, ⟨e2, he2⟩, d2, bas2, hb2i, hb2e, hb2n⟩ := h2
  have G1 : IsIntegralNoConstant c₁ := g1
  have G2 : IsIntegralNoConstant c₂ := g2
  have hs := G1.subst_subst G2
  let e : Fin (d1 * d2) ≃ Fin d1 × Fin d2 := finProdFinEquiv.symm
  let bas : Fin (d1 * d2) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun q => subst c₂ (bas1 (e q).1) * bas2 (e q).2
  have hre : ∀ F : Fin d1 → Fin d2 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, ∑ q, F (e q).1 (e q).2 = ∑ b, ∑ a, F a b := by
    intro F
    rw [e.sum_comp (fun x => F x.1 x.2), Fintype.sum_prod_type, Finset.sum_comm]
  have hkey : ∀ A : Fin (d1 * d2) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) * bas q =
      ∑ b, subst c₂ (∑ a, subst c₁ (A (e.symm (a, b))) * bas1 a) * bas2 b := by
    intro A
    have := hre fun a b => subst (fun i => subst c₂ (c₁ i)) (A (e.symm (a, b))) *
      (subst c₂ (bas1 a) * bas2 b)
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
    rw [show ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) * bas q =
      ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) *
        (subst c₂ (bas1 (e q).1) * bas2 (e q).2) from rfl, this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [G2.subst_sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs, mul_assoc]
  refine ⟨⟨G1.comp G2, fun g hg I => ?_⟩, ⟨e1 + e2, fun f hf => ?_⟩, d1 * d2, bas,
    fun q => hasIntegralCoeffs_mul (G2.hasIntegralCoeffs_subst (hb1i _)) (hb2i _), fun f hf => ?_, fun A hA q => ?_⟩
  · obtain ⟨I1, hI1⟩ := cw1 g hg I
    obtain ⟨I2, hI2⟩ := cw2 _ (G1.hasBoundedCoeffs_subst hg) I1
    exact ⟨I2, hI1.trans (by rw [← hs]; exact hI2)⟩
  · obtain ⟨g₂, hg₂i, hg₂⟩ := he2 f hf
    obtain ⟨g₁, hg₁i, hg₁⟩ := he1 g₂ hg₂i
    refine ⟨g₁, hg₁i, ?_⟩
    calc f ^ p ^ (e1 + e2) = (f ^ p ^ e2) ^ p ^ e1 := by rw [← pow_mul, ← pow_add, add_comm]
      _ = subst c₂ (g₂ ^ p ^ e1) := by rw [hg₂, subst_pow G2.hasSubst]
      _ = _ := by rw [hg₁, hs]
  · obtain ⟨a2, ha2b, ha2⟩ := hb2e f hf
    have h1' : ∀ b, ∃ a1 : Fin d1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a1 a)) ∧
        a2 b = ∑ a, subst c₁ (a1 a) * bas1 a := fun b => hb1e _ (ha2b b)
    choose a1 ha1b ha1 using h1'
    refine ⟨fun q => a1 (e q).2 (e q).1, fun q => ha1b _ _, ?_⟩
    rw [hkey, ha2]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.apply_symm_apply]
    rw [← ha1 b]
  · set T : Fin d2 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun b => ∑ a, subst c₁ (A (e.symm (a, b))) * bas1 a
    have hT : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T b) := fun b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (G1.hasBoundedCoeffs_subst (hA _)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hb1i a))
    have s1 := hb1n (fun a => A (e.symm (a, (e q).2))) (fun a => hA _) (e q).1
    have s2 := hb2n T hT (e q).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at s1
    rw [hkey]
    exact s1.trans s2
end

section
variable {k : Type u} [Field k] {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

def SpansBddSeries {M : Type u} [Field M] [Algebra k M] (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop :=
  ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (h : Fin r → M), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧
    g = ∑ s, subst c (a s) * Ψ (h s)

lemma spansBddSeries_X {M : Type u} [Field M] [Algebra k M] (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    SpansBddSeries (fun i => X i : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) Ψ := fun g hg =>
  ⟨1, fun _ => g, fun _ => 1, fun _ => hg, by
    rw [subst_self]; simp⟩

theorem spansBddSeries_comp {M₁ M₂ : Type u} [Field M₁] [Field M₂] [Algebra k M₁] [Algebra k M₂]
    {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (G1 : IsIntegralNoConstant c₁) (G2 : IsIntegralNoConstant c₂) (ι₂ : M₁ →ₐ[k] M₂)
    {Ψ₁ : M₁ →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {Ψ₂ : M₂ →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hΨ : ∀ h, Ψ₂ (ι₂ h) = subst c₂ (Ψ₁ h))
    (h1 : SpansBddSeries c₁ Ψ₁) (h2 : SpansBddSeries c₂ Ψ₂) : SpansBddSeries (fun i => subst c₂ (c₁ i)) Ψ₂ := by
  intro g hg
  obtain ⟨r, a, h, ha, hga⟩ := h2 g hg
  choose r' a' h' ha' hae using fun s => h1 (a s) (ha s)
  let E : (Σ s, Fin (r' s)) ≃ Fin (∑ s, r' s) := finSigmaFinEquiv
  let F : (s : Fin r) → Fin (r' s) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun s t =>
    subst (fun i => subst c₂ (c₁ i)) (a' s t) * Ψ₂ (ι₂ (h' s t) * h s)
  refine ⟨∑ s, r' s, fun q => a' (E.symm q).1 (E.symm q).2,
    fun q => ι₂ (h' (E.symm q).1 (E.symm q).2) * h (E.symm q).1, fun q => ha' _ _, ?_⟩
  have key : ∀ s, subst c₂ (a s) * Ψ₂ (h s) = ∑ t, F s t := by
    intro s
    rw [hae s, G2.subst_sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [F]
    rw [G1.subst_subst G2, map_mul, hΨ, mul_assoc]
  calc g = ∑ s, subst c₂ (a s) * Ψ₂ (h s) := hga
    _ = ∑ s, ∑ t, F s t := Finset.sum_congr rfl fun s _ => key s
    _ = ∑ x : (Σ s, Fin (r' s)), F x.1 x.2 := by rw [Fintype.sum_sigma]
    _ = ∑ q, F (E.symm q).1 (E.symm q).2 := (Equiv.sum_comp E.symm (fun x => F x.1 x.2)).symm
end
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

end RadicialSubstitution

section FiberSystemTransport

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems IntermediateField

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {k L L' : Type u} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']

theorem isRelativePBasis_map {σ : Type} [Fintype σ] [DecidableEq σ] {B : IntermediateField k L} {y : σ → L} (e : L ≃ₐ[k] L')
    (hy : IsRelativePBasis B y) : IsRelativePBasis (B.map (e : L →ₐ[k] L')) (fun i => e (y i)) := by
  obtain ⟨l, tb, hBt, hpb⟩ := hy
  refine ⟨l, fun i => e (tb i), ?_, ?_⟩
  · rw [hBt, IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  · have h := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_ringEquiv (e : L ≃+* L') hpb
    have h2 : (fun i => (e : L ≃+* L') (Sum.elim tb y i)) =
        Sum.elim (fun i => e (tb i)) (fun i => e (y i)) := by
      funext i; cases i <;> rfl
    rw [h2] at h
    exact h

theorem isFiberSystem_map {P : Type u} [NormedField P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} (e : L ≃ₐ[k] L') {η' : L' →ₐ[k] P} {Ψ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (h : IsFiberSystem B y (η'.comp (e : L →ₐ[k] L')) Ψ) :
    IsFiberSystem (B.map (e : L →ₐ[k] L')) (fun i => e (y i)) η' (Ψ.comp (e.symm : L' →ₐ[k] L)) := by
  obtain ⟨⟨hc, hcon, hcst⟩, het, huniv⟩ := h
  refine ⟨⟨fun h' => ?_, fun h' I => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · simpa using hc (e.symm h')
  · simpa using hcon (e.symm h') I
  · obtain ⟨b₀, hb₀, rfl⟩ := hb
    simpa using hcst b₀ hb₀
  · simpa using het
  · intro Q _ _ _ i hi σ' _ Ψ' hΨ'
    have hctr : IsContractingPolydisc B (i.comp (η'.comp (e : L →ₐ[k] L'))) (Ψ'.comp (e : L →ₐ[k] L')) := by
      obtain ⟨c1, c2, c3⟩ := hΨ'
      exact ⟨fun h => by simpa using c1 (e h), fun h I => by simpa using c2 (e h) I,
        fun b hb => by simpa using c3 (e b) ⟨b, hb, rfl⟩⟩
    obtain ⟨τ, hτ, hτΨ⟩ := huniv Q i hi σ' (Ψ'.comp (e : L →ₐ[k] L')) hctr
    refine ⟨τ, hτ, fun h' => ?_⟩
    simpa using hτΨ (e.symm h')
end

section
variable {k N M' : Type u} [Field k] [Field N] [Field M'] [Algebra k N] [Algebra k M'] {p : ℕ}
  [hp : Fact p.Prime] [CharP M' p]

theorem exists_derivation_ne_zero_of_not_mem_fieldRange [PerfectField k] (j : N →ₐ[k] M') (BN : IntermediateField k N) {m : ℕ} {y' : Fin m → M'}
    (hy' : IsRelativePBasis (BN.map j) y') {z : M'} {f : N} (hz : z ^ p = j f) (hzn : z ∉ j.fieldRange) :
    ∃ D : Derivation k N N, (∀ b ∈ BN, D b = 0) ∧ D f ≠ 0 := by
  haveI : CharP N p := (j : N →+* M').charP j.toRingHom.injective p
  by_cases hf : f ∈ baseMulPthPowers p BN
  · exfalso
    apply hzn
    obtain ⟨r, b, x, hfx⟩ := exists_sum_of_mem_baseMulPthPowers p BN hf
    refine mem_of_pow_eq_sum_mul_pow hy' j.fieldRange ?_
      (fun i => (⟨j (b i), b i, (b i).2, rfl⟩ : BN.map j)) (fun i => j (x i))
      (fun i => AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩) ?_
    · rintro _ ⟨b, _, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨b, rfl⟩
    · rw [hz, hfx, map_sum]
      simp [map_mul, map_pow]
  · obtain ⟨D, hD, hDf⟩ := exists_derivation_eq_zero_apply_eq_one (baseMulPthPowers p BN) (pow_mem_baseMulPthPowers p BN) hf
    exact ⟨D, fun b hb => hD b (le_baseMulPthPowers p BN hb), by rw [hDf]; exact one_ne_zero⟩
end
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

end FiberSystemTransport

section RelativeFiberData

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems IntermediateField

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {k : Type u} [Field k] {M M' P : Type u} [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [NormedField P] [IsUltrametricDist P] [Algebra k P] (p : ℕ) (ι : M →ₐ[k] M') {m : ℕ}
  (B : IntermediateField k M) (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)

def codRestrictField (N : IntermediateField k M') (hN : ι.fieldRange ≤ N) : M →ₐ[k] N where
  toFun x := ⟨ι x, hN ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι x y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι x y)
  commutes' c := Subtype.ext (ι.commutes c)

def HasRelativeFiberData (N : IntermediateField k M') : Prop :=
  ∃ (hN : ι.fieldRange ≤ N) (yN : Fin m → N) (ΨN : N →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P),
    IsRelativePBasis (B.map (codRestrictField ι N hN)) yN ∧ IsFiberSystem (B.map (codRestrictField ι N hN)) yN (η.comp N.val) ΨN ∧ IsRadicialSubst p c ∧
    (∀ h, ΨN (codRestrictField ι N hN h) = subst c (Ψ h)) ∧ SpansBddSeries c ΨN

theorem hasRelativeFiberData_fieldRange {y : Fin m → M} (hy : IsRelativePBasis B y) (hf : IsFiberSystem B y (η.comp ι) Ψ) :
    HasRelativeFiberData p ι B η Ψ ι.fieldRange := by
  let e : M ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have he : (e : M →ₐ[k] ι.fieldRange) = codRestrictField ι ι.fieldRange le_rfl := AlgHom.ext fun x => rfl
  have hη : (η.comp ι.fieldRange.val).comp (e : M →ₐ[k] ι.fieldRange) = η.comp ι :=
    AlgHom.ext fun x => rfl
  refine ⟨le_rfl, fun i => e (y i), Ψ.comp (e.symm : ι.fieldRange →ₐ[k] M), fun i => X i, ?_, ?_,
    isRadicialSubst_X p, fun h => ?_, spansBddSeries_X _⟩
  · rw [← he]; exact isRelativePBasis_map e hy
  · rw [← he]; exact isFiberSystem_map e (by rw [hη]; exact hf)
  · rw [← he, subst_self]; simp

theorem exists_gt_hasRelativeFiberData [hp : Fact p.Prime] [CharP M' p] [PerfectField k] (hR : SimpleRadicialExtensionFibration k p) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {y' : Fin m → M'} (hy' : IsRelativePBasis (B.map ι) y') {a : ℕ} (hpow : ∀ g : M', g ^ p ^ a ∈ ι.fieldRange)
    (N : IntermediateField k M') (hN : HasRelativeFiberData p ι B η Ψ N) (htop : N ≠ ⊤) :
    ∃ N', N < N' ∧ HasRelativeFiberData p ι B η Ψ N' := by
  classical
  obtain ⟨hNr, yN, ΨN, c, hrel, hfib, hrad, hcomp, hspan⟩ := hN
  obtain ⟨w, hw⟩ : ∃ w : M', w ∉ N := by
    by_contra h; push Not at h; exact htop (eq_top_iff.2 fun x _ => h x)
  have hex : ∃ i, w ^ p ^ i ∈ N := ⟨a, hNr (hpow w)⟩
  have hi : w ^ p ^ Nat.find hex ∈ N := Nat.find_spec hex
  have hi0 : Nat.find hex ≠ 0 := by
    intro h0; apply hw; have := hi; rw [h0] at this; simpa using this
  set z := w ^ p ^ (Nat.find hex - 1) with hzdef
  have hz : z ∉ N := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi0) one_pos)
  have hzp : z ^ p ∈ N := by
    have : z ^ p = w ^ p ^ Nat.find hex := by
      rw [hzdef, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
    rw [this]; exact hi
  set N' := N ⊔ IntermediateField.adjoin k {z}
  have hle : N ≤ N' := le_sup_left
  have hzN' : z ∈ N' := (le_sup_right : IntermediateField.adjoin k {z} ≤ N') (mem_adjoin_simple_self k z)
  have hlt : N < N' := lt_of_le_of_ne hle (fun h => hz (h ▸ hzN'))
  let incl := IntermediateField.inclusion hle
  have hNr' : ι.fieldRange ≤ N' := hNr.trans hle
  have hBB : (B.map (codRestrictField ι N hNr)).map incl = B.map (codRestrictField ι N' hNr') := by rw [IntermediateField.map_map]; rfl
  have hBMapComp : (B.map (codRestrictField ι N hNr)).map N.val = B.map ι := by rw [IntermediateField.map_map]; rfl
  have hη : (η.comp N'.val).comp incl = η.comp N.val := AlgHom.ext fun _ => rfl
  have htop' : incl.fieldRange ⊔ IntermediateField.adjoin k {(⟨z, hzN'⟩ : N')} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    set S := incl.fieldRange ⊔ IntermediateField.adjoin k {(⟨z, hzN'⟩ : N')}
    have hS : N' ≤ S.map N'.val := by
      apply sup_le
      · intro x hx
        exact ⟨⟨x, hle hx⟩, (le_sup_left : incl.fieldRange ≤ S) (AlgHom.mem_fieldRange.2 ⟨⟨x, hx⟩, rfl⟩),
          rfl⟩
      · rw [adjoin_simple_le_iff]
        exact ⟨⟨z, hzN'⟩, (le_sup_right : IntermediateField.adjoin k {(⟨z, hzN'⟩ : N')} ≤ S)
          (mem_adjoin_simple_self k _), rfl⟩
    obtain ⟨x', hx', hxx⟩ := hS hx
    have : x' = ⟨x, hx⟩ := Subtype.ext hxx
    rw [← this]; exact hx'
  obtain ⟨D, hD, hDf⟩ := exists_derivation_ne_zero_of_not_mem_fieldRange N.val (B.map (codRestrictField ι N hNr)) (by rw [hBMapComp]; exact hy')
    (z := z) (f := ⟨z ^ p, hzp⟩) rfl (by rw [fieldRange_val]; exact hz)
  obtain ⟨y'', Ψ'', c'', hrel'', hfib'', hrad'', hcomp'', hspan''⟩ :=
    hR N N' P incl m (B.map (codRestrictField ι N hNr)) yN (η.comp N'.val) ΨN ⟨z, hzN'⟩ ⟨z ^ p, hzp⟩ hBig hrel
      (by rw [hη]; exact hfib) (Subtype.ext rfl) htop' ⟨D, hD, hDf⟩ (FinitePBasisDimension.cardLtResidueField_range_comp η N'.val hSm)
  rw [hBB] at hrel'' hfib''
  refine ⟨N', hlt, hNr', y'', Ψ'', fun i => subst c'' (c i), hrel'', hfib'', isRadicialSubst_comp hrad hrad'',
    fun h => ?_, ?_⟩
  · have : codRestrictField ι N' hNr' h = incl (codRestrictField ι N hNr h) := rfl
    rw [this, hcomp'', hcomp, IsIntegralNoConstant.subst_subst hrad.1.1 hrad''.1.1]
  · exact spansBddSeries_comp hrad.1.1 hrad''.1.1 incl hcomp'' hspan hspan''
end

section
variable {k : Type u} [Field k] {M M' P : Type u} [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [NormedField P] [IsUltrametricDist P] [Algebra k P] (p : ℕ) [hp : Fact p.Prime] [CharP M' p]
  (ι : M →ₐ[k] M') {m : ℕ} (B : IntermediateField k M) (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)

theorem hasRelativeFiberData_top [PerfectField k] (hfin : Desingularization.LogResolution.AlgClosedValuedFields.HasFinitePBasis M') (hR : SimpleRadicialExtensionFibration k p) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {y' : Fin m → M'} (hy' : IsRelativePBasis (B.map ι) y') {a : ℕ} (hpow : ∀ g : M', g ^ p ^ a ∈ ι.fieldRange)
    {y : Fin m → M} (hy : IsRelativePBasis B y) (hf : IsFiberSystem B y (η.comp ι) Ψ) : HasRelativeFiberData p ι B η Ψ ⊤ := by
  suffices H : ∀ n, ∀ N, HasRelativeFiberData p ι B η Ψ N → Module.finrank N M' = n → HasRelativeFiberData p ι B η Ψ ⊤ from
    H _ _ (hasRelativeFiberData_fieldRange p ι B η Ψ hy hf) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hN hn
  by_cases htop : N = ⊤
  · rw [← htop]; exact hN
  obtain ⟨N', hlt, hN'⟩ := exists_gt_hasRelativeFiberData p ι B η Ψ hR hBig hSm hy' hpow N hN htop
  haveI := FinitePBasisDimension.finiteDimensional_of_hasFinitePBasis hfin N (fun g => hN.1 (hpow g))
  exact ih _ (hn ▸ finrank_lt_of_gt hlt) N' hN' rfl
end
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

end RelativeFiberData

section PrimePowerApproximation

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {σ : Type} {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma mvPolynomial_coeff_pow_prime_pow_eq_zero (Q : MvPolynomial σ R) (N : ℕ) (I : σ →₀ ℕ)
    (hI : ¬ ∀ m, p ^ N ∣ I m) : MvPolynomial.coeff I (Q ^ p ^ N) = 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q, sum_pow_char_pow]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun K _ => ?_
  rw [if_neg]
  rintro rfl
  exact hI fun m => by simp

lemma coeff_pow_prime_pow_eq_zero [DecidableEq σ] (F : MvPowerSeries σ R) (N : ℕ) (I : σ →₀ ℕ)
    (hI : ¬ ∀ m, p ^ N ∣ I m) : coeff I (F ^ p ^ N) = 0 := by
  have h1 : coeff I (F ^ p ^ N) = MvPolynomial.coeff I (trunc' R I (F ^ p ^ N)) := by
    rw [coeff_trunc', if_pos le_rfl]
  rw [h1, ← trunc'_trunc'_pow (Nat.one_le_pow _ _ hp.out.pos), coeff_trunc', if_pos le_rfl]
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  exact mvPolynomial_coeff_pow_prime_pow_eq_zero (p := p) (trunc' R I F) N I hI
end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [hp : Fact p.Prime] {n s : ℕ}
  {t : Fin n → K}

lemma exists_sum_monomial_mul_pow_valuation_lt (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (g : K) :
    ∃ a : (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K,
      (g ≠ 0 → v (g - ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p) < v g) ∧
      ∀ J, v ((∏ m, t m.1 ^ (J m : ℕ)) * a J ^ p) ≤ v g := by
  by_cases hg : g = 0
  · refine ⟨0, fun h => absurd hg h, fun J => ?_⟩
    simp [hg, zero_pow hp.out.ne_zero]
  · obtain ⟨a, ha⟩ := hgr.2.2 g hg
    have hS : v (∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p) = v g :=
      Valuation.map_eq_of_sub_lt v (by rwa [Valuation.map_sub_swap])
    exact ⟨a, fun _ => ha, fun J => (hgr.1 a J).trans hS.le⟩

lemma pow_mem_of_mul_mem (B : Set K) (hB1 : (1 : K) ∈ B) (hBmul : ∀ x y, x ∈ B → y ∈ B → x * y ∈ B) {x : K}
    (hx : x ∈ B) (e : ℕ) : x ^ e ∈ B := by
  induction e with
  | zero => simpa using hB1
  | succ e ih => rw [pow_succ]; exact hBmul _ _ ih hx

lemma exists_sum_mul_pow_prime_pow_valuation_lt [CharP K p] (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (B : Set K) (hB1 : (1 : K) ∈ B)
    (hBmul : ∀ x y, x ∈ B → y ∈ B → x * y ∈ B) (ht : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ B) (N : ℕ) (g : K)
    (hg : g ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (u hh : ι → K) (g' : K), (∀ l, u l ∈ B) ∧
      (∀ l, v (u l * hh l ^ p ^ N) ≤ v g) ∧ g = ∑ l, u l * hh l ^ p ^ N + g' ∧ v g' < v g := by
  have hpos : 0 < v g := v.pos_iff.2 hg
  induction N with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => g, 0, fun _ => hB1, fun _ => by simp,
      by simp, by simpa using hpos⟩
  | succ N ih =>
    obtain ⟨ι, _, u, hh, g', hu, hub, hsum, hg'⟩ := ih
    choose a ha hab using fun l => exists_sum_monomial_mul_pow_valuation_lt v hgr (hh l)
    set S : ι → K := fun l => ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a l I ^ p with hSdef
    have hmon : ∀ I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p, (∏ m, t m.1 ^ (I m : ℕ)) ∈ B := fun I =>
      Finset.prod_induction _ (· ∈ B) hBmul hB1 fun m _ => pow_mem_of_mul_mem B hB1 hBmul (ht m) _
    refine ⟨ι × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p), inferInstance,
      fun x => u x.1 * (∏ m, t m.1 ^ (x.2 m : ℕ)) ^ p ^ N, fun x => a x.1 x.2,
      ∑ l, u l * (hh l - S l) ^ p ^ N + g', fun x => hBmul _ _ (hu _) (pow_mem_of_mul_mem B hB1 hBmul (hmon _) _),
      fun x => ?_, ?_, ?_⟩
    · have e : u x.1 * (∏ m, t m.1 ^ (x.2 m : ℕ)) ^ p ^ N * a x.1 x.2 ^ p ^ (N + 1) =
          u x.1 * ((∏ m, t m.1 ^ (x.2 m : ℕ)) * a x.1 x.2 ^ p) ^ p ^ N := by
        rw [mul_pow (∏ m, t m.1 ^ (x.2 m : ℕ)), ← pow_mul, ← pow_succ', mul_assoc]
      rw [e, map_mul, map_pow]
      calc v (u x.1) * v ((∏ m, t m.1 ^ (x.2 m : ℕ)) * a x.1 x.2 ^ p) ^ p ^ N
          ≤ v (u x.1) * v (hh x.1) ^ p ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hab x.1 x.2) _) zero_le
        _ = v (u x.1 * hh x.1 ^ p ^ N) := by rw [map_mul, map_pow]
        _ ≤ v g := hub x.1
    · have hpow : ∀ l, hh l ^ p ^ N = ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) ^ p ^ N * a l I ^ p ^ (N + 1) +
          (hh l - S l) ^ p ^ N := by
        intro l
        have : hh l = S l + (hh l - S l) := by ring
        conv_lhs => rw [this]
        rw [add_pow_char_pow, hSdef, sum_pow_char_pow]
        congr 1
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ']
      rw [Fintype.sum_prod_type]
      conv_lhs => rw [hsum]
      simp_rw [hpow, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun I _ => ?_
      ring
    · refine Valuation.map_add_lt v (Valuation.map_sum_lt v (ne_of_gt hpos) fun l _ => ?_) hg'
      rw [map_mul, map_pow]
      have hN0 : p ^ N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
      by_cases hhl : hh l = 0
      · have hS0 : S l = 0 := by
          refine Finset.sum_eq_zero fun I _ => ?_
          have := hab l I
          rw [hhl, map_zero] at this
          exact (Valuation.zero_iff v).1 (le_antisymm this zero_le)
        rw [hhl, hS0, sub_zero, map_zero, zero_pow hN0, mul_zero]; exact hpos
      · by_cases hu0 : v (u l) = 0
        · rw [hu0, zero_mul]; exact hpos
        · calc v (u l) * v (hh l - S l) ^ p ^ N < v (u l) * v (hh l) ^ p ^ N :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (ha l hhl) zero_le hN0)
                (pos_iff_ne_zero.2 hu0)
            _ = v (u l * hh l ^ p ^ N) := by rw [map_mul, map_pow]
            _ ≤ v g := hub l
end
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

end PrimePowerApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems IntermediateField Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem radicialExtensionFibration_of_simple {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hR : SimpleRadicialExtensionFibration k p) (hF : FiberSystems.FiberSystemBaseChangeAndVolume k p) : RadicialExtensionFibration k p := by
  intro M M' P _ _ _ _ _ _ _ ι m a B y y' η Ψ hBig hEss hpow hy hy' hfib hSm
  haveI : CharP M' p := charP_of_injective_algebraMap (algebraMap k M').injective p
  obtain ⟨hN, yT, ΨT, c, hrel, hfT, hrad, hcomp, hspan⟩ :=
    hasRelativeFiberData_top p ι B η Ψ hEss hR hBig hSm hy' hpow hy hfib
  let e : (⊤ : IntermediateField k M') ≃ₐ[k] M' := IntermediateField.topEquiv
  have hBe : (B.map (codRestrictField ι ⊤ hN)).map (e : (⊤ : IntermediateField k M') →ₐ[k] M') = B.map ι := by
    rw [IntermediateField.map_map]; rfl
  have hη : η.comp (e : (⊤ : IntermediateField k M') →ₐ[k] M') =
      η.comp (⊤ : IntermediateField k M').val :=
    AlgHom.ext fun _ => rfl
  have hrel' := isRelativePBasis_map e hrel
  have hfib' := isFiberSystem_map (η' := η) e (by rw [hη]; exact hfT)
  rw [hBe] at hrel' hfib'
  have hfin := ((hF M' P m (B.map ι) _ η _ hBig hrel' hfib' hSm).2.1 y' hy')
  refine ⟨ΨT.comp (e.symm : M' →ₐ[k] (⊤ : IntermediateField k M')), c, hfin, hrad, fun h => ?_,
    fun g hg => ?_⟩
  · rw [← hcomp h]; rfl
  · obtain ⟨r, a', h', ha', hg'⟩ := hspan g hg
    refine ⟨r, a', fun s => e (h' s), ha', ?_⟩
    rw [hg']
    refine Finset.sum_congr rfl fun s _ => ?_
    simp

theorem contractionHigherCoeffNormLt_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] :
    ContractionHigherCoeffNormLt k p := by
  intro K P _ _ _ _ _ v n s t B η σ _ Ψ hgr hη htB hctr h hh I hI
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨m0, hm0⟩ : ∃ m0, I m0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hI (Finsupp.ext hc)
  have hI' : ¬ ∀ m, p ^ I m0 ∣ I m := fun hd =>
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hd m0))
      (not_le.2 (Nat.lt_pow_self hp.out.one_lt))
  obtain ⟨ι, _, u, hh', g', hu, -, hsum, hg'⟩ := exists_sum_mul_pow_prime_pow_valuation_lt v hgr (B : Set K) B.one_mem
    (fun x y hx hy => B.mul_mem hx hy) htB (I m0) h hh
  have hcoeff : coeff I (Ψ h) = coeff I (Ψ g') := by
    rw [hsum, map_add, map_sum, map_add, map_sum, Finset.sum_eq_zero, zero_add]
    intro l _
    rw [map_mul, hctr.cst _ (hu l), map_pow, coeff_C_mul, coeff_pow_prime_pow_eq_zero _ _ _ hI', mul_zero]
  rw [hcoeff, hη h]
  calc ‖coeff I (Ψ g')‖ ≤ ‖η g'‖ := hctr.contr g' I
    _ = v g' := hη g'
    _ < v h := by exact_mod_cast hg'

end Desingularization.LogResolution.ArtinSchreierFlows
