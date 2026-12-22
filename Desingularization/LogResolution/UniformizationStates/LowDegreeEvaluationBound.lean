module

public import Desingularization.LogResolution.UniformizationStates.PowerSeriesAlgHomExt
public import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

section RescaledTaylor

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {n : ℕ}

noncomputable def rescaledTaylor (η : K →ₐ[k] P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K) :
    K →ₐ[k] MvPowerSeries (Fin n) P where
  toRingHom := (rescale (fun i => η (τ i))).comp ((MvPowerSeries.map η.toRingHom).comp T.toRingHom)
  commutes' c := by
    classical
    ext I
    have e1 : (algebraMap k (MvPowerSeries (Fin n) K)) c = C (algebraMap k K c) :=
      MvPowerSeries.algebraMap_apply
    have e2 : (algebraMap k (MvPowerSeries (Fin n) P)) c = C (algebraMap k P c) :=
      MvPowerSeries.algebraMap_apply
    show coeff I (rescale (fun i => η (τ i)) (MvPowerSeries.map η.toRingHom (T (algebraMap k K c)))) = _
    rw [T.commutes, e1, e2, coeff_rescale, MvPowerSeries.coeff_map, coeff_C, coeff_C]
    split_ifs with h
    · subst h; simp
    · simp

lemma coeff_rescaledTaylor (η : K →ₐ[k] P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K) (g : K)
    (I : Fin n →₀ ℕ) : coeff I (rescaledTaylor η T τ g) = (∏ i, η (τ i) ^ I i) * η (coeff I (T g)) := by
  simp only [rescaledTaylor, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply, coeff_rescale,
    MvPowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

variable {η : K →ₐ[k] P} {T : K →ₐ[k] MvPowerSeries (Fin n) K} {τ : Fin n → K}
  (hT0 : ∀ g, constantCoeff (T g) = g) (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
include hT0

lemma constantCoeff_rescaledTaylor (g : K) : constantCoeff (rescaledTaylor η T τ g) = η g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaledTaylor, coeff_zero_eq_constantCoeff_apply, hT0]
  simp

include hT1 in
lemma rescaledTaylor_apply_coord (i : Fin n) : rescaledTaylor η T τ (τ i) = C (η (τ i)) + η (τ i) • X i := by
  classical
  ext I
  rw [coeff_rescaledTaylor, hT1]
  simp only [map_add, coeff_C, coeff_X, coeff_smul, smul_eq_mul]
  by_cases h0 : I = 0
  · subst h0
    have : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun h => by
      have := congrArg Finsupp.degree h; simp at this
    simp [this]
  · by_cases h1 : I = Finsupp.single i 1
    · subst h1
      simp only [h0, ↓reduceIte, map_zero, map_one, zero_add, mul_one]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
      · simp
    · simp [h0, h1]

omit hT0 in
lemma norm_coeff_rescaledTaylor_le {v : Valuation K ℝ≥0} (hη : ∀ g, ‖η g‖ = v g) {c : ℝ≥0}
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (g : K) (I : Fin n →₀ ℕ) : ‖coeff I (rescaledTaylor η T τ g)‖ ≤ ((c : ℝ) ^ 2) ^ I.degree * v g := by
  rw [coeff_rescaledTaylor, norm_mul, norm_prod]
  simp only [norm_pow, hη]
  have := hTb g I
  rw [← pow_mul]
  calc (∏ i, (v (τ i) : ℝ) ^ I i) * (v (coeff I (T g)) : ℝ)
      = ((v (coeff I (T g)) * ∏ i, v (τ i) ^ I i : ℝ≥0) : ℝ) := by push_cast; ring
    _ ≤ ((c ^ (2 * I.degree) * v g : ℝ≥0) : ℝ) := by exact_mod_cast this
    _ = (c : ℝ) ^ (2 * I.degree) * v g := by push_cast; ring

include hT1 in
lemma hasUnitCostCoordinatePresentation_rescaledTaylor [IsUltrametricDist P] {v : Valuation K ℝ≥0} (hη : ∀ g, ‖η g‖ = v g)
    (hτ0 : ∀ i, τ i ≠ 0) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasUnitCostCoordinatePresentation v (rescaledTaylor η T τ) := by
  intro i
  have hne : η (τ i) ≠ 0 := by
    intro h; have := hη (τ i); rw [h, norm_zero] at this
    exact hτ0 i ((map_eq_zero v).1 (by exact_mod_cast this.symm))
  refine ⟨τ i, (η (τ i))⁻¹, -1, ?_, ?_, by simp⟩
  · rw [rescaledTaylor_apply_coord hT0 hT1, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_eq_C_mul,
      ← map_mul, inv_mul_cancel₀ hne, map_one]
    simp
  · rw [norm_inv, hη, inv_mul_cancel₀]
    intro h; exact hτ0 i ((map_eq_zero v).1 (by exact_mod_cast h))

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end RescaledTaylor

section TaylorChart

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

section
variable {P : Type u} [CommRing P] {n : ℕ}

lemma coeff_single_subst_of_constantCoeff_eq_zero {G : Fin n → MvPowerSeries (Fin n) P} (hG0 : ∀ i, constantCoeff (G i) = 0)
    {F : MvPowerSeries (Fin n) P} (hF0 : constantCoeff F = 0) (l : Fin n) :
    coeff (Finsupp.single l 1) (subst G F) =
      ∑ j, coeff (Finsupp.single j 1) F * coeff (Finsupp.single l 1) (G j) := by
  set E : Fin n → MvPowerSeries (Fin n) P := fun _ => F
  set A : Matrix (Fin n) (Fin n) P := fun _ j => coeff (Finsupp.single j 1) F
  have h2 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.vanishesBelowDegree_two_subst_nonlinearPart (E := E) (A := A) (fun _ => hF0) (fun _ _ => rfl) l G hG0
  have hF : F = ∑ j, A l j • X j + Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart E A l := by simp [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart, E]
  conv_lhs => rw [hF]
  rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.subst_sum_smul_X_add hG0, map_add, h2 _ (by rw [Finsupp.degree_single]; norm_num), add_zero, map_sum]
  simp [A, coeff_smul]

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {v : Valuation K ℝ≥0} {n : ℕ}

def HasTaylorCharts (p : ℕ) (v : Valuation K ℝ≥0) (n : ℕ) : Prop :=
  ∀ c : ℝ≥0, 1 < c → ∃ (τ : Fin n → K) (T : K →ₐ[k] MvPowerSeries (Fin n) K),
    (∀ g, constantCoeff (T g) = g) ∧ (∀ i, T (τ i) = C (τ i) + X i) ∧ (∀ i, τ i ≠ 0) ∧
    (∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p) ∧
    ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

theorem exists_isVirtualCoordinates (hP : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (η : K →ₐ[k] P) (hη : ∀ g, ‖η g‖ = v g) (hch : HasTaylorCharts (k := k) p v n) :
    ∃ Φ : K →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨τ₀, T₀, hT0, hT1, hτ0, -, hTb⟩ := hch 2 (by norm_num)
  set Θ := rescaledTaylor η T₀ τ₀
  have hX : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasUnitCostCoordinatePresentation v Θ := hasUnitCostCoordinatePresentation_rescaledTaylor hT0 hT1 hη hτ0
  have hΘc : ∀ g, constantCoeff (Θ g) = η g := constantCoeff_rescaledTaylor hT0
  have hΘb : ∀ g I, ‖coeff I (Θ g)‖ ≤ (4 : ℝ) ^ I.degree * v g := fun g I => by
    have := norm_coeff_rescaledTaylor_le hη hTb g I; norm_num at this; exact this
  obtain ⟨x, hx1, hxlow⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_orthonormal_basis_linearPartSeminorm (p := p) hX hp2 hP honto (by norm_num : (0 : ℝ) < 4) hΘb
  have hlift := fun m => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_lift_of_linearPartSeminorm_le_one hX hp2 hP (x m) (hx1 m)
  choose E hE0 hE1 hEnu using hlift
  set A : Matrix (Fin n) (Fin n) P := fun m l => x m l
  have hli : LinearIndependent P (fun m => A m) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have := hxlow c m
    rw [show (∑ j, c j • x j) = 0 from hc, (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isUltrametricSeminorm_linearPartSeminorm hX hp2).map_zero] at this
    exact norm_le_zero_iff.1 this
  have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  set B := A⁻¹
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hAu)
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  obtain ⟨G, hG0, hG1, hGE⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one E A B hE0 (fun m l => hE1 m l) hAB
  have hs := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasSubst_of_constantCoeff_eq_zero hG0
  let Φ : K →ₐ[k] MvPowerSeries (Fin n) P := ((substAlgHom hs).restrictScalars k).comp Θ
  have hΦ : ∀ g, Φ g = subst G (Θ g) := fun g => by simp [Φ]
  have hgen : ∀ (N : ℕ) (m : Fin n) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P),
      (∀ s, ‖a s‖ * v (h s) ≤ c) ∧ Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p N (X m) (∑ s, a s • Φ (h s)) := by
    intro N m c hc
    obtain ⟨r, h, a, hcost, he⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt (hEnu m N) hc)
    refine ⟨r, h, a, hcost, ?_⟩
    have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.subst hG0 he
    rw [hGE m, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.subst_sum_smul hG0] at this
    simpa [hΦ] using this
  refine ⟨Φ, ⟨fun g => ?_, ?_, fun N m c hc => ?_⟩⟩
  · rw [hΦ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hG0, constantCoeff_rescaledTaylor hT0]
  · have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_coeff_le_valuation_of_subst_approx v (fun g => Φ g) hgen ?_
    · intro g I; rw [hη]; exact this g I
    intro c hc
    set c' : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
    have hc' : 1 < c' := by
      show (1 : ℝ) < Real.sqrt c
      rw [Real.lt_sqrt zero_le_one]; simpa using hc
    have hc'2 : ((c' : ℝ)) ^ 2 = c := Real.sq_sqrt (by linarith)
    obtain ⟨τ, T, hTc0, hTc1, hτc0, hspan, hTcb⟩ := hch c' hc'
    set Θc := rescaledTaylor η T τ
    have hΘcc : ∀ g, constantCoeff (Θc g) = η g := constantCoeff_rescaledTaylor hTc0
    have hne : ∀ i, η (τ i) ≠ 0 := fun i h => by
      have := hη (τ i); rw [h, norm_zero] at this
      exact hτc0 i ((map_eq_zero v).1 (by exact_mod_cast this.symm))
    set D : Fin n → MvPowerSeries (Fin n) P := fun i => (η (τ i))⁻¹ • (Φ (τ i) - C (η (τ i)))
    have hD0 : ∀ i, constantCoeff (D i) = 0 := fun i => by
      simp only [D, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hΦ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hG0,
        hΘc, sub_self, mul_zero]
    have hsD := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasSubst_of_constantCoeff_eq_zero hD0
    refine ⟨fun g => Θc g, D, hD0, fun i l => ?_, fun g I => ?_, fun g => ?_⟩
    · set F : MvPowerSeries (Fin n) P := (η (τ i))⁻¹ • (Θ (τ i) - C (η (τ i)))
      have hF0 : constantCoeff F = 0 := by
        simp only [F, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hΘc, sub_self,
          mul_zero]
      have hDF : D i = subst G F := by
        simp only [D, F, hΦ]
        rw [subst_smul hs, subst_sub hs, subst_C]
      set z : Fin n → P := fun j => coeff (Finsupp.single j 1) F
      have hz : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.linearPartSeminorm v Θ p z ≤ 1 := by
        refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.linearPartSeminorm_le ⟨zero_le_one, F, ?_, hF0, fun l => rfl⟩
        have e : F = (η (τ i))⁻¹ • Θ (τ i) + (-1 : P) • Θ 1 := by
          simp only [F, map_one, smul_sub, smul_eq_C_mul, map_neg, map_one, neg_mul, one_mul]
          rw [← map_mul, inv_mul_cancel₀ (hne i), map_one]; ring
        rw [e]
        refine ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator 1 _ (τ i)).mono ?_).add ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator 1 (-1) 1).mono (by simp))
        rw [norm_inv, hη, inv_mul_cancel₀]
        intro h; exact hτc0 i ((map_eq_zero v).1 (by exact_mod_cast h))
      set y : Fin n → P := fun m => ∑ j, z j * B j m
      have hzy : (∑ m, y m • x m) = z := by
        funext j
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum]
        have : ∀ j', ∑ m, B j' m * x m j = (B * A) j' j := fun j' => (Matrix.mul_apply).symm
        simp only [this, hBA, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      have := hxlow y l
      rw [hzy] at this
      rw [hDF, coeff_single_subst_of_constantCoeff_eq_zero hG0 hF0 l]
      simp only [hG1]
      exact this.trans hz
    · have := norm_coeff_rescaledTaylor_le (η := η) (T := T) (τ := τ) hη hTcb g I
      rwa [hc'2] at this
    · have hU := algHom_ext_of_constantCoeff (p := p) Φ (((substAlgHom hsD).restrictScalars k).comp Θc) τ hspan
        (fun g => by simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          substAlgHom_apply, hΦ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hG0, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hD0, hΘc, hΘcc])
        (fun i => by
          simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
            substAlgHom_apply, Θc, rescaledTaylor_apply_coord hTc0 hTc1, subst_add hsD, subst_C, subst_smul hsD,
            subst_X hsD, D, smul_smul, mul_inv_cancel₀ (hne i), one_smul]
          ring)
      have := congrArg (fun F : K →ₐ[k] MvPowerSeries (Fin n) P => F g) hU
      simpa using this
  · obtain ⟨r, h, a, hcost, he⟩ := hgen N m c hc
    exact ⟨r, h, a, fun s => by rw [hη]; exact hcost s, fun I hI => (he I hI).symm⟩

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end TaylorChart

section SeparatingBasisTaylorChart

open scoped NNReal
open IntermediateField
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma card_eq_of_isSeparatingBasis {p : ℕ} [Fact p.Prime] [CharP K p] {n n' : ℕ} {τ : Fin n → K} {τ' : Fin n' → K}
    (h : IsSeparatingBasis k τ) (h' : IsSeparatingBasis k τ') : n = n' := by
  have hp : ringExpChar K = p := ringExpChar.eq K p
  have e1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K n := ⟨τ, by
    have h0 := h; unfold IsSeparatingBasis IsPBasis at h0; rw [hp] at h0; exact h0⟩
  have e2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K n' := ⟨τ', by
    have h0 := h'; unfold IsSeparatingBasis IsPBasis at h0; rw [hp] at h0; exact h0⟩
  exact (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p K (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p K n e1)).2 n n' e1 e2

lemma ne_zero_of_isOrthoPBasis {p : ℕ} [hp : Fact p.Prime] {v : Valuation K ℝ≥0} {n : ℕ} {τ : Fin n → K} {c : ℝ≥0}
    (h : IsOrthoPBasis v p τ c) (i : Fin n) : τ i ≠ 0 := by
  classical
  intro h0
  let I0 : Fin n → Fin p := fun _ => ⟨1, hp.out.one_lt⟩
  have hs : ∑ I, evalMonomial τ I * (if I = I0 then (1 : K) else 0) ^ p = 0 := by
    have hpz : p ≠ 0 := hp.out.ne_zero
    simp only [ite_pow, one_pow, zero_pow hpz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I0, h0])
  have := congrFun (h.1 _ hs) I0
  simp at this

section
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] (v : Valuation K ℝ≥0) {n : ℕ} (τ : Fin n → K)
  {c : ℝ≥0} (hc : 1 ≤ c) (hopb : IsOrthoPBasis v p τ c)
include hc hopb

theorem exists_sum_prod_pow_mul_pow_pow_le : ∀ (N : ℕ) (h : K), ∃ (ι : Type) (_ : Fintype ι) (E : ι → Fin n → ℕ) (g : ι → K),
    h = ∑ s, (∏ i, τ i ^ E s i) * g s ^ p ^ N ∧
      ∀ s, v ((∏ i, τ i ^ E s i) * g s ^ p ^ N) ≤ c ^ p ^ N * v h := by
  intro N
  induction N with
  | zero =>
    intro h
    refine ⟨Unit, inferInstance, fun _ _ => 0, fun _ => h, by simp, fun _ => ?_⟩
    simp only [pow_zero, Finset.prod_const_one, one_mul, pow_one]
    exact le_mul_of_one_le_left (by positivity) hc
  | succ N ih =>
    intro h
    obtain ⟨ι, hι, E, g, hsum, hbd⟩ := ih h
    choose a ha hab using fun s => hopb.2 (g s)
    refine ⟨ι × (Fin n → Fin p), inferInstance, fun x i => E x.1 i + (x.2 i : ℕ) * p ^ N,
      fun x => a x.1 x.2, ?_, fun x => ?_⟩
    · conv_lhs => rw [hsum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hg : g s ^ p ^ N = ∑ I, (evalMonomial τ I) ^ p ^ N * a s I ^ p ^ (N + 1) := by
        rw [ha s, sum_pow_char_pow]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ']
      rw [hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [evalMonomial, ← Finset.prod_pow, ← mul_assoc, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    · obtain ⟨s, I⟩ := x
      have h1 := hab s I
      have h2 := hbd s
      simp only
      have e : (∏ i, τ i ^ (E s i + (I i : ℕ) * p ^ N)) * a s I ^ p ^ (N + 1) =
          (∏ i, τ i ^ E s i) * (evalMonomial τ I * a s I ^ p) ^ p ^ N := by
        rw [mul_pow, ← mul_assoc]
        congr 1
        · rw [evalMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_mul, ← pow_add]
        · rw [← pow_mul, pow_succ']
      rw [e, map_mul, map_pow]
      calc v (∏ i, τ i ^ E s i) * v (evalMonomial τ I * a s I ^ p) ^ p ^ N
          ≤ v (∏ i, τ i ^ E s i) * (c * v (g s)) ^ p ^ N := by gcongr
        _ = c ^ p ^ N * v ((∏ i, τ i ^ E s i) * g s ^ p ^ N) := by
            rw [map_mul, map_pow, mul_pow]; ring
        _ ≤ c ^ p ^ N * (c ^ p ^ N * v h) := by gcongr
        _ = c ^ (p ^ N + p ^ N) * v h := by rw [pow_add]; ring
        _ ≤ c ^ p ^ (N + 1) * v h := by
            gcongr
            rw [pow_succ]; nlinarith [hp.out.two_le, Nat.one_le_pow N p hp.out.pos]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime]
  [CharP K p] [CharP P p]

lemma norm_le_of_distLE {η Q : K → P} {d : ℝ} (hd : d < 1) (h : Desingularization.NonarchimedeanAnalysis.DistLE η Q d) (x : K) :
    ‖Q x‖ ≤ ‖η x‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (Q x - η x) (η x)
  rw [sub_add_cancel] at h1
  refine h1.trans (max_le ?_ le_rfl)
  exact (h x).trans (mul_le_of_le_one_left (norm_nonneg _) hd.le)

theorem algHom_eq_of_distLE_of_apply_eq (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hη : ∀ g, ‖η g‖ = v g) {n : ℕ}
    (τ : Fin n → K) {c : ℝ≥0} (hc : 1 ≤ c) (hopb : IsOrthoPBasis v p τ c) (Q Q' : K →ₐ[k] P) {d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d * c < 1) (hQ : Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑Q) d) (hQ' : Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑Q') d)
    (hτ : ∀ i, Q (τ i) = Q' (τ i)) : Q = Q' := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hd1 : d < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hd0 hc1) hdc
  ext h
  by_contra hne
  have hx : 0 < ‖Q h - Q' h‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hbound : ∀ N, ‖Q h - Q' h‖ ≤ (d * c) ^ p ^ N * v h := by
    intro N
    obtain ⟨ι, _, E, g, hsum, hbd⟩ := exists_sum_prod_pow_mul_pow_pow_le v τ hc hopb N h
    have hdiff : Q h - Q' h = ∑ s, Q (∏ i, τ i ^ E s i) * (Q (g s) - Q' (g s)) ^ p ^ N := by
      conv_lhs => rw [hsum]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : Q (∏ i, τ i ^ E s i) = Q' (∏ i, τ i ^ E s i) := by simp [map_prod, map_pow, hτ]
      rw [map_mul, map_mul, this, map_pow, map_pow, ← mul_sub, sub_pow_char_pow]
    rw [hdiff]
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by positivity) fun s _ => ?_
    have hg : ‖Q (g s) - Q' (g s)‖ ≤ d * v (g s) := by
      have := IsUltrametricDist.norm_add_le_max (Q (g s) - η (g s)) (η (g s) - Q' (g s))
      rw [sub_add_sub_cancel] at this
      refine this.trans (max_le ?_ ?_)
      · rw [← hη]; exact hQ (g s)
      · rw [norm_sub_rev, ← hη]; exact hQ' (g s)
    have hb := hbd s
    rw [map_mul, map_pow] at hb
    rw [norm_mul, norm_pow]
    calc ‖Q (∏ i, τ i ^ E s i)‖ * ‖Q (g s) - Q' (g s)‖ ^ p ^ N
        ≤ v (∏ i, τ i ^ E s i) * (d * v (g s)) ^ p ^ N := by
          gcongr
          · exact (norm_le_of_distLE hd1 hQ _).trans (hη _).le
      _ = d ^ p ^ N * ((v (∏ i, τ i ^ E s i) * v (g s) ^ p ^ N : ℝ≥0) : ℝ) := by
          push_cast; ring
      _ ≤ d ^ p ^ N * ((c ^ p ^ N * v h : ℝ≥0) : ℝ) := by gcongr
      _ = (d * c) ^ p ^ N * v h := by push_cast; ring
  have hdc0 : 0 ≤ d * c := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hx (by positivity : (0:ℝ) < v h + 1)) hdc
  have h1 := hbound m
  have h2 : (d * c) ^ p ^ m ≤ (d * c) ^ m :=
    pow_le_pow_of_le_one hdc0 hdc.le (Nat.lt_pow_self hp.out.one_lt).le
  have h3 : (d * c) ^ m * v h < ‖Q h - Q' h‖ := by
    rw [lt_div_iff₀ (by positivity)] at hm
    nlinarith [NNReal.coe_nonneg (v h), pow_nonneg hdc0 m]
  nlinarith [NNReal.coe_nonneg (v h)]

end

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end SeparatingBasisTaylorChart

section VirtualCoordinateEvaluation

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [Algebra k P] [CompleteSpace P] in
lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

lemma hasBoundedCoeffs_of_isVirtualCoordinates {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (h : K) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) := ⟨‖η h‖, hΦ.contr h⟩

noncomputable def evalFamily (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h)) (a : Fin n → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : K →ₐ[k] P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hb x) (hb y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hb x) (hb y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma evalFamily_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h)) (a : Fin n → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (h : K) : evalFamily Φ hb a ha h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) := rfl

lemma evalTsum_sum_smul {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {r : ℕ} (c : Fin r → P)
    (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) := by
  have key : ∀ s : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ s, c s • f s) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c t • f t) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hb1 ih.2⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha hb1 ih.2, ih.1, smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hf t), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  exact (key _).1

lemma distLE_evalFamily {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ m, ‖a m‖ ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑(evalFamily Φ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ) a ha)) ρ := by
  intro h
  rw [evalFamily_apply]
  have hb := hasBoundedCoeffs_of_isVirtualCoordinates hΦ h
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) - η h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h - C (η h)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖η h‖ 1 (Φ h - C (η h)) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hΦ.const, constantCoeff_C, sub_self, norm_zero]
      positivity
    · have h0 : 1 - J.degree = 0 := by
        have := (Finsupp.degree_eq_zero_iff J).not.2 hJ
        omega
      rw [h0, pow_zero, mul_one, map_sub, coeff_C, if_neg hJ, sub_zero]
      exact hΦ.contr h J
  have hn := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1 hρ (norm_nonneg _) hfil
  rw [pow_one] at hn
  linarith [hn]

theorem eq_of_evalTsum_eq_of_isVirtualCoordinates {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) {a a' : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ g, Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ g) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (Φ g)) : a = a' := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hra, hra'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc ha ha'
  funext m
  by_contra hne
  have hx : 0 < ‖a m - a' m‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hbound : ∀ N, ‖a m - a' m‖ ≤ 2 * ρ ^ p ^ N := by
    intro N
    obtain ⟨r, hs, as, hcost, hco⟩ := hΦ.gen N m 2 (by norm_num)
    set W := ∑ s, as s • Φ (hs s) - X m
    have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, as s • Φ (hs s)) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ _)
    have hev : ∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b →
        Desingularization.NonarchimedeanAnalysis.evalTsum b W = ∑ s, as s * Desingularization.NonarchimedeanAnalysis.evalTsum b (Φ (hs s)) - b m := fun b hb => by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hsb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m),
        evalTsum_sum_smul hb _ _ (fun s => hasBoundedCoeffs_of_isVirtualCoordinates hΦ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 2 (p ^ N) W := by
      intro J
      by_cases hJ : ∀ i, J i < p ^ N
      · rw [map_sub, hco J hJ, sub_self, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i, hi⟩ := hJ
        have h0 : p ^ N - J.degree = 0 := by
          have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_le_degree (n := n) J i
          omega
        rw [h0, pow_zero, mul_one, map_sub]
        refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by norm_num) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (norm_nonneg _)).trans (hcost s)
        · rw [coeff_X]
          split_ifs <;> norm_num
    have e : a m - a' m = Desingularization.NonarchimedeanAnalysis.evalTsum a' W - Desingularization.NonarchimedeanAnalysis.evalTsum a W := by
      rw [hev a ha, hev a' ha']
      simp only [h]
      ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hra' (by norm_num) hfil
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hra (by norm_num) hfil
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx (by norm_num : (0:ℝ) < 2)) hρ1
  have h1 := hbound N
  have h2 : ρ ^ p ^ N ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self hp.out.one_lt).le
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at hN
  linarith

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end VirtualCoordinateEvaluation

section LowDegreeEvaluationBound

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n : ℕ}

lemma norm_monomialEval_sub_le {a a' : Fin n → P} {r δ : ℝ} (hr0 : 0 ≤ r) (hδ : 0 ≤ δ) (ha : ∀ m, ‖a m‖ ≤ r)
    (ha' : ∀ m, ‖a' m‖ ≤ r) (hd : ∀ m, ‖a m - a' m‖ ≤ δ) :
    ∀ d (I : Fin n →₀ ℕ), I.degree = d + 1 → ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I‖ ≤ r ^ d * δ := by
  classical
  intro d
  induction d with
  | zero =>
    intro I hI
    obtain ⟨m, rfl⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.eq_single_of_degree_eq_one I hI
    simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single] using hd m
  | succ d ih =>
    intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h
      have : I = 0 := Finsupp.ext h
      subst this; simp at hI
    set I' := I - Finsupp.single m 1
    have hle : Finsupp.single m 1 ≤ I := by
      intro i; by_cases h : i = m
      · subst h; simp; omega
      · simp [Finsupp.single_apply, Ne.symm h]
    have hII : I = I' + Finsupp.single m 1 := (tsub_add_cancel_of_le hle).symm
    have hdeg : I'.degree = d + 1 := by
      have := congrArg Finsupp.degree hII; rw [map_add, Finsupp.degree_single] at this; omega
    rw [hII, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, pow_one, pow_one]
    have e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I' * a m - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I' * a' m =
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I' - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I') * a m + Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I' * (a m - a' m) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, pow_succ]
      exact mul_le_mul (ih I' hdeg) (ha m) (norm_nonneg _) (by positivity) |>.trans_eq (by ring)
    · rw [norm_mul, pow_succ]
      calc ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I'‖ * ‖a m - a' m‖ ≤ r ^ (d + 1) * δ :=
            mul_le_mul (by rw [← hdeg]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hr0 ha' I') (hd m) (norm_nonneg _) (by positivity)
        _ ≤ r ^ d * r * δ := by rw [pow_succ]

lemma norm_evalTsum_sub_le_of_coeff_degree_lt_two (H : MvPowerSeries (Fin n) P) (hH2 : ∀ J : Fin n →₀ ℕ, J.degree < 2 → coeff J H = 0)
    (hH1 : ∀ J, ‖coeff J H‖ ≤ 1) {a a' : Fin n → P} {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hδ : 0 ≤ δ) (ha : ∀ m, ‖a m‖ ≤ r) (ha' : ∀ m, ‖a' m‖ ≤ r) (hd : ∀ m, ‖a m - a' m‖ ≤ δ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a H - Desingularization.NonarchimedeanAnalysis.evalTsum a' H‖ ≤ r * δ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H := ⟨1, hH1⟩
  have hia : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => lt_of_le_of_lt (ha m) hr1
  have hia' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := fun m => lt_of_le_of_lt (ha' m) hr1
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hia hb).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hia' hb)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_
  rw [← mul_sub, norm_mul]
  by_cases hI : I.degree < 2
  · rw [hH2 I hI, norm_zero, zero_mul]; positivity
  · obtain ⟨d, hd1⟩ : ∃ d, I.degree = d + 1 := ⟨I.degree - 1, by omega⟩
    have := norm_monomialEval_sub_le hr0 hδ ha ha' hd d I hd1
    calc ‖coeff I H‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I‖ ≤ 1 * (r ^ d * δ) :=
          mul_le_mul (hH1 I) this (norm_nonneg _) zero_le_one
      _ ≤ r * δ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hr0 hr1.le (by omega)) hδ

theorem exists_eq_sum_mul_sub_evalTsum_of_coeff_degree_lt_two (H : Fin n → MvPowerSeries (Fin n) P)
    (hH2 : ∀ j (J : Fin n →₀ ℕ), J.degree < 2 → coeff J (H j) = 0) (hH1 : ∀ j J, ‖coeff J (H j)‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) P) {β : ℝ} (hβ : 1 ≤ β) (hM : ∀ i j, ‖M i j‖ ≤ β)
    (y : Fin n → P) {d : ℝ} (hd0 : 0 ≤ d) (hy : ∀ i, ‖y i‖ ≤ d) (hβd : β * β * d < 1) :
    ∃ a : Fin n → P, (∀ m, ‖a m‖ ≤ β * d) ∧
      ∀ i, a i = ∑ j, M i j * (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)) := by
  classical
  set r := β * d
  have hr0 : 0 ≤ r := by positivity
  have hβ0 : 0 ≤ β := by linarith
  have hr1 : r < 1 := by nlinarith
  have hβr : β * r < 1 := by simp only [r]; nlinarith
  let T : (Fin n → P) → (Fin n → P) := fun a i => ∑ j, M i j * (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j))
  set S := Metric.closedBall (0 : Fin n → P) r
  have hmem : ∀ a : Fin n → P, a ∈ S ↔ ∀ m, ‖a m‖ ≤ r := fun a => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr0]
  have hHr : ∀ a : Fin n → P, (∀ m, ‖a m‖ ≤ r) → ∀ j, ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)‖ ≤ r * r := by
    intro a ha j
    have := norm_evalTsum_sub_le_of_coeff_degree_lt_two (H j) (hH2 j) (hH1 j) hr0 hr1 hr0 ha (a' := 0) (fun _ => by simp; exact hr0)
      (fun m => by simpa using ha m)
    have h0 : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) (H j) = 0 := by
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H j) := ⟨1, hH1 j⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
      refine (tsum_congr fun I => ?_).trans tsum_zero
      by_cases hI : I = 0
      · subst hI; rw [hH2 j 0 (by simp), zero_mul]
      · obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
          by_contra h; push Not at h; exact hI (Finsupp.ext h)
        have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin n → P) I = 0 := by
          rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)]
          simp [zero_pow hm]
        rw [this, mul_zero]
    rwa [h0, sub_zero] at this
  have hTS : ∀ a ∈ S, T a ∈ S := by
    intro a ha
    rw [hmem] at ha ⊢
    intro i
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ hr0 fun j _ => ?_
    rw [norm_mul]
    have h1 : ‖y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)‖ ≤ max d (r * r) :=
      (norm_sub_le_max _ _).trans (max_le_max (hy j) (hHr a ha j))
    calc ‖M i j‖ * ‖y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)‖ ≤ β * max d (r * r) :=
          mul_le_mul (hM i j) h1 (norm_nonneg _) hβ0
      _ ≤ r := by
          rcases le_total d (r * r) with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]
  have hlip : ∀ a ∈ S, ∀ a' ∈ S, ‖T a - T a'‖ ≤ (β * r) * ‖a - a'‖ := by
    intro a ha a' ha'
    rw [hmem] at ha ha'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [T, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by positivity) fun j _ => ?_
    rw [norm_mul, show y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j) - (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a' (H j)) =
      -(Desingularization.NonarchimedeanAnalysis.evalTsum a (H j) - Desingularization.NonarchimedeanAnalysis.evalTsum a' (H j)) by ring, norm_neg]
    have := norm_evalTsum_sub_le_of_coeff_degree_lt_two (H j) (hH2 j) (hH1 j) hr0 hr1 (norm_nonneg (a - a')) ha ha'
      (fun m => by simpa using norm_le_pi_norm (a - a') m)
    calc ‖M i j‖ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (H j) - Desingularization.NonarchimedeanAnalysis.evalTsum a' (H j)‖ ≤ β * (r * ‖a - a'‖) :=
          mul_le_mul (hM i j) this (norm_nonneg _) hβ0
      _ = β * r * ‖a - a'‖ := by ring
  haveI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hr0⟩⟩
  let f : S → S := fun a => ⟨T a, hTS a a.2⟩
  have hf : ContractingWith (β * r).toNNReal f := by
    refine ⟨Real.toNNReal_lt_one.2 hβr, LipschitzWith.of_dist_le_mul fun a a' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity)]
    exact hlip a a.2 a' a'.2
  set a := ContractingWith.fixedPoint f hf
  have hfix : f a = a := ContractingWith.fixedPoint_isFixedPt hf
  refine ⟨a, (hmem a).1 a.2, fun i => ?_⟩
  have := congrArg (fun x : S => (x : Fin n → P) i) hfix
  exact this.symm

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end LowDegreeEvaluationBound
