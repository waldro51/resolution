module

public import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section SubstitutionCoeffNorm

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.InverseSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ τ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_coeff_prod_pow_le_one (a : σ → MvPowerSeries τ E) (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    (d : σ →₀ ℕ) (e : τ →₀ ℕ) : ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ 1 := by
  classical
  have mulle : ∀ (f g : MvPowerSeries τ E), (∀ I, ‖coeff I f‖ ≤ 1) →
      (∀ I, ‖coeff I g‖ ≤ 1) → ∀ e, ‖coeff e (f * g)‖ ≤ 1 := by
    intro f g hf hg e
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)
  have one_le : ∀ I, ‖coeff I (1 : MvPowerSeries τ E)‖ ≤ 1 := by
    intro I
    rw [coeff_one]
    split_ifs <;> simp
  have key : ∀ (F : Finset σ) (f : σ → MvPowerSeries τ E), (∀ s I, ‖coeff I (f s)‖ ≤ 1) →
      ∀ e, ‖coeff e (∏ s ∈ F, f s)‖ ≤ 1 := by
    intro F f hf
    induction F using Finset.induction_on with
    | empty => intro e; rw [Finset.prod_empty]; exact one_le e
    | insert x F hx ih =>
      intro e; rw [Finset.prod_insert hx]
      exact mulle _ _ (hf x) ih e
  have hpow : ∀ s (n : ℕ) I, ‖coeff I (a s ^ n)‖ ≤ 1 := by
    intro s n
    induction n with
    | zero => intro I; rw [pow_zero]; exact one_le I
    | succ n ih =>
      intro I; rw [pow_succ]
      exact mulle _ _ ih (ha s) I
  exact key d.support (fun s => a s ^ d s) (fun s => hpow s (d s)) e

lemma norm_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ E} (h0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1) {f : MvPowerSeries σ E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (S := E) h0
  rw [coeff_subst hs]
  have hfin := coeff_subst_finite hs f e
  rw [finsum_eq_sum _ hfin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ C * 1 :=
        mul_le_mul (hf d) (norm_coeff_prod_pow_le_one a ha d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma constantCoeff_subst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ E}
    (h0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ E) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (S := E) h0
  rw [constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i : σ, d i ≠ 0 := by
      by_contra! hc; exact hd (Finsupp.ext hc)
    have : constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [map_finsuppProd]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [h0, zero_pow hi])
    rw [this, smul_zero]

end
end Desingularization.LogResolution.DeckTransformations.InverseSeries

end SubstitutionCoeffNorm

section FlagBasisInverse

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.InverseSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma exists_mul_eq_one_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)
    (hW : IsOrthonormalFlagBasis T h A) : ∃ B : Matrix (Fin M) (Fin M) P, (∀ a l, B a l ∈ T.K') ∧ B * A = 1 := by
  let A₀ : Matrix (Fin M) (Fin M) T.K' := Matrix.of fun a l => ⟨A a l, hW.mem a l⟩
  have hA : A₀.map T.K'.subtype = A := by ext a l; rfl
  have hdet : A₀.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A₀ ?_]
    · refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
      intro h0
      apply (hW.diag a).2
      have := congrArg Subtype.val h0
      simpa [A₀] using this
    · intro a l hal
      exact Subtype.ext (hW.tri a l (OrderDual.toDual_lt_toDual.1 hal))
  refine ⟨A₀⁻¹.map T.K'.subtype, fun a l => (A₀⁻¹ a l).2, ?_⟩
  rw [← hA, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma inv_map_eq_map_of_mul_eq_one {Q : Type u} [Field Q] {M : ℕ} {A B : Matrix (Fin M) (Fin M) P} (hBA : B * A = 1)
    (f : P →+* Q) : (A.map f)⁻¹ = B.map f :=
  Matrix.inv_eq_left_inv (by rw [← Matrix.map_mul, hBA, Matrix.map_one _ f.map_zero f.map_one])

end
end Desingularization.LogResolution.DeckTransformations.InverseSeries

end FlagBasisInverse

section BaseSeriesIsometry

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.InverseSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma constantCoeff_baseSeries (T : UltrametricSetting p η n n' j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma map_map_comp {σ : Type} {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S)
    (g : S →+* U) (F : MvPowerSeries σ R) : map g (map f F) = map (g.comp f) F := by
  ext I; simp [coeff_map]

theorem norm_sum_isometry_embedding_mul_le_one (T : UltrametricSetting p η n n' j) (hO : T.OrthonormalOverUnitBall) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : ∀ x, constantCoeff (tay' x) = x) (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
    (hfac : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
    {M : ℕ} (h : Fin M → K) (A B : Matrix (Fin M) (Fin M) P) (hW : IsOrthonormalFlagBasis T h A)
    (hB : ∀ a l, B a l ∈ T.K') (hBA : B * A = 1)
    (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q) (hg : IsIsometryFixing (Set.range fun h => E.i (η h)) g) (a b : Fin M) :
    ‖∑ l, g (E.i (A a l)) * E.i (B l b)‖ ≤ 1 := by
  classical
  obtain ⟨τ, σ, hτ, -, hσ, hσ0, hL, hst⟩ := T.act E g hg
  set iR : P →+* E.Q := (E.i : P →+* E.Q) with hiR
  set gR : E.Q →+* E.Q := (g : E.Q →+* E.Q) with hgR
  set st' : Fin j → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun i => map iR (T.st i) with hst'
  have hst0 : ∀ i, constantCoeff (st' i) = 0 := fun i => by
    simp only [hst', constantCoeff_map, constantCoeff_baseSeries, map_zero]
  have hsP : HasSubst T.st := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T)
  have hsQ : HasSubst st' := hasSubst_of_constantCoeff_zero hst0
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun m => (hτ m).2
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hgst : HasSubst fun i => map gR (st' i) :=
    hasSubst_of_constantCoeff_zero fun i => by simp [constantCoeff_map, hst0]
  have hxK : ∀ a, ∑ l, A a l * η (h l) ∈ T.KK := fun a =>
    T.KK.sum_mem fun l _ => T.KK.mul_mem (T.le₂ (hW.mem a l)) (T.L_le (h l))
  let x : Fin M → T.KK := fun a => ⟨∑ l, A a l * η (h l), hxK a⟩
  have hAA : ∀ a, (x a : P) ∈ T.adjoinRangeClosure := fun a => by
    unfold UltrametricSetting.adjoinRangeClosure
    apply subset_closure
    rw [SetLike.mem_coe]
    show ∑ l, A a l * η (h l) ∈ _
    refine sum_mem fun l _ => mul_mem ?_ ?_
    · exact Subring.subset_closure (Set.mem_union_left _ (hW.mem a l))
    · exact Subring.subset_closure (Set.mem_union_right _ ⟨h l, rfl⟩)
  have hO' := hO M x (fun s => ⟨hAA s, hW.le s⟩) (fun c hc' s => hW.orth c hc' s) E
  have hx_eq : ∀ a, x a = ∑ l, (⟨A a l, T.le₂ (hW.mem a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ :=
    fun a => Subtype.ext (by simp [x])
  have hη_eq : ∀ l, (⟨η (h l), T.L_le (h l)⟩ : T.KK) = ∑ b, ⟨B l b, T.le₂ (hB l b)⟩ * x b := by
    intro l
    have hP : η (h l) = ∑ b, B l b * ∑ m, A b m * η (h m) := by
      calc η (h l) = ∑ m, (B * A) l m * η (h m) := by rw [hBA]; simp [Matrix.one_apply]
        _ = _ := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
    exact Subtype.ext (by simpa [x] using hP)
  let cA : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l => map iR (tay' ⟨A a l, hW.mem a l⟩)
  let dB : Fin M → Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l b => map iR (tay' ⟨B l b, hB l b⟩)
  let Xt : Fin M → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun b => map iR (T.taylor (x b))
  let Et : Fin M → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun l => map iR (T.taylor ⟨η (h l), T.L_le (h l)⟩)
  have hmapst : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map iR (subst T.st c) = subst st' (map iR c) := fun c => by
    rw [map_subst hsP]
  have hXt : Xt a = ∑ l, subst st' (cA l) * Et l := by
    simp only [Xt, Et, cA]
    rw [hx_eq a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, ← hmapst, ← hfac ⟨A a l, hW.mem a l⟩]
  have hEt : ∀ l, Et l = ∑ b, subst st' (dB l b) * Xt b := by
    intro l
    simp only [Xt, Et, dB]
    rw [hη_eq l, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, ← hmapst, ← hfac ⟨B l b, hB l b⟩]
  let Hh : MvPowerSeries (Fin n ⊕ Fin n') E.Q →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    (substAlgHom hτs : MvPowerSeries (Fin n ⊕ Fin n') E.Q →ₐ[E.Q] _).toRingHom.comp (map gR)
  have hHh : ∀ F, Hh F = subst τ (map gR F) := fun F => by
    simp [Hh, coe_substAlgHom]
  let Sst : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    (substAlgHom hsQ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q →ₐ[E.Q] _).toRingHom
  have hSst : ∀ c, Sst c = subst st' c := fun c => by simp [Sst]
  have hHE : ∀ l, Hh (Et l) = Et l := fun l => by
    rw [hHh]; simp only [Et]; rw [map_map_comp, hL (h l)]
  have hHS : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Hh (subst st' c) = subst st' (subst σ (map gR c)) := fun c => by
    rw [hHh, map_subst hsQ, subst_comp_subst_apply hgst hτs]
    have : (fun i => subst τ (map gR (st' i))) = fun i => subst st' (σ i) := by
      funext i; rw [← hst i]; simp only [hst']; rw [map_map_comp]
    rw [this, ← subst_comp_subst_apply hσs hsQ]
  let N : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun b => ∑ l, subst σ (map gR (cA l)) * dB l b
  have hHX : Hh (Xt a) = ∑ b, subst st' (N b) * Xt b := by
    rw [hXt, map_sum]
    simp_rw [map_mul, hHS, hHE, hEt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [N, ← hSst, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  have hgi : ∀ (F : MvPowerSeries (Fin n ⊕ Fin n') P) I, ‖coeff I (map gR (map iR F))‖ = ‖coeff I F‖ :=
    fun F I => by
      rw [coeff_map, coeff_map, hgR, hiR]
      exact (hg.1 (E.i (coeff I F))).trans (E.iso _)
  have hgi' : ∀ (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) I, ‖coeff I (map gR (map iR F))‖ = ‖coeff I F‖ :=
    fun F I => by
      rw [coeff_map, coeff_map, hgR, hiR]
      exact (hg.1 (E.i (coeff I F))).trans (E.iso _)
  have hi' : ∀ (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) I, ‖coeff I (map iR F)‖ = ‖coeff I F‖ :=
    fun F I => by rw [coeff_map, hiR]; exact E.iso _
  have hHb : Desingularization.NonarchimedeanAnalysis.supNorm (Hh (Xt a)) ≤ 1 := by
    rw [hHh]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => norm_coeff_subst_le (fun m => (hτ m).2) (fun m => (hτ m).1)
      zero_le_one (fun I => ?_) I
    simp only [Xt]; rw [hgi]
    exact (T.norm_coeff_taylor_le (x a) I).trans (hW.le a)
  have hNb : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (N b) := fun b => by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ?_ ?_
    · refine ⟨‖A a l‖, fun I => norm_coeff_subst_le hσ0 (fun m => (hσ.1 m).1) (norm_nonneg _) (fun I => ?_) I⟩
      simp only [cA]; rw [hgi']; exact hle _ I
    · exact ⟨‖B l b‖, fun I => by simp only [dB]; rw [hi']; exact hle _ I⟩
  have hON : Desingularization.NonarchimedeanAnalysis.supNorm (N b) ≤ 1 := by
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (N b) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b', subst st' (N b') * Xt b') := hO' N hNb b
    rw [← hHX] at h1
    exact h1.trans hHb
  have hcN : constantCoeff (N b) = ∑ l, g (E.i (A a l)) * E.i (B l b) := by
    simp only [N, cA, dB, map_sum, map_mul, constantCoeff_subst_of_constantCoeff_eq_zero hσ0, constantCoeff_map, hc]
    rfl
  rw [← hcN, ← coeff_zero_eq_constantCoeff_apply]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hNb b) 0).trans hON

end
end Desingularization.LogResolution.DeckTransformations.InverseSeries

end BaseSeriesIsometry
