module

public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section SpecializeCoordinate

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def IsFreeOfVar (a : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ I : Fin j →₀ ℕ, I a ≠ 0 → coeff I f = 0

noncomputable def specializeCoord (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => if I a = 0 then ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k else 0

noncomputable def divByXSub (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k

lemma coeff_specializeCoord (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (specializeCoord a b f) =
    if I a = 0 then ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k else 0 := rfl

lemma coeff_divByXSub (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (divByXSub a b f) =
    ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k := rfl

lemma summable_coeff_mul_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {b : P} (hb : ‖b‖ < 1) (c : ℕ → Fin j →₀ ℕ) :
    Summable (fun k => coeff (c k) f * b ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left (Desingularization.NonarchimedeanAnalysis.supNorm f)) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _) (by positivity)

lemma norm_tsum_coeff_mul_pow_le_supNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {b : P} (hb : ‖b‖ ≤ 1) (c : ℕ → Fin j →₀ ℕ) :
    ‖∑' k, coeff (c k) f * b ^ k‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun k => ?_)
  rw [norm_mul, norm_pow]
  calc ‖coeff (c k) f‖ * ‖b‖ ^ k ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * 1 :=
        mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := mul_one _

lemma norm_coeff_specializeCoord_le_supNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖coeff I (specializeCoord a b f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [coeff_specializeCoord]
  split_ifs
  · exact norm_tsum_coeff_mul_pow_le_supNorm hf hb _
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f

lemma hasBoundedCoeffs_specializeCoord {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (specializeCoord a b f) :=
  ⟨_, norm_coeff_specializeCoord_le_supNorm hf a hb⟩

lemma supNorm_specializeCoord_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm (specializeCoord a b f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (norm_coeff_specializeCoord_le_supNorm hf a hb)

lemma hasBoundedCoeffs_divByXSub {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (divByXSub a b f) :=
  ⟨_, fun I => by rw [coeff_divByXSub]; exact norm_tsum_coeff_mul_pow_le_supNorm hf hb _⟩

lemma supNorm_divByXSub_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm (divByXSub a b f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun I => by rw [coeff_divByXSub]; exact norm_tsum_coeff_mul_pow_le_supNorm hf hb _)

lemma free_specializeCoord (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IsFreeOfVar a (specializeCoord a b f) := by
  intro I hI
  rw [coeff_specializeCoord, if_neg hI]

lemma tsum_coeff_add_single_mul_pow_eq {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {b : P} (hb : ‖b‖ < 1) (I : Fin j →₀ ℕ)
    (a : Fin j) :
    ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k =
      coeff I f + b * ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k := by
  rw [(summable_coeff_mul_pow hf hb _).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Finsupp.single_zero, add_zero, pow_zero, mul_one]
  congr 1
  congr 1
  funext k
  ring

theorem eq_specializeCoord_add_mul_divByXSub {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ < 1) :
    f = specializeCoord a b f + (X a - C b) * divByXSub a b f := by
  ext I
  rw [map_add, sub_mul, map_sub, coeff_C_mul, X_def, coeff_monomial_mul, coeff_specializeCoord, coeff_divByXSub]
  by_cases hI : I a = 0
  · have hle : ¬ Finsupp.single a 1 ≤ I := fun h => by
      have := h a
      simp [hI] at this
    rw [if_pos hI, if_neg hle, coeff_divByXSub, tsum_coeff_add_single_mul_pow_eq hf hb]
    ring
  · have hle : Finsupp.single a 1 ≤ I := fun m => by
      rcases eq_or_ne m a with rfl | h
      · simp; omega
      · simp [Ne.symm h]
    have key : ∀ k : ℕ,
        I - Finsupp.single a 1 + Finsupp.single a (k + 1) = I + Finsupp.single a k := by
      intro k
      ext m
      rcases eq_or_ne m a with rfl | h
      · simp; omega
      · simp [Ne.symm h]
    rw [if_neg hI, if_pos hle, one_mul, coeff_divByXSub]
    simp only [key]
    rw [tsum_coeff_add_single_mul_pow_eq hf hb]
    ring

lemma inOpenUnitPolydisc_update {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (a : Fin j) {b : P} (hb : ‖b‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Function.update x a b) := by
  intro m
  rcases eq_or_ne m a with rfl | h
  · simpa using hb
  · rw [Function.update_of_ne h]
    exact hx m

lemma evalTsum_eq_of_free {a : Fin j} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : IsFreeOfVar a f) {x x' : Fin j → P}
    (h : ∀ m, m ≠ a → x m = x' m) : Desingularization.NonarchimedeanAnalysis.evalTsum x f = Desingularization.NonarchimedeanAnalysis.evalTsum x' f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  congr 1
  funext I
  by_cases hc : coeff I f = 0
  · simp [hc]
  · have hIa : I a = 0 := by
      by_contra h'
      exact hc (hF I h')
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro m hm
    have hma : m ≠ a := by
      rintro rfl
      exact (Finsupp.mem_support_iff.1 hm) hIa
    show x m ^ I m = x' m ^ I m
    rw [h m hma]

theorem evalTsum_specializeCoord {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ < 1)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.evalTsum x (specializeCoord a b f) = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a b) f := by
  have hy := inOpenUnitPolydisc_update hx a hb
  conv_rhs => rw [eq_specializeCoord_add_mul_divByXSub hf a hb]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hy (hasBoundedCoeffs_specializeCoord hf a hb.le)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b)) (hasBoundedCoeffs_divByXSub hf a hb.le)),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b)) (hasBoundedCoeffs_divByXSub hf a hb.le),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Function.update_self, sub_self,
    zero_mul, add_zero]
  exact evalTsum_eq_of_free (free_specializeCoord a b f) (fun m hm => by rw [Function.update_of_ne hm])

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

end SpecializeCoordinate

section ArtinSchreierProduct

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

theorem specializeCoord_eq_zero_of_evalTsum_eq_zero (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ < 1)
    (h : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a b) f = 0) : specializeCoord a b f = 0 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (hasBoundedCoeffs_specializeCoord hf a hb.le) (fun x hx => by rw [evalTsum_specializeCoord hf a hb hx]; exact h x hx)

theorem exists_eq_prod_X_sub_C_mul_of_evalTsum_eq_zero (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (a : Fin j) (s : Finset P) (hs : ∀ b ∈ s, ‖b‖ < 1) :
    ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → (∀ b ∈ s, ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a b) f = 0) →
    ∃ q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q ∧ Desingularization.NonarchimedeanAnalysis.supNorm q ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ∧ f = (∏ b ∈ s, (X a - C b)) * q := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, le_rfl, by simp⟩
  | insert b0 s hb0 ih =>
    intro f hf hv
    have hb0' : ‖b0‖ < 1 := hs b0 (Finset.mem_insert_self _ _)
    have hR := specializeCoord_eq_zero_of_evalTsum_eq_zero hP hf a hb0' (hv b0 (Finset.mem_insert_self _ _))
    have hfe := eq_specializeCoord_add_mul_divByXSub hf a hb0'
    rw [hR, zero_add] at hfe
    have hD := hasBoundedCoeffs_divByXSub hf a hb0'.le
    obtain ⟨q, hq, hqs, hDe⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)) (divByXSub a b0 f) hD
      (fun b hb x hx => by
        have hbne : b ≠ b0 := fun h => hb0 (h ▸ hb)
        have hb' : ‖b‖ < 1 := hs b (Finset.mem_insert_of_mem hb)
        have hy := inOpenUnitPolydisc_update hx a hb'
        have e := hv b (Finset.mem_insert_of_mem hb) x hx
        rw [hfe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b0)) hD,
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b0), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Function.update_self] at e
        exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hbne))
    refine ⟨q, hq, hqs.trans (supNorm_divByXSub_le hf a hb0'.le), ?_⟩
    rw [Finset.prod_insert hb0, mul_assoc, ← hDe]; exact hfe

theorem polynomial_prod_X_sub_C_eq_artinSchreier (p : ℕ) [hp : Fact p.Prime] [CharP P p] (π : P) (hπ : π ≠ 0) :
    (∏ c : ZMod p, (Polynomial.X - Polynomial.C (ZMod.castHom (dvd_refl p) P c * π))) =
      Polynomial.X ^ p - Polynomial.C (π ^ (p - 1)) * Polynomial.X := by
  classical
  set ψ := ZMod.castHom (dvd_refl p) P
  set F : Polynomial P := Polynomial.X ^ p - Polynomial.C (π ^ (p - 1)) * Polynomial.X with hFdef
  have hp1 : 1 < p := hp.out.one_lt
  have hlt : (Polynomial.C (π ^ (p - 1)) * Polynomial.X).natDegree < (Polynomial.X ^ p : Polynomial P).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) hp1
  have hmon : F.Monic := by
    apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p)
    exact Polynomial.degree_lt_degree hlt
  have hdeg : F.natDegree = p := by
    rw [hFdef, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hinj : Function.Injective fun c : ZMod p => ψ c * π := by
    intro c c' h
    exact ψ.injective (mul_right_cancel₀ hπ h)
  set S : Multiset P := Finset.univ.val.map fun c : ZMod p => ψ c * π
  have hSn : S.Nodup := Finset.univ.nodup.map hinj
  have hF0 : F ≠ 0 := hmon.ne_zero
  have hroot : ∀ c : ZMod p, F.IsRoot (ψ c * π) := by
    intro c
    have hc : ψ c ^ p = ψ c := by rw [← map_pow, ZMod.pow_card]
    simp only [hFdef, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_pow, hc, mul_comm (ψ c) π, ← mul_assoc, pow_sub_one_mul hp.out.ne_zero]
    ring
  have hle : S ≤ F.roots := by
    rw [Multiset.le_iff_subset hSn]
    intro x hx
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (Polynomial.mem_roots hF0).2 (hroot c)
  have hcard : Multiset.card S = p := by simp [S, ZMod.card]
  have hSr : S = F.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard, ← hdeg]; exact Polynomial.card_roots' F)
  have hrc : Multiset.card F.roots = F.natDegree := by rw [← hSr, hcard, hdeg]
  have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hrc
  rw [← hSr, Multiset.map_map] at this
  rw [Finset.prod_eq_multiset_prod]
  exact this

theorem prod_X_sub_C_eq_artinSchreier (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) (hπ : π ≠ 0) :
    (∏ c : ZMod p, ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (ZMod.castHom (dvd_refl p) P c * π))) =
      (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p - C (π ^ (p - 1)) * X a := by
  have h := congrArg (Polynomial.aeval (R := P) (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (polynomial_prod_X_sub_C_eq_artinSchreier p π hπ)
  simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_pow,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C] at h
  simpa only [map_mul, map_pow] using h

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

end ArtinSchreierProduct

section ArtinSchreierCoordinate

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

def IsTranslationInvariant (a : Fin j) (π : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) g = Desingularization.NonarchimedeanAnalysis.evalTsum x g

noncomputable def artinSchreierCoord (p : ℕ) (a : Fin j) (π : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p - C (π ^ (p - 1)) * X a

lemma hasBoundedCoeffs_artinSchreierCoord (p : ℕ) (a : Fin j) (π : P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (artinSchreierCoord p a π) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a))

lemma evalTsum_artinSchreierCoord (p : ℕ) (a : Fin j) (π : P) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (artinSchreierCoord p a π) = x a ^ p - π ^ (p - 1) * x a := by
  rw [artinSchreierCoord, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a)),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma norm_natCast_mul_lt_one {π : P} (hπ : ‖π‖ < 1) (n : ℕ) : ‖(n : P) * π‖ < 1 := by
  rw [norm_mul]
  calc ‖(n : P)‖ * ‖π‖ ≤ 1 * ‖π‖ :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one P n) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hπ

lemma inOpenUnitPolydisc_update_add {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (a : Fin j) {π : P} (hπ : ‖π‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Function.update x a (x a + π)) :=
  inOpenUnitPolydisc_update hx a (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hx a) hπ))

lemma evalTsum_update_natCast_mul_of_isTranslationInvariant {a : Fin j} {π : P} (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : IsTranslationInvariant a π g) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a ((n : P) * π)) g = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a 0) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy := inOpenUnitPolydisc_update hx a (norm_natCast_mul_lt_one hπ n)
    have e := hg _ hy
    rw [Function.update_idem, Function.update_self] at e
    rw [← ih, ← e]
    congr 2
    push_cast; ring

lemma evalTsum_artinSchreierCoord_update_add (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ : ‖π‖ < 1) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) (artinSchreierCoord p a π) = Desingularization.NonarchimedeanAnalysis.evalTsum x (artinSchreierCoord p a π) := by
  rw [evalTsum_artinSchreierCoord p a π (inOpenUnitPolydisc_update_add hx a hπ), evalTsum_artinSchreierCoord p a π hx, Function.update_self, add_pow_char,
    mul_add, pow_sub_one_mul hp.out.ne_zero]
  ring

lemma artinSchreierCoord_ne_zero (p : ℕ) [hp : Fact p.Prime] (a : Fin j) {π : P} (hπ : π ≠ 0) : artinSchreierCoord p a π ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single a p ≠ Finsupp.single a 1 := by
    intro e
    have := congrArg (fun I => I a) e
    simp only [Finsupp.single_eq_same] at this
    exact hp.out.one_lt.ne' this
  rw [artinSchreierCoord, map_sub, X_pow_eq, coeff_monomial, if_neg hne.symm, coeff_C_mul, coeff_X, if_pos rfl,
    map_zero] at h1
  simp only [zero_sub, mul_one, neg_eq_zero] at h1
  exact pow_ne_zero _ hπ h1

lemma norm_castHom_le_one (p : ℕ) [Fact p.Prime] [CharP P p] (c : ZMod p) :
    ‖ZMod.castHom (dvd_refl p) P c‖ ≤ 1 := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val]
  exact IsUltrametricDist.norm_natCast_le_one P _

theorem exists_eq_specializeCoord_add_artinSchreierCoord_mul (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hinv : IsTranslationInvariant a π g) :
    ∃ q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q ∧ Desingularization.NonarchimedeanAnalysis.supNorm q ≤ Desingularization.NonarchimedeanAnalysis.supNorm g ∧ IsTranslationInvariant a π q ∧ g = specializeCoord a 0 g + artinSchreierCoord p a π * q := by
  classical
  set ψ := ZMod.castHom (dvd_refl p) P
  have h0 : ‖(0 : P)‖ < 1 := by simp
  set g' := g - specializeCoord a 0 g with hg'
  have hR := hasBoundedCoeffs_specializeCoord hg a h0.le
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hR
  have hbn : ∀ c : ZMod p, ‖ψ c * π‖ < 1 := fun c => by
    rw [norm_mul]
    calc ‖ψ c‖ * ‖π‖ ≤ 1 * ‖π‖ := mul_le_mul_of_nonneg_right (norm_castHom_le_one p c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hπ
  have hinj : Function.Injective fun c : ZMod p => ψ c * π := fun c c' h =>
    ψ.injective (mul_right_cancel₀ hπ0 h)
  obtain ⟨q, hq, hqs, hqe⟩ := exists_eq_prod_X_sub_C_mul_of_evalTsum_eq_zero hP a (Finset.univ.image fun c : ZMod p => ψ c * π)
    (fun b hb => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb; exact hbn c) g' hgb
    (fun b hb x hx => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
      have hy := inOpenUnitPolydisc_update hx a (hbn c)
      rw [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy hg hR, evalTsum_specializeCoord hg a h0 hy, Function.update_idem]
      have : ψ c = ((c.val : ℕ) : P) := by rw [ZMod.castHom_apply, ZMod.natCast_val]
      rw [this, evalTsum_update_natCast_mul_of_isTranslationInvariant hπ hinv hx, sub_self])
  rw [Finset.prod_image (fun c _ c' _ h => hinj h), prod_X_sub_C_eq_artinSchreier p a π hπ0] at hqe
  change g' = artinSchreierCoord p a π * q at hqe
  refine ⟨q, hq, hqs.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le hg hR).trans (max_le le_rfl (supNorm_specializeCoord_le hg a h0.le))), ?_, ?_⟩
  · set e : Fin j → P := Function.update 0 a π
    have he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e := inOpenUnitPolydisc_update (fun m => by simp) a hπ
    have hT : ∀ x : Fin j → P, (fun m => e m + x m) = Function.update x a (x a + π) := by
      intro x; funext m
      rcases eq_or_ne m a with rfl | h
      · simp [e, add_comm]
      · simp [e, Function.update_of_ne h]
    set Δ := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) q - q
    have hΔb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst he hq) hq
    have hev : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum x Δ = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) q - Desingularization.NonarchimedeanAnalysis.evalTsum x q := by
      intro x hx
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst he hq) hq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst he hx hq, hT]
    have hg'T : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) g' = Desingularization.NonarchimedeanAnalysis.evalTsum x g' := by
      intro x hx
      have hTx := inOpenUnitPolydisc_update_add hx a hπ
      rw [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hTx hg hR, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx hg hR, hinv x hx]
      congr 1
      exact evalTsum_eq_of_free (free_specializeCoord a 0 g) (fun m hm => by rw [Function.update_of_ne hm])
    have hz : artinSchreierCoord p a π * Δ = 0 := by
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_artinSchreierCoord p a π) hΔb) (fun x hx => ?_)
      have hTx := inOpenUnitPolydisc_update_add hx a hπ
      have e1 := hg'T x hx
      rw [hqe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hTx (hasBoundedCoeffs_artinSchreierCoord p a π) hq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hasBoundedCoeffs_artinSchreierCoord p a π) hq,
        evalTsum_artinSchreierCoord_update_add p a hπ hx] at e1
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hasBoundedCoeffs_artinSchreierCoord p a π) hΔb, hev x hx, mul_sub, e1, sub_self]
    have hΔ : Δ = 0 := (mul_eq_zero.1 hz).resolve_left (artinSchreierCoord_ne_zero p a hπ0)
    intro x hx
    have := hev x hx
    rw [hΔ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero] at this
    exact (sub_eq_zero.1 this.symm)
  · rw [← hqe, hg']; ring

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

end ArtinSchreierCoordinate

section ArtinSchreierSubstitution

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

lemma hasSubst_artinSchreierSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) : HasSubst (FiberSystems.artinSchreierSubst p a π) := by
  apply hasSubst_of_constantCoeff_zero
  intro m
  unfold FiberSystems.artinSchreierSubst
  split_ifs
  · simp [hp.out.ne_zero]
  · simp

lemma subst_artinSchreierSubst_of_isFreeOfVar (p : ℕ) [Fact p.Prime] {a : Fin j} (π : P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : IsFreeOfVar a f) :
    subst (FiberSystems.artinSchreierSubst p a π) f = f := by
  have e0 : subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) f = f := by
    have h := congrFun (subst_self (R := P) (σ := Fin j)) f
    simpa using h
  conv_rhs => rw [← e0]
  ext e
  rw [coeff_subst (hasSubst_artinSchreierSubst p a π),
    coeff_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X m)]
  apply finsum_congr
  intro d
  by_cases hc : coeff d f = 0
  · simp [hc]
  · have hda : d a = 0 := by
      by_contra h'
      exact hc (hF d h')
    congr 2
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro m hm
    have hma : m ≠ a := by
      rintro rfl
      exact (Finsupp.mem_support_iff.1 hm) hda
    simp [FiberSystems.artinSchreierSubst, hma]

lemma subst_artinSchreierSubst_X (p : ℕ) [Fact p.Prime] (a : Fin j) (π : P) :
    subst (FiberSystems.artinSchreierSubst p a π) (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = artinSchreierCoord p a π := by
  rw [subst_X (hasSubst_artinSchreierSubst p a π)]
  simp [FiberSystems.artinSchreierSubst, artinSchreierCoord]

lemma coeff_mul_X_pow_of_isFreeOfVar {a : Fin j} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : IsFreeOfVar a f) (n : ℕ) (I : Fin j →₀ ℕ) :
    coeff I (f * X a ^ n) = if I a = n then coeff (I.erase a) f else 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases hle : Finsupp.single a n ≤ I
  · rw [if_pos hle]
    by_cases hn : I a = n
    · rw [if_pos hn]
      have e : I - Finsupp.single a n = I.erase a := by
        ext m
        rcases eq_or_ne m a with rfl | h
        · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.erase_same, hn, Nat.sub_self]
        · rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm h), Finsupp.erase_ne h,
            Nat.sub_zero]
      rw [e]
    · rw [if_neg hn]
      apply hF
      have h1 := hle a
      simp only [Finsupp.single_eq_same] at h1
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
  · rw [if_neg hle, if_neg]
    intro hn
    apply hle
    intro m
    rcases eq_or_ne m a with rfl | h
    · simp [hn]
    · simp [Ne.symm h]

lemma artinSchreierCoord_eq_X_mul (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) :
    artinSchreierCoord p a π = X a * ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1) - C (π ^ (p - 1))) := by
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  rw [artinSchreierCoord, mul_sub, ← pow_succ', ← hp1]
  ring

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

end ArtinSchreierSubstitution

section TranslationInvariantSeries

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

abbrev BoundedInvariantSeries (a : Fin j) (π : P) (C0 : ℝ) : Type u := {q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q ∧ Desingularization.NonarchimedeanAnalysis.supNorm q ≤ C0 ∧ IsTranslationInvariant a π q}

noncomputable def divisionStep (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) (C0 : ℝ) (x : BoundedInvariantSeries a π C0) : BoundedInvariantSeries a π C0 :=
  ⟨(exists_eq_specializeCoord_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose, (exists_eq_specializeCoord_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.1,
    (exists_eq_specializeCoord_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.1.trans x.2.2.1,
    (exists_eq_specializeCoord_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.2.1⟩

lemma eq_specializeCoord_add_mul_divisionStep (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) (C0 : ℝ) (x : BoundedInvariantSeries a π C0) :
    x.1 = specializeCoord a 0 x.1 + artinSchreierCoord p a π * (divisionStep hP p a hπ0 hπ C0 x).1 :=
  (exists_eq_specializeCoord_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.2.2

theorem exists_eq_subst_artinSchreierSubst_of_isTranslationInvariant (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hinv : IsTranslationInvariant a π g) :
    ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ g = subst (FiberSystems.artinSchreierSubst p a π) h := by
  classical
  set C0 := Desingularization.NonarchimedeanAnalysis.supNorm g
  let x0 : BoundedInvariantSeries a π C0 := ⟨g, hg, le_rfl, hinv⟩
  let qs : ℕ → BoundedInvariantSeries a π C0 := fun n => (divisionStep hP p a hπ0 hπ C0)^[n] x0
  have hqs : ∀ n, qs (n + 1) = divisionStep hP p a hπ0 hπ C0 (qs n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  let gs : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n => specializeCoord a 0 (qs n).1
  have hgs : ∀ n, IsFreeOfVar a (gs n) := fun n => free_specializeCoord a 0 _
  have h0 : ‖(0 : P)‖ ≤ 1 := by simp
  have hexp : ∀ N, g = ∑ n ∈ Finset.range N, gs n * artinSchreierCoord p a π ^ n + artinSchreierCoord p a π ^ N * (qs N).1 := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]; rfl
    | succ N ih =>
      rw [ih, eq_specializeCoord_add_mul_divisionStep hP p a hπ0 hπ C0 (qs N), ← hqs N, Finset.sum_range_succ]
      ring
  let h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff (I.erase a) (gs (I a))
  have hcoeff : ∀ I, coeff I h = coeff (I.erase a) (gs (I a)) := fun I => rfl
  have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h := ⟨C0, fun I => by
    rw [hcoeff]
    exact (norm_coeff_specializeCoord_le_supNorm (qs (I a)).2.1 a h0 _).trans (qs (I a)).2.2.1⟩
  refine ⟨h, hbdd, ?_⟩
  have hAS := hasSubst_artinSchreierSubst p a π
  ext J
  set N := J a + 1
  have hdiv : (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ N ∣ h - ∑ n ∈ Finset.range N, gs n * X a ^ n := by
    rw [X_pow_dvd_iff]
    intro I hI
    rw [map_sub, map_sum]
    simp only [coeff_mul_X_pow_of_isFreeOfVar (hgs _)]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hI), hcoeff, sub_self]
  obtain ⟨hN, he⟩ := hdiv
  have hh : h = ∑ n ∈ Finset.range N, gs n * X a ^ n + X a ^ N * hN := by rw [← he]; ring
  have hsub : subst (FiberSystems.artinSchreierSubst p a π) h = ∑ n ∈ Finset.range N, gs n * artinSchreierCoord p a π ^ n + artinSchreierCoord p a π ^ N * subst (FiberSystems.artinSchreierSubst p a π) hN := by
    rw [hh]
    simp only [← MvPowerSeries.substAlgHom_apply hAS, map_add, map_sum, map_mul, map_pow]
    simp only [MvPowerSeries.substAlgHom_apply, subst_artinSchreierSubst_X, subst_artinSchreierSubst_of_isFreeOfVar p π (hgs _)]
  have hdiff : subst (FiberSystems.artinSchreierSubst p a π) h - g = artinSchreierCoord p a π ^ N * (subst (FiberSystems.artinSchreierSubst p a π) hN - (qs N).1) := by
    rw [hsub]; conv_lhs => rw [hexp N]
    ring
  have hdvd : (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ N ∣ subst (FiberSystems.artinSchreierSubst p a π) h - g := by
    rw [hdiff, artinSchreierCoord_eq_X_mul p a π, mul_pow, mul_assoc]
    exact Dvd.intro _ rfl
  have := (X_pow_dvd_iff.1 hdvd) J (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

end TranslationInvariantSeries

section AutomorphismFixingOrigin

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (subst w g) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (w m)) g := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact h0⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hr hg]

theorem inOpenUnitPolydisc_evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (w m)) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact h0⟩
  exact fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA h0 h1.le hr m).trans_lt h1

theorem exists_eq_subst_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : FiberSystems.IsAutFixingOrigin v) {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ h = subst v h' := by
  obtain ⟨σ', hσ, h1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hv.1
  obtain ⟨ρ1, a0, a1, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hv.1
  obtain ⟨ρ2, b0, b1, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  have hA1' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left ρ1 ρ2)
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 (le_max_right ρ1 ρ2)
  have m0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left a0
  have m1 : max ρ1 ρ2 < 1 := max_lt a1 b1
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA2' m0 m1.le hh, ?_⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA1' hA2' m0 m1 hh]
  simp only [h1]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self h).symm

theorem hasIntegralCoeffs_artinSchreierSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (FiberSystems.artinSchreierSubst p a π m) := by
  classical
  intro I
  unfold FiberSystems.artinSchreierSubst
  have hX : ∀ (m' : Fin j) (J : Fin j →₀ ℕ), ‖coeff J (X m' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
    intro m' J; rw [coeff_X]; split_ifs <;> simp
  split_ifs with h
  · subst h
    rw [map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [X_pow_eq, coeff_monomial]; split_ifs <;> simp
    · rw [norm_neg, coeff_C_mul, norm_mul, norm_pow]
      calc ‖π‖ ^ (p - 1) * ‖coeff I (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hπ.le) (hX m I) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · exact hX m I

theorem constantCoeff_artinSchreierSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) (m : Fin j) :
    constantCoeff (FiberSystems.artinSchreierSubst p a π m) = 0 := by
  unfold FiberSystems.artinSchreierSubst; split_ifs
  · simp [hp.out.ne_zero]
  · simp

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

end AutomorphismFixingOrigin
