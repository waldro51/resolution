module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts

@[expose] public section

section DualFrameJacobian

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem derivation_mul_div_mul {L : IntermediateField k Ω} (D : Derivation k L Ω) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    D (f * g) / ((f * g : L) : Ω) = D f / (f : Ω) + D g / (g : Ω) := by
  have hf' : (f : Ω) ≠ 0 := fun h => hf (Subtype.ext h)
  have hg' : (g : Ω) ≠ 0 := fun h => hg (Subtype.ext h)
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.coe_mul]
  simp only [IntermediateField.algebraMap_apply]
  field_simp
  ring

theorem derivation_zpow_div {L : IntermediateField k Ω} (D : Derivation k L Ω) {f : L} (hf : f ≠ 0) (n : ℤ) :
    D (f ^ n) / ((f ^ n : L) : Ω) = (n : Ω) * (D f / (f : Ω)) := by
  have hf' : (f : Ω) ≠ 0 := fun h => hf (Subtype.ext h)
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, Algebra.smul_def]
  have hz : ∀ m : ℤ, ((f ^ m : L) : Ω) = (f : Ω) ^ m := fun m => map_zpow₀ L.val f m
  simp only [IntermediateField.algebraMap_apply, hz]
  rw [zpow_sub_one₀ hf']
  field_simp

theorem derivation_prod_zpow_div {L : IntermediateField k Ω} (D : Derivation k L Ω) {κ : Type} [Fintype κ]
    (g : κ → L) (hg : ∀ l, g l ≠ 0) (β : κ → ℤ) :
    D (∏ l, g l ^ β l) / ((∏ l, g l ^ β l : L) : Ω) = ∑ l, (β l : Ω) * (D (g l) / (g l : Ω)) := by
  classical
  suffices h : ∀ s : Finset κ, D (∏ l ∈ s, g l ^ β l) / ((∏ l ∈ s, g l ^ β l : L) : Ω) =
      ∑ l ∈ s, (β l : Ω) * (D (g l) / (g l : Ω)) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1 : g j ^ β j ≠ 0 := zpow_ne_zero _ (hg j)
    have h2 : ∏ l ∈ s, g l ^ β l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hg l)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, derivation_mul_div_mul D h1 h2, ih, derivation_zpow_div D (hg j)]

theorem valuation_det_dual_frame_eq_one {L : IntermediateField k Ω} (C' : ValuationChart w L) {n : Type} [Fintype n] [DecidableEq n]
    (E : n ≃ C'.CoordinateIndex) (A : Matrix n n ℤ) (hA : IsUnit A.det) (N : n → Ω) (σ : n → L)
    (hσ : ∀ l, (σ l : Ω) = C'.coords (E l)) (hN : ∀ l, w (C'.logNormalizer (E l) / N l) = 1)
    (τ : n → L) (ν : n → Ω)
    (hD : ∀ (D : Derivation k L Ω) i, D (τ i) / ν i = ∑ l, (A i l : Ω) * (D (σ l) / N l))
    (d : C'.CoordinateIndex → Derivation k L Ω) (hd : C'.IsDualDerivations d) :
    w (Matrix.det (Matrix.of fun i j => d (E j) (τ i) / ν i)) = 1 := by
  have hM : (Matrix.of fun i j => d (E j) (τ i) / ν i) =
      (A.map (Int.cast : ℤ → Ω)) * Matrix.diagonal (fun l => C'.logNormalizer (E l) / N l) := by
    ext i j
    rw [Matrix.of_apply, hD, Matrix.mul_diagonal, Matrix.map_apply]
    rw [Finset.sum_eq_single j]
    · rw [hd (E j) (E j) (σ j) (hσ j), if_pos rfl]
    · intro l _ hl
      rw [hd (E j) (E l) (σ l) (hσ l), if_neg (fun h => hl (E.injective h).symm)]
      simp
    · simp
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod]
  have : (A.map (Int.cast : ℤ → Ω)).det = ((A.det : ℤ) : Ω) := by
    rw [show ((A.det : ℤ) : Ω) = Int.castRingHom Ω A.det from rfl, RingHom.map_det]; rfl
  rw [this]
  rcases Int.isUnit_iff.1 hA with h | h <;> simp [h, hN]

theorem isUnit_det_basis_repr {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℤ (ι → ℤ)) (ψ : ι ≃ κ) :
    IsUnit (Matrix.det (Matrix.of fun o o' : ι => b.repr (Pi.single o 1) (ψ o'))) := by
  have h := (b.reindex ψ.symm).isUnit_det (Pi.basisFun ℤ ι)
  rw [Module.Basis.det_apply] at h
  have e : (Matrix.of fun o o' : ι => b.repr (Pi.single o 1) (ψ o')) =
      ((b.reindex ψ.symm).toMatrix (Pi.basisFun ℤ ι)).transpose := by
    ext o o'
    simp [Module.Basis.toMatrix_apply]
  rw [e, Matrix.det_transpose]
  exact h

def optionFrame {K : IntermediateField k Ω} (C : ValuationChart w K) (a : Ω) : Option (Fin C.r) → Ω := fun o => Option.elim o a C.x

theorem optionFrame_ne_zero {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (ha : a ≠ 0) (o : Option (Fin C.r)) :
    optionFrame C a o ≠ 0 := by
  cases o
  · exact ha
  · exact C.monomialCoords_ne_zero _

def optionSumEquiv (r c s : ℕ) : Option (Fin r) ⊕ (Fin c ⊕ Fin s) ≃ Option (Fin r ⊕ Fin c ⊕ Fin s) where
  toFun := fun i => Sum.elim (fun o => o.map Sum.inl) (fun m => some (Sum.inr m)) i
  invFun := fun o => match o with
    | none => Sum.inl none
    | some (Sum.inl i) => Sum.inl (some i)
    | some (Sum.inr m) => Sum.inr m
  left_inv := by rintro ((_ | i) | m) <;> rfl
  right_inv := by rintro (_ | i | m) <;> rfl

theorem exists_equiv_valuation_jacobian_det_eq_one {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (ha : a ≠ 0)
    {κ : Type} [Fintype κ] [DecidableEq κ] (ψ : Option (Fin C.r) ≃ κ)
    (b : Module.Basis κ ℤ (Option (Fin C.r) → ℤ))
    (hmon : ∀ α, laurentMonomial (optionFrame C a) α = laurentMonomial (fun q => laurentMonomial (optionFrame C a) (b q)) (b.repr α))
    (E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex)
    (hE1 : ∀ q, C'.coords (E (Sum.inl (ψ.symm q))) = laurentMonomial (optionFrame C a) (b q))
    (hE1' : ∀ q, w (C'.logNormalizer (E (Sum.inl (ψ.symm q))) / laurentMonomial (optionFrame C a) (b q)) = 1)
    (hE2 : ∀ m, C'.coords (E (Sum.inr m)) = Sum.elim C.y C.W m) (hE2' : ∀ m, C'.logNormalizer (E (Sum.inr m)) = 1) :
    ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivations d → ∀ τ : Option C.CoordinateIndex → L,
      (∀ o, (τ o : Ω) = Option.elim o a C.coords) →
      w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logNormalizer)) = 1 := by
  classical
  set u := optionFrame C a with hu
  refine ⟨(optionSumEquiv C.r C.c C.s).symm.trans E, fun d hd τ hτ => ?_⟩
  rw [← Matrix.det_submatrix_equiv_self (optionSumEquiv C.r C.c C.s)]
  let gL : κ → L := fun q => ⟨C'.coords (E (Sum.inl (ψ.symm q))), C'.mem_of_mem_centerRing (C'.coords_mem _)⟩
  let σL : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → L := fun l => ⟨C'.coords (E l), C'.mem_of_mem_centerRing (C'.coords_mem _)⟩
  let N : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → Ω := Sum.elim (fun o => laurentMonomial u (b (ψ o))) (fun _ => 1)
  let B : Matrix (Option (Fin C.r)) (Option (Fin C.r)) ℤ := Matrix.of fun o o' => b.repr (Pi.single o 1) (ψ o')
  let A : Matrix (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) ℤ :=
    Matrix.fromBlocks B 0 0 1
  have hA : IsUnit A.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact isUnit_det_basis_repr b ψ
  have hgL : ∀ q, (gL q : Ω) = laurentMonomial u (b q) := hE1
  have hgL0 : ∀ q, gL q ≠ 0 := fun q h => by
    have := hgL q
    rw [h] at this
    exact laurentMonomial_ne_zero (optionFrame_ne_zero C ha) (b q) (by simpa using this.symm)
  have hN : ∀ l, w (C'.logNormalizer (E l) / N l) = 1 := by
    rintro (o | m)
    · have := hE1' (ψ o)
      rwa [ψ.symm_apply_apply] at this
    · simp [N, hE2' m]
  have key : ∀ o, τ (optionSumEquiv C.r C.c C.s (Sum.inl o)) = ∏ q, gL q ^ (b.repr (Pi.single o 1) q) := by
    intro o
    apply Subtype.ext
    rw [hτ]
    change _ = L.val _
    rw [map_prod]
    simp only [map_zpow₀]
    change _ = ∏ q, (gL q : Ω) ^ _
    simp only [hgL]
    change _ = laurentMonomial (fun q => laurentMonomial u (b q)) (b.repr (Pi.single o 1))
    rw [← hmon, laurentMonomial_single]
    cases o <;> rfl
  have hD : ∀ (D : Derivation k L Ω) i, D (τ (optionSumEquiv C.r C.c C.s i)) / Option.elim (optionSumEquiv C.r C.c C.s i) a C.logNormalizer =
      ∑ l, (A i l : Ω) * (D (σL l) / N l) := by
    intro D i
    rw [Fintype.sum_sum_type]
    rcases i with o | m
    · have hν : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inl o)) a C.logNormalizer = ((∏ q, gL q ^ (b.repr (Pi.single o 1) q) : L) : Ω) := by
        rw [← key, hτ]; cases o <;> rfl
      rw [hν, key, derivation_prod_zpow_div D gL hgL0]
      simp only [A, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      refine (Fintype.sum_equiv ψ.symm _ _ fun q => ?_)
      have e1 : σL (Sum.inl (ψ.symm q)) = gL q := rfl
      simp only [B, Matrix.of_apply, ψ.apply_symm_apply, e1, N, Sum.elim_inl, hgL]
    · have hτm : τ (optionSumEquiv C.r C.c C.s (Sum.inr m)) = σL (Sum.inr m) := by
        apply Subtype.ext; rw [hτ]; exact (hE2 m).symm
      have hνm : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inr m)) a C.logNormalizer = 1 := rfl
      rw [hτm, hνm]
      simp only [A, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, N, Sum.elim_inr, div_one]
      rw [Finset.sum_eq_single m (fun m' _ h => by simp [Ne.symm h]) (by simp)]
      simp
  have := valuation_det_dual_frame_eq_one C' E A hA N σL (fun l => rfl) hN (fun i => τ (optionSumEquiv C.r C.c C.s i))
    (fun i => Option.elim (optionSumEquiv C.r C.c C.s i) a C.logNormalizer) hD d hd
  convert this using 3
  ext i j
  simp

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end DualFrameJacobian

section GaussVariableBounds

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_mul_pow_le_sum_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) (N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, ∀ j ≤ N, f i = f j → i = j) (c : ℕ → Ω) (hc : ∀ j, c j ∈ K)
    {i : ℕ} (hi : i ≤ N) : w (c i) * w a ^ f i ≤ w (∑ j ∈ Finset.range (N + 1), c j * a ^ f j) := by
  classical
  set G : Polynomial Ω := ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * X ^ f j with hGdef
  have hcoef : ∀ m, G.coeff m = ∑ j ∈ Finset.range (N + 1), if m = f j then c j else 0 := by
    intro m; simp [G, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hK : ∀ m, G.coeff m ∈ K := fun m => by
    rw [hcoef]; exact sum_mem fun j _ => by split_ifs; exacts [hc j, zero_mem _]
  have hfi : G.coeff (f i) = c i := by
    rw [hcoef, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [if_neg]
      intro h
      exact hji (hf j (by simp at hj; omega) i hi h.symm)
    · intro h; simp at h; omega
  have hev : G.eval a = ∑ j ∈ Finset.range (N + 1), c j * a ^ f j := by
    simp [G, Polynomial.eval_finset_sum]
  have := hG.2 G hK (f i)
  rwa [hfi, hev] at this

theorem valuation_coeff_le_eval_pow_mul_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) {n : ℕ} (hn : 0 < n) {h : Ω}
    (hh : h ∈ K) (hz : w (a ^ n * h) = 1) (H : Polynomial Ω) (hH : ∀ i, H.coeff i ∈ K) (i : ℕ) :
    w (H.coeff i) ≤ w (H.eval (a ^ n * h)) := by
  rcases le_or_gt i H.natDegree with hi | hi
  · have e : H.eval (a ^ n * h) = ∑ j ∈ Finset.range (H.natDegree + 1), (H.coeff j * h ^ j) * a ^ (n * j) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul]; ring
    have := valuation_mul_pow_le_sum_of_isGaussVariable hG H.natDegree (fun j => n * j)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hn hij) (fun j => H.coeff j * h ^ j)
      (fun j => mul_mem (hH j) (pow_mem hh j)) hi
    rw [← e] at this
    calc w (H.coeff i) = w (H.coeff i) * (w (a ^ n * h)) ^ i := by rw [hz, one_pow, mul_one]
      _ = w (H.coeff i * h ^ i) * w a ^ (n * i) := by
          simp only [map_mul, map_pow, mul_pow, pow_mul]; ring
      _ ≤ _ := this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le

theorem valuation_coeff_le_eval_div_pow_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) {n : ℕ} (hn : 0 < n) {h : Ω}
    (hh : h ∈ K) (hz : w (h / a ^ n) = 1) (H : Polynomial Ω) (hH : ∀ i, H.coeff i ∈ K) (i : ℕ) :
    w (H.coeff i) ≤ w (H.eval (h / a ^ n)) := by
  have ha : a ≠ 0 := hG.1
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)
  have hwh : w h = w a ^ n := by
    rw [map_div₀, map_pow] at hz
    exact (div_eq_one_iff_eq (pow_pos hwa n).ne').1 hz
  rcases le_or_gt i H.natDegree with hi | hi
  · set N := H.natDegree
    have e : a ^ (n * N) * H.eval (h / a ^ n) =
        ∑ j ∈ Finset.range (N + 1), (H.coeff j * h ^ j) * a ^ (n * (N - j)) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := by simp at hj; omega
      have : a ^ (n * N) = a ^ (n * (N - j)) * (a ^ n) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1
        rw [← Nat.mul_add]; congr 1; omega
      rw [this, div_pow]
      field_simp
    have := valuation_mul_pow_le_sum_of_isGaussVariable hG N (fun j => n * (N - j))
      (fun i hi j hj hij => by
        have := Nat.eq_of_mul_eq_mul_left hn hij
        omega) (fun j => H.coeff j * h ^ j) (fun j => mul_mem (hH j) (pow_mem hh j)) hi
    rw [← e] at this
    have hpos : 0 < w a ^ (n * N) := pow_pos hwa _
    refine le_of_mul_le_mul_left ?_ hpos
    calc w a ^ (n * N) * w (H.coeff i) = w (H.coeff i * h ^ i) * w a ^ (n * (N - i)) := by
          rw [map_mul, map_pow, hwh, ← pow_mul, mul_assoc, ← pow_add, mul_comm]
          congr 2
          rw [← Nat.mul_add]; congr 1; omega
      _ ≤ _ := this
      _ = _ := by rw [map_mul, map_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le

theorem laurentMonomial_mem {ι : Type} [Fintype ι] {u : ι → Ω} (F : IntermediateField k Ω) (hu : ∀ i, u i ∈ F)
    (a : ι → ℤ) : laurentMonomial u a ∈ F :=
  prod_mem fun i _ => zpow_mem (hu i) _

theorem valuation_laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem memIdealSpan_laurentMonomial_mul {R : Subalgebra k Ω} {r c : ℕ} {x : Fin r → Ω} (y : Fin c → Ω) (hx : ∀ j, x j ∈ R)
    (hx0 : ∀ j, x j ≠ 0) {e : Ω} (he : e ∈ R) (α : Fin r → ℤ) (hα : ∀ j, 0 < α j) (j0 : Fin r) :
    MemIdealSpan R (Sum.elim x y) (laurentMonomial x α * e) := by
  classical
  have h1 : α = (α - Pi.single j0 1) + Pi.single j0 1 := by simp
  rw [h1, laurentMonomial_add hx0, laurentMonomial_single, mul_comm (laurentMonomial x _), mul_assoc, mul_comm]
  refine MemIdealSpan.mul_left (mul_mem ?_ he) (MemIdealSpan.apply (z := Sum.elim x y) (Sum.inl j0))
  refine Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hx fun j => ?_
  have := hα j
  rcases eq_or_ne j j0 with rfl | hj
  · simp; omega
  · simp [hj]; omega

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end GaussVariableBounds

section AdaptedMonomialBasis

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem zpow_mem_of_inv_mem {R : Subalgebra k Ω} {e : Ω} (he : e ∈ R) (hi : e⁻¹ ∈ R) (n : ℤ) : e ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem he _
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hi _

theorem isMonomial_and_isAdaptedMonomial_of_basis {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (ha : a ≠ 0)
    {r' cP : ℕ} (b : Module.Basis (Fin r' ⊕ Fin cP) ℤ (Option (Fin C.r) → ℤ))
    (hmon : ∀ α, laurentMonomial (optionFrame C a) α = laurentMonomial (fun q => laurentMonomial (optionFrame C a) (b q)) (b.repr α))
    (heq1 : ∀ l, w (laurentMonomial (optionFrame C a) (b (.inr l))) = 1)
    (hzero : ∀ α, w (laurentMonomial (optionFrame C a) α) = 1 → ∀ j, b.repr α (.inl j) = 0)
    (T : Set Ω) (hR : C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k T)) (hT : ∀ z ∈ T, ∃ α, z = laurentMonomial (optionFrame C a) α)
    (hζR : ∀ l, laurentMonomial (optionFrame C a) (b (.inr l)) ∈ C'.R)
    {c' : ℕ} {y' : Fin c' → Ω} (hxy : C'.HasParams (fun j => laurentMonomial (optionFrame C a) (b (.inl j))) y') :
    (∀ α, C'.IsMonomial (laurentMonomial (optionFrame C a) α)) ∧
    (∀ α, (w (laurentMonomial (optionFrame C a) α) < 1 → ∀ j, 0 < b.repr α (.inl j)) → C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a) α)) ∧
    C.R ≤ C'.R ∧
    (∀ A, C.HasMonomialDenominators A → ∀ f ∈ C'.R, C'.HasMonomialDenIn (A ⊔ Algebra.adjoin k {a}) f) := by
  classical
  set u := optionFrame C a with hu
  have hu0 := optionFrame_ne_zero C ha
  set x' : Fin r' → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
  set ζ : Fin cP → Ω := fun l => laurentMonomial u (b (.inr l)) with hζ
  set ε : (Option (Fin C.r) → ℤ) → Ω := fun α => ∏ l, ζ l ^ b.repr α (.inr l) with hε
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => laurentMonomial_ne_zero hu0 _
  have hx'R : ∀ j, x' j ∈ C'.R := by
    obtain ⟨hr, -, hx, -⟩ := hxy
    intro j
    have := (C'.x_mem (Fin.cast hr.symm j)).1
    rwa [hx, Fin.cast_cast, Fin.cast_eq_self] at this
  have hεR : ∀ α, ε α ∈ C'.R := fun α => prod_mem fun l _ =>
    zpow_mem_of_inv_mem (hζR l) (C'.inv_mem (hζR l) (heq1 l)) _
  have hε1 : ∀ α, w (ε α) = 1 := fun α => by
    simp only [ε, map_prod, map_zpow₀]
    exact Finset.prod_eq_one fun l _ => by rw [heq1 l, one_zpow]
  have hdec : ∀ α, laurentMonomial u α = laurentMonomial x' (fun j => b.repr α (.inl j)) * ε α := by
    intro α
    rw [hmon α]
    simp only [laurentMonomial, Fintype.prod_sum_type]
    rfl
  have hmono : ∀ α, C'.IsMonomial (laurentMonomial u α) := fun α =>
    (hxy.isMonomial_iff).2 ⟨ε α, hεR α, hε1 α, _, by rw [hdec, mul_comm]⟩
  have hCR : C.R ≤ C'.R := by rw [hR]; exact le_sup_left.trans (le_centerSubalgebra _)
  refine ⟨hmono, fun α hα => ⟨hmono α, fun h1 => ?_, fun h1 => ?_⟩, hCR, fun A hA f hf => ?_⟩
  · rcases h1.lt_or_eq with h1 | h1
    · rw [hdec]
      exact mul_mem (Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hx'R fun j => (hα h1 j).le) (hεR α)
    · have h0 := hzero α h1
      rw [hdec]
      have : laurentMonomial x' (fun j => b.repr α (.inl j)) = 1 := by simp [laurentMonomial, h0]
      rw [this, one_mul]; exact hεR α
  · rw [hxy.isMultipleOfFullMonomial_iff]
    have hp := hα h1
    have e : laurentMonomial x' (fun j => b.repr α (.inl j)) =
        laurentMonomial x' (fun j => b.repr α (.inl j) - 1) * ∏ j, x' j := by
      have : (fun j => b.repr α (.inl j)) = (fun j => b.repr α (.inl j) - 1) + (fun _ => 1) := by
        funext j; simp
      rw [this, laurentMonomial_add hx'0]
      congr 1
      simp [laurentMonomial]
    have hne : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx'0 j
    rw [hdec, e, mul_assoc, mul_comm (∏ j, x' j), ← mul_assoc, mul_div_assoc, div_self hne, mul_one]
    exact mul_mem (Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hx'R fun j => by have := hp j; omega) (hεR α)
  · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn (A ⊔ Algebra.adjoin k {a})
    have humono : ∀ o, C'.IsMonomial (u o) := fun o => by
      have := hmono (Pi.single o 1); rwa [laurentMonomial_single] at this
    have hCD : ∀ f ∈ C.R, f ∈ D := fun f hf => (hD f).2
      (ValuationChart.HasMonomialDenIn.of_le (C := C) hCR (fun i => humono (some i)) le_sup_left (hA.2 f hf))
    have huD : ∀ o, u o ∈ D := fun o => by
      cases o
      · exact hAD ((le_sup_right : Algebra.adjoin k {a} ≤ _) (Algebra.subset_adjoin rfl))
      · exact hCD _ (C.x_mem _).1
    have hzp : ∀ o (n : ℤ), u o ^ n ∈ D := by
      intro o n
      rcases n with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem (huD o) _
      · rw [zpow_negSucc, inv_eq_one_div]
        exact (hD _).2 (ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (one_mem _))
          ((hD _).1 (pow_mem (huD o) _)) ((humono o).pow _))
    have hmonD : ∀ α, laurentMonomial u α ∈ D := fun α => prod_mem fun o _ => hzp o (α o)
    have hle : C.R ⊔ Algebra.adjoin k T ≤ D := by
      refine sup_le hCD (Algebra.adjoin_le ?_)
      intro z hz
      obtain ⟨α, rfl⟩ := hT z hz
      exact hmonD α
    have hBR : C.R ⊔ Algebra.adjoin k T ≤ C'.R := by rw [hR]; exact le_centerSubalgebra _
    rw [hR] at hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
    exact ValuationChart.HasMonomialDenIn.div ((hD g).1 (hle hg)) ((hD h).1 (hle hh)) (C'.isMonomial_of_valuation_eq_one (hBR hh) hh1)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end AdaptedMonomialBasis
