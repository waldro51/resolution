module

public import Desingularization.LogResolution.AdditivePolynomials.CommutingUnitriangularMatrices
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section UnitriangularStabilizerDensity

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ]

lemma map_mem_span_image {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (S : Set (MvPolynomial (Fin m) R)) (x : MvPolynomial (Fin m) R) (hx : x ∈ Submodule.span R S) :
    map ρ x ∈ Submodule.span R' (map ρ '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hy

lemma mem_span_map_C_of_forall_eval_mem_span {m n : ℕ} (J : Set (MvPolynomial (Fin m) κ)) (D : Set (Fin n → κ))
    (hD : ∀ Q : MvPolynomial (Fin n) κ, (∀ y ∈ D, eval y Q = 0) → Q = 0)
    (F : MvPolynomial (Fin m) (MvPolynomial (Fin n) κ))
    (hF : ∀ y ∈ D, map (eval y) F ∈ Submodule.span κ J) :
    F ∈ Submodule.span (MvPolynomial (Fin n) κ) (map (C : κ →+* MvPolynomial (Fin n) κ) '' J) := by
  classical
  set Φ := commAlgEquiv κ (Fin n) (Fin m)
  set G := Φ.symm F
  have hev : ∀ y : Fin n → κ, map (eval y) F = eval (fun j => C (y j)) G := by
    intro y
    have : (map (eval y)).comp (Φ : MvPolynomial (Fin n) (MvPolynomial (Fin m) κ) →+*
        MvPolynomial (Fin m) (MvPolynomial (Fin n) κ)) = eval (fun j => C (y j)) := by
      refine MvPolynomial.ringHom_ext (fun w => ?_) (fun j => ?_)
      · have e : (eval y).comp (C : κ →+* MvPolynomial (Fin n) κ) = RingHom.id κ :=
          RingHom.ext fun r => eval_C r
        simp [Φ, map_map, e, map_id]
      · simp [Φ]
    rw [show F = Φ G by simp [G], ← this]; rfl
  have hw : ∀ β, G.coeff β ∈ Submodule.span κ J := by
    intro β
    by_contra hβ
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hβ
    have hQ := hD (∑ u ∈ G.support, monomial u (ℓ (G.coeff u))) (fun y hy => by
      have := eval_sum_monomial_map_coeff ℓ G y
      simp only [MvPolynomial.algebraMap_eq] at this
      rw [this, ← hev y]
      exact hker (hF y hy))
    have hc := congrArg (AddMonoidAlgebra.coeff · β) hQ
    rw [coeff_sum, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    by_cases hs : β ∈ G.support
    · rw [Finset.sum_eq_single β (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd hs h), coeff_monomial, if_pos rfl] at hc
      exact hℓ hc
    · exact hℓ (by rw [MvPolynomial.notMem_support_iff.mp hs, map_zero])
  have hFG : F = Φ G := by simp [G]
  rw [hFG, G.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  have hX : Φ (β.prod fun j e => X j ^ e) = C (β.prod fun j e => X j ^ e) := by
    rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, map_pow]; simp only [Φ, commAlgEquiv_X]
  rw [monomial_eq, map_mul, hX]
  simp only [Φ, commAlgEquiv_C]
  rw [mul_comm, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (map_mem_span_image C J _ (hw β))

lemma map_linearSubst {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (g : Matrix (Fin m) (Fin m) R) (H : MvPolynomial (Fin m) R) :
    map ρ (linearSubst g H) = linearSubst (g.map ρ) (map ρ H) := by
  simp only [linearSubst, aeval_def, MvPolynomial.algebraMap_eq]
  rw [eval₂_comp_left, eval₂_map, map_comp_C]
  congr 1
  funext a
  simp [map_sum]

lemma memUnitriangularStabilizer_of_linearSubst_mem_spanMap {m : ℕ} {R : Type u} [CommRing R] (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) R) (hUT : IsLowerUnitriangular g) (h : ∀ G₀ ∈ J, linearSubst g (map φ G₀) ∈ spanMap φ J) :
    MemUnitriangularStabilizer φ J g := by
  refine ⟨hUT, fun G hG => ?_⟩
  induction hG using Submodule.span_induction with
  | mem y hy => obtain ⟨G₀, hG₀, rfl⟩ := hy; exact h G₀ hG₀
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

lemma memUnitriangularStabilizer_map {m : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] (φ₀ : κ →+* R) (ρ : R →+* R')
    (J : Set (MvPolynomial (Fin m) κ)) (g : Matrix (Fin m) (Fin m) R) (hst : MemUnitriangularStabilizer φ₀ J g) :
    MemUnitriangularStabilizer (ρ.comp φ₀) J (g.map ρ) := by
  refine memUnitriangularStabilizer_of_linearSubst_mem_spanMap _ J _ ⟨fun a => by simp [hst.1.1 a], fun a l hal => by simp [hst.1.2 a l hal]⟩ ?_
  intro G₀ hG₀
  rw [← map_map, ← map_linearSubst]
  have h1 := hst.2 (map φ₀ G₀) (Submodule.subset_span ⟨G₀, hG₀, rfl⟩)
  have h2 := map_mem_span_image ρ _ _ h1
  unfold AlgClosedValuedFields.WoundFrames.spanMap
  rwa [Set.image_image, show (fun x => map ρ (map φ₀ x)) = map (ρ.comp φ₀) from
    funext fun x => map_map _ _ _] at h2

lemma memUnitriangularStabilizer_C_of_dense {m n : ℕ} (J : Set (MvPolynomial (Fin m) κ)) (D : Set (Fin n → κ))
    (hD : ∀ Q : MvPolynomial (Fin n) κ, (∀ y ∈ D, eval y Q = 0) → Q = 0)
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ))
    (h : ∀ y ∈ D, MemUnitriangularStabilizer (RingHom.id κ) J (f.map (eval y))) : MemUnitriangularStabilizer C J f := by
  have hid : ∀ y, (eval y).comp (C : κ →+* MvPolynomial (Fin n) κ) = RingHom.id κ := fun y =>
    RingHom.ext fun r => eval_C r
  refine memUnitriangularStabilizer_of_linearSubst_mem_spanMap _ J _ ⟨fun a => ?_, fun a l hal => ?_⟩ ?_
  · have := hD (f a a - 1) (fun y hy => by
      have := (h y hy).1.1 a; simp only [Matrix.map_apply] at this; simp [this])
    exact sub_eq_zero.mp this
  · exact hD _ (fun y hy => by have := (h y hy).1.2 a l hal; simpa using this)
  · intro G₀ hG₀
    refine mem_span_map_C_of_forall_eval_mem_span J D hD _ fun y hy => ?_
    rw [map_linearSubst, map_map, hid, map_id]
    have := (h y hy).2 G₀ (Submodule.subset_span ⟨G₀, hG₀, by simp [map_id]⟩)
    simpa [AlgClosedValuedFields.WoundFrames.spanMap, map_id] using this

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end UnitriangularStabilizerDensity

section UnitriangularStabilizerNotWound

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ]

lemma not_isWound_of_memUnitriangularStabilizer_of_infinite {m n : ℕ} [Infinite κ] (J : Set (MvPolynomial (Fin m) κ))
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) (hst : MemUnitriangularStabilizer C J f)
    (h0 : f.map (eval 0) = 1) (hne : f ≠ 1) : ¬ IsWound J := by
  classical
  obtain ⟨a, l, hal⟩ : ∃ a l, f a l ≠ (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l := by
    by_contra h; push_neg at h; exact hne (Matrix.ext h)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → κ, eval v (f a l) ≠
      eval v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l) := by
    by_contra h; push_neg at h; exact hal (MvPolynomial.funext h)
  set ι := algebraMap κ (SeparableClosure κ)
  let ρ : MvPolynomial (Fin n) κ →+* Polynomial (SeparableClosure κ) :=
    eval₂Hom (Polynomial.C.comp ι) (fun j => Polynomial.C (ι (v j)) * Polynomial.X)
  have hρC : ρ.comp C = Polynomial.C.comp ι := RingHom.ext fun r => by simp [ρ]
  have h0' : (Polynomial.constantCoeff).comp ρ = ι.comp (eval 0) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  have h1' : (Polynomial.evalRingHom 1).comp ρ = ι.comp (eval v) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  intro hw
  have hst' := memUnitriangularStabilizer_map C ρ J f hst
  rw [hρC] at hst'
  have hγ0 : (f.map ρ).map (fun q => q.coeff 0) = 1 := by
    ext a' l'
    have := congrArg (fun M => M a' l') h0
    simp only [Matrix.map_apply] at this ⊢
    rw [← Polynomial.constantCoeff_apply, ← RingHom.comp_apply, h0', RingHom.comp_apply, this]
    by_cases h : a' = l' <;> simp [Matrix.one_apply, h]
  have hγ := hw _ hst' hγ0
  have := congrArg (fun M => (M a l).eval 1) hγ
  simp only [Matrix.map_apply] at this
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply, h1', RingHom.comp_apply] at this
  apply hv
  apply ι.injective
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end UnitriangularStabilizerNotWound

section UnitriangularIdempotent

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

namespace ProductExponentialBasis

lemma eq_one_of_isLowerUnitriangular_of_eq_mul_self {m : ℕ} {R : Type*} [CommRing R] (x : Matrix (Fin m) (Fin m) R) (hx : IsLowerUnitriangular x)
    (h : x = x * x) : x = 1 := by
  have hdet : x.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular x (fun i j hij => hx.2 i j hij)]
    simp [hx.1]
  have hu : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).mpr (by rw [hdet]; exact isUnit_one)
  exact (hu.mul_left_cancel (by rw [mul_one]; exact h)).symm

lemma additivePolyEval_zero (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] {N : ℕ} (χ : Fin N → Polynomial E) :
    additivePolyEval p (R := E) χ 0 = 0 := by
  unfold additivePolyEval
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.sum_def]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]

end ProductExponentialBasis

end Desingularization.LogResolution.AnalyticFrames

end UnitriangularIdempotent

section TruncatedExponential

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

section
variable (p : ℕ) [Fact p.Prime] {κ R : Type u} [Field κ] [CharP κ p] [CommRing R] [Algebra κ R]

lemma truncatedExp_mul_truncatedExp (x : R) (hx : x ^ p = 0) (u u' : R) :
    truncatedExp p (κ := κ) (u * x) * truncatedExp p (κ := κ) (u' * x) = truncatedExp p (κ := κ) ((u + u') * x) := by
  have hz : ∀ n, p ≤ n → x ^ n = 0 := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, hx, zero_mul]
  let g : ℕ → ℕ → R := fun i j => (((i.factorial : κ))⁻¹ * ((j.factorial : κ))⁻¹) • (u ^ i * u' ^ j * x ^ (i + j))
  unfold truncatedExp
  rw [Finset.sum_mul_sum]
  have lhs : ∀ i j, (((i.factorial : κ))⁻¹ • (u * x) ^ i) * (((j.factorial : κ))⁻¹ • (u' * x) ^ j) = g i j := by
    intro i j; simp only [g]; rw [mul_pow, mul_pow, smul_mul_smul, pow_add]; congr 1; ring
  simp_rw [lhs]
  have rhs : ∑ k ∈ Finset.range p, ((k.factorial : κ))⁻¹ • ((u + u') * x) ^ k =
      ∑ k ∈ Finset.range p, ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)), g ij.1 ij.2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < p := Finset.mem_range.mp hk
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ g, mul_pow, add_pow, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [g]
    rw [Nat.add_sub_cancel' hi', ← inv_factorial_mul_choose p (κ := κ) k i hi' hk']
    simp only [Algebra.smul_def, map_mul, map_natCast]; ring
  rw [rhs, Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ => (⟨ij.2.1, ij.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ij hij _
    obtain ⟨k, a, b⟩ := ij
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro ij hij _ ij' hij' _ e
    obtain ⟨k, a, b⟩ := ij
    obtain ⟨k', a', b'⟩ := ij'
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hij hij'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    have : k = k' := by omega
    subst this; rfl
  · intro ab hab hne
    obtain ⟨a, b⟩ := ab
    have hlt : a + b < p := by
      by_contra h
      exact hne (by simp only [g]; rw [hz (a + b) (by omega), mul_zero, smul_zero])
    refine ⟨⟨a + b, a, b⟩, by simp [hlt], ?_, rfl⟩
    simpa using hne
  · intro ij _ _
    rfl

end

section
variable {p : ℕ} [Fact p.Prime] {κ B R : Type u} [Field κ] [CharP κ p] [CommRing B] [Algebra κ B]
  [CommRing R] [Algebra κ R] [Algebra B R] [IsScalarTower κ B R]

structure IsAdaptedFiltration (p : ℕ) (L : ℕ → Submodule B R) (K : ℕ) (ι : Fin K → Type) [∀ k, Fintype (ι k)]
    (b : ∀ k : Fin K, ι k → R) : Prop where
  top : L 0 = ⊤
  anti : ∀ k, L (k + 1) ≤ L k
  mul : ∀ i j x y, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)
  bot : L K = ⊥
  mem : ∀ (k : Fin K) j, b k j ∈ L ((k : ℕ) + 1)
  pz : ∀ k j, b k j ^ p = 0
  ex : ∀ k : Fin K, ∀ x ∈ L ((k : ℕ) + 1), ∃ c : ι k → B, x - ∑ j, c j • b k j ∈ L ((k : ℕ) + 2)
  ind : ∀ k : Fin K, ∀ c : ι k → B, ∑ j, c j • b k j ∈ L ((k : ℕ) + 2) → c = 0

variable {L : ℕ → Submodule B R} {K : ℕ} {ι : Fin K → Type} [∀ k, Fintype (ι k)] {b : ∀ k : Fin K, ι k → R}

lemma IsAdaptedFiltration.isMultiplicativeFiltration (h : IsAdaptedFiltration p L K ι b) : IsMultiplicativeFiltration (κ := κ) (fun k => (L k).restrictScalars κ) K :=
  ⟨by simp [h.top], fun k => by simpa using h.anti k, fun i j x y hx hy => h.mul i j x y hx hy,
    by simp [h.bot]⟩

variable (p κ) in
noncomputable def prodExpFamily (b : ∀ k : Fin K, ι k → R) (t : (Σ k, ι k) → B) : R :=
  ∏ i, truncatedExp p (κ := κ) (algebraMap B R (t i) * b i.1 i.2)

lemma prodExpFamily_add (h : IsAdaptedFiltration p L K ι b) (t t' : (Σ k, ι k) → B) :
    prodExpFamily p κ b (t + t') = prodExpFamily p κ b t * prodExpFamily p κ b t' := by
  unfold prodExpFamily
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [truncatedExp_mul_truncatedExp p _ (h.pz _ _), Pi.add_apply, map_add]

lemma prodExpFamily_zero : prodExpFamily p κ b (0 : (Σ k, ι k) → B) = 1 := by
  unfold prodExpFamily; simp [truncatedExp_zero]

lemma prodExpFamily_neg_mul (h : IsAdaptedFiltration p L K ι b) (t : (Σ k, ι k) → B) : prodExpFamily p κ b (-t) * prodExpFamily p κ b t = 1 := by
  rw [← prodExpFamily_add h, neg_add_cancel, prodExpFamily_zero]

lemma prodExpFamily_sub_one_sub_sum_mem (h : IsAdaptedFiltration p L K ι b) (k : Fin K) (t : (Σ k, ι k) → B)
    (ht : ∀ i : (Σ k, ι k), (i.1 : ℕ) < k → t i = 0) :
    prodExpFamily p κ b t - 1 - ∑ j, t ⟨k, j⟩ • b k j ∈ L (k + 2) := by
  classical
  have hL := h.isMultiplicativeFiltration (κ := κ)
  have hsum : ∑ j, t ⟨k, j⟩ • b k j = ∑ i : (Σ k, ι k), (if i.1 = k then algebraMap B R (t i) * b i.1 i.2 else 0) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.smul_def]
    · intro c _ hc
      exact Finset.sum_eq_zero fun j _ => by simp [hc]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  unfold prodExpFamily
  have hmem : ∀ i : (Σ k, ι k), algebraMap B R (t i) * b i.1 i.2 ∈ (L ((i.1 : ℕ) + 1)).restrictScalars κ := by
    intro i; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (h.mem _ _)
  have := hL.prod_sub_one_sub_sum_mem (k : ℕ) Finset.univ (fun i => truncatedExp p (κ := κ) (algebraMap B R (t i) * b i.1 i.2))
    (fun i => if i.1 = k then algebraMap B R (t i) * b i.1 i.2 else 0) ?_ ?_
  · exact this
  · intro i _
    split_ifs with hik
    · subst hik; exact hmem i
    · exact Submodule.zero_mem _
  · intro i _
    split_ifs with hik
    · have := hL.truncatedExp_sub_one_sub_mem (κ := κ) (hmem i)
      have hik' : ((i.1 : Fin K) : ℕ) = k := by rw [hik]
      rw [hik'] at this
      exact hL.le_of_le (by omega) this
    · rcases lt_or_gt_of_ne hik with h' | h'
      · rw [ht i h', map_zero, zero_mul, truncatedExp_zero]; simp
      · have := hL.truncatedExp_sub_one_mem (κ := κ) (hmem i)
        rw [sub_zero]
        exact hL.le_of_le (by have : (k : ℕ) < i.1 := h'; omega) this

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end TruncatedExponential

section ProductExponentialFamily

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

variable {p : ℕ} [Fact p.Prime] {κ B R : Type u} [Field κ] [CharP κ p] [CommRing B] [Algebra κ B]
  [CommRing R] [Algebra κ R] [Algebra B R] [IsScalarTower κ B R]
  {L : ℕ → Submodule B R} {K : ℕ} {ι : Fin K → Type} [∀ k, Fintype (ι k)] {b : ∀ k : Fin K, ι k → R}

lemma eq_zero_of_prodExpFamily_eq_one (h : IsAdaptedFiltration p L K ι b) (t : (Σ k, ι k) → B) (h1 : prodExpFamily p κ b t = 1) : t = 0 := by
  classical
  have key : ∀ n, n ≤ K → ∀ i : (Σ k, ι k), (i.1 : ℕ) < n → t i = 0 := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      obtain ⟨k, hkn⟩ : ∃ k : Fin K, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      subst hkn
      have hc := prodExpFamily_sub_one_sub_sum_mem (κ := κ) h k t ih'
      rw [h1, sub_self, zero_sub] at hc
      have h2 := h.ind k _ (by have := Submodule.neg_mem _ hc; rwa [neg_neg] at this)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih' i hi
      · obtain ⟨k', j⟩ := i
        have : k' = k := Fin.ext hi
        subst this
        exact congrFun h2 j
  funext i
  exact key K le_rfl i i.1.2

lemma prodExpFamily_injective (h : IsAdaptedFiltration p L K ι b) : Function.Injective (prodExpFamily p κ (B := B) b) := by
  intro t t' h'
  have : prodExpFamily p κ b (t - t') = 1 := by
    rw [sub_eq_add_neg, prodExpFamily_add h, h', ← prodExpFamily_add h, add_neg_cancel, prodExpFamily_zero]
  exact sub_eq_zero.mp (eq_zero_of_prodExpFamily_eq_one h _ this)

lemma exists_prodExpFamily_eq_one_add (h : IsAdaptedFiltration p L K ι b) : ∀ x ∈ L 1, ∃ t : (Σ k, ι k) → B, prodExpFamily p κ b t = 1 + x := by
  classical
  have key : ∀ d k, K ≤ k + d → ∀ x ∈ L (k + 1), ∃ t : (Σ k, ι k) → B, prodExpFamily p κ b t = 1 + x := by
    intro d
    induction d with
    | zero =>
      intro k hk x hx
      have hle : L (k + 1) ≤ L K := (antitone_nat_of_succ_le h.anti) (by omega)
      have : x ∈ L K := hle hx
      rw [h.bot] at this
      refine ⟨0, ?_⟩
      rw [prodExpFamily_zero, (Submodule.mem_bot B).mp this, add_zero]
    | succ d ih =>
      intro k hk x hx
      by_cases hkK : K ≤ k
      · exact ih k (by omega) x hx
      · let kk : Fin K := ⟨k, by omega⟩
        obtain ⟨c, hc⟩ := h.ex kk x hx
        let t₀ : (Σ k, ι k) → B := fun i => if hi : i.1 = kk then c (hi ▸ i.2) else 0
        have ht₀ : ∀ i : (Σ k, ι k), (i.1 : ℕ) < kk → t₀ i = 0 := fun i hi => by
          simp only [t₀]; rw [dif_neg (fun h => by rw [h] at hi; exact lt_irrefl _ hi)]
        have hneg : ∀ i : (Σ k, ι k), (i.1 : ℕ) < kk → (-t₀) i = 0 := fun i hi => by
          simp [ht₀ i hi]
        have ht₀k : ∀ j, t₀ ⟨kk, j⟩ = c j := fun j => by simp [t₀]
        set w := ∑ j, c j • b kk j
        have hw' : ∑ j, (-t₀) ⟨kk, j⟩ • b kk j = -w := by
          simp only [Pi.neg_apply, ht₀k, neg_smul, Finset.sum_neg_distrib, w]
        have c1 := prodExpFamily_sub_one_sub_sum_mem (κ := κ) h kk (-t₀) hneg
        rw [hw'] at c1
        have hwL : w ∈ L (k + 1) := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h.mem kk j)
        set r := prodExpFamily p κ b (-t₀) - 1 - -w
        have hx' : (1 + x) * prodExpFamily p κ b (-t₀) - 1 ∈ L (k + 1 + 1) := by
          have e : (1 + x) * prodExpFamily p κ b (-t₀) - 1 = (x - w) + r + -(x * w) + x * r := by
            simp only [r]; ring
          rw [e]
          have hle : ∀ {i j}, i ≤ j → L j ≤ L i := fun hij => (antitone_nat_of_succ_le h.anti) hij
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hc c1) ?_) ?_
          · exact Submodule.neg_mem _ (hle (by omega) (h.mul _ _ _ _ hx hwL))
          · exact hle (by omega) (h.mul _ _ _ _ hx c1)
        obtain ⟨t', ht'⟩ := ih (k + 1) (by omega) _ hx'
        refine ⟨t' + t₀, ?_⟩
        rw [prodExpFamily_add h, ht', add_sub_cancel, mul_assoc, prodExpFamily_neg_mul h, mul_one]
  intro x hx
  exact key K 0 (by omega) x hx

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end ProductExponentialFamily

section AdjoinLevel

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

lemma exists_linearMap_eq_single_and_eq_zero_on {V : Type*} [AddCommGroup V] [Module κ V] (V₀ : Submodule κ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (h : ∀ c : ι → κ, ∑ j, c j • v j ∈ V₀ → c = 0) :
    ∃ Pr : V →ₗ[κ] (ι → κ), (∀ j, Pr (v j) = Pi.single j 1) ∧ ∀ x ∈ V₀, Pr x = 0 := by
  classical
  have hli : LinearIndependent κ (V₀.mkQ ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := h c (by
      have h0 : V₀.mkQ (∑ j, c j • v j) = 0 := by simpa [map_sum, map_smul] using hc
      exact (Submodule.Quotient.mk_eq_zero V₀).mp h0)
    exact congrFun this
  let bs := Module.Basis.span hli
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (bs.equivFun.toLinearMap)
  refine ⟨g.comp V₀.mkQ, fun j => ?_, fun x hx => by simp [(Submodule.Quotient.mk_eq_zero V₀).mpr hx]⟩
  have e : V₀.mkQ (v j) = ((bs j : Submodule.span κ (Set.range (V₀.mkQ ∘ v))) : V ⧸ V₀) := by
    rw [Module.Basis.span_apply]; rfl
  rw [LinearMap.comp_apply, e]
  have := congrArg (fun F => F (bs j)) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this]
  simp [Finsupp.single_eq_pi_single]

lemma hasLevel_zero_and_pow_eq_smul_one_of_mem_adjoin [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ))
    (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hS : ∀ x ∈ S, HasLevel 0 x ∧ ∃ c : κ, (∀ a, x a a = c) ∧ x ^ p = c ^ p • 1)
    {y : Matrix (Fin M) (Fin M) κ} (hy : y ∈ Algebra.adjoin κ S) :
    HasLevel 0 y ∧ ∃ c : κ, (∀ a, y a a = c) ∧ y ^ p = c ^ p • 1 := by
  have hcomm : ∀ y ∈ Algebra.adjoin κ S, ∀ z ∈ Algebra.adjoin κ S, Commute y z := by
    intro y hy z hz
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz fun b hb => ?_
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b' hb' => hSc b hb b' hb').symm
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    refine ⟨?_, r, fun a => by simp [Algebra.algebraMap_eq_smul_one], ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact one_hasLevel_zero.smul r
    · rw [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
  | add x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨hx0.add hz0, c + d, fun a => by simp [hc a, hd a], ?_⟩
    rw [add_pow_char_of_commute p (hcomm x hx z hz), hcp, hdp, add_pow_char, add_smul]
  | mul x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨by simpa using hx0.mul hz0, c * d, fun a => by rw [diag_mul_of_hasLevel_zero hx0 hz0, hc a, hd a], ?_⟩
    rw [(hcomm x hx z hz).mul_pow, hcp, hdp, smul_mul_smul, one_mul, mul_pow]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end AdjoinLevel

section MatrixLevelBasis

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ] {M : ℕ}

def matrixLevel (r : ℕ) : Submodule κ (Matrix (Fin M) (Fin M) κ) where
  carrier := {x | HasLevel r x}
  add_mem' := fun hx hy => hx.add hy
  zero_mem' := zero_hasLevel r
  smul_mem' := fun c _ hx => hx.smul c

lemma exists_hasLevel_basis_mod_next_level (A : Submodule κ (Matrix (Fin M) (Fin M) κ)) (k : ℕ) :
    ∃ (d : ℕ) (b : Fin d → Matrix (Fin M) (Fin M) κ), (∀ j, b j ∈ A ∧ HasLevel (k + 1) (b j)) ∧
      (∀ x ∈ A, HasLevel (k + 1) x → ∃ c : Fin d → κ, x - ∑ j, c j • b j ∈ A ∧ HasLevel (k + 2) (x - ∑ j, c j • b j)) ∧
      (∀ c : Fin d → κ, HasLevel (k + 2) (∑ j, c j • b j) → c = 0) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (A ⊓ matrixLevel (k + 2))
  let W := (A ⊓ matrixLevel (k + 1)) ⊓ C
  let bas := Module.finBasis κ W
  refine ⟨_, fun j => (bas j : Matrix (Fin M) (Fin M) κ), fun j => ⟨(bas j).2.1.1, (bas j).2.1.2⟩, ?_, ?_⟩
  · intro x hxA hx
    have htop : x ∈ (A ⊓ matrixLevel (k + 2)) ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
    have hcA : c ∈ A ⊓ matrixLevel (k + 1) := by
      have h1 : y + c ∈ A ⊓ matrixLevel (k + 1) := ⟨hxA, hx⟩
      have h2 : y ∈ A ⊓ matrixLevel (k + 1) := ⟨hy.1, (hy.2 : HasLevel (k + 2) y).mono (by omega)⟩
      simpa using Submodule.sub_mem _ h1 h2
    refine ⟨bas.repr ⟨c, hcA, hc⟩, ?_⟩
    have e : ∑ j, (bas.repr ⟨c, hcA, hc⟩) j • (bas j : Matrix (Fin M) (Fin M) κ) = c := by
      have h := congrArg Subtype.val (bas.sum_repr ⟨c, hcA, hc⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h
    rw [e, add_sub_cancel_right]
    exact ⟨hy.1, hy.2⟩
  · intro c hc
    have hW : (∑ j, c j • bas j : W) = 0 := by
      have hmem : ((∑ j, c j • bas j : W) : Matrix (Fin M) (Fin M) κ) ∈ (A ⊓ matrixLevel (k + 2)) ⊓ C := by
        refine ⟨⟨(∑ j, c j • bas j : W).2.1.1, ?_⟩, (∑ j, c j • bas j : W).2.2⟩
        show HasLevel (k + 2) _
        simpa [Submodule.coe_sum] using hc
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Submodule.coe_eq_zero.mp hmem
    funext j
    exact Fintype.linearIndependent_iff.mp bas.linearIndependent c hW j

lemma infinite_separableClosure : Infinite (SeparableClosure κ) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (SeparableClosure κ)
  set q := Fintype.card (SeparableClosure κ)
  let P : Polynomial (SeparableClosure κ) := Polynomial.X ^ q - Polynomial.X - 1
  have hq0 : (q : SeparableClosure κ) = 0 := FiniteField.cast_card_eq_zero _
  have hq1 : 1 < q := Fintype.one_lt_card
  have hder : Polynomial.derivative P = -1 := by
    simp [P, Polynomial.derivative_X_pow, hq0]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  have hdeg : P.degree ≠ 0 := by
    have : P.natDegree = q := by
      simp only [P]
      rw [sub_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_X_pow]
      · exact hq1
    intro h
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0] at this; simp at this; omega), this] at h
    exact absurd (by exact_mod_cast h) (by omega : q ≠ 0)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root P hdeg hsep
  simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  rw [FiniteField.pow_card] at hx
  simp at hx

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end MatrixLevelBasis

section StabilizerSpanOfInjectiveMap

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ]

lemma mem_span_map_C_of_injective {m n : ℕ} {B : Type u} [CommRing B] [Algebra κ B] (J : Set (MvPolynomial (Fin m) κ))
    (Ψ : MvPolynomial (Fin n) κ →ₐ[κ] B) (hΨ : Function.Injective Ψ)
    (F : MvPolynomial (Fin m) (MvPolynomial (Fin n) κ))
    (hF : map (Ψ : MvPolynomial (Fin n) κ →+* B) F ∈ Submodule.span B (map (algebraMap κ B) '' J)) :
    F ∈ Submodule.span (MvPolynomial (Fin n) κ) (map (C : κ →+* MvPolynomial (Fin n) κ) '' J) := by
  classical
  set Φ := commAlgEquiv κ (Fin n) (Fin m)
  set G := Φ.symm F
  have hFG : F = Φ G := by simp [G]
  have hX : ∀ β : Fin n →₀ ℕ, Φ (β.prod fun j e => X j ^ e) = C (β.prod fun j e => X j ^ e) := by
    intro β
    rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, map_pow]; simp only [Φ, commAlgEquiv_X]
  have hdec : F = ∑ β ∈ G.support, C (monomial β 1) * map C (G.coeff β) := by
    conv_lhs => rw [hFG, G.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [monomial_eq, map_mul, hX, mul_comm]
    simp only [Φ, commAlgEquiv_C, monomial_eq, C_1, one_mul]
  have hw : ∀ β, G.coeff β ∈ Submodule.span κ J := by
    intro β
    by_contra hβ
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hβ
    let ℓB : MvPolynomial (Fin m) B →ₗ[B] B :=
      (basisMonomials (Fin m) B).constr B (fun α => algebraMap κ B (ℓ (monomial α 1)))
    have hℓB : ∀ (α : Fin m →₀ ℕ) (r : B), ℓB (monomial α r) = r * algebraMap κ B (ℓ (monomial α 1)) := by
      intro α r
      have : monomial α r = r • (basisMonomials (Fin m) B) α := by
        rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
      rw [this, map_smul, Module.Basis.constr_basis, smul_eq_mul]
    have h1 : ∀ G₀ : MvPolynomial (Fin m) κ, ℓB (map (algebraMap κ B) G₀) = algebraMap κ B (ℓ G₀) := by
      intro G₀
      induction G₀ using MvPolynomial.induction_on' with
      | monomial α a =>
        rw [map_monomial, hℓB, ← map_mul]
        congr 1
        rw [show monomial α a = a • monomial α (1 : κ) by rw [smul_monomial, smul_eq_mul, mul_one],
          map_smul, smul_eq_mul]
      | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
    have h2 : ∀ x ∈ Submodule.span B (map (algebraMap κ B) '' J), ℓB x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨G₀, hG₀, rfl⟩ := hy
        rw [h1, hker (Submodule.subset_span hG₀), map_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul r y _ hy => rw [map_smul, hy, smul_zero]
    have hΨC : ∀ w : MvPolynomial (Fin m) κ, map (Ψ : MvPolynomial (Fin n) κ →+* B) (map C w) = map (algebraMap κ B) w := by
      intro w
      have e : (Ψ : MvPolynomial (Fin n) κ →+* B).comp C = algebraMap κ B := RingHom.ext fun r => Ψ.commutes r
      rw [map_map, e]
    have h3 : ℓB (map (Ψ : MvPolynomial (Fin n) κ →+* B) F) =
        Ψ (∑ β ∈ G.support, monomial β (ℓ (G.coeff β))) := by
      rw [hdec, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_C, hΨC, ← smul_eq_C_mul, map_smul, h1, smul_eq_mul]
      rw [show monomial β (ℓ (G.coeff β)) = ℓ (G.coeff β) • monomial β (1 : κ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, Algebra.smul_def, mul_comm]
      rfl
    have hQ : ∑ β ∈ G.support, monomial β (ℓ (G.coeff β)) = 0 :=
      hΨ (by rw [← h3, h2 _ hF, map_zero])
    have hc := congrArg (AddMonoidAlgebra.coeff · β) hQ
    rw [coeff_sum, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    by_cases hs : β ∈ G.support
    · rw [Finset.sum_eq_single β (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd hs h), coeff_monomial, if_pos rfl] at hc
      exact hℓ hc
    · exact hℓ (by rw [MvPolynomial.notMem_support_iff.mp hs, map_zero])
  rw [hdec]
  refine Submodule.sum_mem _ fun β _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (map_mem_span_image C J _ (hw β))

lemma memUnitriangularStabilizer_C_of_injective {m n : ℕ} {B : Type u} [CommRing B] [Algebra κ B] (J : Set (MvPolynomial (Fin m) κ))
    (Ψ : MvPolynomial (Fin n) κ →ₐ[κ] B) (hΨ : Function.Injective Ψ)
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ))
    (h : MemUnitriangularStabilizer (algebraMap κ B) J (f.map Ψ)) : MemUnitriangularStabilizer C J f := by
  refine memUnitriangularStabilizer_of_linearSubst_mem_spanMap _ J _ ⟨fun a => hΨ ?_, fun a l hal => hΨ ?_⟩ ?_
  · have := h.1.1 a; simp only [Matrix.map_apply] at this; rw [this, map_one]
  · have := h.1.2 a l hal; simp only [Matrix.map_apply] at this; rw [this, map_zero]
  · intro G₀ hG₀
    refine mem_span_map_C_of_injective J Ψ hΨ _ ?_
    have e : (Ψ : MvPolynomial (Fin n) κ →+* B).comp C = algebraMap κ B := RingHom.ext fun r => Ψ.commutes r
    rw [map_linearSubst, map_map, e]
    exact h.2 _ (Submodule.subset_span ⟨G₀, hG₀, rfl⟩)

lemma not_isWound_of_memUnitriangularStabilizer {m n : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) (hst : MemUnitriangularStabilizer C J f)
    (h0 : f.map (eval 0) = 1) (hne : f ≠ 1) : ¬ IsWound J := by
  classical
  have := infinite_separableClosure (κ := κ)
  obtain ⟨a, l, hal⟩ : ∃ a l, f a l ≠ (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l := by
    by_contra h; push_neg at h; exact hne (Matrix.ext h)
  set ι := algebraMap κ (SeparableClosure κ)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → SeparableClosure κ, eval₂ ι v (f a l) ≠
      eval₂ ι v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l) := by
    by_contra h; push_neg at h
    apply hal
    apply map_injective ι ι.injective
    apply MvPolynomial.funext
    intro x; rw [eval_map, eval_map]; exact h x
  let ρ : MvPolynomial (Fin n) κ →+* Polynomial (SeparableClosure κ) :=
    eval₂Hom (Polynomial.C.comp ι) (fun j => Polynomial.C (v j) * Polynomial.X)
  have hρC : ρ.comp C = Polynomial.C.comp ι := RingHom.ext fun r => by simp [ρ]
  have h0' : (Polynomial.constantCoeff).comp ρ = ι.comp (eval 0) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  have h1' : (Polynomial.evalRingHom 1).comp ρ = eval₂Hom ι v := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  intro hw
  have hst' := memUnitriangularStabilizer_map C ρ J f hst
  rw [hρC] at hst'
  have hγ0 : (f.map ρ).map (fun q => q.coeff 0) = 1 := by
    ext a' l'
    have := congrArg (fun M => M a' l') h0
    simp only [Matrix.map_apply] at this ⊢
    rw [← Polynomial.constantCoeff_apply, ← RingHom.comp_apply, h0', RingHom.comp_apply, this]
    by_cases h : a' = l' <;> simp [Matrix.one_apply, h]
  have hγ := hw _ hst' hγ0
  have := congrArg (fun M => (M a l).eval 1) hγ
  simp only [Matrix.map_apply] at this
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply, h1', coe_eval₂Hom] at this
  apply hv
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end StabilizerSpanOfInjectiveMap

section EntrywiseBaseChange

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

noncomputable def baseChangeEntrywise {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B]
    (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ)) (x : Matrix (Fin M) (Fin M) B) : ι → B :=
  fun j => ∑ a, ∑ l, algebraMap κ B (Pr (Matrix.single a l 1) j) * x a l

lemma baseChangeEntrywise_add {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ))
    (x y : Matrix (Fin M) (Fin M) B) : baseChangeEntrywise Pr (x + y) = baseChangeEntrywise Pr x + baseChangeEntrywise Pr y := by
  funext j
  simp only [baseChangeEntrywise, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]

lemma baseChangeEntrywise_smul {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ))
    (r : B) (x : Matrix (Fin M) (Fin M) B) : baseChangeEntrywise Pr (r • x) = r • baseChangeEntrywise Pr x := by
  funext j
  simp only [baseChangeEntrywise, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma baseChangeEntrywise_map_algebraMap {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ))
    (y : Matrix (Fin M) (Fin M) κ) : baseChangeEntrywise Pr (y.map (algebraMap κ B)) = fun j => algebraMap κ B (Pr y j) := by
  classical
  funext j
  conv_rhs => rw [Matrix.matrix_eq_sum_single y]
  simp only [baseChangeEntrywise, Matrix.map_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show Matrix.single a l (y a l) = y a l • Matrix.single a l (1 : κ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end EntrywiseBaseChange
