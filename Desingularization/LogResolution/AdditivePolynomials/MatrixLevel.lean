import Desingularization.LogResolution.AdditivePolynomials.ReducedEchelonBasis

section UnitriangularStabilizerInverse

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)}

theorem map_mem_spanMap_of_mem_span {R : Type u} [CommRing R] (ψ : κ →+* R) {P : MvPolynomial (Fin m) κ}
    (hP : P ∈ Submodule.span κ J) : map ψ P ∈ spanMap ψ J := by
  induction hP using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem ReducedEchelonBasis.spanMap_le_span_map_polys (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    spanMap ψ J ≤ Submodule.span R (Set.range fun i => map ψ (E.G i)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  have := E.spn P hP
  clear hP
  induction this using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem ReducedEchelonBasis.mem_spanMap_iff_eq_sum_coeff_pivot (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R)
    (H : MvPolynomial (Fin m) R) :
    H ∈ spanMap ψ J ↔ H = ∑ i, C (H.coeff (E.β i)) * map ψ (E.G i) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (E.spanMap_le_span_map_polys ψ h)
    have hcj : ∀ j, H.coeff (E.β j) = c j := by
      intro j; rw [← hc, coeff_sum, Finset.sum_eq_single j]
      · simp [coeff_map, E.piv]
      · intro b _ hb; simp [coeff_map, E.piv, hb]
      · simp
    calc H = ∑ i, c i • map ψ (E.G i) := hc.symm
      _ = _ := by simp_rw [smul_eq_C_mul, hcj]
  · intro h; rw [h]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (map_mem_spanMap_of_mem_span ψ (E.mem i))

theorem ReducedEchelonBasis.spanMap_eq_span_map_polys (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    spanMap ψ J = Submodule.span R (Set.range fun i => map ψ (E.G i)) :=
  le_antisymm (E.spanMap_le_span_map_polys ψ) (Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact map_mem_spanMap_of_mem_span ψ (E.mem i)))

theorem ReducedEchelonBasis.linearIndependent_map_polys (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    LinearIndependent R (fun i => map ψ (E.G i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have := congrArg (coeff (E.β j)) hg
  rw [coeff_sum, Finset.sum_eq_single j] at this
  · simpa [coeff_map, E.piv] using this
  · intro b _ hb; simp [coeff_map, E.piv, hb]
  · simp

theorem mem_spanMap_of_map_mem_of_injective (E : ReducedEchelonBasis J) {R S : Type u} [CommRing R] [CommRing S] (ψ : κ →+* R)
    (f : R →+* S) (hf : Function.Injective f) (H : MvPolynomial (Fin m) R)
    (h : map f H ∈ spanMap (f.comp ψ) J) : H ∈ spanMap ψ J := by
  rw [E.mem_spanMap_iff_eq_sum_coeff_pivot] at h ⊢
  apply map_injective f hf
  rw [h]
  simp only [map_sum, map_mul, map_C, map_map, coeff_map]

theorem memUnitriangularStabilizer_of_map_of_injective (E : ReducedEchelonBasis J) {R S : Type u} [CommRing R] [CommRing S] (ψ : κ →+* R)
    (f : R →+* S) (hf : Function.Injective f) (g : Matrix (Fin m) (Fin m) R)
    (h : MemUnitriangularStabilizer (f.comp ψ) J (g.map f)) : MemUnitriangularStabilizer ψ J g := by
  refine ⟨⟨fun a => hf (by have := h.1.1 a; simpa using this),
    fun a l hal => hf (by have := h.1.2 a l hal; simpa using this)⟩, linearSubst_mem_spanMap_of_forall_mem _ _ J _ fun G hG => ?_⟩
  apply mem_spanMap_of_map_mem_of_injective E ψ f hf
  rw [map_linearSubst, map_map]
  exact h.2 _ (Submodule.subset_span ⟨G, hG, rfl⟩)

theorem linearSubst_inv_linearSubst {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R}
    (hg : IsUnit g.det) (x : MvPolynomial (Fin m) R) : linearSubst g⁻¹ (linearSubst g x) = x := by
  rw [← AlgHom.comp_apply, ← linearSubst_mul, Matrix.mul_nonsing_inv g hg, linearSubst_one]

theorem linearSubst_inv_mem_spanMap_of_linearSubst_mem (E : ReducedEchelonBasis J) {F : Type u} [Field F] (T₁ T₂ : κ →+* F) (A : Matrix (Fin m) (Fin m) F)
    (hA : IsUnit A.det) (h : ∀ H ∈ spanMap T₂ J, linearSubst A H ∈ spanMap T₁ J) :
    ∀ H ∈ spanMap T₁ J, linearSubst A⁻¹ H ∈ spanMap T₂ J := by
  have hd : ∀ T : κ →+* F, Module.finrank F (spanMap T J) = E.s := by
    intro T; rw [E.spanMap_eq_span_map_polys, finrank_span_eq_card (E.linearIndependent_map_polys T), Fintype.card_fin]
  have hfd : ∀ T : κ →+* F, FiniteDimensional F (spanMap T J) := by
    intro T; rw [E.spanMap_eq_span_map_polys]; exact FiniteDimensional.span_of_finite F (Set.finite_range _)
  haveI := hfd T₁; haveI := hfd T₂
  let L : spanMap T₂ J →ₗ[F] spanMap T₁ J := (linearSubst A).toLinearMap.restrict h
  have hinj : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    have h1 : linearSubst A x.1 = linearSubst A y.1 := congrArg Subtype.val hxy
    have h2 := congrArg (linearSubst A⁻¹) h1
    rwa [linearSubst_inv_linearSubst hA, linearSubst_inv_linearSubst hA] at h2
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hd T₁, hd T₂])).mp hinj
  intro H hH
  obtain ⟨y, hy⟩ := hsurj ⟨H, hH⟩
  have : linearSubst A y.1 = H := congrArg Subtype.val hy
  rw [← this, linearSubst_inv_linearSubst hA]; exact y.2

theorem memUnitriangularStabilizer_inv_of_field (E : ReducedEchelonBasis J) {F : Type u} [Field F] (ψ : κ →+* F)
    (g : Matrix (Fin m) (Fin m) F) (hg : MemUnitriangularStabilizer ψ J g) : MemUnitriangularStabilizer ψ J g⁻¹ := by
  have hu : IsUnit g.det := by rw [det_eq_one_of_isLowerUnitriangular hg.1]; exact isUnit_one
  exact ⟨isLowerUnitriangular_inv hg.1, linearSubst_inv_mem_spanMap_of_linearSubst_mem E ψ ψ g hu hg.2⟩

theorem memUnitriangularStabilizer_inv_of_isDomain (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] [IsDomain R] (ψ : κ →+* R)
    (g : Matrix (Fin m) (Fin m) R) (hg : MemUnitriangularStabilizer ψ J g) : MemUnitriangularStabilizer ψ J g⁻¹ := by
  let f := algebraMap R (FractionRing R)
  have h1 := memUnitriangularStabilizer_map ψ f J g hg
  have h2 := memUnitriangularStabilizer_inv_of_field E (f.comp ψ) _ h1
  rw [← map_inv_of_isLowerUnitriangular f hg.1] at h2
  exact memUnitriangularStabilizer_of_map_of_injective E ψ f (IsFractionRing.injective R (FractionRing R)) _ h2

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end UnitriangularStabilizerInverse

section StabilizerConstantCoeff

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem exists_memUnitriangularStabilizer_C_coeff_ne_zero {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : TotalDegreeBounded J) {E : Type u} [Field E]
    (T : κ →+* E) (hT : IsSeparableHom p T) (c : Matrix (Fin m) (Fin m) (Polynomial E))
    (hc : MemUnitriangularStabilizer (Polynomial.C.comp T) J c) (a l : Fin m) (k : ℕ) (hk : (c a l).coeff k ≠ 0) :
    ∃ c₀ : Matrix (Fin m) (Fin m) (Polynomial κ), MemUnitriangularStabilizer Polynomial.C J c₀ ∧
      (c₀ a l).coeff k ≠ 0 ∧ ∀ a' l' k', (c a' l').coeff k' = 0 → (c₀ a' l').coeff k' = 0 := by
  classical
  obtain ⟨EB⟩ := nonempty_reducedEchelonBasis_of_totalDegreeBounded J hJ
  letI : Algebra κ E := T.toAlgebra
  let s : Finset E := Finset.univ.biUnion fun al : Fin m × Fin m => (c al.1 al.2).coeffs
  let B := Algebra.adjoin κ (s : Set E)
  have hcoef : ∀ a' l' k', (c a' l').coeff k' ∈ B := by
    intro a' l' k'
    by_cases h0 : (c a' l').coeff k' = 0
    · rw [h0]; exact B.zero_mem
    · apply Algebra.subset_adjoin
      simp only [s, Finset.coe_biUnion]
      simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨(a', l'), Polynomial.coeff_mem_coeffs h0⟩
  have hlift : ∀ a' l', ∃ q : Polynomial B, q.map (algebraMap B E) = c a' l' := by
    intro a' l'
    have : c a' l' ∈ Polynomial.lifts (algebraMap B E) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hcoef a' l' n⟩, rfl⟩
    exact (Polynomial.mem_lifts _).mp this
  choose cB hcB using hlift
  let f : Polynomial B →+* Polynomial E := Polynomial.mapRingHom (algebraMap B E)
  have hfinj : Function.Injective f :=
    Polynomial.map_injective _ (Subtype.val_injective)
  have hcmap : (Matrix.of cB).map f = c := by
    ext a' l'; simp [f, hcB]
  have hstB : MemUnitriangularStabilizer (Polynomial.C.comp (algebraMap κ B)) J (Matrix.of cB) := by
    apply memUnitriangularStabilizer_of_map_of_injective EB _ f hfinj
    have heq : f.comp (Polynomial.C.comp (algebraMap κ B)) = Polynomial.C.comp T := by
      ext x; simp [f]; rfl
    rw [heq, hcmap]; exact hc
  have hg : (cB a l).coeff k ≠ 0 := by
    intro h0; apply hk
    rw [← hcB, Polynomial.coeff_map, h0, map_zero]
  obtain ⟨ψ, hψ⟩ := hS.1 κ E hT s _ hg
  let f' : Polynomial B →+* Polynomial κ := Polynomial.mapRingHom (ψ : B →+* κ)
  refine ⟨(Matrix.of cB).map f', ?_, ?_, ?_⟩
  · have := memUnitriangularStabilizer_map _ f' J _ hstB
    have heq : f'.comp (Polynomial.C.comp (algebraMap κ B)) = Polynomial.C := by
      ext x; simp [f']
    rwa [heq] at this
  · simpa [f'] using hψ
  · intro a' l' k' h0
    have : (cB a' l').coeff k' = 0 := by
      apply Subtype.val_injective
      have := h0; rw [← hcB, Polynomial.coeff_map] at this; exact this
    simp [f', this]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end StabilizerConstantCoeff

section MatrixLevel

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

def IsLevelAtLeast {R : Type u} [CommRing R] (r : ℕ) (c : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ a l : Fin m, (l : ℕ) < a → (a : ℕ) < l + r → c a l = 0

theorem mul_apply_eq_add_of_isLevelAtLeast {R : Type u} [CommRing R] {r : ℕ} {g h : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hh : IsLowerUnitriangular h) (hgl : IsLevelAtLeast r g) (a l : Fin m) (h1 : (l : ℕ) < a)
    (h2 : (a : ℕ) ≤ l + r) : (g * h) a l = g a l + h a l := by
  have hal : a ≠ l := fun e => by rw [e] at h1; exact lt_irrefl _ h1
  rw [Matrix.mul_apply, Fintype.sum_eq_add a l hal]
  · rw [hg.1, hh.1, one_mul, mul_one, add_comm]
  · rintro b ⟨hba, hbl⟩
    rcases lt_or_gt_of_ne hba with hb | hb
    · rcases lt_or_gt_of_ne hbl with hb' | hb'
      · rw [hh.2 b l hb', mul_zero]
      · rw [hgl a b hb (by have : (l : ℕ) < b := hb'; omega), zero_mul]
    · rw [hg.2 a b hb, zero_mul]

theorem isLevelAtLeast_mul {R : Type u} [CommRing R] {r : ℕ} {g h : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hh : IsLowerUnitriangular h) (hgl : IsLevelAtLeast r g) (hhl : IsLevelAtLeast r h) : IsLevelAtLeast r (g * h) := by
  intro a l h1 h2
  rw [mul_apply_eq_add_of_isLevelAtLeast hg hh hgl a l h1 h2.le, hgl a l h1 h2, hhl a l h1 h2, add_zero]

theorem inv_apply_eq_neg_of_isLevelAtLeast {R : Type u} [CommRing R] {r : ℕ} {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hgl : IsLevelAtLeast r g) (a l : Fin m) (h1 : (l : ℕ) < a) (h2 : (a : ℕ) ≤ l + r) :
    g⁻¹ a l = - g a l := by
  have := mul_apply_eq_add_of_isLevelAtLeast hg (isLowerUnitriangular_inv hg) hgl a l h1 h2
  rw [mul_inv_eq_one_of_isLowerUnitriangular hg, Matrix.one_apply_ne (fun e => by rw [e] at h1; exact lt_irrefl _ h1)] at this
  linear_combination -this

theorem isLevelAtLeast_inv {R : Type u} [CommRing R] {r : ℕ} {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hgl : IsLevelAtLeast r g) : IsLevelAtLeast r g⁻¹ := by
  intro a l h1 h2
  rw [inv_apply_eq_neg_of_isLevelAtLeast hg hgl a l h1 h2.le, hgl a l h1 h2, neg_zero]

theorem eq_one_of_isLevelAtLeast_of_le {R : Type u} [CommRing R] {r : ℕ} (hr : m ≤ r) {c : Matrix (Fin m) (Fin m) R}
    (hc : IsLowerUnitriangular c) (hl : IsLevelAtLeast r c) : c = 1 := by
  ext a l
  rcases lt_trichotomy a l with h | rfl | h
  · rw [hc.2 a l h, Matrix.one_apply_ne (ne_of_lt h)]
  · rw [hc.1, Matrix.one_apply_eq]
  · rw [hl a l h (by have := a.2; omega), Matrix.one_apply_ne (ne_of_gt h)]

theorem mul_mul_apply_of_subdiagonal_eq_zero {R : Type u} [CommRing R] {r : ℕ} {P N Q : Matrix (Fin m) (Fin m) R}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0)
    (hN : ∀ b k : Fin m, (b : ℕ) < k + r → N b k = 0) (a l : Fin m) :
    ((a : ℕ) < l + r → (P * N * Q) a l = 0) ∧
    ((a : ℕ) = l + r → (P * N * Q) a l = P a a * N a l * Q l l) := by
  have hPN : ∀ k : Fin m, ((a : ℕ) < k + r → (P * N) a k = 0) ∧
      ((a : ℕ) = k + r → (P * N) a k = P a a * N a k) := by
    intro k
    constructor
    · intro hk; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro b _
      rcases lt_or_ge a b with hb | hb
      · rw [hP a b hb, zero_mul]
      · rw [hN b k (by have : (b : ℕ) ≤ a := hb; omega), mul_zero]
    · intro hk; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with hb | hb
        · rw [hN b k (by have : (b : ℕ) < a := hb; omega), mul_zero]
        · rw [hP a b hb, zero_mul]
      · simp
  constructor
  · intro h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases lt_or_ge k l with hk | hk
    · rw [hQ k l hk, mul_zero]
    · rw [(hPN k).1 (by have : (l : ℕ) ≤ k := hk; omega), zero_mul]
  · intro h; rw [Matrix.mul_apply, Finset.sum_eq_single l, (hPN l).2 h]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hQ k l hk, mul_zero]
      · rw [(hPN k).1 (by have : (l : ℕ) < k := hk; omega), zero_mul]
    · simp

theorem isLevelAtLeast_conj_of_isLowerTriangular {R : Type u} [CommRing R] {r : ℕ} (hr : 1 ≤ r) {P c Q : Matrix (Fin m) (Fin m) R}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) (hPQ : P * Q = 1)
    (hc : IsLowerUnitriangular c) (hcl : IsLevelAtLeast r c) :
    IsLowerUnitriangular (P * c * Q) ∧ IsLevelAtLeast r (P * c * Q) ∧
      ∀ a l : Fin m, (a : ℕ) = l + r → (P * c * Q) a l = P a a * c a l * Q l l := by
  have hN : ∀ b k : Fin m, (b : ℕ) < k + r → (c - 1) b k = 0 := by
    intro b k hbk
    rcases lt_trichotomy b k with h | rfl | h
    · simp [hc.2 b k h, Matrix.one_apply_ne (ne_of_lt h)]
    · simp [hc.1]
    · simp [hcl b k h hbk, Matrix.one_apply_ne (ne_of_gt h)]
  have hdec : P * c * Q = 1 + P * (c - 1) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]; abel
  have key := mul_mul_apply_of_subdiagonal_eq_zero hP hQ hN
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, fun a l h1 h2 => ?_, fun a l h => ?_⟩
  · rw [hdec, Matrix.add_apply, (key a a).1 (by omega), Matrix.one_apply_eq, add_zero]
  · rw [hdec, Matrix.add_apply, (key a l).1 (by have : (a : ℕ) < l := hal; omega),
      Matrix.one_apply_ne (ne_of_lt hal), add_zero]
  · rw [hdec, Matrix.add_apply, (key a l).1 h2,
      Matrix.one_apply_ne (fun e => by rw [e] at h1; exact lt_irrefl _ h1), add_zero]
  · have hne : a ≠ l := fun e => by rw [e] at h; omega
    rw [hdec, Matrix.add_apply, (key a l).2 h, Matrix.one_apply_ne hne, zero_add,
      Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end MatrixLevel
