module

public import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower

@[expose] public section

section SupportedBelowDegree

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} (mo : MonomialOrder (Fin m)) (R : Type u) [CommRing R]

noncomputable def supportedLE (δ : mo.syn) : Submodule R (MvPolynomial (Fin m) R) := restrictSupport R {α | mo.toSyn α ≤ δ}

noncomputable def supportedLT (δ : mo.syn) : Submodule R (MvPolynomial (Fin m) R) := restrictSupport R {α | mo.toSyn α < δ}

variable {mo R}

theorem mem_supportedLE_iff {δ : mo.syn} {x : MvPolynomial (Fin m) R} :
    x ∈ supportedLE mo R δ ↔ ∀ α ∈ x.support, mo.toSyn α ≤ δ := by
  unfold supportedLE; rw [mem_restrictSupport_iff]; exact ⟨fun h α hα => h hα, fun h α hα => h α hα⟩

theorem mem_supportedLT_iff {δ : mo.syn} {x : MvPolynomial (Fin m) R} :
    x ∈ supportedLT mo R δ ↔ ∀ α ∈ x.support, mo.toSyn α < δ := by
  unfold supportedLT; rw [mem_restrictSupport_iff]; exact ⟨fun h α hα => h hα, fun h α hα => h α hα⟩

theorem mem_supportedLE_of_mem_supportedLT {δ : mo.syn} {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLT mo R δ) : x ∈ supportedLE mo R δ :=
  mem_supportedLE_iff.2 fun α hα => (mem_supportedLT_iff.1 h α hα).le

theorem supportedLE_mono {δ δ' : mo.syn} (hd : δ ≤ δ') {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLE mo R δ) :
    x ∈ supportedLE mo R δ' := mem_supportedLE_iff.2 fun α hα => (mem_supportedLE_iff.1 h α hα).trans hd

theorem supportedLT_mono {δ δ' : mo.syn} (hd : δ ≤ δ') {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLT mo R δ) :
    x ∈ supportedLT mo R δ' := mem_supportedLT_iff.2 fun α hα => (mem_supportedLT_iff.1 h α hα).trans_le hd

theorem mem_supportedLT_of_mem_supportedLE_of_lt {δ δ' : mo.syn} (hd : δ < δ') {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLE mo R δ) :
    x ∈ supportedLT mo R δ' := mem_supportedLT_iff.2 fun α hα => (mem_supportedLE_iff.1 h α hα).trans_lt hd

theorem coeff_eq_zero_of_mem_supportedLT {δ : mo.syn} {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLT mo R δ) {β : Fin m →₀ ℕ}
    (hβ : δ ≤ mo.toSyn β) : x.coeff β = 0 := by
  by_contra hc
  exact absurd (mem_supportedLT_iff.1 h β (mem_support_iff.2 hc)) (not_lt.2 hβ)

theorem mul_mem_supportedLE {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ)
    (hy : y ∈ supportedLE mo R δ') : x * y ∈ supportedLE mo R (δ + δ') := by
  classical
  refine mem_supportedLE_iff.2 fun α hα => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
  rw [map_add]; exact add_le_add (mem_supportedLE_iff.1 hx a ha) (mem_supportedLE_iff.1 hy b hb)

theorem mul_mem_supportedLT {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ)
    (hy : y ∈ supportedLE mo R δ') : x * y ∈ supportedLT mo R (δ + δ') := by
  classical
  refine mem_supportedLT_iff.2 fun α hα => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
  rw [map_add]; exact add_lt_add_of_lt_of_le (mem_supportedLT_iff.1 hx a ha) (mem_supportedLE_iff.1 hy b hb)

theorem map_mem_supportedLE {R' : Type u} [CommRing R'] (f : R →+* R') {δ : mo.syn} {x : MvPolynomial (Fin m) R}
    (h : x ∈ supportedLE mo R δ) : map f x ∈ supportedLE mo R' δ :=
  mem_supportedLE_iff.2 fun α hα => mem_supportedLE_iff.1 h α (support_map_subset f x hα)

theorem monomial_mem_supportedLE (α : Fin m →₀ ℕ) (c : R) : monomial α c ∈ supportedLE mo R (mo.toSyn α) := by
  classical
  refine mem_supportedLE_iff.2 fun β hβ => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hβ)]

theorem sub_mem_supportedLT {δ : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ)
    (hy : y ∈ supportedLE mo R δ) (hc : ∀ β, mo.toSyn β = δ → x.coeff β = y.coeff β) : x - y ∈ supportedLT mo R δ := by
  refine mem_supportedLT_iff.2 fun α hα => lt_of_le_of_ne ?_ fun he => ?_
  · classical
    rcases Finset.mem_of_subset (support_sub (Fin m) x y) hα |> Finset.mem_union.1 with h | h
    · exact mem_supportedLE_iff.1 hx α h
    · exact mem_supportedLE_iff.1 hy α h
  · rw [mem_support_iff, MvPolynomial.coeff_sub, hc α he, sub_self] at hα; exact hα rfl

def IsTriangularAt (mo : MonomialOrder (Fin m)) (g : Matrix (Fin m) (Fin m) R) (δ : mo.syn) (x : MvPolynomial (Fin m) R) : Prop :=
  x ∈ supportedLE mo R δ ∧ linearSubst g x - x ∈ supportedLT mo R δ

theorem isTriangularAt_mul {g : Matrix (Fin m) (Fin m) R} {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R}
    (hx : IsTriangularAt mo g δ x) (hy : IsTriangularAt mo g δ' y) : IsTriangularAt mo g (δ + δ') (x * y) := by
  refine ⟨mul_mem_supportedLE hx.1 hy.1, ?_⟩
  have e : linearSubst g (x * y) - x * y = (linearSubst g x - x) * (linearSubst g y - y) + (linearSubst g x - x) * y +
      (linearSubst g y - y) * x := by rw [map_mul]; ring
  rw [e]
  refine add_mem (add_mem (mul_mem_supportedLT hx.2 (mem_supportedLE_of_mem_supportedLT hy.2)) (mul_mem_supportedLT hx.2 hy.1)) ?_
  rw [add_comm δ]; exact mul_mem_supportedLT hy.2 hx.1

theorem isTriangularAt_one (g : Matrix (Fin m) (Fin m) R) : IsTriangularAt mo g 0 (1 : MvPolynomial (Fin m) R) := by
  refine ⟨?_, ?_⟩
  · rw [← C_1, ← monomial_zero']; simpa using monomial_mem_supportedLE (mo := mo) (0 : Fin m →₀ ℕ) (1 : R)
  · rw [map_one, sub_self]; exact zero_mem _

theorem isTriangularAt_X {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hmo : IsVariableOrderMonotone mo) (a : Fin m) :
    IsTriangularAt mo g (mo.toSyn (Finsupp.single a 1)) (X a) := by
  classical
  refine ⟨by rw [X]; exact monomial_mem_supportedLE _ _, ?_⟩
  have e : linearSubst g (X a) = ∑ l, C (g a l) * X l := by simp [linearSubst]
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hg.1 a, C_1, one_mul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun l hl => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
  · rw [X, C_mul_monomial, mul_one]
    exact mem_supportedLT_of_mem_supportedLE_of_lt (hmo l a h) (monomial_mem_supportedLE _ _)
  · rw [hg.2 a l h, C_0, zero_mul]; exact zero_mem _

theorem isTriangularAt_monomial {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hmo : IsVariableOrderMonotone mo)
    (α : Fin m →₀ ℕ) : IsTriangularAt mo g (mo.toSyn α) (monomial α 1) := by
  induction α using Finsupp.induction with
  | zero => rw [map_zero, monomial_zero', C_1]; exact isTriangularAt_one g
  | single_add a b f _ _ ih =>
    have hp : ∀ k : ℕ, IsTriangularAt mo g (mo.toSyn (Finsupp.single a k)) (X a ^ k) := by
      intro k
      induction k with
      | zero => simpa using isTriangularAt_one (mo := mo) g
      | succ k ihk =>
        rw [pow_succ, Finsupp.single_add, map_add]; exact isTriangularAt_mul ihk (isTriangularAt_X hg hmo a)
    rw [← mul_one (1 : R), ← monomial_mul, X_pow_eq_monomial.symm, map_add]
    exact isTriangularAt_mul (hp b) ih

theorem linearSubst_sub_self_mem_supportedLT {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hmo : IsVariableOrderMonotone mo) {δ : mo.syn}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ) : linearSubst g x - x ∈ supportedLT mo R δ := by
  classical
  rw [x.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun α hα => ?_
  have e : monomial α (x.coeff α) = x.coeff α • monomial α (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (supportedLT_mono (mem_supportedLE_iff.1 hx α hα) (isTriangularAt_monomial hg hmo α).2)

theorem linearSubst_mem_supportedLE {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hmo : IsVariableOrderMonotone mo) {δ : mo.syn}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ) : linearSubst g x ∈ supportedLE mo R δ := by
  have := add_mem (mem_supportedLE_of_mem_supportedLT (linearSubst_sub_self_mem_supportedLT hg hmo hx)) hx
  rwa [sub_add_cancel] at this

theorem coeff_linearSubst_of_mem_supportedLE {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hmo : IsVariableOrderMonotone mo)
    {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R (mo.toSyn β)) :
    (linearSubst g x).coeff β = x.coeff β := by
  have := coeff_eq_zero_of_mem_supportedLT (linearSubst_sub_self_mem_supportedLT hg hmo hx) (le_refl (mo.toSyn β))
  rwa [MvPolynomial.coeff_sub, sub_eq_zero] at this

theorem linearSubst_mul (g g' : Matrix (Fin m) (Fin m) R) :
    linearSubst (g * g') = (linearSubst g').comp (linearSubst g) := by
  apply MvPolynomial.algHom_ext; intro a
  simp only [linearSubst, aeval_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, algebraMap_eq]
  rw [Finset.sum_comm]; simp only [mul_assoc]

theorem map_linearSubst {R' : Type u} [CommRing R'] (f : R →+* R') (g : Matrix (Fin m) (Fin m) R)
    (x : MvPolynomial (Fin m) R) : map f (linearSubst g x) = linearSubst (g.map f) (map f x) := by
  have : (map f).comp (linearSubst g).toRingHom = (linearSubst (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [linearSubst]
    · intro a; simp [linearSubst]
  exact congrArg (fun F : MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) R' => F x) this

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end SupportedBelowDegree

section ReducedEchelon

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} (mo : MonomialOrder (Fin m)) {κ : Type u} [Field κ]

structure IsReducedEchelon {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) : Prop where
  piv : ∀ s t, (G s).coeff (π t) = if s = t then 1 else 0
  le : ∀ s, G s ∈ supportedLE mo κ (mo.toSyn (π s))

variable {mo}

noncomputable def echelonReduce {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    (f : MvPolynomial (Fin m) κ) : MvPolynomial (Fin m) κ :=
  f - ∑ s, f.coeff (π s) • G s

theorem coeff_echelonReduce_eq_zero {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}
    (h : IsReducedEchelon mo G π) (f : MvPolynomial (Fin m) κ) (t : Fin r) : (echelonReduce G π f).coeff (π t) = 0 := by
  simp [echelonReduce, coeff_sum, h.piv]

theorem sum_smul_mem_span {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (S : Set (MvPolynomial (Fin m) κ))
    (hG : ∀ s, G s ∈ Submodule.span κ S) (c : Fin r → κ) : ∑ s, c s • G s ∈ Submodule.span κ S :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hG s)

theorem exists_isReducedEchelon_span_insert {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}
    (h : IsReducedEchelon mo G π) (f : MvPolynomial (Fin m) κ) :
    ∃ (r' : ℕ) (G' : Fin r' → MvPolynomial (Fin m) κ) (π' : Fin r' → Fin m →₀ ℕ), IsReducedEchelon mo G' π' ∧
      Submodule.span κ (Set.range G') = Submodule.span κ (insert f (Set.range G)) := by
  classical
  have hf : f = echelonReduce G π f + ∑ s, f.coeff (π s) • G s := by rw [echelonReduce, sub_add_cancel]
  by_cases hz : echelonReduce G π f = 0
  · refine ⟨r, G, π, h, (Submodule.span_insert_eq_span ?_).symm⟩
    rw [hf, hz, zero_add]
    exact sum_smul_mem_span G _ (fun s => Submodule.subset_span (Set.mem_range_self s)) _
  set δ := mo.degree (echelonReduce G π f) with hδ
  set lc := (echelonReduce G π f).coeff δ with hlc
  have hlc0 : lc ≠ 0 := mo.coeff_degree_ne_zero_iff.2 hz
  set Gn := lc⁻¹ • echelonReduce G π f with hGn
  have hGnδ : Gn.coeff δ = 1 := by rw [hGn, MvPolynomial.coeff_smul, smul_eq_mul, ← hlc, inv_mul_cancel₀ hlc0]
  have hGnπ : ∀ t, Gn.coeff (π t) = 0 := fun t => by
    rw [hGn, MvPolynomial.coeff_smul, coeff_echelonReduce_eq_zero h, smul_zero]
  have hGnle : Gn ∈ supportedLE mo κ (mo.toSyn δ) :=
    Submodule.smul_mem _ _ (mem_supportedLE_iff.2 fun α hα => mo.le_degree hα)
  have hδπ : ∀ t, δ ≠ π t := fun t he => by rw [he, hGnπ t] at hGnδ; exact zero_ne_one hGnδ
  refine ⟨r + 1, Fin.cons Gn (fun s => G s - (G s).coeff δ • Gn), Fin.cons δ π, ⟨?_, ?_⟩, ?_⟩
  · intro s t
    refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
    · simp [hGnδ]
    · simp [hGnπ t, (Fin.succ_ne_zero t).symm]
    · simp [hGnδ, Fin.succ_ne_zero s]
    · simp [hGnπ t, h.piv s t, Fin.succ_inj]
  · intro s
    refine Fin.cases ?_ (fun s => ?_) s
    · simpa using hGnle
    · simp only [Fin.cons_succ]
      by_cases hc : (G s).coeff δ = 0
      · rw [hc, zero_smul, sub_zero]; exact h.le s
      · refine sub_mem (h.le s) (Submodule.smul_mem _ _ (supportedLE_mono ?_ hGnle))
        exact mem_supportedLE_iff.1 (h.le s) δ (mem_support_iff.2 hc)
  · have hGs : ∀ s, G s ∈ Submodule.span κ (insert f (Set.range G)) := fun s =>
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩)
    have hGn' : Gn ∈ Submodule.span κ (insert f (Set.range G)) := by
      refine Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span (Set.mem_insert _ _)) ?_)
      exact sum_smul_mem_span G _ hGs _
    apply le_antisymm
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro s; refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hGn'
      · simp only [Fin.cons_succ]; exact sub_mem (hGs s) (Submodule.smul_mem _ _ hGn')
    · have h0 : Gn ∈ Submodule.span κ (Set.range (Fin.cons Gn (fun s => G s - (G s).coeff δ • Gn) :
          Fin (r + 1) → MvPolynomial (Fin m) κ)) := Submodule.subset_span ⟨0, by simp⟩
      have hs : ∀ s, G s ∈ Submodule.span κ (Set.range (Fin.cons Gn (fun s => G s - (G s).coeff δ • Gn) :
          Fin (r + 1) → MvPolynomial (Fin m) κ)) := fun s => by
        have : G s = (G s - (G s).coeff δ • Gn) + (G s).coeff δ • Gn := by rw [sub_add_cancel]
        rw [this]
        refine add_mem (Submodule.subset_span ⟨s.succ, by simp⟩) (Submodule.smul_mem _ _ h0)
      rw [Submodule.span_le, Set.insert_subset_iff]
      refine ⟨?_, Set.range_subset_iff.2 hs⟩
      have e : echelonReduce G π f = lc • Gn := by rw [hGn, smul_smul, mul_inv_cancel₀ hlc0, one_smul]
      show f ∈ _
      rw [hf, e]
      exact add_mem (Submodule.smul_mem _ _ h0) (sum_smul_mem_span G _ hs _)

theorem exists_isReducedEchelon_span_eq_finset (S : Finset (MvPolynomial (Fin m) κ)) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ), IsReducedEchelon mo G π ∧
      Submodule.span κ (Set.range G) = Submodule.span κ (S : Set (MvPolynomial (Fin m) κ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun s => s.elim0, fun s => s.elim0⟩, ?_⟩
    rw [Finset.coe_empty, Set.range_eq_empty]
  | insert f S _ ih =>
    obtain ⟨r, G, π, h, hs⟩ := ih
    obtain ⟨r', G', π', h', hs'⟩ := exists_isReducedEchelon_span_insert h f
    refine ⟨r', G', π', h', ?_⟩
    rw [hs', Finset.coe_insert, Submodule.span_insert, Submodule.span_insert, hs]

theorem exists_isReducedEchelon_span_eq (J : Set (MvPolynomial (Fin m) κ)) (hJ : TotalDegreeBounded J) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ), IsReducedEchelon mo G π ∧
      Submodule.span κ (Set.range G) = Submodule.span κ J := by
  classical
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span κ J ≤ restrictTotalDegree (Fin m) κ N :=
    Submodule.span_le.2 fun G hG => (mem_restrictTotalDegree _ _ _).2 (hN G hG)
  have : FiniteDimensional κ (Submodule.span κ J) := Submodule.finiteDimensional_of_le hle
  obtain ⟨S, hS, hSJ⟩ := Submodule.fg_def.1 ((Submodule.fg_iff_finiteDimensional _).2 this)
  obtain ⟨r, G, π, h, hs⟩ := exists_isReducedEchelon_span_eq_finset (mo := mo) hS.toFinset
  exact ⟨r, G, π, h, by rw [hs, hS.coe_toFinset, hSJ]⟩

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end ReducedEchelon

section EchelonReductionMap

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ] {R : Type u} [CommRing R]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

theorem map_smul_eq_smul_map {R' : Type u} [CommRing R'] (f : R →+* R') (c : R) (x : MvPolynomial (Fin m) R) :
    map f (c • x) = f c • map f x := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

noncomputable def reductionMap (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  LinearMap.id - ∑ s, (lcoeff R (π s)).smulRight (map φ (G s))

theorem reductionMap_apply (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    (x : MvPolynomial (Fin m) R) :
    reductionMap φ G π x = x - ∑ s, x.coeff (π s) • map φ (G s) := by
  simp [reductionMap, LinearMap.sum_apply]

variable {φ : κ →+* R}

theorem coeff_map_pivot (h : IsReducedEchelon mo G π) (s t : Fin r) :
    (map φ (G s)).coeff (π t) = if s = t then 1 else 0 := by
  rw [coeff_map, h.piv]
  split_ifs <;> simp

theorem coeff_pivot_reductionMap (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) (t : Fin r) :
    (reductionMap φ G π x).coeff (π t) = 0 := by
  simp [reductionMap_apply, coeff_sum, coeff_map_pivot h]

theorem reductionMap_reductionMap (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) :
    reductionMap φ G π (reductionMap φ G π x) = reductionMap φ G π x := by
  conv_lhs => rw [reductionMap_apply]
  simp [coeff_pivot_reductionMap h]

theorem reductionMap_eq_zero_iff (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) :
    reductionMap φ G π x = 0 ↔ x ∈ Submodule.span R (Set.range fun s => map φ (G s)) := by
  constructor
  · intro hx
    rw [reductionMap_apply, sub_eq_zero] at hx
    rw [hx]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hx
    have hle : Submodule.span R (Set.range fun s => map φ (G s)) ≤ LinearMap.ker (reductionMap φ G π) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro t
      simp [reductionMap_apply, coeff_map_pivot h]
    exact hle hx

theorem span_map_image_le_of_span_le {A B : Set (MvPolynomial (Fin m) κ)}
    (hAB : Submodule.span κ A ≤ Submodule.span κ B) :
    Submodule.span R (map φ '' A) ≤ Submodule.span R (map φ '' B) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  suffices H : ∀ y ∈ Submodule.span κ B, map φ y ∈ Submodule.span R (map φ '' B) from
    H a (hAB (Submodule.subset_span ha))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul_eq_smul_map]; exact Submodule.smul_mem _ _ hx

theorem spanMap_eq_span_map_of_span_eq {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) :
    spanMap φ J = Submodule.span R (Set.range fun s => map φ (G s)) := by
  have e : (Set.range fun s => map φ (G s)) = map φ '' Set.range G := by
    rw [← Set.range_comp]; rfl
  rw [e, WoundFrames.spanMap]
  exact le_antisymm (span_map_image_le_of_span_le hs.ge) (span_map_image_le_of_span_le hs.le)

theorem reductionMap_mem_supportedLT (h : IsReducedEchelon mo G π) {δ : mo.syn} {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ) :
    reductionMap φ G π x ∈ supportedLT mo R δ := by
  rw [reductionMap_apply]
  refine sub_mem hx (Submodule.sum_mem _ fun s _ => ?_)
  by_cases hc : x.coeff (π s) = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (mem_supportedLT_of_mem_supportedLE_of_lt (mem_supportedLT_iff.1 hx _ (mem_support_iff.2 hc)) (map_mem_supportedLE φ (h.le s)))

theorem apply_sub_reductionMap_eq_zero {M : Type u} [AddCommGroup M] [Module R M] (L : MvPolynomial (Fin m) R →ₗ[R] M)
    {δ : mo.syn} (hL : ∀ s, mo.toSyn (π s) < δ → L (map φ (G s)) = 0)
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ) : L (x - reductionMap φ G π x) = 0 := by
  rw [reductionMap_apply, sub_sub_cancel, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul]
  by_cases hs : mo.toSyn (π s) < δ
  · rw [hL s hs, smul_zero]
  · rw [coeff_eq_zero_of_mem_supportedLT hx (not_lt.1 hs), zero_smul]

theorem map_reductionMap {R' : Type u} [CommRing R'] (f : R →+* R') (x : MvPolynomial (Fin m) R) :
    map f (reductionMap φ G π x) = reductionMap (f.comp φ) G π (map f x) := by
  simp only [reductionMap_apply, map_sub, map_sum, map_smul_eq_smul_map, coeff_map, map_map]

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end EchelonReductionMap

section ReducedSubstitution

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

noncomputable def reducedSubstitution (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (R : Type u) [CommRing R]
    [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r) : MvPolynomial (Fin m) R :=
  reductionMap (algebraMap κ R) G π (linearSubst g (map (algebraMap κ R) (G s)))

theorem reducedSubstitution_map {R R' : Type u} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']
    (f : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (s : Fin r) :
    reducedSubstitution G π R' (g.map f) s = map (f : R →+* R') (reducedSubstitution G π R g s) := by
  have h1 := map_linearSubst (f : R →+* R') g (map (algebraMap κ R) (G s))
  simp only [AlgHom.coe_toRingHom] at h1
  rw [reducedSubstitution, reducedSubstitution, map_reductionMap, h1, map_map, AlgHom.comp_algebraMap]

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero (h : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : MemUnitriangularStabilizer (algebraMap κ R) J g ↔ ∀ s, reducedSubstitution G π R g s = 0 := by
  rw [MemUnitriangularStabilizer, spanMap_eq_span_map_of_span_eq hs]
  constructor
  · rintro ⟨-, hst⟩ s
    rw [reducedSubstitution, reductionMap_eq_zero_iff h]
    exact hst _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hW
    refine ⟨hg, fun x hx => ?_⟩
    have : Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s)) ≤
        (Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s))).comap
          (linearSubst g).toLinearMap := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro s
      exact (reductionMap_eq_zero_iff h _).1 (hW s)
    exact this hx

theorem coeff_reducedSubstitution_mul (hmo : IsVariableOrderMonotone mo) (h : IsReducedEchelon mo G π) {g g' : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hg' : IsLowerUnitriangular g') {s0 : Fin r} {β0 : Fin m →₀ ℕ}
    (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R g' s = 0)
    (hc : reducedSubstitution G π R g s0 ∈ supportedLE mo R (mo.toSyn β0)) :
    (reducedSubstitution G π R (g * g') s0).coeff β0 = (reducedSubstitution G π R g s0).coeff β0 + (reducedSubstitution G π R g' s0).coeff β0 := by
  set φ := algebraMap κ R
  set q := reductionMap φ G π
  set y := map φ (G s0) with hy0
  set w := reducedSubstitution G π R g s0 with hw0
  have hy : y ∈ supportedLE mo R (mo.toSyn (π s0)) := map_mem_supportedLE φ (h.le s0)
  have hqy : q y = 0 := (reductionMap_eq_zero_iff h y).2 (Submodule.subset_span ⟨s0, rfl⟩)
  set D := linearSubst g y - y with hD0
  have hDl : D ∈ supportedLT mo R (mo.toSyn (π s0)) := linearSubst_sub_self_mem_supportedLT hg hmo hy
  have hD : q D = w := by rw [hD0, map_sub, hqy, sub_zero]; rfl
  have e0 : linearSubst g y = y + (D - q D) + w := by rw [← hD, hD0]; abel
  have e1 : reducedSubstitution G π R (g * g') s0 = reducedSubstitution G π R g' s0 + q (linearSubst g' (D - q D)) + q (linearSubst g' w) := by
    show q (linearSubst (g * g') y) = _
    rw [linearSubst_mul, AlgHom.comp_apply, e0, map_add, map_add, map_add, map_add]; rfl
  have h2 : q (linearSubst g' (D - q D)) = 0 :=
    apply_sub_reductionMap_eq_zero (q.comp (linearSubst g').toLinearMap) (fun s hs => hb s hs) hDl
  have h3 : q (linearSubst g' w) = w + q (linearSubst g' w - w) := by
    rw [map_sub, hw0, reducedSubstitution, reductionMap_reductionMap h]; abel
  have h4 : (q (linearSubst g' w - w)).coeff β0 = 0 :=
    coeff_eq_zero_of_mem_supportedLT (reductionMap_mem_supportedLT h (linearSubst_sub_self_mem_supportedLT hg' hmo hc)) le_rfl
  rw [e1, h2, add_zero, h3, MvPolynomial.coeff_add, MvPolynomial.coeff_add, h4, add_zero, add_comm]

theorem coeff_mem_subring_of_hasIntegralMonicTriangularBasis {R : Type u} [Field R] [Algebra κ R] (hmo : IsVariableOrderMonotone mo) (h : IsReducedEchelon mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hs : Submodule.span κ (Set.range G) = Submodule.span κ J)
    (O : Subring R) (hO : ∀ x, algebraMap κ R x ∈ O) {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    {s0 : Fin r} (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R g s = 0)
    (hI : HasIntegralMonicTriangularBasis mo O ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap)) (β : Fin m →₀ ℕ) :
    (reducedSubstitution G π R g s0).coeff β ∈ O := by
  classical
  obtain ⟨r', G', hsp, hO', hmon, hinj⟩ := hI
  set φ := algebraMap κ R
  set q := reductionMap φ G π
  set y := map φ (G s0)
  have hyE : y ∈ spanMap φ J := by rw [spanMap_eq_span_map_of_span_eq hs]; exact Submodule.subset_span ⟨s0, rfl⟩
  have hy : y ∈ supportedLE mo R (mo.toSyn (π s0)) := map_mem_supportedLE φ (h.le s0)
  set f := linearSubst g y with hf0
  have hfV : f ∈ (spanMap φ J).map (linearSubst g).toLinearMap := Submodule.mem_map_of_mem hyE
  have hfl : f ∈ supportedLE mo R (mo.toSyn (π s0)) := linearSubst_mem_supportedLE hg hmo hy
  have hf1 : f.coeff (π s0) = 1 := by
    rw [hf0, coeff_linearSubst_of_mem_supportedLE hg hmo hy, coeff_map_pivot h, if_pos rfl]
  rw [← hsp] at hfV
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hfV
  have hne : (Finset.univ.filter fun t => a t ≠ 0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have : f = 0 := by
      rw [← ha]
      exact Finset.sum_eq_zero fun t _ => by rw [not_not.1 (hc (Finset.mem_univ t)), zero_smul]
    rw [this, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hf1; exact zero_ne_one hf1
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image _ (fun t => mo.toSyn (mo.degree (G' t))) hne
  have hG'le : ∀ t, G' t ∈ supportedLE mo R (mo.toSyn (mo.degree (G' t))) := fun t =>
    mem_supportedLE_iff.2 fun α hα => mo.le_degree hα
  have hG'1 : ∀ t, (G' t).coeff (mo.degree (G' t)) = 1 := fun t => hmon t
  have hfd : f.coeff (mo.degree (G' t0)) = a t0 := by
    rw [← ha, coeff_sum, Finset.sum_eq_single t0]
    · rw [MvPolynomial.coeff_smul, hG'1, smul_eq_mul, mul_one]
    · intro t _ htt
      by_cases hat : a t = 0
      · rw [hat, zero_smul, MvPolynomial.coeff_zero, Finsupp.zero_apply]
      · have hle := hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)
        have hlt : mo.toSyn (mo.degree (G' t)) < mo.toSyn (mo.degree (G' t0)) :=
          lt_of_le_of_ne hle fun he => htt (hinj (mo.toSyn.injective he))
        rw [MvPolynomial.coeff_smul, coeff_eq_zero_of_mem_supportedLT (mem_supportedLT_of_mem_supportedLE_of_lt hlt (hG'le t)) le_rfl, smul_zero]
    · intro hn; exact absurd (Finset.mem_univ t0) hn
  have hfLe : f ∈ supportedLE mo R (mo.toSyn (mo.degree (G' t0))) := by
    rw [← ha]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases hat : a t = 0
    · rw [hat, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _
        (supportedLE_mono (hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)) (hG'le t))
  have hat0 : a t0 ≠ 0 := (Finset.mem_filter.1 ht0).2
  have hd1 : mo.toSyn (mo.degree (G' t0)) ≤ mo.toSyn (π s0) :=
    mem_supportedLE_iff.1 hfl _ (mem_support_iff.2 (by rw [hfd]; exact hat0))
  have hd2 : mo.toSyn (π s0) ≤ mo.toSyn (mo.degree (G' t0)) :=
    mem_supportedLE_iff.1 hfLe (π s0) (mem_support_iff.2 (by rw [hf1]; exact one_ne_zero))
  have hd : mo.degree (G' t0) = π s0 := mo.toSyn.injective (le_antisymm hd1 hd2)
  have hG0le : G' t0 ∈ supportedLE mo R (mo.toSyn (π s0)) := by rw [← hd]; exact hG'le t0
  have hG01 : (G' t0).coeff (π s0) = 1 := by rw [← hd]; exact hG'1 t0
  have hh : G' t0 - f ∈ supportedLT mo R (mo.toSyn (π s0)) := by
    refine sub_mem_supportedLT hG0le hfl fun β hβ => ?_
    rw [mo.toSyn.injective hβ, hG01, hf1]
  have hhV : G' t0 - f ∈ (spanMap φ J).map (linearSubst g).toLinearMap := by
    rw [← hsp]; exact sub_mem (Submodule.subset_span ⟨t0, rfl⟩) hfV
  obtain ⟨v, hvE, hv⟩ := Submodule.mem_map.1 hhV
  have hv' : linearSubst g v = G' t0 - f := hv
  have hvl : v ∈ supportedLT mo R (mo.toSyn (π s0)) := by
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    have hvle : v ∈ supportedLE mo R (mo.toSyn (mo.degree v)) := mem_supportedLE_iff.2 fun α hα => mo.le_degree hα
    have hc := coeff_linearSubst_of_mem_supportedLE hg hmo hvle
    have hlt : mo.toSyn (mo.degree v) < mo.toSyn (π s0) := by
      refine mem_supportedLT_iff.1 hh _ (mem_support_iff.2 ?_)
      rw [← hv', hc]; exact mo.coeff_degree_ne_zero_iff.2 hv0
    exact mem_supportedLT_of_mem_supportedLE_of_lt hlt hvle
  have hqv : q (linearSubst g v) = 0 := by
    have h0 : q v = 0 := (reductionMap_eq_zero_iff h v).2 (by rw [← spanMap_eq_span_map_of_span_eq hs]; exact hvE)
    have := apply_sub_reductionMap_eq_zero (q.comp (linearSubst g).toLinearMap) (fun s hs' => hb s hs') hvl
    rwa [h0, sub_zero] at this
  have hW : reducedSubstitution G π R g s0 = q (G' t0) := by
    rw [hv', map_sub, sub_eq_zero] at hqv
    exact hqv.symm
  rw [hW, reductionMap_apply, MvPolynomial.coeff_sub, coeff_sum]
  refine O.sub_mem (hO' t0 β) (O.sum_mem fun s _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_map]
  exact O.mul_mem (hO' t0 _) (hO _)

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end ReducedSubstitution

section CandidateCharacter

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem unipotentCoordinateTower_aeval_entries (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R)
    (c : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (T.S.map (aeval x))) c = aeval x (aeval (entries T.S) c) := by
  rw [comp_aeval_apply]; rfl

theorem unipotentCoordinateTower_matrix_map_zero (T : UnipotentCoordinateTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    T.S.map (aeval (0 : Fin n → R)) = 1 := by
  have e : (aeval (0 : Fin n → R)) = (Algebra.ofId κ R).comp (aeval (0 : Fin n → κ)) := by
    rw [comp_aeval]; congr 1; funext i; simp
  ext a l
  have := congrArg (fun M => M a l) T.zero
  simp only [Matrix.map_apply] at this ⊢
  rw [e, AlgHom.comp_apply, this]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

theorem unipotentCoordinateTower_isLowerUnitriangular (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) :
    IsLowerUnitriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [T.ut.1 a], fun a l h => by simp [T.ut.2 a l h]⟩

noncomputable def genericMatrix (κ : Type u) [Field κ] (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a l => X (a, l)

theorem genericMatrix_map_aeval_entries {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix κ m).map (aeval (entries g)) = g := by
  ext a l; simp [genericMatrix, entries]

noncomputable def candidateCharacter {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (s : Fin r)
    (β : Fin m →₀ ℕ) : MvPolynomial (Fin m × Fin m) κ :=
  (reducedSubstitution G π (MvPolynomial (Fin m × Fin m) κ) (genericMatrix κ m) s).coeff β

theorem aeval_entries_candidateCharacter {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r)
    (β : Fin m →₀ ℕ) : aeval (entries g) (candidateCharacter G π s β) = (reducedSubstitution G π R g s).coeff β := by
  have := reducedSubstitution_map (G := G) (π := π) (aeval (entries g)) (genericMatrix κ m) s
  rw [genericMatrix_map_aeval_entries] at this
  rw [this, coeff_map]; rfl

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end CandidateCharacter

section WoundReducedSubstitution

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem C_comp_algebraMap_separableClosure : (Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) : κ →+* Polynomial (SeparableClosure κ)) =
    algebraMap κ (Polynomial (SeparableClosure κ)) := by
  rfl

theorem unipotentCoordinateTower_map_coeff_zero_eq_one (T : UnipotentCoordinateTower κ m n) (x0 : Fin n → Polynomial (SeparableClosure κ))
    (hx : ∀ i, (x0 i).coeff 0 = 0) : (T.S.map (aeval x0)).map (fun f => f.coeff 0) = 1 := by
  let ev0 : Polynomial (SeparableClosure κ) →ₐ[κ] SeparableClosure κ :=
    (Polynomial.aeval (0 : SeparableClosure κ)).restrictScalars κ
  have hev : ∀ f, ev0 f = f.coeff 0 := fun f => by
    simp only [ev0, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.coeff_zero_eq_eval_zero]
  have e1 : (T.S.map (aeval x0)).map (fun f => f.coeff 0) =
      T.S.map (aeval (fun i => ev0 (x0 i))) := by
    ext a l
    simp only [Matrix.map_apply]
    rw [← hev, comp_aeval_apply]
  have e2 : (fun i => ev0 (x0 i)) = 0 := by
    funext i
    rw [hev, hx]
    rfl
  rw [e1, e2, unipotentCoordinateTower_matrix_map_zero]

theorem exists_reducedSubstitution_ne_zero_of_isWound {mo : MonomialOrder (Fin m)} {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ}
    {π : Fin r → Fin m →₀ ℕ} (h : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) (T : UnipotentCoordinateTower κ m n) (hn : 0 < n)
    (hWd : IsWound J) : ∃ s, reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  let i0 : Fin n := ⟨0, hn⟩
  let x0 : Fin n → Polynomial (SeparableClosure κ) := fun i => if i = i0 then Polynomial.X else 0
  have hstab : MemUnitriangularStabilizer (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J
      (T.S.map (aeval x0)) := by
    rw [C_comp_algebraMap_separableClosure]
    refine (memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero h hs (unipotentCoordinateTower_isLowerUnitriangular T x0)).2 fun s => ?_
    rw [reducedSubstitution_map, hall s, map_zero]
  have h1 := unipotentCoordinateTower_map_coeff_zero_eq_one T x0 fun i => by
    simp only [x0]
    split_ifs <;> simp
  have hγ := hWd _ hstab h1
  have hX : aeval (entries (T.S.map (aeval x0))) (T.ξ i0) = Polynomial.X := by
    rw [unipotentCoordinateTower_aeval_entries, T.retr, aeval_X]
    simp [x0]
  rw [hγ, ← unipotentCoordinateTower_matrix_map_zero T (Polynomial (SeparableClosure κ)), unipotentCoordinateTower_aeval_entries, T.retr, aeval_X] at hX
  exact Polynomial.X_ne_zero hX.symm

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end WoundReducedSubstitution

section IntegralCharacterExistence

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem existsIntegralCharacterVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u} := by
  intro κ _ m n T J mo hmo hn hJ hWd
  classical
  obtain ⟨r, G, π, h, hs⟩ := exists_isReducedEchelon_span_eq (mo := mo) J hJ
  obtain ⟨s1, hs1⟩ := exists_reducedSubstitution_ne_zero_of_isWound h hs T hn hWd
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s => reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s ≠ 0)
    (fun s => mo.toSyn (π s)) ⟨s1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1⟩⟩
  have hWS0 : reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s0 ≠ 0 := (Finset.mem_filter.1 hs0).2
  have hlow' : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (s : Fin r),
      mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R (T.S.map (aeval x)) s = 0 := by
    intro R _ _ x s hs'
    have h0 : reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s = 0 := by
      by_contra hc
      exact absurd (hmin s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hs')
    rw [reducedSubstitution_map, h0, map_zero]
  refine ⟨candidateCharacter G π s0 (mo.degree (reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s0)), ?_, ?_, ?_, ?_⟩
  · intro R _ _ g hg g' hg'
    obtain ⟨x, rfl⟩ := hg
    obtain ⟨x', rfl⟩ := hg'
    rw [aeval_entries_candidateCharacter, aeval_entries_candidateCharacter, aeval_entries_candidateCharacter]
    refine coeff_reducedSubstitution_mul hmo h (unipotentCoordinateTower_isLowerUnitriangular T x) (unipotentCoordinateTower_isLowerUnitriangular T x') (hlow' R x') ?_
    rw [reducedSubstitution_map]
    exact map_mem_supportedLE _ (mem_supportedLE_iff.2 fun α hα => mo.le_degree hα)
  · rw [aeval_entries_candidateCharacter]
    exact mo.coeff_degree_ne_zero_iff.2 hWS0
  · intro R _ _ g hg hst
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_entries_candidateCharacter, (memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero h hs (unipotentCoordinateTower_isLowerUnitriangular T x)).1 hst s0, MvPolynomial.coeff_zero, Finsupp.zero_apply]
  · intro R _ _ O hO g hg hI
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_entries_candidateCharacter]
    exact coeff_mem_subring_of_hasIntegralMonicTriangularBasis hmo h hs O hO (unipotentCoordinateTower_isLowerUnitriangular T x) (hlow' R x) hI _

end Desingularization.LogResolution.AdditivePolynomials

end IntegralCharacterExistence
