module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PMonomialResidueBasis
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.LogResolution.LogChartAlgebra.UnitJacobianParameters
public import Desingularization.CommutativeAlgebra.MonomialRowMatrix
public import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
public import Desingularization.LogResolution.LogChartAlgebra.TaylorReparametrizationJacobian
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis

@[expose] public section

section PMonomialApproximation

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix
  Desingularization.LogResolution.Patching.ResolutionConditions

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_mem_nonUnits_iff {R : Subalgebra k K} [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isUnitIn_coe_iff_isUnit]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem spanIn_subset_nonUnits {R : Subalgebra k K} [IsLocalRing R] {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.nonUnits R) :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.nonUnits R := by
  let M : Submodule R K := Submodule.map (Algebra.linearMap R K) (maximalIdeal R)
  have hM : ∀ x : K, x ∈ M ↔ x ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (coe_mem_nonUnits_iff y).2 hy
    · intro hx
      exact ⟨⟨x, hx.1⟩, (coe_mem_nonUnits_iff ⟨x, hx.1⟩).1 hx, rfl⟩
  have hle : Submodule.span R T ≤ M := Submodule.span_le.2 fun x hx => (hM x).2 (hT hx)
  intro x hx
  exact (hM x).1 (hle hx)

theorem coe_mem_spanIn_of_mem_span {R : Subalgebra k K} (G : Set R) {x : R} (hx : x ∈ Ideal.span G) :
    (x : K) ∈ Desingularization.LogRegularModels.spanIn R (Subtype.val '' G) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : ((a • x : R) : K) = a • (x : K) := rfl
    rw [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ hx

theorem mul_mem_nonUnits_of_isUnitIn {R : Subalgebra k K} {u x : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) : u * x ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.mul_mem hu.1 hx.1, fun h => hx.2 ?_⟩
  have : x = u⁻¹ * (u * x) := by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [this]; exact isUnitIn_mul (isUnitIn_inv hu) h

theorem exists_sum_pMonomial_sub_mem {p : ℕ} [hp : Fact p.Prime] [CharP k p] {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime)
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    (hLG : IsGeneratedByPthPowersAndMonomials A e Q y W) {sg : ℕ} (g : Fin sg → Fin r → ℤ)
    (hgU : ∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e (g l)))
    (hspan : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → ∃ m : Fin sg → ℤ, a = ∑ l, m l • g l)
    (hmonoR : ∀ a ∈ Q, laurentMonomial e a ∈ Desingularization.LogRegularModels.localizationAt A P)
    (z : Fin sg ⊕ Fin c ⊕ Fin d → Desingularization.LogRegularModels.localizationAt A P)
    (hz : ∀ j, (z j : K) = Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) j)
    (I : Ideal (Desingularization.LogRegularModels.localizationAt A P)) (hItop : I ≠ ⊤)
    (hIgen : ∀ a (ha : a ∈ Q), ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → (⟨laurentMonomial e a, hmonoR a ha⟩ : Desingularization.LogRegularModels.localizationAt A P) ∈ I) :
    ∀ f : Desingularization.LogRegularModels.localizationAt A P, ∃ a : ((Fin sg ⊕ Fin c ⊕ Fin d) → Fin p) → Desingularization.LogRegularModels.localizationAt A P,
      f - ∑ J, pMonomial p z J * a J ^ p ∈ I := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (Desingularization.LogRegularModels.localizationAt A P) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.LogRegularModels.localizationAt A P)).injective p
  have : CharP (Desingularization.LogRegularModels.localizationAt A P ⧸ I) p := charP_quotient I hItop
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P
  let mk := Ideal.Quotient.mk I
  let Scl : Subring (Desingularization.LogRegularModels.localizationAt A P ⧸ I) :=
    Subring.closure (Set.range (fun x => x ^ p) ∪ Set.range (fun j => mk (z j)))
  let T' : Subring (Desingularization.LogRegularModels.localizationAt A P) := Scl.comap mk
  let T'' : Subring K := T'.map (Desingularization.LogRegularModels.localizationAt A P).val.toRingHom
  have memT'' : ∀ x : Desingularization.LogRegularModels.localizationAt A P, x ∈ T' → (x : K) ∈ T'' := fun x hx => ⟨x, hx, rfl⟩
  have memT' : ∀ x : Desingularization.LogRegularModels.localizationAt A P, (x : K) ∈ T'' → x ∈ T' := by
    rintro x ⟨x', hx', he⟩
    have : x' = x := Subtype.ext he
    rwa [← this]
  have hpow : ∀ x : Desingularization.LogRegularModels.localizationAt A P, x ^ p ∈ T' := fun x =>
    Subring.subset_closure (Or.inl ⟨mk x, by simp [mk]⟩)
  have hzT : ∀ j, z j ∈ T' := fun j => Subring.subset_closure (Or.inr ⟨j, rfl⟩)
  have hIT : ∀ x ∈ I, x ∈ T' := fun x hx => by
    show mk x ∈ Scl
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact Scl.zero_mem
  have hpowK : ∀ x : K, x ∈ Desingularization.LogRegularModels.localizationAt A P → x ^ p ∈ T'' := fun x hx => by
    have := memT'' _ (hpow ⟨x, hx⟩)
    simpa using this
  have hinv : ∀ x : K, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) x → x ∈ T'' → x⁻¹ ∈ T'' := by
    intro x hu hx
    have e1 : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      have hpx : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [inv_pow, hpx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu.2.1), one_mul]
    rw [e1]
    exact T''.mul_mem (T''.pow_mem hx _) (hpowK _ hu.2.2)
  have hzpow : ∀ x : K, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) x → x ∈ T'' → ∀ m : ℤ, x ^ m ∈ T'' := by
    intro x hu hx m
    cases m with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact T''.pow_mem hx _
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact T''.pow_mem (hinv x hu hx) _
  have hgT : ∀ l, laurentMonomial e (g l) ∈ T'' := fun l => by
    have := memT'' _ (hzT (Sum.inl l))
    rwa [hz] at this
  have hgens : ∀ x ∈ ({x | ∃ a ∈ A, x = a ^ ringExpChar K} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
      Set.range y ∪ Set.range W), x ∈ T'' := by
    rw [ringExpChar.eq K p]
    rintro x (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hpowK a (hAR ha)
    · by_cases hu : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a)
      · obtain ⟨m, rfl⟩ := hspan a ha hu
        rw [← laurentMonomial_prod_zpow]
        unfold laurentMonomial
        rw [Units.coe_prod]
        refine T''.prod_mem fun l _ => ?_
        rw [Units.val_zpow_eq_zpow_val]
        exact hzpow _ (hgU l) (hgT l) _
      · exact memT'' _ (hIT _ (hIgen a ha hu))
    · have := memT'' _ (hzT (Sum.inr (Sum.inl i)))
      rwa [hz] at this
    · have := memT'' _ (hzT (Sum.inr (Sum.inr i)))
      rwa [hz] at this
  have hAT : ∀ x ∈ A, x ∈ T'' := fun x hx =>
    (Subring.closure_le.2 hgens) (hLG hx)
  intro f
  have hfT : f ∈ T' := by
    apply memT'
    obtain ⟨a, b, hb, he⟩ := (Desingularization.LogResolution.Patching.ResolutionConditions.mem_localizationAt hP).1 f.2
    have hbU := Desingularization.LogResolution.Patching.ResolutionConditions.isUnitIn_localizationAt (p := P) hb
    have e2 : (f : K) = a * (b : K) ^ (p - 1) * ((b : K)⁻¹) ^ p := by
      rw [he, div_eq_mul_inv, mul_assoc]
      congr 1
      have hpx : (b : K) ^ p = (b : K) ^ (p - 1) * b := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [inv_pow, hpx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbU.2.1), one_mul]
    rw [e2]
    exact T''.mul_mem (T''.mul_mem (hAT _ a.2) (T''.pow_mem (hAT _ b.2) _)) (hpowK _ hbU.2.2)
  obtain ⟨cb, hcb⟩ := subring_closure_subset_pMonomialSumSet (fun j => mk (z j)) hfT
  let a : ((Fin sg ⊕ Fin c ⊕ Fin d) → Fin p) → Desingularization.LogRegularModels.localizationAt A P :=
    fun J => (Ideal.Quotient.mk_surjective (cb J)).choose
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum_pMonomial_mul_pow, sub_eq_zero]
  change mk f = _
  rw [hcb]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [(Ideal.Quotient.mk_surjective (cb J)).choose_spec]

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

end PMonomialApproximation

section TaylorReparametrizationDeterminant

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open MvPowerSeries Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_eq_zero_of_det_ne_zero {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    (hker : ∀ D : Derivation k K K, (∀ i, D (e i : K) = 0) → (∀ i, D (y i) = 0) → (∀ i, D (W i) = 0) → D = 0)
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) {r' c' d' : ℕ} (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K)
    (h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'))
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (taylorReparametrization τ e' y' W' i)) ≠ 0)
    (D : Derivation k K K) (he' : ∀ j, D (e' j) = 0) (hy' : ∀ j, D (y' j) = 0) (hW' : ∀ j, D (W' j) = 0) :
    D = 0 := by
  classical
  set δ := linearCoeffDerivation τ hτ.1 with hδ
  let cv : (Fin r ⊕ Fin c ⊕ Fin d) → K :=
    Sum.elim (fun i => D (e i) / e i) (Sum.elim (fun i => D (y i)) (fun i => D (W i)))
  let D₂ : Derivation k K K := ∑ m, cv m • δ m
  have hsum : ∀ (s : Finset (Fin r ⊕ Fin c ⊕ Fin d)) (f : _ → Derivation k K K) (x : K),
      (∑ m ∈ s, f m) x = ∑ m ∈ s, f m x := by
    intro s f x
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]
  have hD₂ : ∀ x, D₂ x = ∑ m, cv m * δ m x := fun x => by
    rw [hsum]; rfl
  have hE : D - D₂ = 0 := by
    refine hker _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inl i)]
      · rw [linearCoeffDerivation_apply_inl hτ, if_pos rfl]; simp [cv, div_mul_cancel₀ _ (e i).ne_zero]
      · intro m _ hm; rw [linearCoeffDerivation_apply_inl hτ, if_neg hm, mul_zero]
      · simp
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inr (Sum.inl i))]
      · rw [linearCoeffDerivation_apply_inr_inl hτ, if_pos rfl]; simp [cv]
      · intro m _ hm; rw [linearCoeffDerivation_apply_inr_inl hτ, if_neg hm, mul_zero]
      · simp
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inr (Sum.inr i))]
      · rw [linearCoeffDerivation_apply_inr_inr hτ, if_pos rfl]; simp [cv]
      · intro m _ hm; rw [linearCoeffDerivation_apply_inr_inr hτ, if_neg hm, mul_zero]
      · simp
  have hDD : ∀ x, D x = ∑ m, cv m * δ m x := fun x => by
    rw [← hD₂]; exact sub_eq_zero.1 (congrArg (fun E : Derivation k K K => E x) hE)
  have hrow : ∀ i, ∑ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' i) * cv m = 0 := by
    rintro (j | j | j)
    · have := hDD (e' j); rw [he' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inl j)) = δ m (e' j) * (e' j : K)⁻¹ := by
        intro m
        simp [taylorReparametrization, coeff_mul_C, coeff_one, δ, linearCoeffDerivation]
      simp only [h2]
      rw [show (∑ m, δ m (e' j) * (e' j : K)⁻¹ * cv m) = (e' j : K)⁻¹ * ∑ m, cv m * δ m (e' j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), ← this, mul_zero]
    · have := hDD (y' j); rw [hy' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inr (Sum.inl j))) = δ m (y' j) := by
        intro m
        simp [taylorReparametrization, coeff_C, δ, linearCoeffDerivation]
      simp only [h2]
      rw [this]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    · have := hDD (W' j); rw [hW' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inr (Sum.inr j))) = δ m (W' j) := by
        intro m
        simp [taylorReparametrization, coeff_C, δ, linearCoeffDerivation]
      simp only [h2]
      rw [this]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hmul : Matrix.mulVec (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (taylorReparametrization τ e' y' W' i)) (cv ∘ h.symm) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← hrow i]
    exact Fintype.sum_equiv h.symm _ _ (fun _ => rfl)
  have hc := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hcv : ∀ m, cv m = 0 := fun m => by
    have := congrFun hc (h m); simpa using this
  refine hker D (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · have := hcv (Sum.inl i); simp only [cv, Sum.elim_inl, div_eq_zero_iff] at this
    exact this.resolve_right (e i).ne_zero
  · simpa [cv] using hcv (Sum.inr (Sum.inl i))
  · simpa [cv] using hcv (Sum.inr (Sum.inr i))

theorem coeffsIn_localizationAt_of_coeffsIn (A : Subalgebra k K) (P : Ideal A) [P.IsPrime] {σ : Type}
    (τ : K →+* MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hA : ∀ f ∈ A, CoeffsIn (A : Set K) (τ f)) : ∀ f ∈ Desingularization.LogRegularModels.localizationAt A P, CoeffsIn (Desingularization.LogRegularModels.localizationAt A P : Set K) (τ f) := by
  have hle : A ≤ Desingularization.LogRegularModels.localizationAt A P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  intro f hf
  unfold Desingularization.LogRegularModels.localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact coeffsIn_mono hle (hA x hx)
    · have hb0 : (b : K) ≠ 0 := by
        intro h0; apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact P.zero_mem
      refine coeffsIn_of_mul_eq_one (Desingularization.LogRegularModels.localizationAt A P) (F := τ b) (coeffsIn_mono hle (hA b b.2)) ?_ ?_
      · rw [h0]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      · rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  | algebraMap c => exact coeffsIn_mono hle (hA _ (A.algebraMap_mem c))
  | add x y _ _ hx hy => rw [map_add]; intro d; rw [map_add]; exact Subalgebra.add_mem _ (hx d) (hy d)
  | mul x y _ _ hx hy => rw [map_mul]; exact coeffsIn_mul _ hx hy

theorem isUnitIn_det_taylorReparametrization {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) (R : Subalgebra k K) {r' s c' d' : ℕ} (b : Fin r' → Fin r → ℤ)
    (g : Fin s → Fin r → ℤ) (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) (eb : Fin r ≃ Fin r' ⊕ Fin s)
    (hP : (Matrix.of fun ρ i => Sum.elim b g ρ i) * Pinv = 1) (hv : ∀ l, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e (g l)))
    (y' : Fin c' → K) (W' : Fin d' → K) (Jz : Matrix (Fin c' ⊕ Fin d') (Fin s ⊕ Fin c ⊕ Fin d) K)
    (hJy : ∀ D : Derivation k K K, ∀ j, D (y' j) =
      ∑ t, Jz (Sum.inl j) t * D (Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) t))
    (hJW : ∀ D : Derivation k K K, ∀ j, D (W' j) =
      ∑ t, Jz (Sum.inr j) t * D (Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) t))
    (hz : (Fin s ⊕ Fin c ⊕ Fin d) ≃ (Fin c' ⊕ Fin d'))
    (hJ : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Jz.submatrix id hz.symm))) :
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single
      ((((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm).symm).symm l) 1)
      (taylorReparametrization τ (fun j => ∏ i, e i ^ b j i) y' W' i))) := by
  classical
  set z : (Fin s ⊕ Fin c ⊕ Fin d) → K := Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) with hzdef
  set δ := linearCoeffDerivation τ hτ.1
  let X : Matrix (Fin r' ⊕ (Fin c' ⊕ Fin d')) (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) K := Matrix.fromBlocks 1 0 0 Jz
  let Y : Matrix (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) (Fin r ⊕ Fin c ⊕ Fin d) K := Matrix.of fun ρ m =>
    match ρ with
    | Sum.inl j => δ m (laurentMonomial e (b j)) / laurentMonomial e (b j)
    | Sum.inr t => δ m (z t)
  refine isUnitIn_det_of_mul_eq (R := R) (Matrix.of fun i m => coeff (Finsupp.single m 1)
    (taylorReparametrization τ (fun j => ∏ i, e i ^ b j i) y' W' i)) X Y ?_
    (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm)
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))) ?_ ?_
  · ext i m
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with j | j | j
    · simp only [X, Y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const_zero, add_zero, Matrix.of_apply]
      rw [linearCoeff_taylorReparametrization_inl τ hτ.1]; rfl
    · simp only [X, Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.of_apply]
      rw [linearCoeff_taylorReparametrization_inr_inl τ hτ.1, hJy]
    · simp only [X, Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.of_apply]
      rw [linearCoeff_taylorReparametrization_inr_inr τ hτ.1, hJW]
  · have hXs : X.submatrix id (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm) =
        Matrix.fromBlocks 1 0 0 (Jz.submatrix id hz.symm) := by
      ext (i | i) (l | l) <;> simp [X, Matrix.fromBlocks, Matrix.submatrix]
    rw [hXs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact hJ
  · let P : Matrix (Fin r' ⊕ Fin s) (Fin r) ℤ := Matrix.of fun ρ i => Sum.elim b g ρ i
    let dv : (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) → K := fun ρ =>
      match ρ with
      | Sum.inr (Sum.inl l) => laurentMonomial e (g l)
      | _ => 1
    have hY : ∀ ρ m, Y ρ m = dv ρ * ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix (T := Fin c ⊕ Fin d) P ρ m : ℤ) : K) := by
      intro ρ m
      rcases ρ with j | l | t
      · show δ m (laurentMonomial e (b j)) / laurentMonomial e (b j) = 1 * _
        rw [linearCoeffDerivation_laurentMonomial hτ, mul_div_cancel_left₀ _ (laurentMonomial_ne_zero _ _), one_mul]
        rcases m with i | t <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, P]
      · show δ m (laurentMonomial e (g l)) = laurentMonomial e (g l) * _
        rw [linearCoeffDerivation_laurentMonomial hτ]
        rcases m with i | t <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, P]
      · show δ m (Sum.elim y W t) = 1 * _
        rw [one_mul]
        rcases t with i | i
        · rw [Sum.elim_inl, linearCoeffDerivation_apply_inr_inl hτ]
          rcases m with i' | t' <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, eq_comm]
        · rw [Sum.elim_inr, linearCoeffDerivation_apply_inr_inr hτ]
          rcases m with i' | t' <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, eq_comm]
    set ε := (Equiv.sumAssoc (Fin r') (Fin s) (Fin c ⊕ Fin d)).symm.trans
      (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))
    have hYs : Y.submatrix id ε = Matrix.diagonal dv *
        (Int.castRingHom K).mapMatrix ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix (T := Fin c ⊕ Fin d) P).submatrix id ε) := by
      ext ρ κ
      simp [Matrix.diagonal_mul, hY]
    rw [hYs, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    refine isUnitIn_mul ?_ ?_
    · refine Finset.prod_induction _ (fun x => Desingularization.LogRegularModels.IsUnitIn R x) (fun x y hx hy => isUnitIn_mul hx hy) (isUnitIn_one R) ?_
      rintro (j | l | t) _
      · exact isUnitIn_one R
      · exact hv l
      · exact isUnitIn_one R
    · rcases Int.isUnit_iff.1 (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.isUnit_det_monomialRowMatrix_submatrix P Pinv hP ε) with h1 | h1 <;> rw [h1]
      · simpa using isUnitIn_one R
      · simpa using isUnitIn_inv (R := R) (x := -1) ⟨R.neg_mem R.one_mem, by simp, by simpa using R.neg_mem R.one_mem⟩

theorem exists_derivation_prod_pow_eq_sum {k₀ : Type u} [Field k₀] [Algebra k₀ K] (R : Subalgebra k K) {ι : Type} [Fintype ι]
    [DecidableEq ι] (F : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ R) (n : ι → ℕ) :
    ∃ cf : ι → K, (∀ i, cf i ∈ R) ∧
      ∀ D : Derivation k₀ K K, D (∏ i ∈ F, x i ^ n i) = ∑ i, cf i * D (x i) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ => R.zero_mem, fun D => by simp⟩
  | insert a F ha ih =>
    obtain ⟨cf, hcf, hD⟩ := ih
    refine ⟨fun i => x a ^ n a * cf i + (if i = a then (∏ i ∈ F, x i ^ n i) * (n a : K) * x a ^ (n a - 1) else 0),
      fun i => ?_, fun D => ?_⟩
    · refine R.add_mem (R.mul_mem (R.pow_mem (hx a) _) (hcf i)) ?_
      split_ifs
      · exact R.mul_mem (R.mul_mem (R.prod_mem fun j _ => R.pow_mem (hx j) _) (R.natCast_mem _))
          (R.pow_mem (hx a) _)
      · exact R.zero_mem
    · rw [Finset.prod_insert ha, Derivation.leibniz, hD, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
        nsmul_eq_mul, smul_eq_mul]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring

theorem isUnitIn_of_restrictScalars (R : Subalgebra k K) {x : K} (h : Desingularization.LogRegularModels.IsUnitIn (R.restrictScalars (Desingularization.LogResolution.primeSubfield k)) x) : Desingularization.LogRegularModels.IsUnitIn R x :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem isUnitIn_restrictScalars (R : Subalgebra k K) {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn (R.restrictScalars (Desingularization.LogResolution.primeSubfield k)) x :=
  ⟨h.1, h.2.1, h.2.2⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

end TaylorReparametrizationDeterminant

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix
  Desingularization.LogResolution.Patching.ResolutionConditions MvPowerSeries

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_logCoordinatesFFinite_reparametrization {p : ℕ} [hp : Fact p.Prime] [CharP k p] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
    (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
    (hA : A.FG) (hfg : Q.FG) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A)
    (hLG : IsGeneratedByPthPowersAndMonomials A e Q y W) (hdim : HasPDegree (ringExpChar K) K (r + c + d)) (ha₀ : a₀ ∈ Q)
    (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (hrad : ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀})
    (R : Subalgebra k K) (hR : R ∈ Desingularization.LogRegularModels.spec A) :
    ∃ (C : LogCoordinatesFFinite R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧ C.Q = Q.map φ ∧
      (∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a)) ∧ (∀ a, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a / laurentMonomial C.e (φ a))) ∧
      ((∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, (∀ i, D (e i : K) = 0) → (∀ i, D (y i) = 0) →
          (∀ i, D (W i) = 0) → D = 0) →
        (∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsLogTaylorMap (k := k) e y W 1 τ →
          ∀ f ∈ A, CoeffsIn (A : Set K) (τ f)) →
        ∀ τ τ', IsLogTaylorMap (k := k) e y W 1 τ → IsLogTaylorMap (k := k) C.e C.y C.W 1 τ' →
          ∃ cc : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
            Desingularization.LogResolution.BirationalAlgebra.LogCharts.IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)) := by
  classical
  obtain ⟨P, hP, rfl⟩ := hR
  have : IsLocalRing (Desingularization.LogRegularModels.localizationAt A P) := Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isLocalSubring_iff_isLocalRing.1 (Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isLocalSubring_localizationAt hP)
  have : IsNoetherianRing (Desingularization.LogRegularModels.localizationAt A P) := by
    have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
    have hNA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    let _ : Algebra A (Desingularization.LogRegularModels.localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P)).toRingHom.toAlgebra
    have hL : IsLocalization P.primeCompl (Desingularization.LogRegularModels.localizationAt A P) := Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isLocalizationAtPrime_localizationAt hP (Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P)
    exact IsLocalization.isNoetherianRing P.primeCompl _ hNA
  have : CharP (Desingularization.LogRegularModels.localizationAt A P) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.LogRegularModels.localizationAt A P)).injective p
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P
  have hmonoR : ∀ a ∈ Q, laurentMonomial e a ∈ Desingularization.LogRegularModels.localizationAt A P := fun a ha =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
  let F : Set (Fin r → ℤ) := {a | a ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a)}
  obtain ⟨r', φ, b, hsurj, hb, hker, hdiff, hsat', hgen', hfg'⟩ := exists_free_quotient_of_face Q hfg hsat hgen F
    (fun a ha => ha.1) ⟨Q.zero_mem, by rw [laurentMonomial_zero]; exact isUnitIn_one _⟩
    (fun a ha b hb => ⟨Q.add_mem ha.1 hb.1, by rw [laurentMonomial_add]; exact isUnitIn_mul ha.2 hb.2⟩)
    (fun a ha b hb hab => ⟨ha, isUnitIn_left_of_mul (hmonoR a ha) (hmonoR b hb) (by rw [← laurentMonomial_add]; exact hab.2)⟩)
  have hker' : ∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) := fun a ha =>
    (hker a ha).trans ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  have hunit : ∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a / laurentMonomial e (∑ j, φ a j • b j)) := by
    intro a
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := hdiff a
    rw [← laurentMonomial_sub, he, laurentMonomial_sub]
    exact isUnitIn_div h₁.2 h₂.2
  let e' : Fin r' → Kˣ := fun j => ∏ i, e i ^ b j i
  have hunit' : ∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a / laurentMonomial e' (φ a)) := fun a => by
    rw [laurentMonomial_prod_zpow]; exact hunit a
  obtain ⟨sg, g, Pinv, eb, hg0, hgspan, hPinv⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.exists_ker_generators_with_rightInverse φ b hb
  have hgU : ∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e (g l)) := by
    intro l
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := hdiff (g l)
    rw [hg0 l] at he
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at he
    rw [he, laurentMonomial_sub]; exact isUnitIn_div h₁.2 h₂.2
  have hspan : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → ∃ m : Fin sg → ℤ, a = ∑ l, m l • g l :=
    fun a ha hu => hgspan a ((hker' a ha).2 hu)
  have hyR : ∀ i, y i ∈ Desingularization.LogRegularModels.localizationAt A P := fun i => hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  have hWR : ∀ i, W i ∈ Desingularization.LogRegularModels.localizationAt A P := fun i => hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  let zK : Fin sg ⊕ Fin c ⊕ Fin d → K := Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W)
  have hzK : ∀ j, zK j ∈ Desingularization.LogRegularModels.localizationAt A P := by
    rintro (l | i | i)
    · exact (hgU l).1
    · exact hyR i
    · exact hWR i
  let z : Fin sg ⊕ Fin c ⊕ Fin d → Desingularization.LogRegularModels.localizationAt A P := fun j => ⟨zK j, hzK j⟩
  let Igen : Set (Desingularization.LogRegularModels.localizationAt A P) := {x | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) ∧ (x : K) = laurentMonomial e a}
  let I : Ideal (Desingularization.LogRegularModels.localizationAt A P) := Ideal.span Igen
  have hIm : I ≤ maximalIdeal (Desingularization.LogRegularModels.localizationAt A P) := by
    refine Ideal.span_le.2 ?_
    rintro x ⟨a, ha, hnu, hx⟩
    exact (coe_mem_nonUnits_iff x).1 ⟨x.2, by rw [hx]; exact hnu⟩
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal (Desingularization.LogRegularModels.localizationAt A P)).ne_top (top_le_iff.1 (h ▸ hIm))
  have hgenI := exists_sum_pMonomial_sub_mem hP hLG g hgU hspan hmonoR z (fun j => rfl) I hItop
    (fun a ha hnu => Ideal.subset_span ⟨a, ha, hnu, rfl⟩)
  obtain ⟨S, bb, resgen, resind, hbm, hmax⟩ := exists_subset_pMonomial_basis_mod_maximalIdeal I hIm z hgenI
  let ιc := {j : Fin sg ⊕ Fin c ⊕ Fin d // j ∉ S}
  let c' := Fintype.card ιc
  let d' := Fintype.card S
  let eqc : ιc ≃ Fin c' := Fintype.equivFin ιc
  let eqd : S ≃ Fin d' := Fintype.equivFin S
  let zS : S → Desingularization.LogRegularModels.localizationAt A P := fun i => z i
  let yR : (Fin sg ⊕ Fin c ⊕ Fin d) → Desingularization.LogRegularModels.localizationAt A P := fun j => z j - ∑ J, pMonomial p zS J * bb j J ^ p
  let y' : Fin c' → K := fun k => (yR (eqc.symm k) : K)
  let W' : Fin d' → K := fun k => (z (eqd.symm k) : K)
  have hcard : r' + c' + d' = r + c + d := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (fun j : Fin sg ⊕ Fin c ⊕ Fin d => j ∈ S))
    have h2 := Fintype.card_congr eb
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
    have h3 : Fintype.card {j // j ∈ S} = d' := Fintype.card_congr (Equiv.refl _)
    have h4 : Fintype.card {j // j ∉ S} = c' := Fintype.card_congr (Equiv.refl _)
    omega
  have hres : IsResidueFieldPBasis (ringExpChar K) (Desingularization.LogRegularModels.localizationAt A P) W' := by
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    rw [ringExpChar.eq K p]
    refine ⟨fun i => (z (eqd.symm i)).2, fun f hf => ?_, fun cK hcK hsum β => ?_⟩
    · obtain ⟨a, ha⟩ := resgen ⟨f, hf⟩
      refine ⟨fun β => (a (fun j => β (eqd j)) : K), fun β => (a _).2, ?_⟩
      have e1 : ∑ J, pMonomial p zS J * a J ^ p =
          ∑ β, pMonomial p (zS ∘ eqd.symm) β * a (fun j => β (eqd j)) ^ p := by
        rw [sum_pMonomial_comp_equiv]; simp
      rw [e1] at ha
      have := (coe_mem_nonUnits_iff _).2 ha
      simpa [pMonomial, zS, W'] using this
    · let aR : (Fin d' → Fin p) → Desingularization.LogRegularModels.localizationAt A P := fun β => ⟨cK β, hcK β⟩
      have hm : ∑ β, pMonomial p (zS ∘ eqd.symm) β * aR β ^ p ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt A P) := by
        rw [← coe_mem_nonUnits_iff]
        simpa [pMonomial, zS, W', aR] using hsum
      rw [sum_pMonomial_comp_equiv] at hm
      have h1 := resind _ hm (fun j => β (eqd j))
      simp only [Equiv.apply_symm_apply] at h1
      exact (coe_mem_nonUnits_iff (aR β)).2 h1
  have hmaxl : Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A P)
      ({f | ∃ a ∈ Q.map φ, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} ∪ Set.range y') := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' := (coe_mem_nonUnits_iff ⟨x, hx.1⟩).1 hx
      have hx'' := hmax hx'
      rw [← Ideal.span_union] at hx''
      have := coe_mem_spanIn_of_mem_span _ hx''
      refine spanIn_subset_spanIn (fun s hs => ?_) this
      obtain ⟨t, ht, rfl⟩ := hs
      rcases ht with ⟨a, ha, hnu, hat⟩ | ⟨j, rfl⟩
      · refine ⟨laurentMonomial e a / laurentMonomial e' (φ a), (hunit' a).1, laurentMonomial e' (φ a),
          Or.inl ⟨φ a, AddSubmonoid.mem_map_of_mem _ ha, fun h0 => hnu ((hker' a ha).1 h0), rfl⟩, ?_⟩
        rw [hat, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
      · refine ⟨1, Subalgebra.one_mem _, y' (eqc j), Or.inr ⟨eqc j, rfl⟩, ?_⟩
        simp [y', yR, zS]
    · refine spanIn_subset_nonUnits ?_
      rintro s (⟨a', ha', hne, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.1 ha'
        have hnu : laurentMonomial e a ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := ⟨hmonoR a ha, fun hu => hne ((hker' a ha).2 hu)⟩
        have := mul_mem_nonUnits_of_isUnitIn (isUnitIn_inv (hunit' a)) hnu
        have h1 := laurentMonomial_ne_zero e a
        have h2 := laurentMonomial_ne_zero e' (φ a)
        convert this using 1
        show laurentMonomial e' (φ a) = _
        field_simp
      · exact (coe_mem_nonUnits_iff _).2 (hbm _)
  have hbdry : ∃ a₀' ∈ Q.map φ, (∀ a ∈ Q.map φ, ∃ n : ℕ, n • a₀' - a ∈ Q.map φ) ∧
      Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.localizationAt A P) (π (Desingularization.LogRegularModels.localizationAt A P)) = Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.localizationAt A P) {((∏ i, e' i ^ a₀' i : Kˣ) : K)} := by
    refine ⟨φ a₀, AddSubmonoid.mem_map_of_mem _ ha₀, fun a' ha' => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.1 ha'
      obtain ⟨n, hn⟩ := hord a ha
      exact ⟨n, by rw [← map_nsmul, ← map_sub]; exact AddSubmonoid.mem_map_of_mem _ hn⟩
    · rw [hrad _ ⟨P, hP, rfl⟩]
      have := radical_unit_mul (R := Desingularization.LogRegularModels.localizationAt A P) (x := laurentMonomial e' (φ a₀)) (hunit' a₀)
      rw [div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)] at this
      exact this.symm ▸ rfl
  have htay : (∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, (∀ i, D (e i : K) = 0) → (∀ i, D (y i) = 0) →
        (∀ i, D (W i) = 0) → D = 0) →
      (∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsLogTaylorMap (k := k) e y W 1 τ →
        ∀ f ∈ A, CoeffsIn (A : Set K) (τ f)) →
      ∀ τ τ', IsLogTaylorMap (k := k) e y W 1 τ → IsLogTaylorMap (k := k) e' y' W' 1 τ' →
        ∃ cc : (Fin r' ⊕ Fin c' ⊕ Fin d') → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
          Desingularization.LogResolution.BirationalAlgebra.LogCharts.IsReparametrization (Desingularization.LogRegularModels.localizationAt A P) cc ∧ ∀ f, τ f = subst cc (τ' f) := by
    intro hker hkeep τ τ' hτ hτ'
    have : P.IsPrime := hP
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let R0 := (Desingularization.LogRegularModels.localizationAt A P).restrictScalars (Desingularization.LogResolution.primeSubfield k)
    have hcf : ∀ J : S → Fin p, ∃ cf : S → K, (∀ s, cf s ∈ Desingularization.LogRegularModels.localizationAt A P) ∧
        ∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, D (∏ s : S, zK s ^ (J s : ℕ)) = ∑ s : S, cf s * D (zK s) := by
      intro J
      obtain ⟨cf, h1, h2⟩ := exists_derivation_prod_pow_eq_sum (k₀ := Desingularization.LogResolution.primeSubfield k) (Desingularization.LogRegularModels.localizationAt A P) Finset.univ (fun s : S => zK s)
        (fun s => hzK s) (fun s => (J s : ℕ))
      exact ⟨cf, h1, fun D => h2 D⟩
    choose cf hcfR hcfD using hcf
    let jk : Fin c' → Fin sg ⊕ Fin c ⊕ Fin d := fun k => (eqc.symm k).1
    let sk : Fin d' → Fin sg ⊕ Fin c ⊕ Fin d := fun k => (eqd.symm k).1
    let coefY : Fin c' → S → K := fun k s => ∑ J, cf J s * ((bb (jk k) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p
    let Jz : Matrix (Fin c' ⊕ Fin d') (Fin sg ⊕ Fin c ⊕ Fin d) K := Matrix.of fun i t =>
      match i with
      | Sum.inl k => (if t = jk k then 1 else 0) - ∑ s : S, (if t = s.1 then coefY k s else 0)
      | Sum.inr k => if t = sk k then 1 else 0
    have hpw : ∀ (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (x : K), D (x ^ p) = 0 := fun D x => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    have hJy : ∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, ∀ j, D (y' j) = ∑ t, Jz (Sum.inl j) t * D (zK t) := by
      intro D j
      have e1 : y' j = zK (jk j) - ∑ J, (∏ s : S, zK s ^ (J s : ℕ)) * ((bb (jk j) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p := by
        simp only [y', yR, zS, pMonomial]
        push_cast
        rfl
      have e2 : ∀ J, D ((∏ s : S, zK s ^ (J s : ℕ)) * ((bb (jk j) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p) =
          ∑ s : S, (cf J s * ((bb (jk j) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p) * D (zK s) := by
        intro J
        rw [Derivation.leibniz, hpw, smul_zero, zero_add, smul_eq_mul, hcfD, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e1, map_sub, map_sum]
      simp only [e2]
      have e3 : ∀ t, Jz (Sum.inl j) t * D (zK t) = (if t = jk j then D (zK t) else 0) -
          ∑ s : S, (if t = s.1 then coefY j s * D (zK t) else 0) := by
        intro t
        simp only [Jz, Matrix.of_apply, sub_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      simp only [e3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      congr 1
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin sg ⊕ Fin c ⊕ Fin d)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      simp only [coefY, Finset.sum_mul]
    have hJW : ∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, ∀ j, D (W' j) = ∑ t, Jz (Sum.inr j) t * D (zK t) := by
      intro D j
      simp only [Jz, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    let hz : (Fin sg ⊕ Fin c ⊕ Fin d) ≃ (Fin c' ⊕ Fin d') :=
      (Equiv.sumCompl (fun t => t ∈ S)).symm.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr eqc eqd))
    have hzs1 : ∀ k, hz.symm (Sum.inl k) = jk k := fun k => rfl
    have hzs2 : ∀ k, hz.symm (Sum.inr k) = sk k := fun k => rfl
    have hjkS : ∀ k, jk k ∉ S := fun k => (eqc.symm k).2
    have hskS : ∀ k, sk k ∈ S := fun k => (eqd.symm k).2
    have hJs : Jz.submatrix id hz.symm =
        Matrix.fromBlocks 1 (Matrix.of fun k k' => -coefY k (eqd.symm k')) 0 1 := by
      ext (i | i) (l | l)
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, hzs1, Jz, Matrix.one_apply]
        have h0 : ∀ s : S, ¬ (jk l = s.1) := fun s h => hjkS l (h ▸ s.2)
        simp only [h0, if_false, Finset.sum_const_zero, sub_zero]
        by_cases h : i = l
        · subst h; simp
        · rw [if_neg, if_neg h]
          intro h'; apply h; exact (eqc.symm.injective (Subtype.ext h')).symm
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, hzs2, Jz, Matrix.of_apply]
        have h1 : ¬ (sk l = jk i) := fun h => hjkS i (h ▸ hskS l)
        rw [if_neg h1, zero_sub, Finset.sum_eq_single (eqd.symm l)]
        · simp [sk]
        · intro s _ hs; rw [if_neg]; intro h; exact hs (Subtype.ext h).symm
        · simp
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, hzs1, Jz, Matrix.zero_apply]
        rw [if_neg]; intro h; exact hjkS l (h ▸ hskS i)
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, hzs2, Jz, Matrix.one_apply]
        by_cases h : i = l
        · subst h; simp
        · rw [if_neg, if_neg h]
          intro h'; apply h; exact (eqd.symm.injective (Subtype.ext h')).symm
    have hJ : Desingularization.LogRegularModels.IsUnitIn R0 (Matrix.det (Jz.submatrix id hz.symm)) := by
      rw [hJs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]; exact isUnitIn_one _
    have hdet := isUnitIn_det_taylorReparametrization (k := Desingularization.LogResolution.primeSubfield k) hτ R0 b g Pinv eb hPinv (fun l => isUnitIn_restrictScalars _ (hgU l))
      y' W' Jz hJy hJW hz hJ
    have hR := coeffsIn_localizationAt_of_coeffsIn A P τ.toRingHom hτ.1 (hkeep τ hτ)
    refine ⟨taylorReparametrization τ e' y' W', ⟨fun i => ⟨?_, constantCoeff_taylorReparametrization _ _ _ _ hτ.1 i⟩, _, isUnitIn_of_restrictScalars _ hdet⟩, ?_⟩
    · rcases i with j | j | j
      · exact coeffsIn_mul_C_inv_sub_one R0 τ (prod_zpow_mem_unitsWithIntegralTaylorFactor hτ (b j))
      · exact coeffsIn_sub _ (hR _ (yR _).2) (coeffsIn_C _ (yR _).2)
      · exact coeffsIn_sub _ (hR _ (z _).2) (coeffsIn_C _ (z _).2)
    · exact taylorMap_eq_subst_taylorReparametrization e' y' W' τ τ' hτ.1 hτ'
        (fun D he' hy' hW' => derivation_eq_zero_of_det_ne_zero hker hτ e' y' W' _ hdet.2.1 D he' hy' hW')
  exact ⟨LogCoordinatesFFinite.mk r' c' d' e' (Q.map φ) y' W' hfg' hsat' hgen' hmaxl hres
    (by rw [hcard]; exact hdim) hbdry, φ, hsurj, rfl, hker', hunit', htay⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
