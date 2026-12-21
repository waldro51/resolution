module

public import Desingularization.LogResolution.LogChartAlgebra.LogCharts

@[expose] public section

section TaylorReparametrization

open MvPowerSeries
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem eq_of_eqOn_of_derivation_eq_zero {σ : Type} (S : Set K) (ψ τ : K →ₐ[k] MvPowerSeries σ K)
    (hψ : ∀ f, constantCoeff (ψ f) = f) (hτ : ∀ f, constantCoeff (τ f) = f)
    (hS : ∀ s ∈ S, ψ s = τ s)
    (hD : ∀ D : Derivation k K K, (∀ s ∈ S, D s = 0) → D = 0) : ψ = τ := by
  classical
  have key : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → ∀ f, coeff d (ψ f) = coeff d (τ f) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hd
    by_cases h0 : d = 0
    · intro f; subst h0; simp only [coeff_zero_eq_constantCoeff_apply, hψ, hτ]
    have hlow : ∀ a b : σ →₀ ℕ, a + b = d → b ≠ 0 → ∀ f, coeff a (ψ f) = coeff a (τ f) := by
      intro a b hab hb f
      refine ih a.degree ?_ a rfl f
      rw [← hd, ← hab, map_add]
      have : b.degree ≠ 0 := fun h => hb ((Finsupp.degree_eq_zero_iff b).1 h)
      omega
    let D : Derivation k K K :=
      { toFun := fun f => coeff d (ψ f) - coeff d (τ f)
        map_add' := by intro f g; simp only [map_add]; ring
        map_smul' := by
          intro c f
          simp only [map_smul, RingHom.id_apply, smul_sub, LinearMap.map_smul_of_tower]
        map_one_eq_zero' := by simp [coeff_one, h0]
        leibniz' := by
          intro f g
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_mul, smul_eq_mul]
          rw [← Finset.sum_sub_distrib]
          have hdd : ((0 : σ →₀ ℕ), d) ≠ (d, 0) := by
            intro h; exact h0 (congrArg Prod.fst h).symm
          rw [Finset.sum_congr rfl (g := fun p => (if p = ((0 : σ →₀ ℕ), d) then f * (coeff d (ψ g) - coeff d (τ g)) else 0)
            + (if p = (d, (0 : σ →₀ ℕ)) then g * (coeff d (ψ f) - coeff d (τ f)) else 0))]
          · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp [Finset.HasAntidiagonal.mem_antidiagonal]
          · rintro ⟨a, b⟩ hp
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            by_cases ha : a = 0
            · subst ha
              simp only [zero_add] at hp; subst hp
              simp only [if_pos, if_neg hdd, coeff_zero_eq_constantCoeff_apply, hψ, hτ]
              simp; ring
            by_cases hb : b = 0
            · subst hb
              simp only [add_zero] at hp; subst hp
              simp [coeff_zero_eq_constantCoeff_apply, hψ, hτ, ha]; ring
            have e1 := hlow a b hp hb f
            have e2 := hlow b a (by rw [add_comm]; exact hp) ha g
            have n1 : (a, b) ≠ ((0 : σ →₀ ℕ), d) := fun h => ha (congrArg Prod.fst h)
            have n2 : (a, b) ≠ (d, (0 : σ →₀ ℕ)) := fun h => hb (congrArg Prod.snd h)
            rw [if_neg n1, if_neg n2, e1, e2]; ring }
    have hD0 := hD D (fun s hs => by
      show coeff d (ψ s) - coeff d (τ s) = 0
      rw [hS s hs, sub_self])
    intro f
    have := congrArg (fun E : Derivation k K K => E f) hD0
    simp only [Derivation.zero_apply] at this
    exact sub_eq_zero.1 this
  ext f d
  exact key _ d rfl f

noncomputable def taylorReparametrization {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (e' : Fin r' → Kˣ)
    (y' : Fin c' → K) (W' : Fin d' → K) : (Fin r' ⊕ Fin c' ⊕ Fin d') → MvPowerSeries σ' K :=
  Sum.elim (fun j => τ (e' j) * C ((e' j : K)⁻¹) - 1)
    (Sum.elim (fun j => τ (y' j) - C (y' j)) (fun j => τ (W' j) - C (W' j)))

theorem constantCoeff_taylorReparametrization {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (e' : Fin r' → Kˣ)
    (y' : Fin c' → K) (W' : Fin d' → K) (hτ0 : ∀ f, constantCoeff (τ f) = f) (i) :
    constantCoeff (taylorReparametrization τ e' y' W' i) = 0 := by
  rcases i with j | j | j <;> simp [taylorReparametrization, hτ0]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' K}
    (ha : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst a F) = constantCoeff F := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [this, subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs ha (by simp)]
  simp

theorem taylorMap_eq_subst_taylorReparametrization {σ' : Type} {r' c' d' : ℕ} (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K)
    (τ : K →ₐ[k] MvPowerSeries σ' K) (τ' : K →ₐ[k] MvPowerSeries (Fin r' ⊕ Fin c' ⊕ Fin d') K)
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτ' : IsTaylorMap (k := k) e' y' W' 1 τ')
    (hDer : ∀ D : Derivation k K K, (∀ j, D (e' j) = 0) → (∀ j, D (y' j) = 0) →
      (∀ j, D (W' j) = 0) → D = 0) :
    ∀ f, τ f = subst (taylorReparametrization τ e' y' W') (τ' f) := by
  have h0 := constantCoeff_taylorReparametrization τ e' y' W' hτ0
  have hs : HasSubst (taylorReparametrization τ e' y' W') := hasSubst_of_constantCoeff_zero h0
  let ψ : K →ₐ[k] MvPowerSeries σ' K := ((substAlgHom hs).restrictScalars k).comp τ'
  have hψ : ∀ f, ψ f = subst (taylorReparametrization τ e' y' W') (τ' f) := fun f => by
    simp [ψ, coe_substAlgHom]
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have key : τ = ψ := by
    refine eq_of_eqOn_of_derivation_eq_zero (Set.range (fun j => (e' j : K)) ∪ Set.range y' ∪ Set.range W') τ ψ hτ0
      (fun f => by rw [hψ, constantCoeff_subst_of_constantCoeff_eq_zero h0, h1]) ?_ ?_
    · rintro s ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [hψ, h2, subst_mul hs, subst_C, subst_add hs, subst_mul hs, subst_C, subst_X hs]
        simp only [taylorReparametrization, Sum.elim_inl, map_one]
        rw [show (1 : MvPowerSeries (Fin r' ⊕ Fin c' ⊕ Fin d') K) = C 1 from (map_one _).symm, subst_C]
        simp only [map_one, one_mul]
        rw [show C (e' j : K) * (1 + (τ (e' j) * C ((e' j : K)⁻¹) - 1)) =
          τ (e' j) * (C (e' j : K) * C ((e' j : K)⁻¹)) by ring, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, mul_one]
      · rw [hψ, h3, subst_add hs, subst_C, subst_mul hs, subst_C, subst_X hs]
        simp [taylorReparametrization]
      · rw [hψ, h4, subst_add hs, subst_C, subst_mul hs, subst_C, subst_X hs]
        simp [taylorReparametrization]
    · intro D hD
      exact hDer D (fun j => hD _ (Or.inl (Or.inl ⟨j, rfl⟩))) (fun j => hD _ (Or.inl (Or.inr ⟨j, rfl⟩)))
        (fun j => hD _ (Or.inr ⟨j, rfl⟩))
  intro f
  rw [← hψ, ← key]

theorem derivation_eq_zero_of_isEtaleOver (P A : Subalgebra k K) (h : P ≤ A) (hE : IsEtaleOver P A h)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (D : Derivation k K K) (hP : ∀ p ∈ P, D p = 0) : D = 0 := by
  letI : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale P A := hE
  haveI : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let D' : Derivation P A K :=
    { toFun := fun a => D (a : K)
      map_add' := fun a b => by simp
      map_smul' := fun p a => by
        show D (((p : K) * (a : K))) = (p : K) * D (a : K)
        rw [Derivation.leibniz, hP p p.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        show D ((a : K) * (b : K)) = (a : K) * D b + (b : K) * D a
        rw [Derivation.leibniz]; rfl }
  have hA : ∀ a : A, D (a : K) = 0 := by
    intro a
    have h1 : D' a = D'.liftKaehlerDifferential (KaehlerDifferential.D P A a) :=
      (Derivation.liftKaehlerDifferential_comp_D D' a).symm
    rw [Subsingleton.elim (KaehlerDifferential.D P A a) 0, map_zero] at h1
    exact h1
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hb' := hA ⟨b, hb⟩
  have ha' := hA ⟨a, ha⟩
  simp only at ha' hb'
  have : D (a / b * b) = D a := by rw [div_mul_cancel₀ a hb0]
  rw [Derivation.leibniz, ha', smul_eq_mul, smul_eq_mul, hb', mul_zero, zero_add] at this
  simp only [Derivation.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left hb0

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts

end TaylorReparametrization

section LinearCoeffDerivation

open MvPowerSeries
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_units_zpow_eq_zero (D : Derivation k K K) (x : Kˣ) (hx : D (x : K) = 0) (n : ℤ) :
    D ((x ^ n : Kˣ) : K) = 0 := by
  have hinv : D ((x⁻¹ : Kˣ) : K) = 0 := by
    have h1 : D ((x : K) * ((x⁻¹ : Kˣ) : K)) = 0 := by
      rw [Units.mul_inv]; exact D.map_one_eq_zero
    rw [Derivation.leibniz, hx, smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left x.ne_zero
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, Derivation.leibniz, ih, hx]; simp
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, Derivation.leibniz, ih, hinv]; simp

theorem derivation_laurentMonomial_eq_zero (D : Derivation k K K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, D (e i : K) = 0)
    (a : Fin r → ℤ) : D (laurentMonomial e a) = 0 := by
  unfold laurentMonomial
  rw [Units.coe_prod]
  refine Finset.prod_induction _ (fun x => D x = 0) (fun x y hx hy => ?_) D.map_one_eq_zero
    (fun i _ => derivation_units_zpow_eq_zero D (e i) (he i) (a i))
  rw [Derivation.leibniz, hx, hy]; simp

theorem derivation_eq_zero_on_monomialSubalgebra (D : Derivation k K K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (he : ∀ i, D (e i : K) = 0) (hy : ∀ i, D (y i) = 0)
    (hW : ∀ i, D (W i) = 0) : ∀ x ∈ monomialSubalgebra (k := k) e Q y W, D x = 0 := by
  intro x hx
  unfold monomialSubalgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact derivation_laurentMonomial_eq_zero D e he a
    · exact hy i
    · exact hW i
  | algebraMap c => exact D.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy]; simp

noncomputable def linearCoeffDerivation {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (m : σ) : Derivation k K K where
  toFun f := coeff (Finsupp.single m 1) (τ f)
  map_add' f g := by simp
  map_smul' c f := by simp [LinearMap.map_smul_of_tower]
  map_one_eq_zero' := by
    classical
    simp [coeff_one]
  leibniz' f g := by
    classical
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, smul_eq_mul]
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply, h0]
    ring

theorem linearCoeffDerivation_apply_inl {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ) (m) (i : Fin r) :
    linearCoeffDerivation τ hτ.1 m (e i) = if m = Sum.inl i then (e i : K) else 0 := by
  classical
  show coeff _ (τ _) = _
  rw [hτ.2.1 i]
  by_cases hm : m = Sum.inl i
  · subst hm; simp [coeff_C_mul, coeff_X, coeff_one]
  · rw [if_neg hm, coeff_C_mul, map_add, coeff_one, coeff_C_mul, coeff_X]
    simp [Finsupp.single_left_inj one_ne_zero, hm]

theorem linearCoeffDerivation_apply_inr_inl {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ) (m) (i : Fin c) :
    linearCoeffDerivation τ hτ.1 m (y i) = if m = Sum.inr (Sum.inl i) then 1 else 0 := by
  classical
  show coeff _ (τ _) = _
  rw [hτ.2.2.1 i, map_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases hm : m = Sum.inr (Sum.inl i)
  · subst hm; simp
  · simp [Finsupp.single_left_inj one_ne_zero, hm]

theorem linearCoeffDerivation_apply_inr_inr {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ) (m) (i : Fin d) :
    linearCoeffDerivation τ hτ.1 m (W i) = if m = Sum.inr (Sum.inr i) then 1 else 0 := by
  classical
  show coeff _ (τ _) = _
  rw [hτ.2.2.2 i, map_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases hm : m = Sum.inr (Sum.inr i)
  · subst hm; simp
  · simp [Finsupp.single_left_inj one_ne_zero, hm]

theorem derivation_eq_zero_of_det_ne_zero {π : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hL : IsEtaleLogChart π A e Q y W a₀) {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) {r' c' d' : ℕ} (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K)
    (h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'))
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (taylorReparametrization τ e' y' W' i)) ≠ 0)
    (D : Derivation k K K) (he' : ∀ j, D (e' j) = 0) (hy' : ∀ j, D (y' j) = 0) (hW' : ∀ j, D (W' j) = 0) :
    D = 0 := by
  classical
  obtain ⟨⟨-, hfrac, -⟩, -, -, -, ⟨hPA, hEt⟩, -⟩ := hL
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
    refine derivation_eq_zero_of_isEtaleOver _ A hPA hEt hfrac _ ?_
    refine derivation_eq_zero_on_monomialSubalgebra _ e Q y W (fun i => ?_) (fun i => ?_) (fun i => ?_)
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
  refine derivation_eq_zero_of_isEtaleOver _ A hPA hEt hfrac _ ?_
  refine derivation_eq_zero_on_monomialSubalgebra _ e Q y W (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · have := hcv (Sum.inl i); simp only [cv, Sum.elim_inl, div_eq_zero_iff] at this
    exact this.resolve_right (e i).ne_zero
  · simpa [cv] using hcv (Sum.inr (Sum.inl i))
  · simpa [cv] using hcv (Sum.inr (Sum.inr i))
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts

end LinearCoeffDerivation
