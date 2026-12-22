module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.IsometricExtensions.FormalInverseSubst
public import Desingularization.LogResolution.IsometricExtensions.TaylorCoefficientBounds
public import Desingularization.LogResolution.ContractionFlows.BoundedCoefficientSubstitution
public import Desingularization.LogResolution.IsometricExtensions.VariableSubsetPowExpansion
public import Mathlib.Analysis.Normed.Field.Ultra

@[expose] public section

section PowerDecomposition

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [CommRing P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma natCast_choose_eq_choose_mod_pow (N a b : ℕ) (hb : b < p ^ N) :
    ((a.choose b : ℕ) : P) = ((a % p ^ N).choose b : ℕ) := by
  set q := p ^ N with hq
  have h1 : ((Polynomial.X + 1 : Polynomial P)) ^ a =
      (Polynomial.X + 1) ^ (a % q) * (Polynomial.X ^ q + 1) ^ (a / q) := by
    conv_lhs => rw [← Nat.mod_add_div a q, pow_add, pow_mul]
    rw [hq, add_pow_char_pow, one_pow]
  obtain ⟨R, hR⟩ := sub_dvd_pow_sub_pow (Polynomial.X ^ q + 1 : Polynomial P) 1 (a / q)
  rw [add_sub_cancel_right, one_pow] at hR
  have h2 : (Polynomial.X ^ q + 1 : Polynomial P) ^ (a / q) = 1 + Polynomial.X ^ q * R := by
    rw [← hR]; ring
  have e := congrArg (fun F => AddMonoidAlgebra.coeff F b) h1
  rw [h2, mul_add, mul_one, Polynomial.coeff_add, mul_left_comm, Polynomial.coeff_X_pow_mul',
    if_neg (not_le.2 hb), add_zero, Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_X_add_one_pow] at e
  exact e

end


section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def exponentOfFin {q : ℕ} (I : σ → Fin q) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

@[simp] lemma exponentOfFin_apply {q : ℕ} (I : σ → Fin q) (m : σ) : exponentOfFin I m = I m := rfl

noncomputable def powerDecompComponent {P : Type u} [CommRing P] (rt : P → P) (q : ℕ) (f : MvPowerSeries σ P) (I : σ → Fin q) :
    MvPowerSeries σ P := fun J => rt (coeff (exponentOfFin I + q • J) f)

lemma coeff_powerDecompComponent {P : Type u} [CommRing P] (rt : P → P) (q : ℕ) (f : MvPowerSeries σ P) (I : σ → Fin q)
    (J : σ →₀ ℕ) : coeff J (powerDecompComponent rt q f I) = rt (coeff (exponentOfFin I + q • J) f) := rfl

variable {P : Type u} [CommRing P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma not_dvd_sub_of_ne_mod {q a i : ℕ} (hi : i < q) (hle : i ≤ a) (hne : i ≠ a % q) : ¬ q ∣ a - i := by
  intro h
  apply hne
  have := (Nat.modEq_iff_dvd' hle).2 h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at this
  exact this

lemma coeff_powerDecompComponent_pow (rt : P → P) (N : ℕ) (hrt : ∀ x, rt x ^ p ^ N = x) (f : MvPowerSeries σ P)
    (I : σ → Fin (p ^ N)) (J : σ →₀ ℕ) :
    coeff (p ^ N • J) (powerDecompComponent rt (p ^ N) f I ^ p ^ N) = coeff (exponentOfFin I + p ^ N • J) f := by
  rw [Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem.coeff_pow_char_pow p, coeff_powerDecompComponent, hrt]

lemma coeff_powerDecompComponent_pow_eq_zero_of_not_dvd (rt : P → P) (N : ℕ) (f : MvPowerSeries σ P) (I : σ → Fin (p ^ N))
    {L : σ →₀ ℕ} {m : σ} (h : ¬ p ^ N ∣ L m) : coeff L (powerDecompComponent rt (p ^ N) f I ^ p ^ N) = 0 := by
  have : ExpChar P p := ExpChar.prime hp.out
  exact Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.coeff_pow_expChar_pow_eq_zero_of_not_dvd p _ N h

theorem eq_sum_monomial_mul_powerDecompComponent_pow (rt : P → P) (N : ℕ) (hrt : ∀ x, rt x ^ p ^ N = x) (f : MvPowerSeries σ P) :
    f = ∑ I : σ → Fin (p ^ N), monomial (exponentOfFin I) 1 * powerDecompComponent rt (p ^ N) f I ^ p ^ N := by
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  ext L
  rw [map_sum]
  let I₀ : σ → Fin (p ^ N) := fun m => ⟨L m % p ^ N, Nat.mod_lt _ hq⟩
  let Ld : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => L m / p ^ N
  have hle : exponentOfFin I₀ ≤ L := fun m => by simp [I₀, Nat.mod_le]
  have hL : exponentOfFin I₀ + p ^ N • Ld = L := by
    ext m; simp [I₀, Ld, Nat.mod_add_div]
  have hL' : L - exponentOfFin I₀ = p ^ N • Ld := by
    rw [← hL, add_tsub_cancel_left]
  rw [Finset.sum_eq_single I₀]
  · rw [coeff_monomial_mul, if_pos hle, one_mul, hL', coeff_powerDecompComponent_pow rt N hrt, hL]
  · intro I _ hI
    rw [coeff_monomial_mul]
    split_ifs with hle'
    · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I₀ m := by
        by_contra h; push_neg at h; exact hI (funext h)
      refine mul_eq_zero_of_right _ (coeff_powerDecompComponent_pow_eq_zero_of_not_dvd rt N f I (m := m) ?_)
      rw [Finsupp.tsub_apply, exponentOfFin_apply]
      refine not_dvd_sub_of_ne_mod (I m).2 (by simpa using hle' m) fun h => hm (Fin.ext ?_)
      simpa [I₀] using h
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p]

lemma coeff_hasseDeriv_eq_prod_choose_mul (K L : σ →₀ ℕ) (f : MvPowerSeries σ P) :
    coeff L (hasseDeriv K f) = (∏ s, ((L s + K s).choose (K s) : P)) * coeff (L + K) f := rfl

theorem hasseDeriv_eq_sum_powerDecompComponent (rt : P → P) (N : ℕ) (hrt : ∀ x, rt x ^ p ^ N = x) (f : MvPowerSeries σ P)
    (K : σ →₀ ℕ) (hK : ∀ m, K m < p ^ N) :
    hasseDeriv K f = ∑ I : σ → Fin (p ^ N), C (∏ m, (((I m : ℕ).choose (K m) : ℕ) : P)) *
      (monomial (exponentOfFin I - K) 1 * powerDecompComponent rt (p ^ N) f I ^ p ^ N) := by
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  ext L
  rw [coeff_hasseDeriv_eq_prod_choose_mul, map_sum]
  let I₀ : σ → Fin (p ^ N) := fun m => ⟨(L m + K m) % p ^ N, Nat.mod_lt _ hq⟩
  have hprod : (∏ s, ((L s + K s).choose (K s) : P)) =
      ∏ m, (((I₀ m : ℕ).choose (K m) : ℕ) : P) := by
    refine Finset.prod_congr rfl fun m _ => ?_
    exact natCast_choose_eq_choose_mod_pow N _ _ (hK m)
  rw [Finset.sum_eq_single I₀]
  · rw [coeff_C_mul, hprod]
    by_cases hKI : K ≤ exponentOfFin I₀
    · congr 1
      let Ld : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (L m + K m) / p ^ N
      have hL : exponentOfFin I₀ + p ^ N • Ld = L + K := by
        ext m; simp [I₀, Ld, Nat.mod_add_div]
      have hle : exponentOfFin I₀ - K ≤ L := fun m => by
        have := hKI m
        simp only [Finsupp.tsub_apply, exponentOfFin_apply] at this ⊢
        have h2 : (L m + K m) % p ^ N ≤ L m + K m := Nat.mod_le _ _
        simp only [I₀] at this ⊢
        omega
      have hL' : L - (exponentOfFin I₀ - K) = p ^ N • Ld := by
        ext m
        have e1 := congrArg (fun F : σ →₀ ℕ => F m) hL
        have := hKI m
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          exponentOfFin_apply] at e1 this ⊢
        omega
      rw [coeff_monomial_mul, if_pos hle, one_mul, hL', coeff_powerDecompComponent_pow rt N hrt, hL]
    · obtain ⟨m, hm⟩ : ∃ m, ¬ K m ≤ exponentOfFin I₀ m := by
        by_contra h; push_neg at h; exact hKI h
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [Nat.choose_eq_zero_of_lt (by simpa using not_le.1 hm)]; simp),
        zero_mul, zero_mul]
  · intro I _ hI
    rw [coeff_C_mul]
    by_cases hKI : K ≤ exponentOfFin I
    · rw [coeff_monomial_mul]
      split_ifs with hle
      · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I₀ m := by
          by_contra h; push_neg at h; exact hI (funext h)
        rw [one_mul, coeff_powerDecompComponent_pow_eq_zero_of_not_dvd rt N f I (m := m), mul_zero]
        have h1 := hKI m
        have h2 := hle m
        simp only [Finsupp.tsub_apply, exponentOfFin_apply] at h1 h2 ⊢
        have e : L m - (↑(I m) - K m) = L m + K m - I m := by omega
        rw [e]
        refine not_dvd_sub_of_ne_mod (I m).2 (by omega) fun h => hm (Fin.ext ?_)
        simpa [I₀] using h
      · rw [mul_zero]
    · obtain ⟨m, hm⟩ : ∃ m, ¬ K m ≤ exponentOfFin I m := by
        by_contra h; push_neg at h; exact hKI h
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [Nat.choose_eq_zero_of_lt (by simpa using not_le.1 hm)]; simp),
        zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma C_add_X_pow (a : R) (m : σ) (e : ℕ) : (C a + X m : MvPowerSeries σ R) ^ e =
    ∑ k ∈ Finset.range (e + 1), monomial (Finsupp.single m k) (((e.choose k : ℕ) : R) * a ^ (e - k)) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext J
  rw [X_pow_eq, ← map_pow, ← map_natCast (C (σ := σ) (R := R)), mul_assoc, ← map_mul, coeff_mul_C,
    coeff_monomial, coeff_monomial]
  split_ifs <;> ring

lemma coeff_prod_C_add_X_pow (a : σ → R) (e : σ → ℕ) (K : σ →₀ ℕ) :
    coeff K (∏ m, (C (a m) + X m) ^ e m : MvPowerSeries σ R) =
      ∏ m, (((e m).choose (K m) : ℕ) : R) * a m ^ (e m - K m) := by
  simp_rw [C_add_X_pow]
  rw [Finset.prod_univ_sum]
  simp_rw [prod_monomial]
  rw [map_sum]
  simp_rw [coeff_monomial]
  have hsum : ∀ x : σ → ℕ, (K = ∑ m, Finsupp.single m (x m)) ↔ ∀ m, x m = K m := by
    intro x
    constructor
    · intro h m
      have := congrArg (fun F : σ →₀ ℕ => F m) h
      simp [Finsupp.single_apply] at this
      exact this.symm
    · intro h
      ext m
      simp [h]
  by_cases hK : ∀ m, K m ≤ e m
  · rw [Finset.sum_eq_single (fun m => K m)]
    · rw [if_pos ((hsum _).2 fun m => rfl)]
    · intro x _ hx
      rw [if_neg]
      intro h
      exact hx (funext ((hsum x).1 h))
    · intro h
      exfalso; apply h
      rw [Fintype.mem_piFinset]
      intro m; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hK m)
  · push_neg at hK
    obtain ⟨m, hm⟩ := hK
    rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [Nat.choose_eq_zero_of_lt hm]; simp)]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [if_neg]
    intro h
    have := (hsum x).1 h m
    rw [Fintype.mem_piFinset] at hx
    have := Finset.mem_range.1 (hx m)
    omega

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition

end PowerDecomposition

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_natCast_le_one (a : ℕ) : ‖(a : P)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) a

lemma hasBoundedCoeffs_hasseDeriv (K : σ →₀ ℕ) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv K f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun L => ?_⟩
  rw [coeff_hasseDeriv_eq_prod_choose_mul, norm_mul, norm_prod]
  have h1 : ∏ s, ‖(((L s + K s).choose (K s) : ℕ) : P)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => norm_natCast_le_one _
  calc _ ≤ 1 * ‖coeff (L + K) f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ C0 := by rw [one_mul]; exact hC _

lemma hasBoundedCoeffs_monomial_one (J : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial J (1 : P)) :=
  ⟨1, fun L => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_powerDecompComponent (rt : P → P) (q : ℕ) (hq : 0 < q) (hrt : ∀ x, rt x ^ q = x) {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : σ → Fin q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerDecompComponent rt q f I) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_powerDecompComponent]
  set x := rt (coeff (exponentOfFin I + q • J) f)
  by_cases h1 : ‖x‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push_neg at h1
    have : ‖x‖ ≤ ‖x‖ ^ q := by
      calc ‖x‖ = ‖x‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖x‖ ^ q := pow_le_pow_right₀ h1.le hq
    rw [← norm_pow, hrt] at this
    exact this.trans ((hC _).trans (le_max_right _ _))

lemma monomial_one_eq_prod_X_pow {R : Type u} [CommRing R] (J : σ →₀ ℕ) :
    monomial J (1 : R) = ∏ m, (X m : MvPowerSeries σ R) ^ J m := by
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one, Finsupp.univ_sum_single]

end

section
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
variable {n : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] [CharP Q p]

theorem coeff_taylor_eq_hasseDeriv (hac : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x)
    (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ξ : O →+* Q) (iP : P →+* Q)
    (hξC : ∀ c, ξ (algebraMap P O c) = iP c)
    (KK : Subfield Q) (hle : ∀ f, ξ f ∈ KK) (T : KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hTc : ∀ x, constantCoeff (T x) = x)
    (hTX : ∀ m, T ⟨ξ ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, hle _⟩ = C (ξ ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩) + X m)
    (f : O) (K : Fin n →₀ ℕ) :
    coeff K (T ⟨ξ f, hle f⟩) = ξ ⟨hasseDeriv K f, (hO _).2 (hasBoundedCoeffs_hasseDeriv K ((hO _).1 f.2))⟩ := by
  classical
  set N := K.degree + 1
  have hK : ∀ m, K m < p ^ N := fun m => Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.lt_pow_degree_succ (p := p) K m
  choose rt hrt using hac N
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  have hf := (hO _).1 f.2
  let g : (Fin n → Fin (p ^ N)) → O := fun I => ⟨powerDecompComponent rt (p ^ N) f I, (hO _).2 (hasBoundedCoeffs_powerDecompComponent rt _ hq hrt hf I)⟩
  let mo : (Fin n →₀ ℕ) → O := fun J => ⟨monomial J 1, (hO _).2 (hasBoundedCoeffs_monomial_one J)⟩
  let Xo : Fin n → O := fun m => ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩
  have hmo : ∀ J, mo J = ∏ m, Xo m ^ J m := fun J => Subtype.ext (by
    simp only [mo, Xo, monomial_one_eq_prod_X_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow])
  have hdec : f = ∑ I, mo (exponentOfFin I) * g I ^ p ^ N := Subtype.ext (by
    simp only [mo, g, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    exact eq_sum_monomial_mul_powerDecompComponent_pow rt N hrt (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
  have hhas : (⟨hasseDeriv K f, (hO _).2 (hasBoundedCoeffs_hasseDeriv K hf)⟩ : O) = ∑ I, algebraMap P O
      (∏ m, (((I m : ℕ).choose (K m) : ℕ) : P)) * (mo (exponentOfFin I - K) * g I ^ p ^ N) := Subtype.ext (by
    simp only [mo, g, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    exact hasseDeriv_eq_sum_powerDecompComponent rt N hrt (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) K hK)
  let ε : Fin n → KK := fun m => ⟨ξ (Xo m), hle _⟩
  have hKK : (⟨ξ f, hle f⟩ : KK) = ∑ I : Fin n → Fin (p ^ N),
      (∏ m, ε m ^ (I m : ℕ)) * (⟨ξ (g I), hle _⟩ : KK) ^ p ^ N := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, ε]
    conv_lhs => rw [hdec]
    simp only [map_sum, map_mul, map_pow, hmo, map_prod, exponentOfFin_apply]
  rw [hKK, hhas, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_pow, map_prod, Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.coeff_mul_pow_char_pow N _ _ K hK, hTc]
  have hTX' : ∀ m, T ⟨ξ (Xo m), hle _⟩ = C (ξ (Xo m)) + X m := fun m => hTX m
  simp only [map_pow, ε, hTX']
  rw [coeff_prod_C_add_X_pow, map_mul, map_mul, map_pow, hξC, hmo, map_prod, map_prod]
  simp only [map_natCast, map_pow, Finsupp.tsub_apply, exponentOfFin_apply]
  rw [Finset.prod_mul_distrib]
  ring

end

section
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma hasBoundedCoeffs_seriesMap (S : TangentModelData p ι t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma pointEmbedding_mem_completedFirstVarsField (h : S₀.M) : L.η h ∈ L.KKj := by
  have := L.O_le ⟨S₀.Φ h, (L.O_eq _).2 (hasBoundedCoeffs_seriesMap S₀ h)⟩
  rwa [L.ξ_L h _ rfl] at this

theorem flagTaylor_pointEmbedding_eq_seriesMap [hp : Fact p.Prime] [CharP k p] (hac : IsAlgClosed P) (Y : TaylorData L) (h : S₀.M)
    (h' : Y.S.M) (hh' : (h' : K) = h) : Y.tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField h⟩ = Y.S.Φ h' := by
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hac' : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x := fun N x =>
    IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos N)
  have hTX : ∀ m, Y.tayj ⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ =
      C (L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩) + X m := by
    intro m
    have e : (⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ : L.KKj) = L.εj m :=
      Subtype.ext (L.εj_eq m _ rfl).symm
    rw [e, Y.tayj_ε]
    exact congrArg (fun x => C x + X m) (L.εj_eq m _ rfl)
  let f : L.O := ⟨S₀.Φ h, (L.O_eq _).2 (hasBoundedCoeffs_seriesMap S₀ h)⟩
  have e1 : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField h⟩ : L.KKj) = ⟨L.ξ f, L.O_le f⟩ := Subtype.ext (L.ξ_L h f rfl).symm
  ext I
  rw [e1, coeff_taylor_eq_hasseDeriv hac' L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le Y.tayj Y.tayj_c hTX f I]
  exact (Y.Φ_eq h h' I _ hh' rfl).symm

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition
