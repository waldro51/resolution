module

public import Desingularization.LogResolution.IsometricExtensions.SeparatingBasisOfPowMem
public import Desingularization.LogResolution.UniformizationStates.PolynomialActions
public import Mathlib.Algebra.CharP.Algebra
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section VanishingOnPBasis

universe u
namespace Desingularization.LogResolution.FiberSystems.PBasisVanishing

theorem eq_zero_of_eq_zero_on_isPBasis {L P : Type u} [Field L] [Field P] (p : ℕ) [Fact p.Prime] [CharP L p] (η : L →+* P)
    (Δ : L → P) (hadd : ∀ x y, Δ (x + y) = Δ x + Δ y) (hmul : ∀ x y, Δ (x * y) = η x * Δ y + η y * Δ x)
    {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → L) (hy : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis y) (h0 : ∀ i, Δ (y i) = 0)
    (x : L) : Δ x = 0 := by
  classical
  have hP : CharP P p := charP_of_injective_ringHom η.injective p
  have hq : ringExpChar L = p := ringExpChar.eq L p
  have hz : Δ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linear_combination -this
  have h1 : Δ 1 = 0 := by
    have := hmul 1 1
    rw [mul_one, map_one, one_mul] at this
    linear_combination -this
  have hpow : ∀ (a : L) (n : ℕ), Δ (a ^ n) = (n : P) * η a ^ (n - 1) * Δ a := by
    intro a n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hmul, ih, map_pow]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring
  have hpowz : ∀ (a : L) (n : ℕ), Δ a = 0 → Δ (a ^ n) = 0 := fun a n ha => by rw [hpow, ha, mul_zero]
  have hfrob : ∀ a : L, Δ (a ^ ringExpChar L) = 0 := fun a => by
    rw [hq, hpow, CharP.cast_eq_zero, zero_mul, zero_mul]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ z ∈ s, Δ (f z) = 0) → Δ (∑ z ∈ s, f z) = 0 := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert z s hzs ih =>
      rw [Finset.sum_insert hzs, hadd, hf z (Finset.mem_insert_self z s),
        ih fun w hw => hf w (Finset.mem_insert_of_mem hw), add_zero]
  have hprod : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ z ∈ s, Δ (f z) = 0) → Δ (∏ z ∈ s, f z) = 0 := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert z s hzs ih =>
      rw [Finset.prod_insert hzs, hmul, hf z (Finset.mem_insert_self z s),
        ih fun w hw => hf w (Finset.mem_insert_of_mem hw), mul_zero, mul_zero, add_zero]
  obtain ⟨a, ha, -⟩ := hy x
  rw [ha]
  refine hsum _ _ fun I _ => ?_
  rw [hmul, hfrob, hprod _ _ fun i _ => hpowz _ _ (h0 i), mul_zero, mul_zero, add_zero]

end Desingularization.LogResolution.FiberSystems.PBasisVanishing

end VanishingOnPBasis

section DerivationAlong

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma coeff_single_one_mul {σ R : Type*} [CommRing R] (b : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single b 1) g + coeff (Finsupp.single b 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Function.Embedding.coe_prodMap, Prod.map, Function.Embedding.coeFn_mk, Finsupp.single_zero]
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

section
variable (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] {P : Type u} [Field P]

structure IsDerivationAlong (η : L →+* P) (Δ : L → P) : Prop where
  add : ∀ x y, Δ (x + y) = Δ x + Δ y
  mul : ∀ x y, Δ (x * y) = η x * Δ y + η y * Δ x
  alg : ∀ c : k, Δ (algebraMap k L c) = 0

variable {k}

lemma IsDerivationAlong.eq_zero_of_isSeparatingBasis (p : ℕ) [Fact p.Prime] [CharP k p] {η : L →+* P} {Δ : L → P}
    (h : IsDerivationAlong k η Δ) {n : ℕ} (y : Fin n → L)
    (hy : IsSeparatingBasis k y) (h0 : ∀ i, Δ (y i) = 0) (x : L) : Δ x = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact Desingularization.LogResolution.FiberSystems.PBasisVanishing.eq_zero_of_eq_zero_on_isPBasis p η Δ h.add h.mul y hy h0 x

end
section
variable {k : Type u} [Field k] {p : ℕ}

lemma coeff_single_one_C {σ R : Type*} [CommRing R] (b : σ) (c : R) :
    coeff (Finsupp.single b 1) (C c : MvPowerSeries σ R) = 0 := by
  classical
  rw [coeff_C, if_neg]
  intro h
  have := congrArg (fun J => J b) h
  simp at this

theorem det_linear_base_block_ne_zero [Fact p.Prime] [CharP k p] (hT : TaylorMapBound k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [Algebra k P] {n j : ℕ} (hj : j ≤ n) (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (hb : ∀ m : Fin j, t (Fin.castLE hj m) ∈ M) (η : K →ₐ[k] P)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (hc : ∀ h, constantCoeff (Φ h) = η h)
    (t' : Fin n → M) (ht' : IsSeparatingBasis k t') (hlin : jacobianAtOrigin (fun a => Φ (t' a)) ≠ 0)
    (hoff : ∀ (m : Fin j) (b : Fin n), j ≤ (b : ℕ) →
      coeff (Finsupp.single b 1) (Φ ⟨t (Fin.castLE hj m), hb m⟩) = 0) :
    (Matrix.of fun m b : Fin j =>
      coeff (Finsupp.single (Fin.castLE hj b) 1) (Φ ⟨t (Fin.castLE hj m), hb m⟩)).det ≠ 0 := by
  classical
  obtain ⟨T, hT0, hT1, -⟩ := hT K n t ht
  set ηM : M →+* P := ((η.comp M.val : M →ₐ[k] P) : M →+* P) with hηM
  set D : Fin n → M → P := fun b h => coeff (Finsupp.single b 1) (Φ h) with hD
  set A : Matrix (Fin n) (Fin n) P := Matrix.of fun a b => D b (t' a) with hA
  have hAd : IsUnit A.det := isUnit_iff_ne_zero.2 hlin
  have hDer : ∀ b, IsDerivationAlong k ηM (D b) := by
    intro b
    refine ⟨fun x y => by simp [hD], fun x y => ?_, fun c => ?_⟩
    · simp only [hD, map_mul, coeff_single_one_mul, hc, hηM]
      simp only [AlgHom.coe_comp, Function.comp_apply, IntermediateField.coe_val, RingHom.coe_coe]
      ring
    · simp only [hD, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact coeff_single_one_C _ _
  have key : ∀ m0 : Fin j, ∃ e : Fin n → P, ∀ m : Fin j,
      ∑ b, e b * D b ⟨t (Fin.castLE hj m), hb m⟩ = if m = m0 then 1 else 0 := by
    intro m0
    set δ : M → P := fun h => η (coeff (Finsupp.single (Fin.castLE hj m0) 1) (T (h : K))) with hδ
    have hδD : IsDerivationAlong k ηM δ := by
      refine ⟨fun x y => by simp [hδ], fun x y => ?_, fun c => ?_⟩
      · simp only [hδ, IntermediateField.coe_mul, map_mul, coeff_single_one_mul, hT0, hηM]
        simp only [AlgHom.coe_comp, Function.comp_apply, IntermediateField.coe_val, RingHom.coe_coe,
          map_add, map_mul]
        ring
      · simp only [hδ, IntermediateField.coe_algebraMap_apply, AlgHom.commutes,
          MvPowerSeries.algebraMap_apply]
        rw [coeff_single_one_C, map_zero]
    set r : Fin n → P := fun a => δ (t' a) with hr
    set e : Fin n → P := A⁻¹.mulVec r with he
    have hAe : A.mulVec e = r := by
      rw [he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAd, Matrix.one_mulVec]
    have hΔ : IsDerivationAlong k ηM (fun h => δ h - ∑ b, e b * D b h) := by
      refine ⟨fun x y => ?_, fun x y => ?_, fun c => ?_⟩
      · simp only [hδD.add, (hDer _).add, mul_add, Finset.sum_add_distrib]; ring
      · simp only [hδD.mul, (hDer _).mul, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
        have h1 : ∑ i, e i * (ηM x * D i y) = ∑ i, ηM x * (e i * D i y) :=
          Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i, e i * (ηM y * D i x) = ∑ i, ηM y * (e i * D i x) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2]; ring
      · simp only [hδD.alg, (hDer _).alg, mul_zero, Finset.sum_const_zero, sub_zero]
    refine ⟨e, fun m => ?_⟩
    have hz := hΔ.eq_zero_of_isSeparatingBasis p t' ht' (fun a => by
      have := congrFun hAe a
      simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply] at this
      simp only [hr] at this
      rw [← this]
      simp only [mul_comm, sub_self]) ⟨t (Fin.castLE hj m), hb m⟩
    rw [sub_eq_zero] at hz
    rw [← hz]
    have hcoef : coeff (Finsupp.single (Fin.castLE hj m0) 1) (T (t (Fin.castLE hj m))) =
        if m = m0 then 1 else 0 := by
      rw [hT1, map_add, coeff_single_one_C, zero_add, coeff_X]
      by_cases hm : m = m0
      · subst hm; simp
      · rw [if_neg hm, if_neg]
        intro h
        exact hm (Fin.castLE_injective hj (Finsupp.single_left_injective one_ne_zero h)).symm
    simp only [hδ]
    rw [hcoef]
    split_ifs <;> simp
  choose E hE using key
  set N := Matrix.of fun m b : Fin j =>
      coeff (Finsupp.single (Fin.castLE hj b) 1) (Φ ⟨t (Fin.castLE hj m), hb m⟩) with hN
  have hNE : N * Matrix.of (fun b m0 : Fin j => E m0 (Fin.castLE hj b)) = 1 := by
    ext m m0
    rw [Matrix.mul_apply, Matrix.one_apply, ← hE m0 m]
    simp only [hN, Matrix.of_apply]
    refine Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ _ ?_ ?_
    · intro b hbr
      have : j ≤ (b : ℕ) := by
        by_contra h
        exact hbr ⟨⟨b, by omega⟩, rfl⟩
      simp only [hD]
      rw [hoff m b this, mul_zero]
    · intro b; simp only [hD]; ring
  intro h0
  have := congrArg Matrix.det hNE
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end DerivationAlong

section PthRootSeriesExpansion

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R] {p : ℕ}

noncomputable def exponentOfFin (I : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma exponentOfFin_apply (I : σ → Fin p) (m : σ) : exponentOfFin I m = I m := by simp [exponentOfFin]

lemma prod_X_pow_eq_monomial (e : σ →₀ ℕ) : (∏ m, (X m : MvPowerSeries σ R) ^ e m) = monomial e 1 := by
  rw [monomial_one_eq, Finsupp.prod_fintype]
  intro
  simp

noncomputable def pthRootSeries (r : R → R) (I : σ → Fin p) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun J => r (coeff (exponentOfFin I + p • J) f)

lemma coeff_pthRootSeries (r : R → R) (I : σ → Fin p) (f : MvPowerSeries σ R) (J : σ →₀ ℕ) :
    coeff J (pthRootSeries r I f) = r (coeff (exponentOfFin I + p • J) f) := rfl

lemma eq_sum_monomial_mul_pthRootSeries_pow [Fact p.Prime] [CharP R p] (r : R → R) (hr : ∀ x, r x ^ p = x) (f : MvPowerSeries σ R) :
    f = ∑ I : σ → Fin p, monomial (exponentOfFin I) (1 : R) * pthRootSeries r I f ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : ExpChar R p := ExpChar.prime Fact.out
  ext K
  rw [map_sum]
  simp_rw [← map_frobenius_expand p hp, coeff_monomial_mul, coeff_map]
  let I0 : σ → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  rw [Finset.sum_eq_single I0]
  · have hle : exponentOfFin I0 ≤ K := fun m => by rw [exponentOfFin_apply]; exact Nat.mod_le _ _
    let J0 : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p
    have hK : K - exponentOfFin I0 = p • J0 := by
      ext m
      have hJ : J0 m = K m / p := by simp [J0]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, exponentOfFin_apply, Finsupp.smul_apply, smul_eq_mul,
        hJ, I0]
      have := Nat.div_add_mod (K m) p
      generalize p * (K m / p) = c at *
      omega
    have hK' : exponentOfFin I0 + p • J0 = K := by rw [← hK]; exact add_tsub_cancel_of_le hle
    rw [if_pos hle, hK, coeff_expand_smul, one_mul, coeff_pthRootSeries, hK', frobenius_def, hr]
  · intro I _ hI
    split_ifs with hle
    · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I0 m := by
        by_contra h
        push Not at h
        exact hI (funext h)
      have hnd : ¬ p ∣ (K - exponentOfFin I) m := by
        intro hd
        have hIm : (I m : ℕ) ≤ K m := by have := hle m; rwa [exponentOfFin_apply] at this
        rw [Finsupp.coe_tsub, Pi.sub_apply, exponentOfFin_apply] at hd
        have hmod := (Nat.modEq_iff_dvd' hIm).mpr hd
        apply hm
        apply Fin.ext
        show (I m : ℕ) = K m % p
        rw [← hmod, Nat.mod_eq_of_lt (I m).isLt]
      rw [coeff_expand_of_not_dvd p hp _ hnd, map_zero, mul_zero]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {A E : Type*} [CommRing A] [CommRing E] (ψ : A →+* E) (D : A →+ E)

lemma map_one_eq_zero_of_leibniz (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x) : D 1 = 0 := by
  have h := hD 1 1
  rw [one_mul (1 : A), map_one ψ, one_mul] at h
  linear_combination -h

lemma map_pow_succ_of_leibniz (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x) (x : A) (n : ℕ) :
    D (x ^ (n + 1)) = ((n + 1 : ℕ) : E) * ψ x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hD, ih, map_pow]
    push_cast
    ring

lemma map_pow_char_eq_zero_of_leibniz {p : ℕ} [CharP E p] (hp : p ≠ 0) (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x)
    (x : A) : D (x ^ p) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [map_pow_succ_of_leibniz ψ D hD, CharP.cast_eq_zero, zero_mul, zero_mul]

lemma map_prod_pow_eq_zero_of_leibniz {ι : Type*} (s : Finset ι) (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x)
    (u : ι → A) (hu : ∀ m, D (u m) = 0) (e : ι → ℕ) : D (∏ m ∈ s, u m ^ e m) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simpa using map_one_eq_zero_of_leibniz ψ D hD
  | cons a s ha ih =>
    rw [Finset.prod_cons, hD, ih, mul_zero, zero_add]
    cases h : e a with
    | zero => simp [map_one_eq_zero_of_leibniz ψ D hD]
    | succ n => rw [map_pow_succ_of_leibniz ψ D hD, hu, mul_zero, mul_zero]

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end PthRootSeriesExpansion

section LinearTaylorCoefficient

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]

lemma charP_field (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) : CharP G.E p :=
  charP_of_injective_ringHom (f := G.ψ.comp (algebraMap P G.O)) (RingHom.injective _) p

theorem taylor_embedding_algebraMap (hac : IsAlgClosed P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : P) :
    G.taylor (G.ψ (algebraMap P G.O x)) = C (G.ψ (algebraMap P G.O x)) := by
  have hp := (Fact.out : p.Prime)
  have : CharP G.E p := charP_field G
  have : ExpChar G.E p := ExpChar.prime hp
  classical
  ext K
  by_cases hK : K = 0
  · subst hK
    rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h; push Not at h; exact hK (Finsupp.ext h)
    have hlt : K i < p ^ K i := Nat.lt_pow_self hp.one_lt
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos (K i))
    rw [coeff_C, if_neg hK, ← hy, map_pow, map_pow, map_pow,
      ← map_iterateFrobenius_expand p hp.ne_zero, coeff_map,
      coeff_expand_of_not_dvd _ _ _ (i := i) (fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h)
        (not_le.2 hlt)), map_zero]

noncomputable def linearTaylorCoeff (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) : G.O →+ G.E :=
  AddMonoidHom.mk' (fun F => coeff (Finsupp.single b 1) (G.taylor (G.ψ F))) (by intro x y; simp)

noncomputable def partialDeriv (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) (F : G.O) : G.O :=
  ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv ((G.O_eq _).1 F.2) b)⟩

noncomputable def partialDerivToField (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) : G.O →+ G.E :=
  AddMonoidHom.mk' (fun F => G.ψ (partialDeriv G b F)) (by
    intro x y; rw [← map_add]; congr 1; apply Subtype.ext
    simp only [partialDeriv, Subalgebra.coe_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add])

lemma linearTaylorCoeff_mul (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) (x y : G.O) :
    linearTaylorCoeff G b (x * y) = G.ψ x * linearTaylorCoeff G b y + G.ψ y * linearTaylorCoeff G b x := by
  simp only [linearTaylorCoeff, AddMonoidHom.mk'_apply, map_mul, coeff_single_one_mul, G.constantCoeff_taylor]; ring

lemma partialDerivToField_mul (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) (x y : G.O) :
    partialDerivToField G b (x * y) = G.ψ x * partialDerivToField G b y + G.ψ y * partialDerivToField G b x := by
  simp only [partialDerivToField, AddMonoidHom.mk'_apply]
  rw [← map_mul, ← map_mul, ← map_add]; congr 1; apply Subtype.ext
  simp only [partialDeriv, Subalgebra.coe_mul, Subalgebra.coe_add]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma linearTaylorCoeff_coordinate (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b m : Fin j) : linearTaylorCoeff G b (G.u m) = partialDerivToField G b (G.u m) := by
  classical
  simp only [linearTaylorCoeff, partialDerivToField, AddMonoidHom.mk'_apply, G.taylor_coordinate, map_add, coeff_single_one_C, zero_add, coeff_X]
  by_cases h : b = m
  · subst h
    rw [if_pos rfl, ← map_one G.ψ]; congr 1; apply Subtype.ext
    simp only [partialDeriv, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, MvPowerSeries.pderiv_X_self, OneMemClass.coe_one]
  · rw [if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e)), ← map_zero G.ψ]
    congr 1; apply Subtype.ext
    simp only [partialDeriv, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, MvPowerSeries.pderiv_X_of_ne (Ne.symm h),
      ZeroMemClass.coe_zero]

lemma exists_sum_coordinate_pow_mul_pow_char (hac : IsAlgClosed P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (F : G.O) :
    ∃ g : (Fin j → Fin p) → G.O, F = ∑ I, (∏ m, G.u m ^ (I m : ℕ)) * g I ^ p := by
  have hp := (Fact.out : p.Prime)
  have hex : ∀ x : P, ∃ y, y ^ p = x := fun x => IsAlgClosed.exists_pow_nat_eq x hp.pos
  choose r hr using hex
  have hrn : ∀ x, ‖r x‖ ≤ max 1 ‖x‖ := by
    intro x
    by_cases h1 : ‖r x‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      calc ‖r x‖ ≤ ‖r x‖ ^ p := le_self_pow₀ (le_of_lt (not_le.1 h1)) hp.ne_zero
        _ = ‖x‖ := by rw [← norm_pow, hr]
  obtain ⟨Cb, hCb⟩ := (G.O_eq F).1 F.2
  refine ⟨fun I => ⟨pthRootSeries r I (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 ⟨max 1 Cb, fun J => ?_⟩⟩, ?_⟩
  · rw [coeff_pthRootSeries]; exact (hrn _).trans (max_le_max le_rfl (hCb _))
  · apply Subtype.ext
    push_cast
    simp only [G.u_eq]
    conv_lhs => rw [eq_sum_monomial_mul_pthRootSeries_pow r hr (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← prod_X_pow_eq_monomial]
    simp only [exponentOfFin_apply]

theorem coeff_single_taylor_embedding (hac : IsAlgClosed P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (F : G.O) (b : Fin j)
    (hF : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ G.O) :
    coeff (Finsupp.single b 1) (G.taylor (G.ψ F)) = G.ψ ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hF⟩ := by
  have hp := (Fact.out : p.Prime)
  have : CharP G.E p := charP_field G
  let D : G.O →+ G.E := linearTaylorCoeff G b - partialDerivToField G b
  have hD : ∀ x y, D (x * y) = G.ψ x * D y + G.ψ y * D x := by
    intro x y
    simp only [D, AddMonoidHom.sub_apply, linearTaylorCoeff_mul, partialDerivToField_mul]; ring
  have hu : ∀ m, D (G.u m) = 0 := by
    intro m; simp only [D, AddMonoidHom.sub_apply, linearTaylorCoeff_coordinate, sub_self]
  obtain ⟨g, hg⟩ := exists_sum_coordinate_pow_mul_pow_char hac G F
  have h0 : D F = 0 := by
    rw [hg, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [hD, map_prod_pow_eq_zero_of_leibniz G.ψ D _ hD _ hu, map_pow_char_eq_zero_of_leibniz G.ψ D hp.ne_zero hD, mul_zero, mul_zero, add_zero]
  have : linearTaylorCoeff G b F = partialDerivToField G b F := sub_eq_zero.1 h0
  exact this

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end LinearTaylorCoefficient
