module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

section Homogenize

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Homogenization

variable {e : ℕ}

def totalDegree (d : Fin (e + 1) →₀ ℕ) : ℕ := ∑ i, d i

noncomputable def homogenizeExponent (N : ℕ) (d : Fin (e + 1) →₀ ℕ) : Fin (e + 1) →₀ ℕ :=
  Finsupp.update d 0 (N - totalDegree d)

theorem totalDegree_eq_add_sum (d : Fin (e + 1) →₀ ℕ) : totalDegree d = d 0 + ∑ k : Fin e, d k.succ := by
  simp [totalDegree, Fin.sum_univ_succ]

theorem homogenizeExponent_zero (N : ℕ) (d : Fin (e + 1) →₀ ℕ) : homogenizeExponent N d 0 = N - totalDegree d := by
  simp [homogenizeExponent]

theorem homogenizeExponent_succ (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (k : Fin e) : homogenizeExponent N d k.succ = d k.succ := by
  simp [homogenizeExponent, Fin.succ_ne_zero]

theorem totalDegree_homogenizeExponent (N : ℕ) (d : Fin (e + 1) →₀ ℕ) : totalDegree (homogenizeExponent N d) = N - totalDegree d + ∑ k : Fin e, d k.succ := by
  rw [totalDegree_eq_add_sum, homogenizeExponent_zero]; simp only [homogenizeExponent_succ]

theorem totalDegree_homogenizeExponent_le (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (h : totalDegree d ≤ N) : totalDegree (homogenizeExponent N d) ≤ N := by
  have := totalDegree_eq_add_sum d; rw [totalDegree_homogenizeExponent]; omega

theorem homogenizeExponent_homogenizeExponent (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (h : totalDegree d ≤ N) : homogenizeExponent N (homogenizeExponent N d) = d := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [homogenizeExponent_zero, totalDegree_homogenizeExponent]; have := totalDegree_eq_add_sum d; omega
  · rw [homogenizeExponent_succ, homogenizeExponent_succ]

theorem eq_of_homogenizeExponent_eq (N : ℕ) {d d' : Fin (e + 1) →₀ ℕ} (h : totalDegree d ≤ N) (h' : totalDegree d' ≤ N)
    (hh : homogenizeExponent N d = homogenizeExponent N d') : d = d' := by
  rw [← homogenizeExponent_homogenizeExponent N d h, hh, homogenizeExponent_homogenizeExponent N d' h']

theorem totalDegree_le_of_mem_support {κ : Type u} [CommRing κ] {P : MvPolynomial (Fin (e + 1)) κ}
    {d : Fin (e + 1) →₀ ℕ} (h : d ∈ P.support) : totalDegree d ≤ P.totalDegree := by
  have := le_totalDegree h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

section
variable {F : Type u} [Field F] (x0 : F) (xs : Fin e → F)

noncomputable def invertedFirstValues : Fin (e + 1) → F := Fin.cons x0⁻¹ (fun k => xs k / x0)

def consValues : Fin (e + 1) → F := Fin.cons x0 xs

theorem prod_consValues_pow_homogenizeExponent (hx0 : x0 ≠ 0) (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (h : totalDegree d ≤ N) :
    ∏ i, consValues x0 xs i ^ homogenizeExponent N d i = x0 ^ N * ∏ i, invertedFirstValues x0 xs i ^ d i := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [consValues, invertedFirstValues, Fin.cons_zero, Fin.cons_succ, homogenizeExponent_zero, homogenizeExponent_succ, div_pow, inv_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hd := totalDegree_eq_add_sum d
  have hN : N = (N - totalDegree d) + d 0 + ∑ k : Fin e, d k.succ := by omega
  conv_rhs => rw [hN]
  have h1 : x0 ^ d 0 ≠ 0 := pow_ne_zero _ hx0
  have h2 : x0 ^ (∑ k : Fin e, d k.succ) ≠ 0 := pow_ne_zero _ hx0
  rw [pow_add, pow_add]
  field_simp

end

section
variable {κ : Type u} [Field κ] {F : Type u} [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F]

noncomputable def firstVar (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] : F :=
  algebraMap (MvPolynomial (Fin (e + 1)) κ) F (X 0)

noncomputable def succVars (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] :
    Fin e → F := fun k => algebraMap (MvPolynomial (Fin (e + 1)) κ) F (X k.succ)

noncomputable def constantsMap (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] :
    κ →+* F := (algebraMap (MvPolynomial (Fin (e + 1)) κ) F).comp C

noncomputable def invertFirstVarHom (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] :
    MvPolynomial (Fin (e + 1)) κ →+* F := eval₂Hom (constantsMap e κ F) (invertedFirstValues (firstVar e κ F) (succVars e κ F))

noncomputable def homogenize (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) : MvPolynomial (Fin (e + 1)) κ :=
  ∑ d ∈ P.support, monomial (homogenizeExponent N d) (P.coeff d)

theorem algebraMap_eq_eval₂Hom : (algebraMap (MvPolynomial (Fin (e + 1)) κ) F : MvPolynomial (Fin (e + 1)) κ →+* F) =
    eval₂Hom (constantsMap e κ F) (consValues (firstVar e κ F) (succVars e κ F)) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [constantsMap]
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [consValues, firstVar]
    · simp [consValues, succVars]

theorem algebraMap_monomial (a : Fin (e + 1) →₀ ℕ) (c : κ) :
    algebraMap (MvPolynomial (Fin (e + 1)) κ) F (monomial a c) =
      constantsMap e κ F c * ∏ i, consValues (firstVar e κ F) (succVars e κ F) i ^ a i := by
  rw [algebraMap_eq_eval₂Hom, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem invertFirstVarHom_monomial (a : Fin (e + 1) →₀ ℕ) (c : κ) :
    invertFirstVarHom e κ F (monomial a c) = constantsMap e κ F c * ∏ i, invertedFirstValues (firstVar e κ F) (succVars e κ F) i ^ a i := by
  rw [invertFirstVarHom, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

variable (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (e + 1)) κ) F))
include hinj

theorem firstVar_ne_zero : firstVar e κ F ≠ 0 := by
  rw [firstVar, map_ne_zero_iff _ hinj]; exact X_ne_zero _

theorem algebraMap_homogenize (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N) :
    algebraMap _ F (homogenize N P) = firstVar e κ F ^ N * invertFirstVarHom e κ F P := by
  conv_rhs => rw [as_sum P]
  rw [homogenize, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [algebraMap_monomial, invertFirstVarHom_monomial, prod_consValues_pow_homogenizeExponent _ _ (firstVar_ne_zero hinj) N d ((totalDegree_le_of_mem_support hd).trans h)]
  ring

theorem invertFirstVarHom_homogenize_mul_firstVar_pow (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N) :
    invertFirstVarHom e κ F (homogenize N P) * firstVar e κ F ^ N = algebraMap _ F P := by
  conv_rhs => rw [as_sum P]
  rw [homogenize, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := (totalDegree_le_of_mem_support hd).trans h
  rw [algebraMap_monomial, invertFirstVarHom_monomial, ← homogenizeExponent_homogenizeExponent N d hd',
    prod_consValues_pow_homogenizeExponent _ _ (firstVar_ne_zero hinj) N (homogenizeExponent N d) (totalDegree_homogenizeExponent_le N d hd'), homogenizeExponent_homogenizeExponent N d hd']
  ring

omit hinj in
theorem totalDegree_homogenize_le (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N) :
    (homogenize N P).totalDegree ≤ N := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have := (totalDegree_le_of_mem_support hd).trans h
  refine (totalDegree_monomial_le _ _).trans ?_
  have := totalDegree_homogenizeExponent N d
  have hd' := totalDegree_eq_add_sum d
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  change totalDegree (homogenizeExponent N d) ≤ N
  omega

omit hinj in
theorem coeff_homogenize (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N)
    (d : Fin (e + 1) →₀ ℕ) (hd : d ∈ P.support) : (homogenize N P).coeff (homogenizeExponent N d) = P.coeff d := by
  classical
  rw [homogenize, coeff_sum]
  rw [Finset.sum_eq_single d]
  · rw [coeff_monomial, if_pos rfl]
  · intro d' hd' hne
    rw [coeff_monomial, if_neg]
    intro hh
    exact hne (eq_of_homogenizeExponent_eq N ((totalDegree_le_of_mem_support hd').trans h) ((totalDegree_le_of_mem_support hd).trans h) hh)
  · intro hn; exact absurd hd hn

omit hinj in
theorem eq_zero_of_homogenize_eq_zero (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N)
    (hq : homogenize N P = 0) : P = 0 := by
  ext d
  by_cases hd : d ∈ P.support
  · rw [← coeff_homogenize N P h d hd, hq, AddMonoidAlgebra.coeff_zero]
    rfl
  · rw [notMem_support_iff.1 hd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem invertFirstVarHom_injective : Function.Injective (invertFirstVarHom e κ F) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply eq_zero_of_homogenize_eq_zero P.totalDegree P le_rfl
  apply hinj
  rw [algebraMap_homogenize hinj _ P le_rfl, hP, mul_zero, map_zero]

end

end Desingularization.NonarchimedeanAnalysis.Homogenization

end Homogenize

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Homogenization

theorem isFractionRing_of_injective_of_forall_eq_div {R F : Type u} [CommRing R] [IsDomain R] [Field F] (ψ : R →+* F)
    (hinj : Function.Injective ψ) (hsurj : ∀ z : F, ∃ a b, z = ψ a / ψ b) :
    @IsFractionRing R _ F _ ψ.toAlgebra := by
  let _ := ψ.toAlgebra
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 hinj
  exact IsFractionRing.of_field (R := R) (K := F) (surj := hsurj)

variable {e : ℕ} {κ : Type u} [Field κ] {F : Type u} [Field F]
  [Algebra (MvPolynomial (Fin (e + 1)) κ) F]

theorem invertFirstVarHom_X_zero : invertFirstVarHom e κ F (X 0) = (firstVar e κ F)⁻¹ := by
  simp [invertFirstVarHom, invertedFirstValues]

variable (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (e + 1)) κ) F))
include hinj

theorem algebraMap_eq_invertFirstVarHom_div (P : MvPolynomial (Fin (e + 1)) κ) :
    algebraMap _ F P = invertFirstVarHom e κ F (homogenize P.totalDegree P) / invertFirstVarHom e κ F (X 0 ^ P.totalDegree) := by
  rw [map_pow, invertFirstVarHom_X_zero, inv_pow, div_inv_eq_mul, invertFirstVarHom_homogenize_mul_firstVar_pow hinj _ P le_rfl]

theorem exists_eq_invertFirstVarHom_div [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F] (z : F) :
    ∃ a b, z = invertFirstVarHom e κ F a / invertFirstVarHom e κ F b := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (e + 1)) κ) z
  refine ⟨homogenize a.totalDegree a * X 0 ^ b.totalDegree, homogenize b.totalDegree b * X 0 ^ a.totalDegree, ?_⟩
  rw [algebraMap_eq_invertFirstVarHom_div hinj a, algebraMap_eq_invertFirstVarHom_div hinj b, map_mul, map_mul, div_div_div_eq]
  ring

theorem isFractionRing_invertFirstVarHom [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F] :
    @IsFractionRing _ _ F _ (invertFirstVarHom e κ F).toAlgebra :=
  isFractionRing_of_injective_of_forall_eq_div _ (invertFirstVarHom_injective hinj) (exists_eq_invertFirstVarHom_div hinj)

theorem totalDegree_le_of_algebraMap_eq_mul_firstVar_pow (c P : MvPolynomial (Fin (e + 1)) κ) (N : ℕ)
    (h : algebraMap _ F c = invertFirstVarHom e κ F P * firstVar e κ F ^ N) : c.totalDegree ≤ N := by
  by_cases hc : c = 0
  · simp [hc]
  set M := P.totalDegree
  have h1 := algebraMap_homogenize hinj M P le_rfl
  have h2 : c * X 0 ^ M = X 0 ^ N * homogenize M P := by
    apply hinj
    rw [map_mul, map_mul, h1, h, map_pow, map_pow, ← firstVar]
    ring
  have h3 := congrArg MvPolynomial.totalDegree h2
  rw [totalDegree_mul_of_isDomain hc (pow_ne_zero _ (X_ne_zero _)), totalDegree_X_pow] at h3
  have h4 := (totalDegree_mul (X 0 ^ N) (homogenize M P)).trans
    (add_le_add (totalDegree_X_pow (R := κ) (0 : Fin (e + 1)) N).le (totalDegree_homogenize_le M P le_rfl))
  omega

theorem exists_monic_eval₂_inv_firstVar_pow_mul_eq_zero {L : Type u} [Field L] [Algebra F L] [Algebra (MvPolynomial (Fin (e + 1)) κ) L]
    [IsScalarTower (MvPolynomial (Fin (e + 1)) κ) F L] (m : ℕ) (x : L)
    (g : Polynomial (MvPolynomial (Fin (e + 1)) κ)) (hg : g.Monic) (hx : Polynomial.aeval x g = 0)
    (hdeg : ∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) :
    ∃ P : Polynomial (MvPolynomial (Fin (e + 1)) κ), P.Monic ∧
      Polynomial.eval₂ ((algebraMap F L).comp (invertFirstVarHom e κ F)) (algebraMap F L (firstVar e κ F ^ m)⁻¹ * x) P = 0 := by
  set G := g.map (algebraMap (MvPolynomial (Fin (e + 1)) κ) F)
  have hG : G.Monic := hg.map _
  have hGx : Polynomial.eval₂ (algebraMap F L) x G = 0 := by
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]; exact hx
  set S := Polynomial.scaleRoots G (firstVar e κ F ^ m)⁻¹
  have hS : S.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_scaleRoots,
      Polynomial.coeff_scaleRoots_natDegree]; exact hG
  have hSx := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap F L) (s := (firstVar e κ F ^ m)⁻¹) hGx
  have hlift : S ∈ Polynomial.lifts (invertFirstVarHom e κ F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hnd : G.natDegree = g.natDegree := hg.natDegree_map _
    refine ⟨homogenize ((g.natDegree - i) * m) (g.coeff i), ?_⟩
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hnd]
    have := invertFirstVarHom_homogenize_mul_firstVar_pow hinj _ (g.coeff i) (hdeg i)
    rw [← this, inv_pow, ← pow_mul, mul_comm m]
    field_simp [pow_ne_zero _ (firstVar_ne_zero hinj)]
  obtain ⟨P, hP, -, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hS
  refine ⟨P, hPm, ?_⟩
  rw [← Polynomial.eval₂_map, hP]
  exact hSx

end Desingularization.NonarchimedeanAnalysis.Homogenization
