module

public import Desingularization.LogResolution.StableChartRefinement.InversePoint
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables

@[expose] public section

section LaurentMonomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable def laurentMonomial (Z : GaussExtension Y) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) : Ω :=
  (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l

theorem nnnorm_variables (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : ‖allGaussVars Z l‖₊ = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) l :=
  (isGaussTuple_variables Z).1 l

theorem variables_ne_zero (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : allGaussVars Z l ≠ 0 := by
  intro h
  have h1 := nnnorm_variables Z l
  rw [h, nnnorm_zero] at h1
  revert h1
  refine Fin.cases ?_ (fun j => ?_) l
  · simp only [Fin.cons_zero]; exact fun h => (ne_of_lt Y.ru_pos) h
  · simp only [Fin.cons_succ]; exact fun h => (ne_of_lt (Z.r_mem j).1) h

theorem secondChart_monomialCoords_ne_zero (j : Fin X.C₂.r) : X.C₂.x j ≠ 0 := X.C₂.valIndep.1 j

theorem laurentMonomial_mul (Z : GaussExtension Y) (α α' : Fin X.C₂.r → ℤ) (β β' : Fin (Z.m + 1) → ℤ) :
    laurentMonomial Z α β * laurentMonomial Z α' β' = laurentMonomial Z (α + α') (β + β') := by
  have h1 : ∏ j, X.C₂.x j ^ (α + α') j = (∏ j, X.C₂.x j ^ α j) * ∏ j, X.C₂.x j ^ α' j := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (secondChart_monomialCoords_ne_zero j) _ _)
  have h2 : ∏ l, allGaussVars Z l ^ (β + β') l = (∏ l, allGaussVars Z l ^ β l) * ∏ l, allGaussVars Z l ^ β' l := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun l _ => zpow_add₀ (variables_ne_zero Z l) _ _)
  simp only [laurentMonomial]; rw [h1, h2]; ring

theorem laurentMonomial_zero_zero (Z : GaussExtension Y) : laurentMonomial Z 0 0 = 1 := by simp [laurentMonomial]

theorem nnnorm_prod_zpow_monomialCoords (α : Fin X.C₂.r → ℤ) : ‖∏ j, X.C₂.x j ^ α j‖₊ = ∏ j, normValuation Ω (X.C₂.x j) ^ α j := by
  rw [nnnorm_prod]; simp_rw [nnnorm_zpow]; rfl

theorem laurentMonomial_exponent_eq_of_norm_eq_one (Z : GaussExtension Y) {α α' : Fin X.C₂.r → ℤ} {β : Fin (Z.m + 1) → ℤ}
    (h : ‖laurentMonomial Z α β‖ = 1) (h' : ‖laurentMonomial Z α' β‖ = 1) : α = α' := by
  have hv : ‖∏ l, allGaussVars Z l ^ β l‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (variables_ne_zero Z l))
  simp only [laurentMonomial, norm_mul] at h h'
  have e : ‖∏ j, X.C₂.x j ^ α j‖ = ‖∏ j, X.C₂.x j ^ α' j‖ :=
    mul_right_cancel₀ hv (h.trans h'.symm)
  have e' : ‖∏ j, X.C₂.x j ^ α j‖₊ = ‖∏ j, X.C₂.x j ^ α' j‖₊ := NNReal.eq (by simpa using e)
  rw [nnnorm_prod_zpow_monomialCoords, nnnorm_prod_zpow_monomialCoords] at e'
  have hx0 : ∀ j, normValuation Ω (X.C₂.x j) ≠ 0 := fun j => by
    rw [normValuation_eq_nnnorm]; exact nnnorm_ne_zero_iff.2 (secondChart_monomialCoords_ne_zero j)
  have key : ∏ j, normValuation Ω (X.C₂.x j) ^ (α - α') j = 1 := by
    simp_rw [Pi.sub_apply, zpow_sub₀ (hx0 _), div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, e']
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 (fun j _ => zpow_ne_zero _ (hx0 j)))
  exact sub_eq_zero.1 (X.C₂.valIndep.2 _ key)

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end LaurentMonomial

section LaurentMonomialSumNorm

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem secondChart_monomialCoords_mem (j : Fin X.C₂.r) : X.C₂.x j ∈ K := mem_of_mem_centerRing X.C₂ (X.C₂.x_mem j).1

theorem norm_coeff_le_norm_sum_laurentMonomial (Z : GaussExtension Y) (s : Finset Ω) (hs : ∀ z ∈ s, ‖z‖ = 1 ∧ ∃ α β, z = laurentMonomial Z α β)
    (c : Ω → Ω) (hc : ∀ z ∈ s, c z ∈ K) : ∀ z ∈ s, ‖c z‖ ≤ ‖∑ z ∈ s, c z * z‖ := by
  classical
  choose! α β hαβ using fun z hz => (hs z hz).2
  set N : ℕ := ∑ z ∈ s, ∑ l, (β z l).natAbs with hNdef
  have hN : ∀ z ∈ s, ∀ l, 0 ≤ β z l + N := by
    intro z hz l
    have h1 : (β z l).natAbs ≤ ∑ l, (β z l).natAbs :=
      Finset.single_le_sum (f := fun l => (β z l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : ∑ l, (β z l).natAbs ≤ N :=
      Finset.single_le_sum (f := fun z => ∑ l, (β z l).natAbs) (fun _ _ => Nat.zero_le _) hz
    have h3 : (-(β z l) : ℤ) ≤ ((β z l).natAbs : ℤ) := by omega
    have h4 : ((β z l).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1.trans h2
    omega
  let D : Ω → (Fin (Z.m + 1) →₀ ℕ) := fun z => Finsupp.equivFunOnFinite.symm (fun l => (β z l + N).toNat)
  have hDl : ∀ z ∈ s, ∀ l, ((D z l : ℕ) : ℤ) = β z l + N := fun z hz l => by
    show (((β z l + (N : ℤ)).toNat : ℕ) : ℤ) = β z l + N
    exact Int.toNat_of_nonneg (hN z hz l)
  have hDinj : ∀ z ∈ s, ∀ z' ∈ s, D z = D z' → z = z' := by
    intro z hz z' hz' hD
    have hb : β z = β z' := funext fun l => by
      have e1 := hDl z hz l; have e2 := hDl z' hz' l
      rw [hD] at e1; omega
    have h1 : ‖laurentMonomial Z (α z) (β z)‖ = 1 := by rw [← hαβ z hz]; exact (hs z hz).1
    have h2 : ‖laurentMonomial Z (α z') (β z)‖ = 1 := by rw [hb, ← hαβ z' hz']; exact (hs z' hz').1
    rw [hαβ z hz, hαβ z' hz', laurentMonomial_exponent_eq_of_norm_eq_one Z h1 h2, hb]
  set V : Ω := ∏ l, allGaussVars Z l ^ N with hV
  have hterm : ∀ z ∈ s, (c z * ∏ j, X.C₂.x j ^ α z j) * ∏ l, allGaussVars Z l ^ (D z l) = c z * z * V := by
    intro z hz
    have e : ∏ l, allGaussVars Z l ^ (D z l) = (∏ l, allGaussVars Z l ^ β z l) * V := by
      rw [hV, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      rw [← zpow_natCast, hDl z hz l, zpow_add₀ (variables_ne_zero Z l), zpow_natCast]
    have hm : z = laurentMonomial Z (α z) (β z) := hαβ z hz
    have h2 : c z * z * V = c z * laurentMonomial Z (α z) (β z) * V := by rw [← hm]
    rw [e, h2, laurentMonomial]; ring
  let xa : Ω → K := fun z => if h : z ∈ s then ⟨c z * ∏ j, X.C₂.x j ^ α z j,
    mul_mem (hc z h) (prod_mem fun j _ => zpow_mem (secondChart_monomialCoords_mem j) _)⟩ else 0
  have hxa : ∀ z ∈ s, ((xa z : K) : Ω) = c z * ∏ j, X.C₂.x j ^ α z j := fun z hz => by
    simp only [xa, dif_pos hz]
  let P : MvPolynomial (Fin (Z.m + 1)) K := ∑ z ∈ s, MvPolynomial.monomial (D z) (xa z)
  have hev : MvPolynomial.eval₂ (K.val : K →+* Ω) (allGaussVars Z) P = (∑ z ∈ s, c z * z) * V := by
    rw [← MvPolynomial.coe_eval₂Hom, map_sum, Finset.sum_mul]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    show ((xa z : K) : Ω) * _ = _
    rw [hxa z hz]; exact hterm z hz
  intro z₀ hz₀
  have hco : P.coeff (D z₀) = xa z₀ := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single z₀ (fun z hz hne => if_neg (fun h => hne (hDinj z hz z₀ hz₀ h)))
      (fun h => absurd hz₀ h), if_pos rfl]
  have hG := (isGaussTuple_variables Z).2 P (D z₀)
  rw [hco, hev] at hG
  have hlhs : (normValuation Ω) (K.val (xa z₀)) * ∏ i, (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ^ (D z₀ i) =
      ‖c z₀ * z₀ * V‖₊ := by
    rw [← hterm z₀ hz₀, nnnorm_mul, nnnorm_prod]
    simp_rw [nnnorm_pow, nnnorm_variables]
    rw [← hxa z₀ hz₀]; rfl
  rw [hlhs, normValuation_eq_nnnorm, nnnorm_mul, nnnorm_mul, nnnorm_mul] at hG
  have hz1 : ‖z₀‖₊ = 1 := NNReal.eq (by simpa using (hs z₀ hz₀).1)
  rw [hz1, mul_one] at hG
  have hV0 : ‖V‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 (fun l _ => pow_ne_zero _ (variables_ne_zero Z l)))
  have := le_of_mul_le_mul_right hG (pos_iff_ne_zero.2 hV0)
  exact_mod_cast this

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end LaurentMonomialSumNorm

section NormOneMonomials

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def normOneMonomials (Z : GaussExtension Y) : Set Ω := {z | ‖z‖ = 1 ∧ ∃ α β, z = laurentMonomial Z α β}

theorem one_mem_normOneMonomials (Z : GaussExtension Y) : (1 : Ω) ∈ normOneMonomials Z := ⟨norm_one, 0, 0, (laurentMonomial_zero_zero Z).symm⟩

theorem mul_mem_normOneMonomials (Z : GaussExtension Y) {z z' : Ω} (h : z ∈ normOneMonomials Z) (h' : z' ∈ normOneMonomials Z) : z * z' ∈ normOneMonomials Z := by
  obtain ⟨h1, α, β, rfl⟩ := h
  obtain ⟨h1', α', β', rfl⟩ := h'
  exact ⟨by rw [norm_mul, h1, h1', one_mul], α + α', β + β', laurentMonomial_mul Z α α' β β'⟩

theorem exists_finsupp_sum_normOneMonomials_of_mem_adjoin (Z : GaussExtension Y) (A₂ : Subalgebra k Ω) (Z₁ : Set Ω) (hZ₁ : Z₁ ⊆ normOneMonomials Z) :
    ∀ g ∈ Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁), ∃ f : Ω →₀ Ω, (∀ z, f z ≠ 0 → z ∈ normOneMonomials Z) ∧ (∀ z, f z ∈ A₂) ∧
      g = f.sum (fun z a => a * z) := by
  classical
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · refine ⟨Finsupp.single 1 x, fun z hz => ?_, fun z => ?_, ?_⟩
      · rw [Finsupp.single_apply] at hz
        split_ifs at hz with h
        · rw [← h]; exact one_mem_normOneMonomials Z
        · exact absurd rfl hz
      · rw [Finsupp.single_apply]; split_ifs
        · exact hx
        · exact zero_mem _
      · rw [Finsupp.sum_single_index (by simp), mul_one]
    · refine ⟨Finsupp.single x 1, fun z hz => ?_, fun z => ?_, ?_⟩
      · rw [Finsupp.single_apply] at hz
        split_ifs at hz with h
        · rw [← h]; exact hZ₁ hx
        · exact absurd rfl hz
      · rw [Finsupp.single_apply]; split_ifs
        · exact one_mem _
        · exact zero_mem _
      · rw [Finsupp.sum_single_index (by simp), one_mul]
  | algebraMap r =>
    refine ⟨Finsupp.single 1 (algebraMap k Ω r), fun z hz => ?_, fun z => ?_, ?_⟩
    · rw [Finsupp.single_apply] at hz
      split_ifs at hz with h
      · rw [← h]; exact one_mem_normOneMonomials Z
      · exact absurd rfl hz
    · rw [Finsupp.single_apply]; split_ifs
      · exact A₂.algebraMap_mem r
      · exact zero_mem _
    · rw [Finsupp.sum_single_index (by simp), mul_one]
  | add x y _ _ hx hy =>
    obtain ⟨f₁, h₁, v₁, rfl⟩ := hx
    obtain ⟨f₂, h₂, v₂, rfl⟩ := hy
    refine ⟨f₁ + f₂, fun z hz => ?_, fun z => add_mem (v₁ z) (v₂ z), ?_⟩
    · rw [Finsupp.add_apply] at hz
      by_cases h : f₁ z = 0
      · rw [h, zero_add] at hz; exact h₂ z hz
      · exact h₁ z h
    · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  | mul x y _ _ hx hy =>
    obtain ⟨f₁, h₁, v₁, rfl⟩ := hx
    obtain ⟨f₂, h₂, v₂, rfl⟩ := hy
    refine ⟨f₁.sum (fun z a => f₂.sum (fun z' b => Finsupp.single (z * z') (a * b))), fun w hw => ?_, fun w => ?_, ?_⟩
    · rw [Finsupp.sum_apply, Finsupp.sum] at hw
      obtain ⟨z, hz, hz0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      rw [Finsupp.sum_apply, Finsupp.sum] at hz0
      obtain ⟨z', hz', hz0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz0
      rw [Finsupp.single_apply] at hz0'
      split_ifs at hz0' with he
      · rw [← he]
        exact mul_mem_normOneMonomials Z (h₁ z (Finsupp.mem_support_iff.1 hz)) (h₂ z' (Finsupp.mem_support_iff.1 hz'))
      · exact absurd rfl hz0'
    · rw [Finsupp.sum_apply, Finsupp.sum]
      refine Subalgebra.sum_mem _ (fun z _ => ?_)
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Subalgebra.sum_mem _ (fun z' _ => ?_)
      rw [Finsupp.single_apply]; split_ifs
      · exact mul_mem (v₁ z) (v₂ z')
      · exact zero_mem _
    · rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      rw [Finsupp.sum_mul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      dsimp only
      rw [Finsupp.sum_sum_index (h := fun z a => a * z) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.mul_sum]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      dsimp only
      rw [Finsupp.sum_single_index (h := fun z a => a * z) (zero_mul _)]; ring

theorem norm_coeff_lt_one_of_norm_sum_lt_one (Z : GaussExtension Y) (A₂ : Subalgebra k Ω) (hA : ∀ x ∈ A₂, x ∈ K) (f : Ω →₀ Ω)
    (hf : ∀ z, f z ≠ 0 → z ∈ normOneMonomials Z) (hv : ∀ z, f z ∈ A₂) (hg : ‖f.sum (fun z a => a * z)‖ < 1) :
    ∀ z, ‖f z‖ < 1 := by
  classical
  intro z
  by_cases hz : f z = 0
  · rw [hz, norm_zero]; exact one_pos
  have := norm_coeff_le_norm_sum_laurentMonomial Z f.support (fun z hz' => hf z (Finsupp.mem_support_iff.1 hz')) f
    (fun z _ => hA _ (hv z)) z (Finsupp.mem_support_iff.2 hz)
  exact lt_of_le_of_lt this hg

theorem exists_sub_div_mem_of_mem_adjoin (A₂ : Subalgebra k Ω) (Z₁ G : Set Ω) (S : Subalgebra k Ω) (hS1 : ∀ f ∈ S, ‖f‖ ≤ 1) (μ : Ω)
    (hAS : Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁) ≤ S)
    (hG : ∀ x ∈ G, x ∈ (A₂ : Set Ω) ∪ Z₁ ∨ (x ∈ S ∧ x / μ ∈ S ∧ ‖x‖ < 1)) :
    ∀ g ∈ Algebra.adjoin k G, g ∈ S ∧ ∃ g₀ ∈ Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁), (g - g₀) / μ ∈ S ∧ ‖g - g₀‖ < 1 := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hG x hx with h | ⟨h1, h2, h3⟩
    · exact ⟨hAS (Algebra.subset_adjoin h), x, Algebra.subset_adjoin h, by simp, by simp⟩
    · exact ⟨h1, 0, zero_mem _, by simpa using h2, by simpa using h3⟩
  | algebraMap r =>
    exact ⟨S.algebraMap_mem r, algebraMap k Ω r, Subalgebra.algebraMap_mem _ r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨hxS, x₀, hx₀, hx1, hx2⟩ := hx
    obtain ⟨hyS, y₀, hy₀, hy1, hy2⟩ := hy
    refine ⟨add_mem hxS hyS, x₀ + y₀, add_mem hx₀ hy₀, ?_, ?_⟩
    · have e : (x + y - (x₀ + y₀)) / μ = (x - x₀) / μ + (y - y₀) / μ := by ring
      rw [e]; exact add_mem hx1 hy1
    · have e : x + y - (x₀ + y₀) = (x - x₀) + (y - y₀) := by ring
      rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx2 hy2)
  | mul x y _ _ hx hy =>
    obtain ⟨hxS, x₀, hx₀, hx1, hx2⟩ := hx
    obtain ⟨hyS, y₀, hy₀, hy1, hy2⟩ := hy
    have hx₀S := hAS hx₀
    refine ⟨mul_mem hxS hyS, x₀ * y₀, mul_mem hx₀ hy₀, ?_, ?_⟩
    · have e : (x * y - x₀ * y₀) / μ = (x - x₀) / μ * y + x₀ * ((y - y₀) / μ) := by ring
      rw [e]; exact add_mem (mul_mem hx1 hyS) (mul_mem hx₀S hy1)
    · have e : x * y - x₀ * y₀ = (x - x₀) * y + x₀ * (y - y₀) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hS1 _ hyS)) hx2
      · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS1 _ hx₀S)) hy2

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end NormOneMonomials

section UnitTimesMonomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsUnitTimesMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) (z : Ω) : Prop :=
  ∃ U, U ∈ S ∧ ‖U‖ = 1 ∧ ∃ e : Fin C.r → ℤ, z = U * ∏ l, C.x l ^ e l

section
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω)

theorem IsUnitTimesMonomial.of_mem_of_norm_eq_one {U : Ω} (hU : U ∈ S) (h1 : ‖U‖ = 1) : IsUnitTimesMonomial C S U := ⟨U, hU, h1, 0, by simp⟩

theorem IsUnitTimesMonomial.mul {z z' : Ω} (h : IsUnitTimesMonomial C S z) (h' : IsUnitTimesMonomial C S z') : IsUnitTimesMonomial C S (z * z') := by
  obtain ⟨U, hU, h1, e, rfl⟩ := h
  obtain ⟨U', hU', h1', e', rfl⟩ := h'
  refine ⟨U * U', mul_mem hU hU', by rw [norm_mul, h1, h1', one_mul], e + e', ?_⟩
  have hsplit : ∏ l, C.x l ^ (e + e') l = (∏ l, C.x l ^ e l) * ∏ l, C.x l ^ e' l := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun l _ => zpow_add₀ (C.valIndep.1 l) _ _)
  rw [hsplit]
  ring

theorem IsUnitTimesMonomial.zpow (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {z : Ω} (h : IsUnitTimesMonomial C S z) (n : ℤ) : IsUnitTimesMonomial C S (z ^ n) := by
  obtain ⟨U, hU, h1, e, rfl⟩ := h
  have hUn : U ^ n ∈ S := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]
      exact pow_mem hU m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_mem (hinv U hU h1) m
  refine ⟨U ^ n, hUn, by rw [norm_zpow, h1, one_zpow], fun l => e l * n, ?_⟩
  rw [mul_zpow, ← Finset.prod_zpow]
  congr 1
  exact Finset.prod_congr rfl (fun l _ => (zpow_mul _ _ _).symm)

theorem IsUnitTimesMonomial.prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsUnitTimesMonomial C S (f i)) : IsUnitTimesMonomial C S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact IsUnitTimesMonomial.of_mem_of_norm_eq_one C S (one_mem S) norm_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact IsUnitTimesMonomial.mul C S (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsUnitTimesMonomial.mem_of_norm_eq_one {z : Ω} (h : IsUnitTimesMonomial C S z) (hz : ‖z‖ = 1) : z ∈ S := by
  obtain ⟨U, hU, h1, e, rfl⟩ := h
  rw [norm_mul, h1, one_mul] at hz
  have hz' : ∏ l, normValuation Ω (C.x l) ^ e l = 1 := by
    have h2 : ‖∏ l, C.x l ^ e l‖₊ = 1 := NNReal.eq (by simpa using hz)
    rw [nnnorm_prod] at h2
    simp_rw [nnnorm_zpow] at h2
    exact h2
  have he := C.valIndep.2 e hz'
  subst he
  simpa using hU

end

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitTimesMonomial
