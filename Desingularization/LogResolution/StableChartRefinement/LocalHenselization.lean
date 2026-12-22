module

public import Desingularization.LogResolution.StableChartRefinement.StabilityHypotheses
public import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra

@[expose] public section

section PreservesBallNorms

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace StableToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def PreservesBallNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra k Ω) (h : Ω ≃ₐ[k] Ω) : Prop :=
  ∀ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S R₀.x π → ∃ π'' : S₀ →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S₀ R₀.x π'' ∧
    ∀ f ∈ A₀, ∀ (f' : S) (f₀ : S₀), (f' : Ω) = h f → (f₀ : Ω) = f → ‖π f'‖ = ‖π'' f₀‖

theorem normValuation_le_one_of_mem_centerRing {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : ∀ f ∈ C.R, normValuation Ω f ≤ 1 := by
  obtain ⟨κ, B, hB, hRB⟩ := C.aff
  intro f hf
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, -, h1, rfl⟩ := hf'
  rw [map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem normValuation_map_eq_monomialCoords {S₀ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (i : Fin r) (f : S₀) (hf : (f : Ω) = x i) : normValuation Ω (π f) = normValuation Ω (x i) := by
  have hlt := hb.2 i f hf
  rw [← hf] at hlt ⊢
  exact Valuation.map_eq_of_sub_lt _ hlt

theorem normValuation_map_eq_one_of_isInUnitBall {S₀ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (f : S₀) (hf : normValuation Ω (f : Ω) = 1) : normValuation Ω (π f) = 1 := by
  obtain ⟨θ, hθ, hθf⟩ := hb.1
  have hlt := (hθf f).trans_lt hθ
  rw [← hf] at hlt ⊢
  exact Valuation.map_eq_of_sub_lt _ hlt

theorem normValuation_map_le_one_of_isInUnitBall {S₀ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (f : S₀) (hf : normValuation Ω (f : Ω) ≤ 1) : normValuation Ω (π f) ≤ 1 := by
  obtain ⟨θ, hθ, hθf⟩ := hb.1
  have h1 := (hθf f).trans_lt hθ
  have hsplit : π f = (π f - f) + f := by ring
  rw [hsplit]
  exact (Valuation.map_add _ _ _).trans (max_le h1.le hf)

theorem normValuation_map_monomial_of_isInUnitBall {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (S₀ : Subalgebra k Ω) (hR : R₀.R ≤ S₀)
    (π : S₀ →ₐ[k] Ω) (hb : IsInUnitBall (normValuation Ω) S₀ R₀.x π) (μ : S₀) (hμ : R₀.IsMonomial (μ : Ω)) :
    normValuation Ω (π μ) = normValuation Ω (μ : Ω) := by
  obtain ⟨e, he, we, c, hc⟩ := hμ
  have hx0 : ∀ i, R₀.x i ≠ 0 := R₀.valIndep.1
  let xs : Fin R₀.r → S₀ := fun i => ⟨R₀.x i, hR (R₀.x_mem i).1⟩
  let es : S₀ := ⟨e, hR he⟩
  let pos : S₀ := ∏ i, xs i ^ (c i).toNat
  let neg : S₀ := ∏ i, xs i ^ (-c i).toNat
  have hpos : (pos : Ω) = ∏ i, R₀.x i ^ (c i).toNat := by simp [pos, xs]
  have hneg : (neg : Ω) = ∏ i, R₀.x i ^ (-c i).toNat := by simp [neg, xs]
  have key : ∀ i, R₀.x i ^ c i * R₀.x i ^ (-c i).toNat = R₀.x i ^ (c i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    omega
  have iden : μ * neg = es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hc, hneg, hpos, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [key]
    rfl
  have vx : ∀ i, normValuation Ω (π (xs i)) = normValuation Ω (R₀.x i) := fun i => normValuation_map_eq_monomialCoords hb i (xs i) rfl
  have vpos : normValuation Ω (π pos) = normValuation Ω (pos : Ω) := by
    rw [hpos]
    simp only [pos, map_prod, map_pow, vx]
  have vneg : normValuation Ω (π neg) = normValuation Ω (neg : Ω) := by
    rw [hneg]
    simp only [neg, map_prod, map_pow, vx]
  have vneg0 : normValuation Ω (neg : Ω) ≠ 0 := by
    rw [hneg, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ (hx0 i))
  have ve : normValuation Ω (π es) = 1 := normValuation_map_eq_one_of_isInUnitBall hb es we
  have i1 : normValuation Ω (π μ) * normValuation Ω (neg : Ω) = normValuation Ω (pos : Ω) := by
    rw [← vneg, ← map_mul, ← map_mul, iden, map_mul, map_mul, ve, one_mul, vpos]
  have i2 : normValuation Ω (μ : Ω) * normValuation Ω (neg : Ω) = normValuation Ω (pos : Ω) := by
    rw [← map_mul, ← Subalgebra.coe_mul, iden, Subalgebra.coe_mul, map_mul]
    change normValuation Ω e * _ = _
    rw [we, one_mul]
  exact mul_right_cancel₀ vneg0 (i1.trans i2.symm)

theorem ne_zero_of_isMonomial {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (μ : Ω) (hμ : R₀.IsMonomial μ) : μ ≠ 0 := by
  obtain ⟨e, -, we, c, rfl⟩ := hμ
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at we
  exact mul_ne_zero e0 (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (R₀.valIndep.1 i))

theorem monomialNormBound_of_preservesBallNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra k Ω)
    (hA₀ : A₀ ≤ R₀.R) (hR : R₀.R ≤ S₀) (h : Ω ≃ₐ[k] Ω) (hM : ∀ f ∈ A₀, h f ∈ S)
    (hB : PreservesBallNorms R₀ A₀ S S₀ h) : MonomialNormBound R₀ A₀ S h := by
  refine ⟨hM, fun π hπ m hm μ hμ hmono hq m' μ' hm' hμ' => ?_⟩
  obtain ⟨π'', hb, hn⟩ := hB π hπ
  have cv : ∀ (f' : S) (f₀ : S₀), ‖π f'‖ = ‖π'' f₀‖ → normValuation Ω (π f') = normValuation Ω (π'' f₀) :=
    fun f' f₀ e => by
      change ‖(π f' : Ω)‖₊ = ‖(π'' f₀ : Ω)‖₊
      exact NNReal.eq e
  let μ₀ : S₀ := ⟨μ, hR (hA₀ hμ)⟩
  let q₀ : S₀ := ⟨m / μ, hR hq⟩
  let m₀ : S₀ := ⟨m, hR (hA₀ hm)⟩
  have eμ : normValuation Ω (π μ') = normValuation Ω μ :=
    (cv μ' μ₀ (hn μ hμ μ' μ₀ hμ' rfl)).trans (normValuation_map_monomial_of_isInUnitBall R₀ S₀ hR π'' hb μ₀ hmono)
  refine ⟨eμ, ?_⟩
  have μ0 : μ ≠ 0 := ne_zero_of_isMonomial R₀ μ hmono
  have hm₀ : m₀ = μ₀ * q₀ := Subtype.ext (by simp [m₀, μ₀, q₀, mul_div_cancel₀ _ μ0])
  rw [cv m' m₀ (hn m hm m' m₀ hm' rfl), hm₀, map_mul, map_mul,
    normValuation_map_monomial_of_isInUnitBall R₀ S₀ hR π'' hb μ₀ hmono]
  exact mul_le_of_le_one_right' (normValuation_map_le_one_of_isInUnitBall hb q₀ (normValuation_le_one_of_mem_centerRing R₀ _ hq))

end StableToricRefinement

end Desingularization.LogResolution.PushedBall

end PreservesBallNorms

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

section
variable (w : Valuation Ω ℝ≥0)
theorem localHenselization_mono {B B' : Subalgebra k Ω} (h : B ≤ B') : localHenselization κg w B ⊆ localHenselization κg w B' :=
  Desingularization.LogResolution.PushedBall.LocalHenselization.localHenselization_mono h

theorem centerLocalization_subset_localHenselization (B : Subalgebra k Ω) (hκ : ∀ c ∈ κg, c ∈ B) : centerLocalization w B ⊆ localHenselization κg w B :=
  fun _ hg => LocalHenselization.mem_localHenselization_of_mem_centerLocalization (fun c hc => le_centerSubalgebra w B (hκ c hc)) hg

theorem mem_localHenselization_of_mem (B : Subalgebra k Ω) (hκ : ∀ c ∈ κg, c ∈ B) : ∀ f ∈ B, f ∈ localHenselization κg w B :=
  fun _ hf => LocalHenselization.mem_localHenselization hκ hf
end

theorem symm_eq_automorphismFamily_symm {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) (h : Ω ≃ₐ[k] Ω)
    (hh : ∀ z, ‖h z‖ = ‖z‖) (hhg : ∀ f ∈ adjoinTuple K a, h f = Φ.g f) : ∀ f ∈ K, h.symm f = Φ.g.symm f := by
  intro f hf
  have hK : f ∈ adjoinTuple K a := (le_sup_left : K ≤ adjoinTuple K a) hf
  have hfH : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := mem_henselizationOver_of_mem _ f hK
  have hy : Φ.g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    have : f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by rw [Φ.hens_eq]; exact hfH
    obtain ⟨y, hy, rfl⟩ := this
    simpa using hy
  have e := eq_on_henselizationOver_of_isometry h Φ.g hh Φ.iso (adjoinTuple K a) hhg _ hy
  rw [AlgEquiv.symm_apply_eq, e, AlgEquiv.apply_symm_apply]

theorem normValuation_one_add_eq_one_of_isGaussTuple {K' : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1)
    (l : Fin N) : normValuation Ω (1 + a l) = 1 := by
  have h1 : normValuation Ω (a l) = 1 := by simpa using hGa.1 l
  refine le_antisymm ((Valuation.map_add _ _ _).trans (by rw [map_one, h1, max_self])) ?_
  have := hGa.2 (MvPolynomial.C 1 + MvPolynomial.X l) 0
  simpa [MvPolynomial.coeff_X] using this

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem map_mem_of_map_variables_mem (Z : GaussExtension Y) (A₀ S : Subalgebra k Ω)
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z))) (h : Ω ≃ₐ[k] Ω)
    (hC : ∀ f ∈ X.C₁.R, h f ∈ S) (hv : ∀ i, h (ChartDynamics.allGaussVars Z i) ∈ S) : ∀ f ∈ A₀, h f ∈ S := by
  have hle : X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z)) ≤ S.comap (h : Ω →ₐ[k] Ω) := by
    refine sup_le (fun f hf => hC f hf) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hv i
  intro f hf
  exact hle (hA₀ hf)

theorem map_mem_and_symm_map_mem_of_automorphismFamily (Z : GaussExtension Y) (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)))
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z))) (hC2 : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hV : ∀ i, ChartDynamics.allGaussVars Z i ∈ S) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hi : ∀ y, ‖g y‖ = ‖y‖)
    (hg : ∀ f ∈ adjoinTuple K a, g f = (FF t).g f) (hu : g Y.u = Y.u) (hb : ∀ i, g (Z.b i) = Z.b i) :
    (∀ f ∈ A₀, g f ∈ S) ∧ ∀ f ∈ A₀, g.symm f ∈ S := by
  have hL : localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) ⊆ S := by
    rw [localHenselization_centerSubalgebra, hS]
    exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC2 hf) _)
  have fixv : ∀ i, g (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ChartDynamics.allGaussVars] using hu
    · simpa [ChartDynamics.allGaussVars] using hb j
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  refine ⟨map_mem_of_map_variables_mem Z A₀ S hA₀ g (fun f hf => ?_) (fun i => by rw [fixv]; exact hV i),
    map_mem_of_map_variables_mem Z A₀ S hA₀ g.symm (fun f hf => ?_) (fun i => ?_)⟩
  · rw [hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))]
    exact hL (X.g_mem t f hf).1
  · rw [symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf)]
    exact hL (X.g_mem t f hf).2
  · rw [(AlgEquiv.symm_apply_eq _).mpr (fixv i).symm]
    exact hV i

theorem map_mem_and_symm_map_mem_of_isTorusAction (Z : GaussExtension Y) (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)))
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z))) (hC2 : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (hV : ∀ i, ChartDynamics.allGaussVars Z i ∈ S) (g : Ω ≃ₐ[k] Ω) (hg : IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g) :
    (∀ f ∈ A₀, g f ∈ S) ∧ ∀ f ∈ A₀, g.symm f ∈ S := by
  have hκ : ∀ c ∈ κg, c ∈ R₀.R ⊔ Algebra.adjoin k (Set.range a) := fun c hc =>
    le_sup_left (a := R₀.R) (hC2 ((X.h₂ true).le.1.1 (mem_centerRing_of_isCenterOfFiniteType X.G₁ c hc)))
  have inS : ∀ f ∈ R₀.R ⊔ Algebra.adjoin k (Set.range a), f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]
    exact mem_localHenselization_of_mem _ _ hκ f hf
  have hR : ∀ f ∈ R₀.R, f ∈ S := fun f hf => inS f (le_sup_left (a := R₀.R) hf)
  have ha : ∀ l, 1 + a l ∈ S := fun l =>
    inS _ (add_mem (one_mem _)
      ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨l, rfl⟩)))
  have hai : ∀ l, (1 + a l)⁻¹ ∈ S := by
    intro l
    rw [← SetLike.mem_coe, hS]
    refine centerLocalization_subset_localHenselization _ _ hκ ⟨1, one_mem _, 1 + a l, ?_, normValuation_one_add_eq_one_of_isGaussTuple hGa l, by simp⟩
    exact add_mem (one_mem _)
      ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨l, rfl⟩))
  have h0 : ∀ l, 1 + a l ≠ 0 := fun l h => by
    have := normValuation_one_add_eq_one_of_isGaussTuple hGa l
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ S := fun f hf => hR f (hC2 ((X.h₂ true).le.1.1 hf))
  have hmem : ∀ i, ChartDynamics.allGaussVars Z i ∈ insert Y.u (Set.range Z.b) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Set.mem_insert _ _
    · simp only [ChartDynamics.allGaussVars, Fin.cons_succ]
      exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  refine ⟨map_mem_of_map_variables_mem Z A₀ S hA₀ g (fun f hf => by rw [hg.2.2.1 f (hK f hf)]; exact hC12 f hf) (fun i => ?_),
    map_mem_of_map_variables_mem Z A₀ S hA₀ g.symm
      (fun f hf => by
        rw [(AlgEquiv.symm_apply_eq _).mpr (hg.2.2.1 f (hK f hf)).symm]
        exact hC12 f hf) (fun i => ?_)⟩
  · rcases hg.2.2.2 _ (hmem i) with e | ⟨l, e⟩
    · rw [e]
      exact hV i
    · rw [e]
      exact mul_mem (hV i) (ha l)
  · rcases hg.2.2.2 _ (hmem i) with e | ⟨l, e⟩
    · rw [(AlgEquiv.symm_apply_eq _).mpr e.symm]
      exact hV i
    · have : g.symm (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * (1 + a l)⁻¹ := by
        rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, e, map_add, map_one, hg.2.1 l, mul_assoc,
          mul_inv_cancel₀ (h0 l), mul_one]
      rw [this]
      exact mul_mem (hV i) (hai l)

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
