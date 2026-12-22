module

public import Desingularization.LogResolution.StableChartRefinement.ConjugateOfIdentity
public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
public import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension

@[expose] public section

section LaurentMonomialNorm

universe u
namespace Desingularization.LogResolution.PushedBall
namespace LaurentMonomial
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_div {r : ℕ} (z : Fin r → Ω) (hz : ∀ j, z j ≠ 0) (a : Fin r → ℤ) :
    ∏ j, z j ^ a j = (∏ j, z j ^ (a j).toNat) / ∏ j, z j ^ (-a j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz j), Int.toNat_sub_toNat_neg]

end LaurentMonomial
end Desingularization.LogResolution.PushedBall

end LaurentMonomialNorm

section UnitBallRelation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω}

theorem norm_sub_lt_one_of_isInUnitBallOf {π π' : B →ₐ[k] Ω} (h : IsInUnitBallOf x π π') (f : B) : ‖π' f - π f‖ < 1 :=
  let ⟨_, h1, h2⟩ := h.1; (h2 f).trans_lt h1

theorem isCentredPoint_of_isInUnitBallOf {π π' : B →ₐ[k] Ω} (hπ : IsCentredPoint B x π) (h : IsInUnitBallOf x π π') : IsCentredPoint B x π' := by
  refine ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩
  · have e : π' f = π f + (π' f - π f) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ.1 f).1 (norm_sub_lt_one_of_isInUnitBallOf h f).le)
  · have e : π' f = π f + (π' f - π f) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ((hπ.1 f).2 hf) (norm_sub_lt_one_of_isInUnitBallOf h f))
  · have h2 := h.2 i f hf
    have e : π' f = π f + (π' f - π f) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h2), max_eq_left h2.le]
    exact hπ.2 i f hf

theorem norm_map_eq_of_isInUnitBallOf {π π' : B →ₐ[k] Ω} (h : IsInUnitBallOf x π π') (i : Fin r) (f : B)
    (hf : (f : Ω) = x i) : ‖π' f‖ = ‖π f‖ := by
  have h2 := h.2 i f hf
  have e : π' f = π f + (π' f - π f) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h2), max_eq_left h2.le]

theorem isInUnitBallOf_symm {π π' : B →ₐ[k] Ω} (h : IsInUnitBallOf x π π') : IsInUnitBallOf x π' π := by
  refine ⟨h.1.imp fun θ hθ => ⟨hθ.1, fun f => by rw [norm_sub_rev]; exact hθ.2 f⟩, fun i f hf => ?_⟩
  rw [norm_sub_rev, norm_map_eq_of_isInUnitBallOf h i f hf]; exact h.2 i f hf

theorem isInUnitBallOf_trans {π π' π'' : B →ₐ[k] Ω} (h : IsInUnitBallOf x π π') (h' : IsInUnitBallOf x π' π'') :
    IsInUnitBallOf x π π'' := by
  obtain ⟨θ, hθ, h1⟩ := h.1
  obtain ⟨θ', hθ', h1'⟩ := h'.1
  refine ⟨⟨max θ' θ, max_lt hθ' hθ, fun f => ?_⟩, fun i f hf => ?_⟩
  · have e : π'' f - π f = (π'' f - π' f) + (π' f - π f) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h1' f) (h1 f))
  · have e : π'' f - π f = (π'' f - π' f) + (π' f - π f) := by ring
    rw [e]
    have a1 := h'.2 i f hf
    rw [norm_map_eq_of_isInUnitBallOf h i f hf] at a1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt a1 (h.2 i f hf))

end

theorem map_ne_zero_of_inv_mem {B : Subalgebra k Ω} (π : B →ₐ[k] Ω) (e : B) (hi : (e : Ω)⁻¹ ∈ B) (he : (e : Ω) ≠ 0) :
    π e ≠ 0 := by
  have hm : e * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [he])
  intro h0
  have := congrArg π hm
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem map_ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {B : Subalgebra k Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[k] Ω)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) : π f ≠ 0 := by
  obtain ⟨e, heR, he1, α, hfe⟩ := hf
  have hx0 := C.monomialCoords_ne_zero
  let Xb : Fin C.r → B := fun i => ⟨C.x i, hRB (C.x_mem i).1⟩
  have hX : ∀ i, π (Xb i) ≠ 0 := fun i h => by
    have := hπx i (Xb i) rfl; rw [h, norm_zero] at this; exact hx0 i (norm_eq_zero.1 this.symm)
  let U : B := ∏ i, Xb i ^ (α i).toNat
  let V : B := ∏ i, Xb i ^ (-α i).toNat
  let E : B := ⟨e, hRB heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [normValuation_apply] using this
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  have hE : π E ≠ 0 := map_ne_zero_of_inv_mem π E (hinv e heR he1') he0
  have hU : π U ≠ 0 := by
    simp only [U, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hX i)
  have key : f * V = E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfe, LaurentMonomial.prod_zpow_eq_div _ hx0 α]
    rw [mul_assoc, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  intro h0
  have := congrArg π key
  rw [map_mul, map_mul, h0, zero_mul] at this
  exact mul_ne_zero hE hU this.symm

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitBallRelation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

section
variable {B : Subalgebra k Ω} (π π' : B →ₐ[k] Ω)

def equalizerSubalgebra : Subalgebra k Ω := (AlgHom.equalizer π π').map B.val

theorem mem_equalizerSubalgebra {z : Ω} : z ∈ equalizerSubalgebra π π' ↔ ∃ hz : z ∈ B, π ⟨z, hz⟩ = π' ⟨z, hz⟩ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, h, rfl⟩

theorem mem_equalizerSubalgebra_of_mul_mem {f g : Ω} (hf : f ∈ B) (hg : g ∈ equalizerSubalgebra π π') (hfg : f * g ∈ equalizerSubalgebra π π')
    (hne : ∀ hg' : g ∈ B, π ⟨g, hg'⟩ ≠ 0) : f ∈ equalizerSubalgebra π π' := by
  obtain ⟨hgB, hg⟩ := (mem_equalizerSubalgebra π π').1 hg
  obtain ⟨hfgB, hfg⟩ := (mem_equalizerSubalgebra π π').1 hfg
  refine (mem_equalizerSubalgebra π π').2 ⟨hf, ?_⟩
  have e : (⟨f * g, hfgB⟩ : B) = ⟨f, hf⟩ * ⟨g, hgB⟩ := rfl
  rw [e, map_mul, map_mul, ← hg] at hfg
  exact mul_right_cancel₀ (hne hgB) hfg

theorem mem_equalizerSubalgebra_of_centerSubalgebra {S : Subalgebra k Ω} (hB : B = centerSubalgebra (normValuation Ω) S) (hS : S ≤ equalizerSubalgebra π π') :
    ∀ z ∈ B, z ∈ equalizerSubalgebra π π' := by
  intro z hz
  have hz' := hz
  rw [hB] at hz'
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz'
  have hh1 : ‖h‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1
    simpa [normValuation_apply] using this
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh1
    exact zero_ne_one hh1
  have hinv : h⁻¹ ∈ B := by
    rw [hB]
    exact inv_mem_centerSubalgebra (le_centerSubalgebra S hh) h1
  refine mem_equalizerSubalgebra_of_mul_mem π π' hz (hS hh) ?_ (fun hg' => map_ne_zero_of_inv_mem π ⟨h, hg'⟩ hinv hh0)
  rw [div_mul_cancel₀ g hh0]
  exact hS hg
end

theorem centerRing_chart_le_centerSubalgebraAdjoin (Z : GaussExtension Y) : Z.R₁.R ≤ centerSubalgebraSupAdjoin Z.R₁ a := le_trans le_sup_left (le_centerSubalgebra _)
theorem centerRing_firstChart_le_centerSubalgebraAdjoin (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := le_trans le_sup_left (le_centerSubalgebra _)
theorem apply_mem_centerSubalgebraAdjoin {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (i : Fin N) : a i ∈ centerSubalgebraSupAdjoin C a :=
  le_centerSubalgebra _ ((le_sup_right (a := C.R) (b := Algebra.adjoin k (Set.range a)))
    (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem gaussVariable_mem_adjoinTuple (Z : GaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))
theorem gaussVars_mem_adjoinTuple (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
theorem le_adjoinTuple_gaussVariable_gaussVars (Z : GaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  le_trans (le_sup_left : K ≤ adjoinTuple K ![Y.u]) le_sup_left

theorem extendedPoint_gaussVariable (Z : GaussExtension Y) : Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩ = Y.u := by
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  rw [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl]
  exact Y.Q_u _ rfl

theorem variables_zero (Z : GaussExtension Y) : allGaussVars Z 0 = Y.u := by simp [allGaussVars]
theorem variables_succ (Z : GaussExtension Y) (i : Fin Z.m) : allGaussVars Z i.succ = Z.b i := by simp [allGaussVars]

abbrev denominatorRing (Z : GaussExtension Y) : Subalgebra k Ω :=
  ((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb

theorem denominatorRing_le_equalizerSubalgebra (Z : GaussExtension Y) (π π' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (P : Point Z) (h : LiesOver Z π P) (h' : LiesOver Z π' P) :
    denominatorRing Z ≤ equalizerSubalgebra π π' := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun f hf => centerRing_chart_le_centerSubalgebraAdjoin Z (Z.den.1 ⟨f, hf, rfl⟩)
  set T : Subalgebra k Ω := ((equalizerSubalgebra π π').comap Z.Qb).map F.val
  have hT : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ T := by
    refine sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)
    · have gK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
      have gF : g ∈ F := le_adjoinTuple_gaussVariable_gaussVars Z gK
      refine ⟨⟨g, gF⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ (le_sup_left (a := Z.A₁) hg), ?_⟩, rfl⟩
      have hC : g ∈ X.C₁.R := by
        show g ∈ (X.C₁.R : Set Ω)
        rw [Z.hA₁.2]
        exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩
      have e1 := h.1.1 ⟨g, gF⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩ ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      have e2 := h'.1.1 ⟨g, gF⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩ ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      exact e1.symm.trans e2
    · rintro z (rfl | ⟨i, rfl⟩)
      · have hm : Y.u ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) :=
          (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
            (Algebra.subset_adjoin (Set.mem_insert _ _))
        refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ hm, ?_⟩, rfl⟩
        have hv : (⟨_, hD ⟨_, gaussVariable_mem_adjoinTuple Z⟩ hm⟩ : centerSubalgebraSupAdjoin Z.R₁ a).1 = allGaussVars Z 0 := by
          rw [variables_zero]
          exact extendedPoint_gaussVariable Z
        exact (h.2 0 _ hv).trans (h'.2 0 _ hv).symm
      · have hm : Z.b i ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) :=
          (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
            (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
        refine ⟨⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ hm, ?_⟩, rfl⟩
        have hv : (⟨_, hD ⟨_, gaussVars_mem_adjoinTuple Z i⟩ hm⟩ : centerSubalgebraSupAdjoin Z.R₁ a).1 = allGaussVars Z i.succ := by
          rw [variables_succ]
          exact Z.Qb_b i _ rfl
        exact (h.2 _ _ hv).trans (h'.2 _ _ hv).symm
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', hff⟩ := hT hf
  have : f' = f := Subtype.ext hff
  subst this
  exact hf'

theorem inv_mem_centerSubalgebraAdjoin {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ centerSubalgebraSupAdjoin C a := by
  intro e he h1
  have hw : normValuation Ω e = 1 := by
    rw [normValuation_apply]
    ext
    simpa using h1
  exact inv_mem_centerSubalgebra (le_centerSubalgebra _ ((le_sup_left (a := C.R) (b := Algebra.adjoin k (Set.range a))) he)) hw

theorem eq_of_liesOver (Z : GaussExtension Y) (π π' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)
    (hπ : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = Z.R₁.x i → ‖π f‖ = ‖Z.R₁.x i‖) (P : Point Z)
    (h : LiesOver Z π P) (h' : LiesOver Z π' P) : π = π' := by
  have hDl := denominatorRing_le_equalizerSubalgebra Z π π' P h h'
  have hR : Z.R₁.R ≤ equalizerSubalgebra π π' := by
    intro f hf
    obtain ⟨b', hb'D, hm, hfb⟩ := Z.den.2 f hf
    exact mem_equalizerSubalgebra_of_mul_mem π π' (centerRing_chart_le_centerSubalgebraAdjoin Z hf) (hDl hb'D) (hDl hfb)
      (fun hg' => map_ne_zero_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π hπ ⟨b', hg'⟩ hm)
  have ha : Algebra.adjoin k (Set.range a) ≤ equalizerSubalgebra π π' := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine (mem_equalizerSubalgebra π π').2 ⟨apply_mem_centerSubalgebraAdjoin Z.R₁ i, ?_⟩
    exact (h.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl).symm.trans
      (h'.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl)
  have hall := mem_equalizerSubalgebra_of_centerSubalgebra π π' rfl (sup_le hR ha)
  ext z
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra π π').1 (hall z z.2)
  exact e
