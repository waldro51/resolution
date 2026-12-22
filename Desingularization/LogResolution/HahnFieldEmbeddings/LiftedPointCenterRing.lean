module

public import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
public import Desingularization.LogResolution.StableChartRefinement.LiesOverThetaMap
public import Desingularization.LogResolution.StableChartRefinement.GenericConjugateOfGaussTuple
public import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios

@[expose] public section

section EqualizerSubalgebra

section PulledPointFunction

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

theorem isPresentedFunctionWithResidue_comp {A B : Type u} [CommRing A] {gA : Subring A} [CommRing B] {gB : Subring B} {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (I : Ideal A) (J : Ideal B) (φ : B →+* A)
    (hJ : ∀ x ∈ J, φ x ∈ I) (hgr : IsGround gB → IsGround gA ∧ ∀ c ∈ gB, φ c ∈ gA) (g : (B →+* F) → F) (b : B)
    (hg : IsPresentedFunctionWithResidue gB J g b) : IsPresentedFunctionWithResidue gA I (fun π => g (π.comp φ)) (φ b) :=
  IsPresentedFunction.comp_ringHom φ hJ hgr hg

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

structure ContainsChartGenerators (Y : PushedValuationWithFamilies X) (A : Subalgebra k Ω) : Prop where
  r2 : ∀ r : centerSubring X.C₂, secondChartRingHom Y r ∈ A
  nu : secondChartRingHom Y X.ν₂ / Y.u ∈ A
  c : ∀ i, Y.c i ∈ A

variable {A : Subalgebra k Ω}

def centerRingHom (hA : ContainsChartGenerators Y A) : centerSubring X.C₂ →+* A := (secondChartRingHom Y).codRestrict A hA.r2

def letterVarValue (hA : ContainsChartGenerators Y A) (i : Fin X.e) : A := ⟨secondChartRingHom Y X.ν₂ / Y.u * Y.c i, mul_mem hA.nu (hA.c i)⟩

def evalHom (hA : ContainsChartGenerators Y A) : MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* A := eval₂Hom (centerRingHom hA) (letterVarValue hA)

def pulledPointFunction (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) : (A →+* Ω) → Ω := fun χ => X.T₂ true (χ.comp (evalHom hA)) b

theorem comp_evalHom (hA : ContainsChartGenerators Y A) (χ : A →+* Ω) :
    χ.comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (χ.comp (centerRingHom hA)) (fun i => χ (letterVarValue hA i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalHom, Desingularization.HenselianFunctions.evalPoint]

theorem isPresentedFunctionWithResidue_pulledPointFunction [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) (pulledPointFunction hA b) (evalHom hA (MvPolynomial.C ⟨b.1, centerRing_firstChart_le_secondChart X b.2⟩)) := by
  refine isPresentedFunctionWithResidue_comp (normLtOneIdeal A) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) (evalHom hA) ?_ ?_ _ _ ((X.h₂ true).hf b _ rfl)
  swap
  · intro hgB
    have hmem : ∀ c ∈ groundPolynomial (if true then X.Θ else X.Θi).gr (centerSubring X.C₂) X.e, evalHom hA c ∈ PushedBall.groundSubalgebra Y.pushedGround A := by
      rintro _ ⟨r, hr, rfl⟩
      have hr0 : (r : K) ∈ X.Θ.gr := hr
      rw [X.grΘ.1] at hr0
      have hr' : ((r : K) : Ω) ∈ κg := hr0
      show ((evalHom hA (MvPolynomial.C r) : A) : Ω) ∈ Y.pushedGround
      have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
      rw [e]
      exact ⟨⟨((r : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (r : K).2⟩, hr', rfl⟩
    refine ⟨?_, hmem⟩
    letI : Field (groundPolynomial (if true then X.Θ else X.Θi).gr (centerSubring X.C₂) X.e) := hgB.1.toField
    let f := (evalHom hA).restrict _ _ hmem
    have hsurj : Function.Surjective f := by
      rintro ⟨c, hc⟩
      have hc1 : (c : Ω) ∈ Y.pushedGround := hc
      obtain ⟨x, hx, hxc⟩ := hc1
      have hx' : (x : Ω) ∈ κg := hx
      have hx1 : (x : Ω) ∈ X.C₁.R := mem_centerRing_of_isCenterOfFiniteType X.G₁ _ hx'
      have hxK : (x : Ω) ∈ K := X.mem_of_mem_ground _ hx'
      let r : centerSubring X.C₂ := ⟨⟨(x : Ω), hxK⟩, centerRing_firstChart_le_secondChart X hx1⟩
      have hr : (r : K) ∈ X.Θ.gr := by rw [X.grΘ.1]; exact hx'
      refine ⟨⟨MvPolynomial.C r, r, hr, rfl⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      show ((evalHom hA (MvPolynomial.C r) : A) : Ω) = c
      have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
      rw [e, ← hxc]; rfl
    exact IsPresentedFunction.RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective f ⟨f.injective, hsurj⟩) hgB
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e ≤ (normLtOneIdeal A).comap (evalHom hA) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    show evalHom hA (MvPolynomial.C r) ∈ normLtOneIdeal A
    refine Ideal.subset_span ?_
    show ‖((evalHom hA (MvPolynomial.C r) : A) : Ω)‖ < 1
    have e : ((evalHom hA (MvPolynomial.C r) : A) : Ω) = secondChartRingHom Y r := by simp [evalHom, centerRingHom]
    rw [e, secondChartRingHom_eq_extendedPoint Z r]
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : normValuation Ω ((r : K) : Ω) < 1 := hr
      rw [normValuation_apply] at this; exact_mod_cast this
    exact norm_extendedPoint_lt_one Z (centerRing_secondChart_le_thirdChart X r.2) hr'
  exact hle hx

theorem pulledPointFunction_val_eq_secondPointMap (hA : ContainsChartGenerators Y A) (b : centerSubring X.C₁) :
    pulledPointFunction hA b (A.val : A →+* Ω) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u))) b := by
  have e : (A.val : A →+* Ω).comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalHom, centerRingHom, Desingularization.HenselianFunctions.evalPoint]
    · intro i; simp [evalHom, letterVarValue, Desingularization.HenselianFunctions.evalPoint]; ring
  show X.T₂ true _ b = _
  rw [e]

theorem algEquiv_extendedPoint_eq_pulledPointFunction (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (g : Ω ≃ₐ[k] Ω)
    (hg2 : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) (b : centerSubring X.C₁)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    g (Z.Qb f) = pulledPointFunction hA b (A.val : A →+* Ω) := by
  let f' : adjoinTuple K ![Y.u] := ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩
  have hQb : Z.Qb f = Y.Q f' := Z.Qb_Q f' f hf.symm
  have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
    hg2 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
  have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
    rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
  rw [hQb, hgQ, hΘ, pulledPointFunction_val_eq_secondPointMap]

theorem pulledPointFunction_apply_eq_letterMove (hA : ContainsChartGenerators Y A) (χ : A →+* Ω) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (h1 : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩)
    (h2 : ∀ i, χ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * s i) (b : centerSubring X.C₁) :
    pulledPointFunction hA b χ = X.mΘ true s (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := by
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂ hπ₂).1 true s hs
  have e : χ.comp (evalHom hA) = Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂) (fun i => restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂ X.ν₂ * s i) := by
    rw [comp_evalHom]
    congr 1
    · exact RingHom.ext h1
    · funext i; exact h2 i
  show X.T₂ true _ b = _
  rw [e, ← hm]
  rfl

def toCenterSubring {f : Ω} (hf : f ∈ X.C₂.R) : centerSubring X.C₂ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₂ hf⟩, hf⟩

theorem ringHom_eq_of_isCentredPoint_of_eqOn_firstChart (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂) (β : centerSubring X.C₂ →+* Ω)
    (h : ∀ r : centerSubring X.C₂, ((r : K) : Ω) ∈ X.C₁.R → β r = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩) (r : centerSubring X.C₂) :
    β r = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
  obtain ⟨b, hb, hm, hrb⟩ := (X.h₂ true).le.1.2 _ r.2
  have hb2 : b ∈ X.C₂.R := centerRing_firstChart_le_secondChart X hb
  have hmem : (((toCenterSubring hb2 * r : centerSubring X.C₂) : K) : Ω) ∈ X.C₁.R := by
    show b * ((r : K) : Ω) ∈ X.C₁.R; rw [mul_comm]; exact hrb
  have e2 : β (toCenterSubring hb2) = π₂ ⟨b, secondChart_centerRing_le_centerSubalgebraAdjoin X hb2⟩ := h (toCenterSubring hb2) hb
  have hne : π₂ ⟨b, secondChart_centerRing_le_centerSubalgebraAdjoin X hb2⟩ ≠ 0 :=
    map_ne_zero_of_isMonomial X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (inv_mem_centerSubalgebraAdjoin X.C₂) π₂ hπ₂.2 _ hm
  have e3 : β (toCenterSubring hb2 * r) = π₂ ⟨b, secondChart_centerRing_le_centerSubalgebraAdjoin X hb2⟩ * π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
    rw [h _ hmem, ← map_mul]; rfl
  rw [map_mul, e2] at e3
  exact mul_left_cancel₀ hne e3

theorem norm_isCentredPoint_apply_eq_one_of_norm_eq_one (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂) {h : Ω} (hh : h ∈ X.C₂.R)
    (h1 : ‖h‖ = 1) : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ = 1 := by
  have hi : h⁻¹ ∈ X.C₂.R := MonomialElements.inv_mem_centerRing_of_nnnorm_eq_one X.C₂ hh (by ext; simpa using h1)
  have h0 : h ≠ 0 := fun e => by rw [e, norm_zero] at h1; exact zero_ne_one h1
  have e : (⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩ : centerSubalgebraSupAdjoin X.C₂ a) * ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩ = 1 := Subtype.ext (by simp [h0])
  have e2 := congrArg π₂ e
  rw [map_mul, map_one] at e2
  have a1 := (hπ₂.1 ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩).1
  have a2 := (hπ₂.1 ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩).1
  have e3 : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ * ‖π₂ ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩‖ = 1 := by rw [← norm_mul, e2, norm_one]
  by_contra hne
  have hlt : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π₂ ⟨h, secondChart_centerRing_le_centerSubalgebraAdjoin X hh⟩‖ * ‖π₂ ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩‖ < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by
      rcases (norm_nonneg (π₂ ⟨h⁻¹, secondChart_centerRing_le_centerSubalgebraAdjoin X hi⟩)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at e3; exact absurd e3 zero_ne_one)) (by rw [one_mul]; exact a2)
  linarith

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end PulledPointFunction

section EqualizerSubalgebra

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem denominatorRing_le_equalizerSubalgebra (Z : GaussExtension Y) {B : Subalgebra k Ω} (π π' : B →ₐ[k] Ω)
    (hA1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ equalizerSubalgebra π π')
    (hu : Y.u ∈ equalizerSubalgebra π π') (hb : ∀ i, Z.b i ∈ equalizerSubalgebra π π') : denominatorRing Z ≤ equalizerSubalgebra π π' := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  set T : Subalgebra k Ω := ((equalizerSubalgebra π π').comap Z.Qb).map F.val
  have hT : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ T := by
    refine sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)
    · have gK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
      have gF : g ∈ F := le_adjoinTuple_gaussVariable_gaussVars Z gK
      exact ⟨⟨g, gF⟩, hA1 ⟨g, gF⟩ hg, rfl⟩
    · rintro z (rfl | ⟨i, rfl⟩)
      · refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, ?_, rfl⟩
        show Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩ ∈ equalizerSubalgebra π π'
        rw [extendedPoint_gaussVariable Z]
        exact hu
      · refine ⟨⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩, ?_, rfl⟩
        show Z.Qb ⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩ ∈ equalizerSubalgebra π π'
        rw [Z.Qb_b i _ rfl]
        exact hb i
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', e⟩ := hT hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem mem_equalizerSubalgebra_of_mem_chart_centerRing (Z : GaussExtension Y) {B : Subalgebra k Ω} (hBR : B ≤ centerSubalgebraSupAdjoin Z.R₁ a) (π π' : B →ₐ[k] Ω)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = Z.R₁.x i → ‖π₁ f‖ = ‖Z.R₁.x i‖)
    (h' : ∀ f : B, π' f = π₁ (Subalgebra.inclusion hBR f))
    (hD : denominatorRing Z ≤ equalizerSubalgebra π π') {t : Ω} (ht : t ∈ Z.R₁.R) (htB : t ∈ B) : t ∈ equalizerSubalgebra π π' := by
  obtain ⟨b', hb'D, hm, htb⟩ := Z.den.2 t ht
  refine mem_equalizerSubalgebra_of_mul_mem π π' htB (hD hb'D) (hD htb) (fun hg' => ?_)
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra π π').1 (hD hb'D)
  rw [e, h']
  exact map_ne_zero_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π₁ hπ₁ _ hm

variable {A : Subalgebra k Ω}

theorem algHom_extendedPoint_eq_letterMove_of_mem_firstChart [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (g : Ω ≃ₐ[k] Ω)
    (hg2 : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) {Hs : Set Ω}
    (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (χ : A →+* Ω)
    (hΓ : ∀ (h : Algebra.adjoin k Hs) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F χ = Γ h)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (h1 : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩)
    (h2 : ∀ i, χ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * s i)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₁.R) (hm : Z.Qb f ∈ Algebra.adjoin k Hs) :
    Γ ⟨Z.Qb f, hm⟩ = X.mΘ true s (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ := by
  let b : centerSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₁ hf⟩, hf⟩
  have e := hΓ ⟨Z.Qb f, hm⟩ (pulledPointFunction hA b) ⟨_, isPresentedFunctionWithResidue_pulledPointFunction Z hA b⟩ (algEquiv_extendedPoint_eq_pulledPointFunction Z hA g hg2 b f rfl).symm
  rw [← e, pulledPointFunction_apply_eq_letterMove hA χ π₂ hπ₂ s hs h1 h2 b]

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end EqualizerSubalgebra

end EqualizerSubalgebra

section ShiftedParameter

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem variables_mem_adjoinTuple (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  cases i using Fin.cases with
  | zero => rw [variables_zero]; exact gaussVariable_mem_adjoinTuple Z
  | succ j => rw [variables_succ]; exact gaussVars_mem_adjoinTuple Z j

theorem extendedPoint_variables (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : Z.Qb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ = allGaussVars Z i := by
  cases i using Fin.cases with
  | zero =>
    have e : (⟨allGaussVars Z 0, variables_mem_adjoinTuple Z 0⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩ :=
      Subtype.ext (variables_zero Z)
    rw [e, extendedPoint_gaussVariable Z, variables_zero]
  | succ j => exact (Z.Qb_b j _ (variables_succ Z j)).trans (variables_succ Z j).symm

theorem shiftedParameter_eq (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParameter Z j c i = (Y.s' i - constantsAtRatio Z j c i) / Y.u := by
  show baseParameter Y i - specializedParameter Z j c (identityPoint Z) i = _
  rw [specializedParameter_identityPoint, sub_div]
  rfl

theorem nnnorm_shiftedParameter_le_radius (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖shiftedParameter Z j c i‖₊ ≤ X.ρ := by
  have h1 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast nnnorm_scaledParams_div_le_radius Y i
  have h2 : ‖constantsAtRatio Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, GaussStableDynamics.norm_gaussVariable]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one (fun c hc => hB.triv c hc) Z hj c i
    rw [div_le_iff₀ hr]; nlinarith
  have e : shiftedParameter Z j c i = Y.s' i / Y.u - constantsAtRatio Z j c i / Y.u := by rw [shiftedParameter_eq, sub_div]
  have : ‖shiftedParameter Z j c i‖ ≤ X.ρ := by
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg]; exact h2
  exact_mod_cast this

variable {A : Subalgebra k Ω}

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h; have hn := nnnorm_gaussVariable Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn

theorem apply_letterVarValue_eq_secondScale_mul_shiftedParameter (Z : GaussExtension Y) {j : Fin Z.m} (hA : ContainsChartGenerators Y A) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (ψ : A →ₐ[k] Ω) (huA : Y.u ∈ A)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (h1 : ∀ r : centerSubring X.C₂, ψ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩) (i : Fin X.e) :
    ψ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * shiftedParameter Z j c i := by
  have hu0 := gaussVariable_ne_zero Y
  have e : letterVarValue hA i * ⟨Y.u, huA⟩ = centerRingHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show secondChartRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg ψ e
  rw [map_mul, map_mul] at e2
  have hψu : ψ ⟨Y.u, huA⟩ = Y.u := by
    rw [hψQb ⟨allGaussVars Z 0, variables_mem_adjoinTuple Z 0⟩ ⟨Y.u, huA⟩ (by rw [extendedPoint_variables, variables_zero])]
    exact (hTh.2 0 _ rfl).trans (variables_zero Z)
  have hψc : ψ ⟨Y.c i, hA.c i⟩ = Y.s' i - constantsAtRatio Z j c i := by
    rw [hψd (Fin.natAdd N i) ⟨Y.c i, hA.c i⟩ (by rw [Fin.append_right])]
    simp [arrowParameterValues]
  have hh := h1 X.ν₂
  rw [hψu, hψc] at e2
  rw [shiftedParameter_eq]
  have e3 : ψ (letterVarValue hA i) * Y.u = (ψ (centerRingHom hA X.ν₂) * ((Y.s' i - constantsAtRatio Z j c i) / Y.u)) * Y.u := by
    rw [e2]; field_simp
  rw [← hh]
  exact mul_right_cancel₀ hu0 e3

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end ShiftedParameter

section LiftedPointCenterRing

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem apply_variables_of_isCompatibleAutomorphism (Z : GaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g) (i : Fin (Z.m + 1)) : g (allGaussVars Z i) = allGaussVars Z i := by
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
  · rw [hg.2.1 _ (gaussVariable_mem_adjoinTuple_embedding_fieldRange Y)]; exact Y.pushedFamilies_apply_gaussVariable_eq.2
  · exact hg.2.2.1 l

theorem mem_firstChart_centerRing_of_mem_affineModel (Z : GaussExtension Y) {f : Ω} (hf : f ∈ Z.A₁) : f ∈ X.C₁.R := by
  show f ∈ (X.C₁.R : Set Ω); rw [Z.hA₁.2]
  exact ⟨f, hf, 1, one_mem _, by simp, by simp⟩

variable {A : Subalgebra k Ω}

theorem apply_centerRingHom_eq_of_isLiftedPoint (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[k] Ω)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1) :
    ∀ r : centerSubring X.C₂, ψ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
  refine ringHom_eq_of_isCentredPoint_of_eqOn_firstChart π₂ hπ₂ ((ψ : A →+* Ω).comp (centerRingHom hA)) (fun r hr => ?_)
  show ψ (centerRingHom hA r) = _
  rw [hψQb ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ (centerRingHom hA r) (by rw [← secondChartRingHom_eq_extendedPoint Z r]; rfl)]
  have e1 := hP₀.1 ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ ⟨_, centerRing_firstChart_le_centerSubalgebraAdjoin X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
  rw [← hπ₂P] at e1
  exact e1.symm

theorem algHom_eq_of_mem_chart_centerRing_of_isLiftedPoint [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A) (ψ : A →ₐ[k] Ω)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    {Hs : Set Ω} (Γ : Algebra.adjoin k Hs →ₐ[k] Ω)
    (hΓ : ∀ (h : Algebra.adjoin k Hs) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F (ψ : A →+* Ω) = Γ h)
    (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (hHsv : ∀ i, allGaussVars Z i ∈ Algebra.adjoin k Hs)
    {t : Ω} (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k Hs) : Γ ⟨t, htH⟩ = π₁ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩ := by
  set B : Subalgebra k Ω := Algebra.adjoin k Hs ⊓ centerSubalgebraSupAdjoin Z.R₁ a with hBdef
  let πΓ : B →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion inf_le_left)
  let π' : B →ₐ[k] Ω := π₁.comp (Subalgebra.inclusion inf_le_right)
  have h1 := apply_centerRingHom_eq_of_isLiftedPoint Z hA ϑ S hϑS ψ hψQb P₀ hP₀ π₂ hπ₂ hπ₂P
  have hs := nnnorm_shiftedParameter_le_radius hB Z hj c
  have huA : Y.u ∈ A := by have := hvA 0; rwa [variables_zero] at this
  have h2 := apply_letterVarValue_eq_secondScale_mul_shiftedParameter Z hA c ϑ hTh ψ huA hψQb hψd π₂ h1
  have hC1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Algebra.adjoin k Hs →
      Z.Qb f ∈ equalizerSubalgebra πΓ π' := by
    intro f hf hm
    have hmR : Z.Qb f ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z (firstChart_centerRing_le_thirdChart X hf)
    refine (mem_equalizerSubalgebra πΓ π').2 ⟨⟨hm, centerRing_chart_le_centerSubalgebraAdjoin Z hmR⟩, ?_⟩
    show Γ ⟨Z.Qb f, hm⟩ = π₁ ⟨Z.Qb f, centerRing_chart_le_centerSubalgebraAdjoin Z hmR⟩
    rw [algHom_extendedPoint_eq_letterMove_of_mem_firstChart Z hA g hg.2.1 Γ (ψ : A →+* Ω) hΓ π₂ hπ₂ (shiftedParameter Z j c) hs h1 h2 f hf hm, hπ₂P]
    exact ho₁.1.1 f ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨Z.Qb f, centerRing_chart_le_centerSubalgebraAdjoin Z hmR⟩ hf rfl rfl
  have hv : ∀ i, allGaussVars Z i ∈ equalizerSubalgebra πΓ π' := by
    intro i
    refine (mem_equalizerSubalgebra πΓ π').2 ⟨⟨hHsv i, variables_mem_centerSubalgebraAdjoin Z i⟩, ?_⟩
    show Γ ⟨allGaussVars Z i, hHsv i⟩ = π₁ ⟨allGaussVars Z i, variables_mem_centerSubalgebraAdjoin Z i⟩
    have e := hΓ ⟨allGaussVars Z i, hHsv i⟩ (fun χ => χ ⟨allGaussVars Z i, hvA i⟩) ⟨_, IsPresentedFunction.const _⟩
      (by show allGaussVars Z i = g (allGaussVars Z i); rw [apply_variables_of_isCompatibleAutomorphism Z hg])
    rw [← e]
    show ψ ⟨allGaussVars Z i, hvA i⟩ = _
    rw [hψQb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ _ (extendedPoint_variables Z i).symm, hTh.2 i _ rfl, ho₁.2 i _ rfl]
    exact (hP₀.2.2 i ⟨allGaussVars Z i, hvS i⟩ rfl).symm
  have hD : denominatorRing Z ≤ equalizerSubalgebra πΓ π' := by
    refine denominatorRing_le_equalizerSubalgebra Z πΓ π' (fun f hf => hC1 f (mem_firstChart_centerRing_of_mem_affineModel Z hf) (hHs1 f hf)) ?_ (fun i => ?_)
    · have := hv 0; rwa [variables_zero] at this
    · have := hv i.succ; rwa [variables_succ] at this
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra πΓ π').1 (mem_equalizerSubalgebra_of_mem_chart_centerRing Z inf_le_right πΓ π' π₁ hπ₁.2 (fun f => rfl) hD ht ⟨htH, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩)
  exact e

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end LiftedPointCenterRing
