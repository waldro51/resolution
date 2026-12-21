module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety

@[expose] public section

section IntegralClosureCoeffs

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_subalgebra_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_spanIn_mul {R : Subalgebra k K} {T : Set K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (spanIn R T) G) : HasCoeffsIn (spanIn R T) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e : coeff p.1 F * coeff p.2 G = (⟨_, hF p.1⟩ : R) • coeff p.2 G := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem preserves_expansion_and_radius_mem_of_isAdaptedToChart {p : LocalPresentation k K} {A : Subalgebra k K} (h : p.IsAdaptedToChart A) : Preserves p.τ A ∧ p.T ∈ A :=
  ⟨h.2.1, h.1⟩

theorem hasCoeffsIn_spanIn_of_mem_spanIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K} (hR : Preserves τ R)
    (hS : ∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) : ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; exact hasCoeffsIn_spanIn_mul (hR _ a.2) hx

theorem preserves_of_isLocalizationOf (hA : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K} (hτ : IsConstantCoeffSection τ) (hk : Preserves τ A)
    (hl : IsLocalizationOf A R) : Preserves τ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 x hx
  have hb0 : b ≠ 0 := hbU.2.1
  have hbR : HasCoeffsIn (R : Set K) (τ b) := fun d => hl.1 (hk b hb d)
  have hc : IsUnitIn R (constantCoeff (τ b)) := by rw [hτ b]; exact hbU
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hbR hc
  have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have e : τ b⁻¹ = (τ b)⁻¹ := by
    calc τ b⁻¹ = (τ b * (τ b)⁻¹) * τ b⁻¹ := by rw [hmul, one_mul]
      _ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [mul_comm (τ b), mul_assoc]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_subalgebra_mul (fun d => hl.1 (hk a ha d)) hinv

theorem isLocalizationOf_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalizationOf A R := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨le_localizationAt A p, fun x hx => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hx
  exact ⟨a, a.2, b, b.2, isUnitIn_localizationAt hb, rfl⟩

theorem exists_mem_rel_of_forall₂ {α β : Type*} {r : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ →
    ∀ a ∈ l₁, ∃ b ∈ l₂, r a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons (a := a₀) (b := b₀) hab h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b₀, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h'⟩ := exists_mem_rel_of_forall₂ h a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

def HasCoeffsInIntegralClosure (τ : PowerSeriesHom k K σ) (R : Subalgebra k K) (M : Submodule R K) : Prop :=
  ∀ x ∈ M, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (M : Set K)) (τ x)

theorem hasCoeffsInIntegralClosure_span (hIc : IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hk : Preserves τ R) {P : Set K}
    (h : ∀ x ∈ P, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R P) (τ x)) : HasCoeffsInIntegralClosure τ R (Submodule.span R P) := by
  intro x hx
  have e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R P : Submodule R K) : Set K) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R P :=
    (hIc.span (R := R) (I := P)).2.1
  rw [e, ← (hIc.span (R := R) (I := P)).1]
  exact hasCoeffsIn_spanIn_of_mem_spanIn τ hk (fun y hy => by rw [(hIc.span (R := R) (I := P)).1]; exact h y hy) x hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients

end IntegralClosureCoeffs

section IntegralClosureCoeffsMul

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsInIntegralClosure_mul (hIc : IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hk : Preserves τ R) {M N : Submodule R K}
    (hM : HasCoeffsInIntegralClosure τ R M) (hN : HasCoeffsInIntegralClosure τ R N) : HasCoeffsInIntegralClosure τ R (M * N) := by
  classical
  intro x hx
  have hT : spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K) :=
    (hIc.span (R := R)).1
  rw [Submodule.mul_eq_span_mul_set] at hx
  rw [← hT]
  refine hasCoeffsIn_spanIn_of_mem_spanIn τ hk (fun y hy => ?_) x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hy
  intro e
  rw [map_mul, MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun q _ => ?_
  have h := hIc.mul (hM a ha q.1) (hN b hb q.2)
  rw [Submodule.span_eq, Submodule.span_eq] at h
  exact Submodule.subset_span h

theorem hasCoeffsInIntegralClosure_pow_succ (hIc : IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hk : Preserves τ R) {M : Submodule R K}
    (hM : HasCoeffsInIntegralClosure τ R M) : ∀ n : ℕ, HasCoeffsInIntegralClosure τ R (M ^ (n + 1))
  | 0 => by rw [zero_add, pow_one]; exact hM
  | n + 1 => by rw [pow_succ]; exact hasCoeffsInIntegralClosure_mul hIc τ hk (hasCoeffsInIntegralClosure_pow_succ hIc τ hk hM n) hM

theorem mulIdeal_powIdeal_eq_span_pow_mul {R : Subalgebra k K} (I J : IdealSheaf k K) (n : ℕ) :
    mulIdeal (powIdeal I n) J R =
      ((Submodule.span R (I R) ^ n * Submodule.span R (J R) : Submodule R K) : Set K) := by
  have e : (Submodule.span R (I R) ^ n : Submodule R K) =
      Submodule.span R ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) := (Submodule.span_eq _).symm
  rw [e, Submodule.span_mul_span]
  unfold mulIdeal spanIn powIdeal
  congr 2
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients

end IntegralClosureCoeffsMul

section NormalizedBlowupChainStability

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem stabilizesIdeal_of_normalizedBlowup_chain (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hS : PowerSeriesMapProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (c : PresentationChain F F.X) {J J' J'' : IdealSheaf k K} (c' : PresentationChain F (normalizedBlowup F.X J))
    (d : ℕ) (hJ : IsCoherentIdeal F.X J) (hcs : ∀ m ∈ c.M, m.StabilizesIdeal F.X J)
    (hF2 : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (normalizedBlowup F.X J)) =>
      ∀ R ∈ normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M)
    (hc's : ∀ m ∈ c'.M, m.StabilizesIdeal (normalizedBlowup F.X J) J')
    (hpull : ∀ R ∈ normalizedBlowup F.X J, pullback F.X J'' R = mulIdeal (powIdeal (pullback F.X J) (d + 1)) J' R) :
    ∀ m ∈ c.M, m.StabilizesIdeal F.X J'' := by
  intro m hm R hR p hp f hf e
  have hX := F.var
  have hvar := hN.var hX hJ
  have hW := hvar.1
  have hloc : ∀ R' ∈ normalizedBlowup F.X J, IsLocalSubalgebra R' := fun R' hR' => by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR'
    exact (hB.pt ⟨A, hA, hRA⟩).1
  refine (hN2.icl_test hX hvar.2.1 hloc hR).2 ?_
  intro R' hR' hdom
  obtain ⟨m', hm', hrel⟩ := exists_mem_rel_of_forall₂ hF2 m hm
  obtain ⟨i, hi⟩ := m'.cover R' hR'
  have hp'm : m'.p i ∈ m.presentationsAt R' := hrel R' hR' ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩
  obtain ⟨i', hi', R₁, hR₁, hdom1⟩ := hp'm
  obtain ⟨l, rfl, R₀, hR₀, hdom0⟩ := hp
  have hR₀X : R₀ ∈ F.X := (m.chart l).2.1 hR₀
  have hR₁X : R₁ ∈ F.X := (m.chart i').2.1 hR₁
  have hdom0' : Dominates R' R₀ := ⟨hdom0.1.trans hdom.1, hdom0.2.trans hdom.2⟩
  have h10 : R₁ = R₀ := hV.dom_eq hX hR₁X hR₀X (hloc R' hR') hdom1 hdom0'
  obtain ⟨-, cc, hcc, hτ⟩ := m.compat i' l R₀ ⟨h10 ▸ hR₁, hR₀⟩
  rw [hτ f]
  have hk : Preserves (m'.p i).τ R' :=
    preserves_of_isLocalizationOf hS (m'.p i).τ (m'.p i).id0 (preserves_expansion_and_radius_mem_of_isAdaptedToChart (m'.chart i).2.2.1).1 (isLocalizationOf_of_mem_spec hi)
  have hpa : pullback F.X J R' = spanIn R' (J R) := hId.pull_at hX hR (hloc R' hR') hdom
  have hpR : m'.p i ∈ m.presentationsAt R := ⟨i', hi', R₀, h10 ▸ hR₁, hdom0⟩
  have g1 : HasCoeffsInIntegralClosure (m'.p i).τ R' (Submodule.span R' (pullback F.X J R')) := by
    apply hasCoeffsInIntegralClosure_span hIc _ hk
    intro x hx
    have e1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (pullback F.X J R') = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J R) := by rw [hpa]; exact (hIc.span (R := R')).2.1
    rw [e1, ← (hIc.span (R := R')).1]
    rw [hpa] at hx
    refine hasCoeffsIn_spanIn_of_mem_spanIn _ hk (fun g hg => ?_) x hx
    rw [(hIc.span (R := R')).1]
    intro e'
    have := hcs m hm R hR _ hpR g hg e'
    exact hIc.mono hdom.1 (fun y hy => (hIc.span (R := R')).2.2.1 (Submodule.subset_span hy)) this
  have g2 : HasCoeffsInIntegralClosure (m'.p i).τ R' (Submodule.span R' (J' R')) :=
    hasCoeffsInIntegralClosure_span hIc _ hk (fun x hx => hc's m' hm' R' hR' _ ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩ x hx)
  have g3 := hasCoeffsInIntegralClosure_mul hIc _ hk (hasCoeffsInIntegralClosure_pow_succ hIc _ hk g1 d) g2
  have hfI : f ∈ mulIdeal (powIdeal (pullback F.X J) (d + 1)) J' R' := by
    rw [← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact Submodule.subset_span hf
  rw [mulIdeal_powIdeal_eq_span_pow_mul] at hfI
  have key := g3 f hfI
  have hI : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J'' R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' ((Submodule.span R' (pullback F.X J R') ^ (d + 1) *
      Submodule.span R' (J' R') : Submodule R' K) : Set K) := by
    rw [← mulIdeal_powIdeal_eq_span_pow_mul, ← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact (hIc.span (R := R')).2.1.symm
  rw [hI, ← (hIc.span (R := R')).1]
  refine hS.coefIn_subst (fun t => ⟨fun e' => hdom0'.1 ((hcc.1 t).1 e'), (hcc.1 t).2⟩) ?_ e
  rw [(hIc.span (R := R')).1]
  rw [hi'] at key
  exact key

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients

end NormalizedBlowupChainStability

section NormalizedBlowupCompStability

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
universe u
variable (k : Type u) [Field k]

theorem stableNormalizedBlowupComp_of_powerSeriesMapProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) (hM : ModelProperties k) (hS : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.StableNormalizedBlowupComp k := by
  intro K _ _ j F c J c' J' hc hF2 hc'
  have hX := F.var
  have hJ : IsCoherentIdeal F.X J := hc.1.1
  have hW := (hN.var hX hJ).1
  have hJ' : IsCoherentIdeal (normalizedBlowup F.X J) J' := hc'.1.1
  obtain ⟨d₀, hd⟩ := hBC hX hJ hJ'
  obtain ⟨hpull, hnbl⟩ := hd (d₀ + 1) (Nat.le_succ d₀)
  refine ⟨extendFromOpen (normalizedBlowup F.X J) (mulIdeal (powIdeal (pullback F.X J) (d₀ + 1)) J'), d₀ + 1, ⟨?_, ?_⟩, hnbl, hpull⟩
  · have hmod : F.IsNormalizedBlowup (normalizedBlowup F.X J) := hM.isModel_normalizedBlowup (hM.self F).1 hc.1
    have hopen : IsOpenIn (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun R hR => by
      obtain ⟨A, hA, hRA, hsub⟩ := hV.pt hW hR
      exact ⟨A, hA, hRA, hsub⟩⟩
    have hq1 : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ _ hmod hopen hc.1
    have hq2 := (hM.qops hmod hopen hq1 hc'.1).2.2.1 (d₀ + 1)
    have hq3 := (hM.qops hmod hopen hq2 hc'.1).1
    obtain ⟨h1, -, h3, h4⟩ := hCG hX hW hq3.1
    exact ⟨h1, h4 F.G F.inv (hM.var hmod).2.1 hq3.2.1, fun R hR => by
      rw [hId.pull_self hX F.idl hR]; exact h3 F.π F.idl hq3.2.2 R hR⟩
  · exact stabilizesIdeal_of_normalizedBlowup_chain hB hV hId hIc hN hN2 hS c c' d₀ hJ hc.2 hF2 hc'.2 hpull

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end NormalizedBlowupCompStability
