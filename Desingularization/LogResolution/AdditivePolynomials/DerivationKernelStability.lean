import Desingularization.LogResolution.AdditivePolynomials.FrameBasis

section TransportedPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (G : MvPolynomial (Fin U.M) U.K') (hG : ∀ α, ‖((G.coeff α : U.K') : P)‖ ≤ 1)

noncomputable def transportedPolynomial : MvPolynomial (Fin U.M) (integralSubring U) :=
  ∑ α ∈ G.support, MvPolynomial.C (⟨transportedTaylor U H hT (G.coeff α),
    hasIntegralCoeffs_of_supNorm_le_one U (by rw [supNorm_transportedTaylor]; exact hG α)⟩ : integralSubring U) *
    α.prod (fun a e => (∑ l, MvPolynomial.C (⟨Θ a l, hΘint a l⟩ : integralSubring U) * MvPolynomial.X l) ^ e)

lemma eval₂_transportedPolynomial {S : Type*} [CommRing S] (φ : U.O →+* S) (v : Fin U.M → S) :
    MvPolynomial.eval₂ (φ.comp (integralSubring U).subtype) v (transportedPolynomial U H hT Θ hΘint G hG) =
      MvPolynomial.eval₂ (φ.comp (transportedTaylor U H hT)) (fun a => ∑ l, φ (Θ a l) * v l) G := by
  conv_rhs => rw [MvPolynomial.as_sum G]
  simp only [transportedPolynomial, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, Finsupp.prod, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, RingHom.comp_apply, Subring.coe_subtype]

noncomputable def hasseTaylorSubringMap : U.O →+* PowerSeries U.OO := (PowerSeries.map U.jO).comp (hasseTaylorSubring U B)

noncomputable def flowAffinoidMap : U.AA →+* PowerSeries U.OO := (PowerSeries.map U.jA).comp (flowAffinoid U B)

lemma flowAffinoidMap_subfieldToAffinoid (z : U.K') : flowAffinoidMap U B (subfieldToAffinoid U z) = hasseTaylorSubringMap U B (U.taylor z) := by
  have hpt := RingHom.congr_fun (hasseTaylorSubring_comp_taylor U B) z
  simp only [RingHom.comp_apply] at hpt
  ext n
  simp only [flowAffinoidMap, hasseTaylorSubringMap, RingHom.comp_apply, PowerSeries.coeff_map, flowAffinoid_subfieldToAffinoid, hpt, ofAdjoinRange_subfieldToAffinoid]

lemma flowAffinoid_basisElement (m : Fin U.M) : flowAffinoid U B (basisElement U m) = PowerSeries.C (basisElement U m) := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowAffinoid, PowerSeries.map_C, basisElement, B.flow_embedding]; rfl

lemma flowAffinoidMap_basisElement (m : Fin U.M) : flowAffinoidMap U B (basisElement U m) = PowerSeries.C (U.jA (basisElement U m)) := by
  rw [flowAffinoidMap, RingHom.comp_apply, flowAffinoid_basisElement, PowerSeries.map_C]

theorem eval₂_transportedPolynomial_eq_rescale_map_flowAffinoid {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) :
    MvPolynomial.eval₂ ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) (fun a => flowAffinoidMap U B (frameAffinoid U a))
        (transportedPolynomial U H hT Θ hΘint G hG) =
      PowerSeries.rescale (U.jO (algebraMap P U.O (B.lam / h B.lam)))
        (PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)
          (flowAffinoid U B (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G))) := by
  set χO := U.jO (algebraMap P U.O (B.lam / h B.lam))
  set Rc : U.AA →+* PowerSeries U.OO := (PowerSeries.rescale χO).comp
    ((PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)).comp (flowAffinoid U B)) with hRc
  have hfix : ∀ m, H (U.jA (basisElement U m)) = U.jA (basisElement U m) := fun m => hact.2.1 (U.h m)
  have hpT := fun z => RingHom.congr_fun (hasseTaylorSubring_comp_transportedTaylor U B H hT hact hβ) z
  simp only [RingHom.comp_apply] at hpT
  have hf : (hasseTaylorSubringMap U B).comp (transportedTaylor U H hT) = Rc.comp (subfieldToAffinoid U) := by
    ext z n
    simp only [Rc, hasseTaylorSubringMap, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_rescale, hpT,
      flowAffinoid_subfieldToAffinoid, map_mul, map_pow, ofAdjoinRange_subfieldToAffinoid, RingEquiv.coe_toRingHom, χO, ofBoundedSeries_transportedTaylor]
  have hRe : ∀ m, Rc (basisElement U m) = PowerSeries.C (U.jA (basisElement U m)) := by
    intro m
    simp only [Rc, RingHom.comp_apply, flowAffinoid_basisElement, PowerSeries.map_C, RingEquiv.coe_toRingHom, hfix,
      rescale_C_eq]
  have hv : ∀ a, ∑ l, hasseTaylorSubringMap U B (Θ a l) * flowAffinoidMap U B (frameAffinoid U l) = Rc (frameAffinoid U a) := by
    intro a
    have e1 : Rc (frameAffinoid U a) = ∑ m, hasseTaylorSubringMap U B (transportedTaylor U H hT (frameMatrix U a m)) * PowerSeries.C (U.jA (basisElement U m)) := by
      rw [frameAffinoid_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hRe, ← RingHom.comp_apply Rc (subfieldToAffinoid U), ← hf, RingHom.comp_apply]
    rw [e1]
    simp only [frameAffinoid_eq_sum U, map_sum, map_mul, flowAffinoidMap_subfieldToAffinoid, flowAffinoidMap_basisElement, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_mul_taylor_frameMatrix_eq_transportedTaylor U H hT hact Θ hΘ a m, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  rw [eval₂_transportedPolynomial]
  change _ = Rc (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G)
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  congr 1
  funext a
  exact hv a

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end TransportedPolynomial

section FrameMonomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

noncomputable def frameMonomial (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a e => frameAffinoid U a ^ e

lemma norm_frameMonomial_le_one (β : Fin U.M →₀ ℕ) : ‖((frameMonomial U β : U.AA) : P)‖ ≤ 1 := by
  have h : ((frameMonomial U β : U.AA) : P) = β.prod fun a e => U.x a ^ e := by
    simp [frameMonomial, Finsupp.prod, frameAffinoid]
  rw [h]
  exact norm_finsuppProd_pow_le_one _ (fun a => (U.aff.1 a).2) _

lemma eval₂_eq_sum_frameMonomial {S : Type*} [CommRing S] (φ : U.AA →+* S) (g : integralSubring U →+* S)
    (F : MvPolynomial (Fin U.M) (integralSubring U)) :
    MvPolynomial.eval₂ g (fun a => φ (frameAffinoid U a)) F = ∑ β ∈ F.support, g (F.coeff β) * φ (frameMonomial U β) := by
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [frameMonomial, Finsupp.prod, map_prod, map_pow]

lemma coeff_hasseTaylorSubringMap_mul_flowAffinoidMap (c : U.O) (x : U.AA) (n : ℕ) :
    PowerSeries.coeff n (hasseTaylorSubringMap U B c * flowAffinoidMap U B x) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, U.jO (PowerSeries.coeff ab.1 (hasseTaylorSubring U B c)) *
        U.jA (PowerSeries.coeff ab.2 (flowAffinoid U B x)) := by
  rw [PowerSeries.coeff_mul]
  simp [hasseTaylorSubringMap, flowAffinoidMap, PowerSeries.coeff_map]

lemma norm_coeff_hasseTaylorSubringMap_mul_sub_lt_one (c : U.O) (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (hasseTaylorSubringMap U B c * flowAffinoidMap U B x) -
      U.jO c * U.jA (PowerSeries.coeff n (flowAffinoid U B x))‖ < 1 := by
  classical
  have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)
  rw [coeff_hasseTaylorSubringMap_mul_flowAffinoidMap, ← Finset.add_sum_erase _ _ hmem,
    coeff_zero_hasseTaylorSubring, add_sub_cancel_left]
  refine norm_sum_lt_one _ _ fun ab hab => ?_
  obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have h1 : 0 < ab.1 := by
    rcases Nat.eq_zero_or_pos ab.1 with h | h
    · exact absurd (Prod.ext h (by simp at hab ⊢; omega)) hne
    · exact h
  refine norm_mul_lt_one_of_lt_of_le ?_ ?_
  · rw [norm_ofBoundedSeries]
    exact supNorm_coeff_hasseTaylorSubring_lt_one U B c hc _ h1
  · rw [norm_ofAdjoinRange, coe_coeff_flowAffinoid]
    exact (B.mem x _).2.trans hx

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end FrameMonomial

section FlowAffinoidCoefficients

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

lemma coeff_zero_flowAffinoid (y : U.AA) : PowerSeries.coeff 0 (flowAffinoid U B y) = y :=
  Subtype.ext (by rw [coe_coeff_flowAffinoid, B.zero])

lemma flowAffinoid_axisCoordinate : flowAffinoid U B B.b = PowerSeries.C B.b + PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowAffinoid, B.b_mov, map_add, PowerSeries.map_C, PowerSeries.map_X]; rfl

lemma coeff_flowAffinoid_coeff_flowAffinoid (y : U.AA) (l m : ℕ) : PowerSeries.coeff l (flowAffinoid U B (PowerSeries.coeff m (flowAffinoid U B y))) =
    ((l + m).choose l : U.AA) * PowerSeries.coeff (l + m) (flowAffinoid U B y) := by
  apply Subtype.ext
  have e : PowerSeries.coeff m (flowAffinoid U B y) = ⟨PowerSeries.coeff m (B.ψ y), (B.mem y m).1⟩ :=
    Subtype.ext (coe_coeff_flowAffinoid U B y m)
  rw [coe_coeff_flowAffinoid, e, B.iter y l m, MulMemClass.coe_mul, coe_coeff_flowAffinoid]
  simp

lemma sub_truncatedTaylorProjection (q : ℕ) (hq : 0 < q) (x : U.AA) : x - truncatedTaylorProjection (flowAffinoid U B) B.b q x =
    -∑ n ∈ Finset.Ico 1 q, PowerSeries.coeff n (flowAffinoid U B x) * (-B.b) ^ n := by
  rw [truncatedTaylorProjection, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, coeff_zero_flowAffinoid]
  ring

lemma norm_truncatedTaylorProjection_le_one (q : ℕ) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) :
    ‖((truncatedTaylorProjection (flowAffinoid U B) B.b q x : U.AA) : P)‖ ≤ 1 := by
  rw [truncatedTaylorProjection]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow, coe_coeff_flowAffinoid]
  have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
    rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]; exact B.b_le
  exact mul_le_one₀ ((B.mem x n).2.trans hx) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hb)

lemma coeff_flow_truncatedTaylorProjection_eq_zero (N : ℕ) (x : U.AA) (n : ℕ) (hn0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (B.ψ (truncatedTaylorProjection (flowAffinoid U B) B.b (p ^ N) x)) = 0 := by
  rw [← coe_coeff_flowAffinoid, coeff_apply_truncatedTaylorProjection_eq_zero p (flowAffinoid U B) B.b (flowAffinoid_axisCoordinate U B) (coeff_flowAffinoid_coeff_flowAffinoid U B) N n hn0 hn x]
  rfl

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end FlowAffinoidCoefficients

section InducedActionApproximation

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

include hT hΘint in
theorem exists_norm_sub_sum_lt_one_of_isInducedAction {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hiso : IsIsometryFixing (η.fieldRange : Set P) h)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) (N : ℕ) (y : U.AA)
    (hyd : ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0) (hy1 : ‖(y : P)‖ ≤ 1) :
    ∃ (s : Finset (Fin U.M →₀ ℕ)) (c : (Fin U.M →₀ ℕ) → U.O) (m : (Fin U.M →₀ ℕ) → U.AA),
      (∀ β, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
        (∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ (m β)) = 0) ∧ ‖(m β : P)‖ ≤ 1) ∧
      ‖H (U.jA y) - ∑ β ∈ s, U.jO (c β) * U.jA (m β)‖ < 1 := by
  obtain ⟨G, hG, hQ⟩ := exists_integral_polynomial_norm_sub_lt_one U y hy1
  set Q := MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G with hQdef
  set F := transportedPolynomial U H hT Θ hΘint G hG with hF
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos N
  let cf : (Fin U.M →₀ ℕ) → U.O := fun β => (F.coeff β : integralSubring U)
  let mb : (Fin U.M →₀ ℕ) → U.AA := fun β => truncatedTaylorProjection (flowAffinoid U B) B.b q (frameMonomial U β)
  refine ⟨F.support, cf, mb, fun β => ⟨(F.coeff β).2, fun n hn0 hn => coeff_flow_truncatedTaylorProjection_eq_zero U B N _ n hn0 hn,
    norm_truncatedTaylorProjection_le_one U B q _ (norm_frameMonomial_le_one U β)⟩, ?_⟩
  have hΦ := eval₂_transportedPolynomial_eq_rescale_map_flowAffinoid U B H hT Θ hΘint G hG hact hβ hΘ
  set Φ := MvPolynomial.eval₂ ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) (fun a => flowAffinoidMap U B (frameAffinoid U a)) F with hΦdef
  have hJ1 : Φ = ∑ β ∈ F.support, hasseTaylorSubringMap U B (cf β) * flowAffinoidMap U B (frameMonomial U β) :=
    eval₂_eq_sum_frameMonomial U (flowAffinoidMap U B) ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) F
  have hJ2 : ∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β) = H (U.jA Q) := by
    have e := eval₂_eq_sum_frameMonomial U U.jA (U.jO.comp (integralSubring U).subtype) F
    simp only [RingHom.comp_apply] at e
    rw [show (∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β)) =
      MvPolynomial.eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (frameAffinoid U a)) F from e.symm, eval₂_transportedPolynomial]
    change _ = ((H : U.OO →+* U.OO).comp U.jA) (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G)
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext z
      simp only [RingHom.comp_apply, ofBoundedSeries_transportedTaylor, ← ofAdjoinRange_subfieldToAffinoid, RingEquiv.coe_toRingHom]
    · funext a
      simp only [Function.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, hΘ]
  have hχ : ‖U.jO (algebraMap P U.O (B.lam / h B.lam))‖ = 1 := by
    rw [norm_ofBoundedSeries, coe_algebraMap_boundedSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, norm_div, hiso.1]
    exact div_self (norm_ne_zero_iff.2 B.lam_mem.2)
  have hY : ∀ n, 0 < n → n < q →
      ‖∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β)))‖ < 1 := by
    intro n hn0 hn
    have h1 : ‖PowerSeries.coeff n Φ -
        ∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β)))‖ < 1 := by
      rw [hJ1, map_sum, ← Finset.sum_sub_distrib]
      exact norm_sum_lt_one _ _ fun β _ =>
        norm_coeff_hasseTaylorSubringMap_mul_sub_lt_one U B (cf β) (F.coeff β).2 (frameMonomial U β) (norm_frameMonomial_le_one U β) n
    have h2 : ‖PowerSeries.coeff n Φ‖ < 1 := by
      rw [hΦ, PowerSeries.coeff_rescale, PowerSeries.coeff_map, RingHom.comp_apply]
      refine norm_mul_lt_one_of_le_of_lt ?_ ?_
      · exact (norm_pow_le' _ hn0).trans (by rw [hχ, one_pow])
      · rw [RingEquiv.coe_toRingHom, hact.1, norm_ofAdjoinRange, coe_coeff_flowAffinoid]
        have : PowerSeries.coeff n (B.ψ Q) = PowerSeries.coeff n (B.ψ (Q - y)) := by
          rw [map_sub, map_sub, hyd n hn0 hn, sub_zero]
        rw [this]
        refine lt_of_le_of_lt (B.mem _ n).2 ?_
        rw [show ((Q - y : U.AA) : P) = (Q : P) - y from rfl, norm_sub_rev]
        exact hQ
    have := norm_sub_lt_one h2 h1
    rwa [sub_sub_cancel] at this
  have hsplit : H (U.jA y) - ∑ β ∈ F.support, U.jO (cf β) * U.jA (mb β) =
      H (U.jA (y - Q)) + (H (U.jA Q) - ∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β)) -
      ∑ n ∈ Finset.Ico 1 q, U.jA ((-B.b) ^ n) *
        ∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β))) := by
    have e : ∀ β, U.jA (mb β) = U.jA (frameMonomial U β) +
        ∑ n ∈ Finset.Ico 1 q, U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β))) * U.jA ((-B.b) ^ n) := by
      intro β
      change U.jA (truncatedTaylorProjection (flowAffinoid U B) B.b q (frameMonomial U β)) = _
      have := sub_truncatedTaylorProjection U B q hq0 (frameMonomial U β)
      rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq] at this
      rw [← this, map_add, map_sum]
      simp only [map_mul]
    simp only [e, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sub]
    rw [Finset.sum_comm (s := F.support)]
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hsplit, ← hJ2, sub_self, add_zero]
  refine norm_sub_lt_one ?_ (norm_sum_lt_one _ _ fun n hn => ?_)
  · rw [hact.1, norm_ofAdjoinRange]
    exact hQ
  · have hn' := Finset.mem_Ico.1 hn
    refine norm_mul_lt_one_of_le_of_lt ?_ (hY n (by omega) hn'.2)
    rw [norm_ofAdjoinRange, SubmonoidClass.coe_pow, norm_pow]
    have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
      rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]
      exact B.b_le
    exact pow_le_one₀ (norm_nonneg _) hb

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end InducedActionApproximation

section DerivationKernelStability

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

theorem stabilizesDerivationKernel_of_existsResidueTransitionMatrix {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : ExistsResidueTransitionMatrix k p) : StabilizesDerivationKernel k p := by
  intro K P _ _ _ _ _ _ v η j U hv B N CC h H σ hCC hiso hact hβ
  obtain ⟨E, _, red, φ₁, -, -, ⟨ub, -, -, hact'⟩, -⟩ := hU K P v η j U hv
  obtain ⟨φ₂, Θ, -, -, hT, -, hΘint, -, hΘ⟩ := hact' h H σ hiso hact
  intro y hyCC hy1
  have hyd : ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0 := by
    have hm : (y : P) ∈ B.derivationKernel N := by rw [← hCC]; exact hyCC
    obtain ⟨y', hy', hd⟩ := hm
    have : y = y' := Subtype.ext hy'
    subst this
    exact hd
  obtain ⟨s, c, m, hcm, hlt⟩ := exists_norm_sub_sum_lt_one_of_isInducedAction U B H hT Θ hΘint hact hiso hβ hΘ N y hyd hy1
  refine ⟨s.card, fun i => c (s.equivFin.symm i), fun i => m (s.equivFin.symm i),
    fun i => ⟨(hcm _).1, ?_, (hcm _).2.2⟩, ?_⟩
  · rw [← SetLike.mem_coe, hCC]
    exact ⟨_, rfl, (hcm _).2.1⟩
  · have e : ∑ i, U.jO (c (s.equivFin.symm i)) * U.jA (m (s.equivFin.symm i)) =
        ∑ β ∈ s, U.jO (c β) * U.jA (m β) := by
      rw [← Finset.sum_coe_sort s]
      exact s.equivFin.symm.sum_comp (fun x : s => U.jO (c x) * U.jA (m x))
    rw [e]
    exact hlt

end Desingularization.LogResolution.AnalyticFrames

end DerivationKernelStability
