module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ScalarLaurentMonomial
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses

@[expose] public section

section ScaledConstantCoeffSection

section NonUnitsIn

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} : IsLocalSubalgebra R → IsLocalRing R := by
  intro h
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases h a a.2 with h | h
  · exact Or.inl ((isUnitIn_coe_iff a).1 h)
  · exact Or.inr ((isUnitIn_coe_iff (1 - a)).1 (by simpa using h))

theorem spanIn_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : spanIn R (nonUnitsIn R) = nonUnitsIn R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  apply Set.Subset.antisymm _ (subset_span (R := R))
  intro x hx
  change x ∈ span R (nonUnitsIn R) at hx
  induction hx using span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ a b =>
    refine ⟨add_mem a.1 b.1, fun h => ?_⟩
    have h' := (isUnitIn_coe_iff (⟨x, a.1⟩ + ⟨y, b.1⟩ : R)).1 h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h' with h'' | h''
    · exact a.2 ((isUnitIn_coe_iff _).2 h'')
    · exact b.2 ((isUnitIn_coe_iff _).2 h'')
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, fun h => a.2 ?_⟩
    have h' := (isUnitIn_coe_iff (r * ⟨x, a.1⟩ : R)).1 h
    exact (isUnitIn_coe_iff _).2 (isUnit_of_mul_isUnit_right h')

theorem spanIn_one (R : Subalgebra k K) : spanIn R {(1:K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem add_mem_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) :
    x + y ∈ nonUnitsIn R := by
  rw [← spanIn_nonUnitsIn hR]
  exact Submodule.add_mem _ (subset_span hx) (subset_span hy)

theorem neg_mem_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {y : K} (hy : y ∈ nonUnitsIn R) : -y ∈ nonUnitsIn R := by
  rw [← spanIn_nonUnitsIn hR]
  exact Submodule.neg_mem (span R (nonUnitsIn R)) (subset_span hy)

theorem isUnitIn_add_of_mem_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {x y : K} (hx : IsUnitIn R x) (hy : y ∈ nonUnitsIn R) :
    IsUnitIn R (x + y) := by
  by_contra h
  have h1 : x + y ∈ nonUnitsIn R := ⟨add_mem hx.1 hy.1, h⟩
  have h2 := add_mem_nonUnitsIn hR h1 (neg_mem_nonUnitsIn hR hy)
  rw [add_neg_cancel_right] at h2
  exact h2.2 hx

theorem isUnitIn_map {K' : Type u} [Field K'] [Algebra k K'] (j : K →ₐ[k] K') {R : Subalgebra k K} {x : K}
    (h : IsUnitIn R x) : IsUnitIn (R.map j) (j x) :=
  ⟨⟨x, h.1, rfl⟩, (map_ne_zero j).mpr h.2.1, ⟨x⁻¹, h.2.2, map_inv₀ j x⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers

end NonUnitsIn

section PowerSeriesSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem hasSubst_X_inl : HasSubst (fun _ : Unit => (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp
theorem hasSubst_X_inr : HasSubst (fun _ : Unit => (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp
theorem hasSubst_sumElim_X_of_constantCoeff_eq_zero (c : MvPowerSeries Unit L) (hc : constantCoeff c = 0) :
    HasSubst (Sum.elim (fun _ : Unit => (X () : MvPowerSeries Unit L)) (fun _ : Unit => c) :
      Unit ⊕ Unit → MvPowerSeries Unit L) :=
  hasSubst_of_constantCoeff_zero fun s => by cases s <;> simp [hc]

theorem hasCoeffsIn_X (z : Subalgebra k L) {σ : Type} (s : σ) : HasCoeffsIn (z : Set L) (X s : MvPowerSeries σ L) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact one_mem z
  · exact zero_mem z

theorem hasCoeffsIn_subst (hA : PowerSeriesMapProperties k) {σ τ : Type} [Finite σ] (z : Subalgebra k L) (a : σ → MvPowerSeries τ L)
    (ha : ∀ s, HasCoeffsIn (z : Set L) (a s) ∧ constantCoeff (a s) = 0) (F : MvPowerSeries σ L)
    (hF : HasCoeffsIn (z : Set L) F) : HasCoeffsIn (z : Set L) (subst a F) := by
  have := hA.coefIn_subst (R := z) (S := {(1:L)}) (c := a) (F := F) ha (by rwa [spanIn_one])
  rwa [spanIn_one] at this

theorem hasCoeffsIn_mul (hA : PowerSeriesMapProperties k) {σ : Type} (z : Subalgebra k L) {F G : MvPowerSeries σ L}
    (hF : HasCoeffsIn (z : Set L) F) (hG : HasCoeffsIn (z : Set L) G) : HasCoeffsIn (z : Set L) (F * G) := by
  have := hA.coefIn_mul (R := z) (S := {(1:L)}) hF (by rwa [spanIn_one])
  rwa [spanIn_one] at this

theorem hasCoeffsIn_nonUnitsIn_mul (hA : PowerSeriesMapProperties k) {σ : Type} (z : Subalgebra k L) (hz : IsLocalSubalgebra z) {F G : MvPowerSeries σ L}
    (hF : HasCoeffsIn (z : Set L) F) (hG : HasCoeffsIn (nonUnitsIn z) G) : HasCoeffsIn (nonUnitsIn z) (F * G) := by
  have := hA.coefIn_mul (R := z) (S := nonUnitsIn z) hF (by rwa [spanIn_nonUnitsIn hz])
  rwa [spanIn_nonUnitsIn hz] at this

theorem constantCoeff_subst (hA : PowerSeriesMapProperties k) {σ τ : Type} [Fintype σ] (j : τ) (a : σ → MvPowerSeries τ L)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ L) :
    constantCoeff (subst a F) = constantCoeff F :=
  (hA.subst_lin (k := k) F j ha).1

theorem exists_algHom_extending_of_constantCoeff_eq_zero (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (φ : PowerSeriesHom k L Unit) (hφ : IsConstantCoeffSection φ) (c : MvPowerSeries Unit L)
    (hc : constantCoeff c = 0) :
    ∃ E : MvPowerSeries Unit L →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit L, (∀ x, E (C x) = φ x) ∧ E (X ()) = c ∧
      (∀ F, constantCoeff (E F) = constantCoeff F) ∧
      ∀ z : Subalgebra k L, Preserves φ z → HasCoeffsIn (z : Set L) c → ∀ F, HasCoeffsIn (z : Set L) F →
        HasCoeffsIn (z : Set L) (E F) := by
  let iL : MvPowerSeries Unit L →ₐ[L] MvPowerSeries (Unit ⊕ Unit) L := substAlgHom hasSubst_X_inl
  let iR : MvPowerSeries Unit L →ₐ[L] MvPowerSeries (Unit ⊕ Unit) L := substAlgHom hasSubst_X_inr
  let ev : MvPowerSeries (Unit ⊕ Unit) L →ₐ[L] MvPowerSeries Unit L := substAlgHom (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)
  have hiL : ∀ F, iL F = subst _ F := fun F => by rw [coe_substAlgHom]
  have hiR : ∀ F, iR F = subst _ F := fun F => by rw [coe_substAlgHom]
  have hev : ∀ F, ev F = subst _ F := fun F => by rw [coe_substAlgHom]
  let φ' : PowerSeriesHom k L (Unit ⊕ Unit) := (iL.restrictScalars (⊥ : Subfield k)).comp φ
  have hφ' : IsConstantCoeffSection φ' := fun x => by
    change constantCoeff (iL (φ x)) = x
    rw [hiL, constantCoeff_subst hA (Sum.inl ()) _ (fun _ => by simp), hφ x]
  obtain ⟨θ, hθ, hθX, hθC, hθc, hθk⟩ := hB.til φ' hφ'
  refine ⟨((ev.restrictScalars (⊥ : Subfield k)).comp θ.toAlgHom).comp (iR.restrictScalars (⊥ : Subfield k)), ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : iR (C x) = C x := by
      have := iR.commutes x
      rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply] at this
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, h1, hθC]
    change ev (iL (φ x)) = φ x
    rw [hev, hiL, subst_comp_subst_apply hasSubst_X_inl (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)]
    have : (fun _ : Unit => subst (Sum.elim (fun _ : Unit => (X () : MvPowerSeries Unit L)) (fun _ : Unit => c) :
      Unit ⊕ Unit → MvPowerSeries Unit L) (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) L)) = X := by
      funext s; rw [subst_X (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)]; rfl
    rw [this, subst_self]; rfl
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hiR, subst_X hasSubst_X_inr, hθX, hev, subst_X (hasSubst_sumElim_X_of_constantCoeff_eq_zero c hc)]; rfl
  · intro F
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hev, constantCoeff_subst hA () _ (fun s => by cases s <;> simp [hc]), hθc, hiR,
      constantCoeff_subst hA (Sum.inr ()) _ (fun _ => by simp)]
  · intro z hz hcz F hF
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    rw [hev]
    refine hasCoeffsIn_subst hA z _ (fun s => by cases s <;> simp [hc, hcz, hasCoeffsIn_X]) _ ?_
    have hk : Preserves φ' (z.toSubmodule.toAddSubgroup : Set L) := fun f hf => by
      change HasCoeffsIn (z : Set L) (iL (φ f))
      rw [hiL]; exact hasCoeffsIn_subst hA z _ (fun _ => ⟨hasCoeffsIn_X z _, by simp⟩) _ (hz f hf)
    refine (hθk (z.toSubmodule.toAddSubgroup) hk _).mpr ?_
    rw [hiR]; exact hasCoeffsIn_subst hA z _ (fun _ => ⟨hasCoeffsIn_X z _, by simp⟩) _ hF

theorem hasCoeffsIn_C (z : Subalgebra k L) {σ : Type} {f : L} (hf : f ∈ z) : HasCoeffsIn (z : Set L) (C f : MvPowerSeries σ L) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact hf
  · exact zero_mem z

theorem exists_eq_X_mul_of_constantCoeff_eq_zero (z : Subalgebra k L) {F : MvPowerSeries Unit L} (hF : HasCoeffsIn (z : Set L) F)
    (h0 : constantCoeff F = 0) : ∃ G, HasCoeffsIn (z : Set L) G ∧ F = X () * G := by
  obtain ⟨G, hG⟩ := (X_dvd_iff (s := ()) (φ := F)).mpr fun m hm => by
    have : m = 0 := by ext; exact hm
    subst this; rw [coeff_zero_eq_constantCoeff_apply, h0]
  refine ⟨G, fun d => ?_, hG⟩
  have := hF (Finsupp.single () 1 + d)
  rwa [hG, X, coeff_add_monomial_mul, one_mul] at this

theorem exists_isConstantCoeffSection_twist (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (φ θ : PowerSeriesHom k L Unit) (hφ : IsConstantCoeffSection φ) (hθ : IsConstantCoeffSection θ)
    (c : MvPowerSeries Unit L) (hc : constantCoeff c = 0) :
    ∃ ψ : PowerSeriesHom k L Unit, IsConstantCoeffSection ψ ∧ (∀ x, θ x = C x → ψ x = φ x) ∧
      (∀ x, θ x = C x * (1 + X ()) → ψ x = φ x * (1 + c)) ∧
      ∀ z : Subalgebra k L, Preserves φ z → HasCoeffsIn (z : Set L) c → Preserves θ z →
        Preserves ψ z ∧ (∀ f ∈ z, ∃ W, HasCoeffsIn (z : Set L) W ∧ ψ f = φ f + c * W) ∧
        (∀ m, IsUnitMultiple z θ m → ∃ W, HasCoeffsIn (z : Set L) W ∧ ψ m = φ m * (1 + c * W)) := by
  obtain ⟨E, hEC, hEX, hEc, hEk⟩ := exists_algHom_extending_of_constantCoeff_eq_zero hA hB φ hφ c hc
  refine ⟨E.comp θ, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun z hz hcz hθz => ⟨fun f hf => ?_, fun f hf => ?_, fun m hm => ?_⟩⟩
  · rw [AlgHom.comp_apply, hEc, hθ x]
  · rw [AlgHom.comp_apply, hx, hEC]
  · rw [AlgHom.comp_apply, hx, map_mul, map_add, map_one, hEC, hEX]
  · exact hEk z hz hcz _ (hθz f hf)
  · obtain ⟨G, hG, e⟩ := exists_eq_X_mul_of_constantCoeff_eq_zero z (F := θ f - C f) (fun d => by rw [map_sub]; exact sub_mem (hθz f hf d) (hasCoeffsIn_C z hf d))
      (by rw [map_sub, hθ f, constantCoeff_C, sub_self])
    refine ⟨E G, hEk z hz hcz G hG, ?_⟩
    rw [AlgHom.comp_apply, show θ f = C f + X () * G by rw [← e]; ring, map_add, map_mul, hEC, hEX]
  · obtain ⟨u, hu, hu1, hum⟩ := hm
    obtain ⟨G, hG, e⟩ := exists_eq_X_mul_of_constantCoeff_eq_zero z (F := u - 1)
      (fun d => by
        rw [map_sub, coeff_one]
        refine sub_mem (hu d) ?_
        split_ifs
        · exact one_mem z
        · exact zero_mem z)
      (by rw [map_sub, hu1, map_one, sub_self])
    refine ⟨E G, hEk z hz hcz G hG, ?_⟩
    rw [AlgHom.comp_apply, hum, show u = 1 + X () * G by rw [← e]; ring, map_mul, map_add, map_one, map_mul,
      hEC, hEX]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers

end PowerSeriesSubstitution

section ScaledConstantCoeffSection

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι : Type} [DecidableEq ι]

theorem exists_isConstantCoeffSection_scaled_on_list (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (a : PowerSeriesHom k L Unit) (ha : IsConstantCoeffSection a) (θ : ι → PowerSeriesHom k L Unit)
    (hθ : ∀ b, IsConstantCoeffSection (θ b)) (c : ι → MvPowerSeries Unit L) (hc : ∀ b, constantCoeff (c b) = 0)
    (y : ι → L) (hy : ∀ b b', θ b (y b') = if b' = b then C (y b') * (1 + X ()) else C (y b'))
    (l : List ι) (hl : l.Nodup) :
    ∃ Φ : PowerSeriesHom k L Unit, IsConstantCoeffSection Φ ∧ (∀ x, (∀ b, θ b x = C x) → Φ x = a x) ∧
      (∀ b, Φ (y b) = if b ∈ l then a (y b) * (1 + c b) else a (y b)) ∧
      ∀ z : Subalgebra k L, Preserves a z → (∀ b, HasCoeffsIn (z : Set L) (c b)) → (∀ b, Preserves (θ b) z) →
        Preserves Φ z ∧
        (∀ m, (∀ b, IsUnitMultiple z (θ b) m) → ∃ N, HasCoeffsIn (z : Set L) N ∧ constantCoeff N = 0 ∧
          Φ m = a m * (1 + N) ∧ (IsLocalSubalgebra z → (∀ b, HasCoeffsIn (nonUnitsIn z) (c b)) → HasCoeffsIn (nonUnitsIn z) N)) ∧
        (IsLocalSubalgebra z → (∀ b, HasCoeffsIn (nonUnitsIn z) (c b)) → ∀ f ∈ z, HasCoeffsIn (nonUnitsIn z) (Φ f - a f)) := by
  induction l with
  | nil =>
    refine ⟨a, ha, fun x _ => rfl, fun b => by simp, fun z hz _ _ => ⟨hz, fun m _ => ⟨0, fun d => by
      simp [zero_mem], by simp, by simp, fun _ _ d => ⟨by simp [zero_mem], fun h => h.2.1 (by simp)⟩⟩,
      fun _ _ f _ d => ⟨by simp [zero_mem], fun h => h.2.1 (by simp)⟩⟩⟩
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨Φ, hΦ, hΦx, hΦy, hΦz⟩ := ih hl'
    obtain ⟨ψ, hψ, hψx, hψy, hψz⟩ := exists_isConstantCoeffSection_twist hA hB Φ (θ b) hΦ (hθ b) (c b) (hc b)
    refine ⟨ψ, hψ, fun x hx => by rw [hψx x (hx b), hΦx x hx], fun b' => ?_, fun z hz hcz hθz => ?_⟩
    · by_cases e : b' = b
      · subst e
        rw [hψy _ (by rw [hy, if_pos rfl]), hΦy, if_neg hb, if_pos List.mem_cons_self]
      · rw [hψx _ (by rw [hy, if_neg e]), hΦy]
        simp only [List.mem_cons, e, false_or]
    · obtain ⟨hk, hm, hn⟩ := hΦz z hz hcz hθz
      obtain ⟨hk', hf', hm'⟩ := hψz z hk (hcz b) (hθz b)
      refine ⟨hk', fun m hmθ => ?_, fun hloc hcn f hf => ?_⟩
      · obtain ⟨N, hN, hN0, hNe, hNn⟩ := hm m hmθ
        obtain ⟨W, hW, hWe⟩ := hm' m (hmθ b)
        refine ⟨N + c b * W + N * (c b * W), ?_, ?_, ?_, fun hloc hcn => ?_⟩
        · exact fun d => by
            rw [map_add, map_add]
            exact add_mem (add_mem (hN d) (hasCoeffsIn_mul hA z (hcz b) hW d))
              (hasCoeffsIn_mul hA z hN (hasCoeffsIn_mul hA z (hcz b) hW) d)
        · simp [hN0, hc b]
        · rw [hWe, hNe]; ring
        · have h1 : HasCoeffsIn (nonUnitsIn z) (c b * W) := by
            rw [mul_comm]; exact hasCoeffsIn_nonUnitsIn_mul hA z hloc hW (hcn b)
          intro d
          rw [map_add, map_add]
          refine add_mem_nonUnitsIn hloc (add_mem_nonUnitsIn hloc (hNn hloc hcn d) (h1 d)) ?_
          rw [mul_comm]
          exact hasCoeffsIn_nonUnitsIn_mul hA z hloc (hasCoeffsIn_mul hA z (hcz b) hW) (hNn hloc hcn) d
      · obtain ⟨W, hW, hWe⟩ := hf' f hf
        have h1 : HasCoeffsIn (nonUnitsIn z) (c b * W) := by
          rw [mul_comm]; exact hasCoeffsIn_nonUnitsIn_mul hA z hloc hW (hcn b)
        intro d
        rw [hWe, show Φ f + c b * W - a f = (Φ f - a f) + c b * W by ring, map_add]
        exact add_mem_nonUnitsIn hloc (hn hloc hcn f hf d) (h1 d)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers

end ScaledConstantCoeffSection

end ScaledConstantCoeffSection

section ScaledDirectionTransfer

section PureTranscendentalConstantCoeff

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K Kc KU : Type u} [Field k] [Field K] [Algebra k K] [Field Kc] [Algebra k Kc] [Field KU] [Algebra k KU]
  {ι υ : Type}

theorem algHom_ext_of_isPureTranscendentalBy (hB : PowerSeriesHomExtensionLaws k) (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU)
    (hVc : IsPureTranscendentalBy ic μ) (hVU : IsPureTranscendentalBy κ w) {L : Type u} [CommRing L] [Algebra (⊥ : Subfield k) L]
    (φ₁ φ₂ : KU →ₐ[(⊥ : Subfield k)] L)
    (h1 : ∀ f, φ₁ (κ (ic f)) = φ₂ (κ (ic f))) (h2 : ∀ b, φ₁ (κ (μ b)) = φ₂ (κ (μ b)))
    (h3 : ∀ a, φ₁ (w a) = φ₂ (w a)) : φ₁ = φ₂ := by
  have hκ' := hB.algHom_ext_of_range_algebraMap_subset (Set.range ic ∪ Set.range μ) (φ₁.comp (κ.restrictScalars (⊥ : Subfield k)))
    (φ₂.comp (κ.restrictScalars (⊥ : Subfield k))) hVc.2 (by
      rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
      · exact h1 f
      · exact h2 b)
  have hκ : ∀ x : Kc, φ₁ (κ x) = φ₂ (κ x) := fun x => AlgHom.congr_fun hκ' x
  exact hB.algHom_ext_of_range_algebraMap_subset (Set.range κ ∪ Set.range w) φ₁ φ₂ hVU.2 (by
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact hκ f
    · exact h3 a)

theorem isConstantCoeffSection_of_isPureTranscendentalBy (hB : PowerSeriesHomExtensionLaws k) (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU)
    (hVc : IsPureTranscendentalBy ic μ) (hVU : IsPureTranscendentalBy κ w) (τ : PowerSeriesHom k KU Unit) (h1 : ∀ f, constantCoeff (τ (κ (ic f))) = κ (ic f))
    (h2 : ∀ b, constantCoeff (τ (κ (μ b))) = κ (μ b)) (h3 : ∀ a, constantCoeff (τ (w a)) = w a) : IsConstantCoeffSection τ := by
  have := algHom_ext_of_isPureTranscendentalBy hB ic μ κ w hVc hVU (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom ((constantCoeff : MvPowerSeries Unit KU →+* KU).comp τ.toRingHom))
    (AlgHom.id (⊥ : Subfield k) KU) h1 h2 h3
  exact fun f => AlgHom.congr_fun this f

theorem coeff_rescaleFamily_map_mul_eq {KB : Type u} [Field KB] [Algebra k KB] [Fintype ι] (ic : K →ₐ[k] Kc) (μ : ι → Kc)
    (κ : Kc →ₐ[k] KU) (jc : Kc →ₐ[k] KB) (jU : KU →ₐ[k] KB) (hj : ∀ f, jU (κ (ic f)) = jc (ic f))
    (αc : PowerSeriesHom k Kc Unit) (αU : PowerSeriesHom k KU Unit) (αB : PowerSeriesHom k KB Unit) (e : ι → ℤ) (u : KU) (hμ0 : ∀ b, μ b ≠ 0)
    (hhom : ∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
      coeff a (αc (ic f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = ic g * ∏ b, μ b ^ n b)
    (hU1 : ∀ f d, coeff d (αU (κ f)) = κ (coeff d (αc f)))
    (hB1 : ∀ f d, coeff d (αB (jc f)) = jc (coeff d (αc f)))
    (g : K) (n : ι → ℤ) (d : Unit →₀ ℕ) :
    coeff d (rescaleFamily (fun _ => jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b))) αB
        (jc (ic g * ∏ b, μ b ^ n b))) * jU (κ (∏ b, μ b ^ n b)) =
      jU (coeff d (rescaleFamily (fun _ => u) αU (κ (ic g * ∏ b, μ b ^ n b)))) * jc (∏ b, μ b ^ n b) := by
  obtain ⟨g', hg'⟩ := hhom g n d
  have hE : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (hμ0 b)
  have e1 : jc (coeff d (αc (ic g * ∏ b, μ b ^ n b))) * jc (∏ b, μ b ^ e b) ^ Finsupp.degree d =
      jc (ic g') * jc (∏ b, μ b ^ n b) := by
    rw [← map_pow, ← map_mul, hg', map_mul]
  have e2 : jU (κ (coeff d (αc (ic g * ∏ b, μ b ^ n b)))) * jU (κ (∏ b, μ b ^ e b)) ^ Finsupp.degree d =
      jc (ic g') * jU (κ (∏ b, μ b ^ n b)) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hg', map_mul, map_mul, hj]
  unfold rescaleFamily
  rw [coeff_rescale, coeff_rescale, prod_pow_eq_pow_degree, prod_pow_eq_pow_degree, hB1, hU1, map_mul (jU), map_pow]
  have hB0 : jU (κ (∏ b, μ b ^ e b)) ≠ 0 := by
    rw [map_ne_zero, map_ne_zero]; exact hE
  have hv : jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b)) * jU (κ (∏ b, μ b ^ e b)) =
      jU u * jc (∏ b, μ b ^ e b) := div_mul_cancel₀ _ hB0
  have hv' := congrArg (· ^ Finsupp.degree d) hv
  apply mul_right_cancel₀ (pow_ne_zero (Finsupp.degree d) hB0)
  linear_combination (jc (coeff d (αc (ic g * ∏ b, μ b ^ n b))) * jU (κ (∏ b, μ b ^ n b))) * hv' +
    (jU u ^ Finsupp.degree d * jU (κ (∏ b, μ b ^ n b))) * e1 -
    (jU u ^ Finsupp.degree d * jc (∏ b, μ b ^ n b)) * e2
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers

end PureTranscendentalConstantCoeff

section ScaledDirectionTransfer

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k : Type u} [Field k]

theorem scaledDirectionTransfers_of_powerSeriesMapProperties (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : ScaledDirectionTransfers k := by
  intro K _ _ Kc KU KB _ _ _ _ _ _ ι υ _ _ ic μ κ w jc jU αc αU αB θ e z M u hVc hVU hj hαc hhom hU hBx hθ
    hz hu hMμ hM0 hak has
  intro v
  have hμ0 : ∀ b, μ b ≠ 0 := hVc.1.ne_zero
  have hαU : IsConstantCoeffSection αU := isConstantCoeffSection_of_isPureTranscendentalBy hB ic μ κ w hVc hVU αU
    (fun f => by rw [← coeff_zero_eq_constantCoeff_apply, hU.1, coeff_zero_eq_constantCoeff_apply, hαc])
    (fun b => by rw [← coeff_zero_eq_constantCoeff_apply, hU.1, coeff_zero_eq_constantCoeff_apply, hαc])
    (fun a => by rw [hU.2 a, constantCoeff_C])
  have hθM : ∀ b, IsConstantCoeffSection (θ b) := fun b => isConstantCoeffSection_of_isPureTranscendentalBy hB ic μ κ w hVc hVU (θ b)
    (fun f => by rw [(hθ b).1 f, constantCoeff_C])
    (fun b' => by rw [(hθ b).2.2.1 b']; split_ifs <;> simp)
    (fun a => by rw [(hθ b).2.1 a, constantCoeff_C])
  let a : PowerSeriesHom k KU Unit := ((rescaleAlgHom fun _ : Unit => u).restrictScalars (⊥ : Subfield k)).comp αU
  have haf : (⇑a) = rescaleFamily (fun _ => u) αU := funext fun f => by
    simp [a, rescaleFamily, rescaleAlgHom_apply]
  have haM : IsConstantCoeffSection a := fun f => by
    rw [haf, rescaleFamily, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, hαU]
  have hak' : Preserves a z := by rw [haf]; exact hak
  choose U hUz hU1 hUe using fun b => has _ (hMμ b)
  have hone : IsUnitIn z 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hinv : ∀ b, HasCoeffsIn (z : Set KU) (U b)⁻¹ ∧ U b * (U b)⁻¹ = 1 := fun b =>
    hA.coefIn_inv (R := z) (hUz b) (by rw [hU1]; exact hone)
  let c : ι → MvPowerSeries Unit KU := fun b => (U b)⁻¹ - 1
  have hc0 : ∀ b, constantCoeff (c b) = 0 := fun b => by
    simp only [c, map_sub, MvPowerSeries.constantCoeff_inv, hU1, inv_one, map_one, sub_self]
  have hcz : ∀ b, HasCoeffsIn (z : Set KU) (c b) := fun b d => by
    simp only [c, map_sub, coeff_one]
    refine sub_mem ((hinv b).1 d) ?_
    split_ifs
    · exact one_mem z
    · exact zero_mem z
  obtain ⟨Φ, hΦ, hΦx, hΦy, hΦz⟩ := exists_isConstantCoeffSection_scaled_on_list hA hB a haM θ hθM c hc0 (fun b => κ (μ b))
    (fun b b' => (hθ b).2.2.1 b') Finset.univ.toList (Finset.nodup_toList _)
  have hΦy' : ∀ b, Φ (κ (μ b)) = C (κ (μ b)) := fun b => by
    rw [hΦy, if_pos (Finset.mem_toList.mpr (Finset.mem_univ b))]
    change a (κ (μ b)) * (1 + ((U b)⁻¹ - 1)) = _
    rw [haf, hUe, add_sub_cancel, mul_assoc, (hinv b).2, mul_one]
  have hΦic : ∀ f, Φ (κ (ic f)) = a (κ (ic f)) := fun f => hΦx _ fun b => (hθ b).1 f
  have hΦw : ∀ a', Φ (w a') = C (w a') := fun a' => by
    rw [hΦx _ fun b => (hθ b).2.1 a', haf, rescaleFamily, hU.2 a', rescale_C]
  let Ψ : KU →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit KB :=
    ((rescaleAlgHom fun _ : Unit => v).restrictScalars (⊥ : Subfield k)).comp (αB.comp (jU.restrictScalars (⊥ : Subfield k)))
  have hΨ : ∀ f, Ψ f = rescaleFamily (fun _ => v) αB (jU f) := fun f => by
    simp [Ψ, rescaleFamily, rescaleAlgHom_apply]
  let Mp : MvPowerSeries Unit KU →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit KB :=
    Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (MvPowerSeries.map (jU : KU →+* KB))
  have hPsiEqComp : Ψ = Mp.comp Φ := by
    refine algHom_ext_of_isPureTranscendentalBy hB ic μ κ w hVc hVU Ψ (Mp.comp Φ) (fun f => ?_) (fun b => ?_) (fun a' => ?_)
    · rw [hΨ, AlgHom.comp_apply, hΦic, hj, haf]
      refine MvPowerSeries.ext fun d => ?_
      have := coeff_rescaleFamily_map_mul_eq ic μ κ jc jU hj αc αU αB e u hμ0 hhom hU.1 hBx.1 f 0 d
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, map_one] at this
      rw [this]
      rfl
    · have h1 := hBx.2 (Sum.inl b)
      simp only [Sum.elim_inl] at h1
      rw [hΨ, AlgHom.comp_apply, hΦy', rescaleFamily, h1, rescale_C]
      simp [Mp]
    · have h1 := hBx.2 (Sum.inr a')
      simp only [Sum.elim_inr] at h1
      rw [hΨ, AlgHom.comp_apply, hΦw, rescaleFamily, h1, rescale_C]
      simp [Mp]
  have hΨM : ∀ f, rescaleFamily (fun _ => v) αB (jU f) = MvPowerSeries.map (jU : KU →+* KB) (Φ f) := fun f => by
    rw [← hΨ, hPsiEqComp]; rfl
  obtain ⟨hΦk, hΦm, hΦn⟩ := hΦz z hak' hcz (fun b => (hθ b).2.2.2.1)
  have hmapz : ∀ F : MvPowerSeries Unit KU, HasCoeffsIn (z : Set KU) F →
      HasCoeffsIn ((z.map jU : Subalgebra k KB) : Set KB) (MvPowerSeries.map (jU : KU →+* KB) F) := fun F hF d => by
    rw [MvPowerSeries.coeff_map]; exact ⟨_, hF d, rfl⟩
  have hone' : HasCoeffsIn (z : Set KU) (1 : MvPowerSeries Unit KU) := by
    have := hasCoeffsIn_C (σ := Unit) z (one_mem z); rwa [map_one] at this
  have hps : ∀ b, (∏ b', μ b' ^ (Pi.single b (1:ℤ) : ι → ℤ) b') = μ b := fun b => by
    rw [Finset.prod_eq_single b (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb', zpow_zero])
      (fun h => absurd (Finset.mem_univ b) h), Pi.single_eq_same, zpow_one]
  have h3eq : ∀ b, rescaleFamily (fun _ => v) αB (jc (μ b)) =
      C (jc (μ b)) * MvPowerSeries.map (jU : KU →+* KB) (U b) := fun b => by
    refine MvPowerSeries.ext fun d => ?_
    have h0 := coeff_rescaleFamily_map_mul_eq ic μ κ jc jU hj αc αU αB e u hμ0 hhom hU.1 hBx.1 1 (Pi.single b 1) d
    simp only [hps, map_one, one_mul] at h0
    have h1 : coeff d (rescaleFamily (fun _ => v) αB (jc (μ b))) * jU (κ (μ b)) =
        jU (coeff d (rescaleFamily (fun _ => u) αU (κ (μ b)))) * jc (μ b) := h0
    have hκμ : jU (κ (μ b)) ≠ 0 := by rw [map_ne_zero, map_ne_zero]; exact hμ0 b
    apply mul_right_cancel₀ hκμ
    rw [h1, hUe, coeff_C_mul, map_mul, coeff_C_mul, MvPowerSeries.coeff_map]
    simp only [RingHom.coe_coe]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    show HasCoeffsIn _ (rescaleFamily (fun _ => v) αB (jU f))
    rw [hΨM]; exact hmapz _ (hΦk f hf)
  · intro m hm
    obtain ⟨N, hNz, hN0, hNe, -⟩ := hΦm m (fun b => (hθ b).2.2.2.2 m hm)
    obtain ⟨Um, hUmz, hUm1, hUme⟩ := has m hm
    refine ⟨MvPowerSeries.map (jU : KU →+* KB) (Um * (1 + N)),
      hmapz _ (hasCoeffsIn_mul hA z hUmz (fun d => by rw [map_add]; exact add_mem (hone' d) (hNz d))), ?_, ?_⟩
    · rw [MvPowerSeries.constantCoeff_map, map_mul, map_add, map_one, hUm1, hN0]; simp
    · rw [hΨM, hNe, haf, hUme]; simp only [map_mul, MvPowerSeries.map_C, RingHom.coe_coe]; ring
  · intro b
    exact ⟨MvPowerSeries.map (jU : KU →+* KB) (U b), hmapz _ (hUz b),
      by rw [MvPowerSeries.constantCoeff_map, hU1, map_one], h3eq b⟩
  · intro hvis
    by_cases hcase : ∃ b, ∃ d : Unit →₀ ℕ, d ≠ 0 ∧ IsUnitIn z (coeff d (U b))
    · obtain ⟨b, d, hd, hub⟩ := hcase
      refine ⟨d, hd, Or.inr ⟨jc (μ b), Or.inr ⟨b, rfl⟩, ?_⟩⟩
      rw [h3eq b, coeff_C_mul, MvPowerSeries.coeff_map,
        mul_div_cancel_left₀ _ ((map_ne_zero jc).mpr (hμ0 b))]
      exact isUnitIn_map jU hub
    · push Not at hcase
      have hcn : ∀ b, HasCoeffsIn (nonUnitsIn z) (c b) := fun b => by
        have h1 : HasCoeffsIn (nonUnitsIn z) (1 - U b) := fun d => by
          by_cases hd : d = 0
          · subst hd
            rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_one, hU1,
              sub_self]
            exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
          · rw [map_sub, coeff_one, if_neg hd, zero_sub]
            exact neg_mem_nonUnitsIn hz ⟨hUz b d, hcase b d hd⟩
        have : c b = (U b)⁻¹ * (1 - U b) := by
          simp only [c]; rw [mul_sub, mul_one, mul_comm _ (U b), (hinv b).2]
        rw [this]; exact hasCoeffsIn_nonUnitsIn_mul hA z hz (hinv b).1 h1
      obtain ⟨d, hd, h | h⟩ := hvis
      · obtain ⟨f, hf, hfu⟩ := h
        refine ⟨d, hd, Or.inl ⟨jU f, ⟨f, hf, rfl⟩, ?_⟩⟩
        rw [hΨM, MvPowerSeries.coeff_map]
        have := isUnitIn_add_of_mem_nonUnitsIn hz hfu (hΦn hz hcn f hf d)
        rw [map_sub, haf, add_sub_cancel] at this
        exact isUnitIn_map jU this
      · obtain ⟨m, hm, hmu⟩ := h
        obtain ⟨N, hNz, hN0, hNe, hNn⟩ := hΦm m (fun b => (hθ b).2.2.2.2 m hm)
        obtain ⟨Um, hUmz, hUm1, hUme⟩ := has m hm
        have hm0 := hM0 m hm
        refine ⟨d, hd, Or.inr ⟨jU m, Or.inl ⟨m, hm, rfl⟩, ?_⟩⟩
        rw [hΨM, MvPowerSeries.coeff_map, RingHom.coe_coe, ← map_div₀]
        apply isUnitIn_map jU
        rw [hUme, coeff_C_mul, mul_div_cancel_left₀ _ hm0] at hmu
        have e1 : coeff d (Φ m) / m = coeff d Um + coeff d (Um * N) := by
          rw [hNe, haf, hUme, mul_assoc, coeff_C_mul, mul_div_cancel_left₀ _ hm0, mul_add, mul_one, map_add]
        rw [e1]; exact isUnitIn_add_of_mem_nonUnitsIn hz hmu (hasCoeffsIn_nonUnitsIn_mul hA z hz hUmz (hNn hz hcn) d)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers

end ScaledDirectionTransfer

end ScaledDirectionTransfer

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem hasseOperatorsLowerWeight_of_regularChartLogCoord (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : PowerSeriesHomExtensionLaws k) (hR : RegularChartLogCoord k) : HasseOperatorsLowerWeight k :=
  ScaledDirectionTransfers.hasseOperatorsLowerWeight_of_powerSeriesHomExtensionLaws hB hR

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
