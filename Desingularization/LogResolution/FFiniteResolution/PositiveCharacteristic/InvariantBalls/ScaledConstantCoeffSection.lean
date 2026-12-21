module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses

@[expose] public section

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
