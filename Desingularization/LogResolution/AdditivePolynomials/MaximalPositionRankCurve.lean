import Desingularization.LogResolution.AdditivePolynomials.StabilizerCurveLevel

section StabilizerCurveLevelExistence

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem isLevelAtLeast_succ {R : Type u} [CommRing R] {r : ℕ} {c : Matrix (Fin m) (Fin m) R} (hc : IsLevelAtLeast r c)
    (h : ∀ a l : Fin m, (a : ℕ) = l + r → c a l = 0) : IsLevelAtLeast (r + 1) c := by
  intro a l h1 h2
  rcases Nat.lt_or_ge (a : ℕ) (l + r) with h3 | h3
  · exact hc a l h1 h3
  · exact h a l (by omega)

theorem nonempty_stabilizerCurveLevelData {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : TotalDegreeBounded J)
    (hγ : ∃ γ : Matrix (Fin m) (Fin m) (Polynomial κ), MemUnitriangularStabilizer Polynomial.C J γ ∧
      γ.map (fun f => f.coeff 0) = 1 ∧ γ ≠ 1) : Nonempty (StabilizerCurveLevelData p J) := by
  classical
  let GoodK : ℕ → Prop := fun r => ∃ c : Matrix (Fin m) (Fin m) (Polynomial κ),
    MemUnitriangularStabilizer Polynomial.C J c ∧ c.map (fun f => f.coeff 0) = 1 ∧ IsLevelAtLeast r c ∧ c ≠ 1
  have hg1 : GoodK 1 := by
    obtain ⟨γ, h1, h2, h3⟩ := hγ
    exact ⟨γ, h1, h2, fun a l h h' => by omega, h3⟩
  have hbd : ∀ r, GoodK r → r < m := by
    intro r ⟨c, h1, _, h3, h4⟩
    by_contra hr
    exact h4 (eq_one_of_isLevelAtLeast_of_le (by omega) h1.1 h3)
  let r := Nat.findGreatest GoodK m
  have hgr : GoodK r := Nat.findGreatest_spec (hbd 1 hg1).le hg1
  have hr1 : 1 ≤ r := Nat.le_findGreatest (hbd 1 hg1).le hg1
  have hng : ¬ GoodK (r + 1) := by
    intro h
    have := hbd _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (by omega) h
  have noG : ∀ c : Matrix (Fin m) (Fin m) (Polynomial κ), MemUnitriangularStabilizer Polynomial.C J c →
      c.map (fun f => f.coeff 0) = 1 → IsLevelAtLeast (r + 1) c → c = 1 := by
    intro c h1 h2 h3
    by_contra h4
    exact hng ⟨c, h1, h2, h3, h4⟩
  let DegK : ℕ → Prop := fun d => ∃ c : Matrix (Fin m) (Fin m) (Polynomial κ),
    MemUnitriangularStabilizer Polynomial.C J c ∧ c.map (fun f => f.coeff 0) = 1 ∧ IsLevelAtLeast r c ∧ NatDegreeSubdiagonalLE r d c ∧ c ≠ 1
  have hex : ∃ d, DegK d := by
    obtain ⟨c, h1, h2, h3, h4⟩ := hgr
    exact ⟨Finset.univ.sup fun al : Fin m × Fin m => (c al.1 al.2).natDegree, c, h1, h2, h3,
      fun a l _ => Finset.le_sup (f := fun al : Fin m × Fin m => (c al.1 al.2).natDegree)
        (Finset.mem_univ (a, l)), h4⟩
  let d := Nat.find hex
  have hdK : DegK d := Nat.find_spec hex
  have G1 : ∀ (F : Type u) [Field F] (T : κ →+* F), IsSeparableHom p T →
      ∀ c : Matrix (Fin m) (Fin m) (Polynomial F), MemUnitriangularStabilizer (Polynomial.C.comp T) J c →
      c.map (fun f => f.coeff 0) = 1 → IsLevelAtLeast (r + 1) c → c = 1 := by
    intro F _ T hT c hc h0 hl
    by_contra h1
    obtain ⟨a, l, k, hal, hk⟩ := exists_coeff_ne_zero_of_ne_one hc.1 h1
    obtain ⟨c₀, hst, h00, hnz, _, hlev, _⟩ := exists_memUnitriangularStabilizer_C_preserving_level hS hJ T hT c hc h0 a l k hk
    have := noG c₀ hst h00 (hlev _ hl)
    rw [this, Matrix.one_apply_ne hal, Polynomial.coeff_zero] at hnz
    exact hnz rfl
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := hdK
    rw [hd0'] at h4
    apply h5
    apply noG c h1 h2
    apply isLevelAtLeast_succ h3
    intro a l hal
    have hne : a ≠ l := fun e => by rw [e] at hal; omega
    rw [Polynomial.eq_C_of_natDegree_le_zero (h4 a l hal)]
    have := congrFun (congrFun h2 a) l
    simp only [Matrix.map_apply, Matrix.one_apply_ne hne] at this
    rw [this, map_zero]
  refine ⟨⟨r, d, hr1, hd1, G1, ?_, ⟨hdK.choose, hdK.choose_spec.1, hdK.choose_spec.2.1,
    hdK.choose_spec.2.2.1, hdK.choose_spec.2.2.2.1, hdK.choose_spec.2.2.2.2⟩⟩⟩
  intro F _ T hT c hc h0 hl hdeg
  by_cases hz : ∀ a l : Fin m, (a : ℕ) = l + r → c a l = 0
  · exact G1 F T hT c hc h0 (isLevelAtLeast_succ hl hz)
  · push Not at hz
    obtain ⟨a, l, hal, hne⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k, (c a l).coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Polynomial.ext fun k => by simpa using h k)
    obtain ⟨c₀, hst, h00, hnz, _, hlev, hdg⟩ := exists_memUnitriangularStabilizer_C_preserving_level hS hJ T hT c hc h0 a l k hk
    have hal' : a ≠ l := fun e => by rw [e] at hal; omega
    have hc1 : c₀ ≠ 1 := by
      intro e
      rw [e, Matrix.one_apply_ne hal', Polynomial.coeff_zero] at hnz
      exact hnz rfl
    have := Nat.find_min' hex ⟨c₀, hst, h00, hlev r hl, hdg r (d - 1) hdeg, hc1⟩
    omega

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end StabilizerCurveLevelExistence

section CurveOfLevelDegree

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem infinite_of_isSepClosed (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    [IsSepClosed κ] : Infinite κ := by
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  letI := Fintype.ofFinite κ
  set q := Fintype.card κ with hq
  have hq2 : 1 < q := Fintype.one_lt_card
  have hqC : (q : κ) = 0 := FiniteField.cast_card_eq_zero κ
  have hqP : (q : Polynomial κ) = 0 := by rw [← Polynomial.C_eq_natCast, hqC, map_zero]
  let f : Polynomial κ := Polynomial.X ^ q - Polynomial.X - 1
  have hsep : f.Separable := by
    refine ⟨0, -1, ?_⟩
    simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, hqC, hqP, map_zero, zero_mul, Polynomial.C_eq_natCast]
    ring
  have hdeg : f.degree ≠ 0 := by
    intro h
    have h2 := congrArg (fun g => g.coeff q) (Polynomial.eq_C_of_degree_eq_zero h)
    have hq1 : q ≠ 1 := by omega
    have hq0 : q ≠ 0 := by omega
    simp [f, Polynomial.coeff_X, Polynomial.coeff_one, hq0, Ne.symm hq1, Ne.symm hq0] at h2
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root f hdeg hsep
  have hx' : x ^ q - x - 1 = 0 := by simpa [f] using hx
  rw [hq, FiniteField.pow_card, sub_self, zero_sub, neg_eq_zero] at hx'
  exact one_ne_zero hx'

theorem map_coeff_zero_eq_map_constantCoeff {F : Type u} [CommRing F] (c : Matrix (Fin m) (Fin m) (Polynomial F)) :
    c.map (fun f => f.coeff 0) = c.map Polynomial.constantCoeff := by
  ext; simp

theorem map_coeff_zero_mul {F : Type u} [CommRing F] (c c' : Matrix (Fin m) (Fin m) (Polynomial F)) :
    (c * c').map (fun f => f.coeff 0) = c.map (fun f => f.coeff 0) * c'.map (fun f => f.coeff 0) := by
  rw [map_coeff_zero_eq_map_constantCoeff, map_coeff_zero_eq_map_constantCoeff, map_coeff_zero_eq_map_constantCoeff, Matrix.map_mul]

theorem map_coeff_zero_inv {F : Type u} [CommRing F] {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsLowerUnitriangular c) : (c⁻¹).map (fun f => f.coeff 0) = (c.map (fun f => f.coeff 0))⁻¹ := by
  rw [map_coeff_zero_eq_map_constantCoeff, map_coeff_zero_eq_map_constantCoeff, map_inv_of_isLowerUnitriangular _ hc]

theorem memUnitriangularStabilizer_map_of_comp_C {κ F : Type u} [Field κ] [CommRing F] {J : Set (MvPolynomial (Fin m) κ)}
    (T : κ →+* F) (f : Polynomial F →+* Polynomial F) (hf : f.comp Polynomial.C = Polynomial.C)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : MemUnitriangularStabilizer (Polynomial.C.comp T) J c) :
    MemUnitriangularStabilizer (Polynomial.C.comp T) J (c.map f) := by
  have h := memUnitriangularStabilizer_map _ f J c hc
  rwa [← RingHom.comp_assoc, hf] at h

theorem isLevelAtLeast_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ}
    {c : Matrix (Fin m) (Fin m) R} (hc : IsLevelAtLeast r c) : IsLevelAtLeast r (c.map f) := by
  intro a l h1 h2
  simp [hc a l h1 h2]

def IsCurveOfLevelDegree {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {F : Type u} [Field F] (T : κ →+* F) (c : Matrix (Fin m) (Fin m) (Polynomial F)) : Prop :=
  MemUnitriangularStabilizer (Polynomial.C.comp T) J c ∧ c.map (fun f => f.coeff 0) = 1 ∧ IsLevelAtLeast S.r c ∧ NatDegreeSubdiagonalLE S.r S.d c

theorem isCurveOfLevelDegree_mul {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {F : Type u} [Field F] (T : κ →+* F) {c c' : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) (hc' : IsCurveOfLevelDegree S T c') : IsCurveOfLevelDegree S T (c * c') := by
  refine ⟨memUnitriangularStabilizer_mul _ J hc.1 hc'.1, by rw [map_coeff_zero_mul, hc.2.1, hc'.2.1, one_mul],
    isLevelAtLeast_mul hc.1.1 hc'.1.1 hc.2.2.1 hc'.2.2.1, fun a l h => ?_⟩
  rw [mul_apply_eq_add_of_isLevelAtLeast hc.1.1 hc'.1.1 hc.2.2.1 a l (by have := S.hr; omega) h.le]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hc.2.2.2 a l h) (hc'.2.2.2 a l h))

theorem isCurveOfLevelDegree_inv {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] (T : κ →+* F) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) : IsCurveOfLevelDegree S T c⁻¹ := by
  refine ⟨memUnitriangularStabilizer_inv_of_isDomain EB _ _ hc.1, by rw [map_coeff_zero_inv hc.1.1, hc.2.1, inv_one],
    isLevelAtLeast_inv hc.1.1 hc.2.2.1, fun a l h => ?_⟩
  rw [inv_apply_eq_neg_of_isLevelAtLeast hc.1.1 hc.2.2.1 a l (by have := S.hr; omega) h.le, Polynomial.natDegree_neg]
  exact hc.2.2.2 a l h

theorem natDegree_le_pred_of_coeff_eq_zero {F : Type u} [CommRing F] {f : Polynomial F} {d : ℕ} (hf : f.natDegree ≤ d)
    (hd : f.coeff d = 0) : f.natDegree ≤ d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hf ⊢
  intro N hN
  rcases Nat.lt_or_ge d N with h | h
  · exact hf N h
  · have hN' : N = d := by omega
    rw [hN']
    exact hd

theorem taylor_coeff_of_natDegree_le {F : Type u} [CommRing F] (f : Polynomial F) (y : F) {d : ℕ}
    (hf : f.natDegree ≤ d) : (Polynomial.taylor y f).coeff d = f.coeff d := by
  rw [Polynomial.taylor_coeff]
  have hC : Polynomial.hasseDeriv d f = Polynomial.C (f.coeff d) := by
    ext n
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hC, Polynomial.eval_C]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end CurveOfLevelDegree

section OneParameterSubgroup

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem map_comp_X_add_C_eq_mul_map_eval {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] (T : κ →+* F) (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsCurveOfLevelDegree S T c) (y : F) :
    c.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C y)) =
      c * c.map (Polynomial.C.comp (Polynomial.evalRingHom y)) := by
  set τ := Polynomial.compRingHom (Polynomial.X + Polynomial.C y) with hτ
  set ε : Polynomial F →+* Polynomial F := Polynomial.C.comp (Polynomial.evalRingHom y) with hε
  have hτC : τ.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [τ]
  have hεC : ε.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [ε]
  have hX := memUnitriangularStabilizer_map_of_comp_C T τ hτC hc.1
  have hY := memUnitriangularStabilizer_map_of_comp_C T ε hεC hc.1
  set X' := c.map τ with hX'
  set Y := c.map ε with hY'
  have uX := hX.1
  have uY := hY.1
  have uc := hc.1.1
  have lX : IsLevelAtLeast S.r X' := isLevelAtLeast_map τ hc.2.2.1
  have lY : IsLevelAtLeast S.r Y := isLevelAtLeast_map ε hc.2.2.1
  have hτf : ∀ f, τ f = Polynomial.taylor y f := by
    intro f; rw [Polynomial.taylor_apply]; rfl
  have hst : MemUnitriangularStabilizer (Polynomial.C.comp T) J (X' * Y⁻¹ * c⁻¹) :=
    memUnitriangularStabilizer_mul _ J (memUnitriangularStabilizer_mul _ J hX (memUnitriangularStabilizer_inv_of_isDomain EB _ _ hY)) (memUnitriangularStabilizer_inv_of_isDomain EB _ _ hc.1)
  have h0 : (X' * Y⁻¹ * c⁻¹).map (fun f => f.coeff 0) = 1 := by
    rw [map_coeff_zero_mul, map_coeff_zero_mul, map_coeff_zero_inv uY, map_coeff_zero_inv uc, hc.2.1, inv_one, mul_one]
    have : X'.map (fun f => f.coeff 0) = Y.map (fun f => f.coeff 0) := by
      ext a l
      simp only [Matrix.map_apply, X', Y, hτf, Polynomial.taylor_coeff_zero, ε, RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.coeff_C_zero]
    rw [this, map_coeff_zero_eq_map_constantCoeff]; exact mul_inv_eq_one_of_isLowerUnitriangular (isLowerUnitriangular_map _ uY)
  have lXY : IsLevelAtLeast S.r (X' * Y⁻¹) := isLevelAtLeast_mul uX (isLowerUnitriangular_inv uY) lX (isLevelAtLeast_inv uY lY)
  have hl : IsLevelAtLeast S.r (X' * Y⁻¹ * c⁻¹) :=
    isLevelAtLeast_mul (isLowerUnitriangular_mul uX (isLowerUnitriangular_inv uY)) (isLowerUnitriangular_inv uc) lXY (isLevelAtLeast_inv uc hc.2.2.1)
  have hdeg : NatDegreeSubdiagonalLE S.r (S.d - 1) (X' * Y⁻¹ * c⁻¹) := by
    intro a l h
    have hrl : (l : ℕ) < a := by have := S.hr; omega
    have he : (X' * Y⁻¹ * c⁻¹) a l = τ (c a l) - ε (c a l) - c a l := by
      rw [mul_apply_eq_add_of_isLevelAtLeast (isLowerUnitriangular_mul uX (isLowerUnitriangular_inv uY)) (isLowerUnitriangular_inv uc) lXY a l hrl h.le,
        mul_apply_eq_add_of_isLevelAtLeast uX (isLowerUnitriangular_inv uY) lX a l hrl h.le, inv_apply_eq_neg_of_isLevelAtLeast uY lY a l hrl h.le,
        inv_apply_eq_neg_of_isLevelAtLeast uc hc.2.2.1 a l hrl h.le]
      simp only [X', Y, Matrix.map_apply]; ring
    rw [he]
    have hf := hc.2.2.2 a l h
    have hεd : (ε (c a l)).natDegree = 0 := by simp [ε]
    apply natDegree_le_pred_of_coeff_eq_zero
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ (by omega))) hf)
      rw [hτf, Polynomial.natDegree_taylor]; exact hf
    · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hτf, taylor_coeff_of_natDegree_le _ _ hf]
      have : (ε (c a l)).coeff S.d = 0 := by
        simp only [ε, RingHom.comp_apply, Polynomial.coeff_C]
        rw [if_neg (by have := S.hd; omega)]
      rw [this]; ring
  have he1 := S.G2 F T hT _ hst h0 hl hdeg
  have h1 : X' * Y⁻¹ = c := by
    calc X' * Y⁻¹ = X' * Y⁻¹ * c⁻¹ * c := by rw [mul_assoc (X' * Y⁻¹), inv_mul_eq_one_of_isLowerUnitriangular uc, mul_one]
      _ = c := by rw [he1, one_mul]
  calc X' = X' * Y⁻¹ * Y := by rw [mul_assoc, inv_mul_eq_one_of_isLowerUnitriangular uY, mul_one]
    _ = c * Y := by rw [h1]

theorem isOneParameterSubgroup_of_isCurveOfLevelDegree {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] [Infinite F] (T : κ →+* F) (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsCurveOfLevelDegree S T c) : IsOneParameterSubgroup c := by
  refine ⟨hc.2.1, fun i j => ?_⟩
  ext a l
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have hPQ : Polynomial.hasseDeriv i (c a l) = ∑ b, Polynomial.C ((c a b).coeff i) * c b l := by
    apply Polynomial.funext; intro y
    have := congrArg (fun M => (M a l).coeff i) (map_comp_X_add_C_eq_mul_map_eval S EB T hT hc y)
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.coe_compRingHom_apply,
      ← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.finsetSum_coeff,
      RingHom.comp_apply, Polynomial.coeff_mul_C, Polynomial.coe_evalRingHom] at this
    rw [this, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have := congrArg (fun P => P.coeff j) hPQ
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at this
  rw [add_comm j i] at this
  exact this.symm

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end OneParameterSubgroup

section RescaleCurve

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem coeff_eq_zero_of_not_dvd_of_coeff_one_eq_zero {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {F : Type u} [Field F] (T : κ →+* F) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsOneParameterSubgroup c) (h1 : c.map (fun f => f.coeff 1) = 0) :
    ∀ n, ¬ p ∣ n → c.map (fun f => f.coeff n) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
    ⟨n - 1, by have : n ≠ 0 := fun h => hn (h ▸ dvd_zero p); omega⟩
  have := hc.2 k 1
  rw [h1, Matrix.mul_zero, Nat.choose_succ_self_right] at this
  have hne : ((k + 1 : ℕ) : F) ≠ 0 := by
    rw [← map_natCast T]; intro h; apply hn
    exact (CharP.cast_eq_zero_iff κ p _).mp ((map_eq_zero T).mp h)
  exact (smul_eq_zero.mp this.symm).resolve_left hne

theorem eq_one_of_map_coeff_one_eq_zero {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J) (EB : ReducedEchelonBasis J) {F : Type u} [Field F]
    [Infinite F] (T : κ →+* F) (hT : IsSeparableHom p T) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) (h1 : c.map (fun f => f.coeff 1) = 0) : c = 1 := by
  have hz := coeff_eq_zero_of_not_dvd_of_coeff_one_eq_zero T (isOneParameterSubgroup_of_isCurveOfLevelDegree S EB T hT hc) h1
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp2 : 2 ≤ p := hp.out.two_le
  let ex : Polynomial F →+* Polynomial F := (Polynomial.expand F p).toRingHom
  let c₁ := c.map (Polynomial.contract p)
  have hec : ∀ a l, Polynomial.expand F p (Polynomial.contract p (c a l)) = c a l := by
    intro a l; ext n
    rw [Polynomial.coeff_expand (Nat.pos_of_ne_zero hp0), Polynomial.coeff_contract hp0]
    split_ifs with h
    · rw [Nat.div_mul_cancel h]
    · have := congrFun (congrFun (hz n h) a) l; simpa using this.symm
  have hcm : c₁.map ex = c := Matrix.ext fun a l => by simp [c₁, ex, hec]
  have hst : MemUnitriangularStabilizer (Polynomial.C.comp T) J c₁ := by
    apply memUnitriangularStabilizer_of_map_of_injective EB _ ex (Polynomial.expand_injective (Nat.pos_of_ne_zero hp0))
    have : ex.comp (Polynomial.C.comp T) = Polynomial.C.comp T := RingHom.ext fun x => by simp [ex]
    rw [this, hcm]; exact hc.1
  have h0 : c₁.map (fun f => f.coeff 0) = 1 := by
    rw [← hc.2.1]; ext a l; simp [c₁, Polynomial.coeff_contract hp0]
  have hcz : Polynomial.contract p (0 : Polynomial F) = 0 := by
    ext n; simp [Polynomial.coeff_contract hp0]
  have hl : IsLevelAtLeast S.r c₁ := fun a l h h' => by simp [c₁, hc.2.2.1 a l h h', hcz]
  have hd : NatDegreeSubdiagonalLE S.r (S.d - 1) c₁ := by
    intro a l h
    have h1 := hc.2.2.2 a l h
    rw [← hec a l, Polynomial.natDegree_expand] at h1
    have := Nat.mul_le_mul_left (Polynomial.contract p (c a l)).natDegree hp2
    have hd1 := S.hd
    show (Polynomial.contract p (c a l)).natDegree ≤ S.d - 1
    omega
  have := S.G2 F T hT c₁ hst h0 hl hd
  rw [← hcm, this, Matrix.map_one ex (map_zero ex) (map_one ex)]

noncomputable def rescaleX {F : Type u} [CommRing F] (t : F) : Polynomial F →+* Polynomial F :=
  Polynomial.compRingHom (Polynomial.C t * Polynomial.X)

theorem coeff_rescaleX {F : Type u} [CommRing F] (t : F) (f : Polynomial F) (n : ℕ) :
    (rescaleX t f).coeff n = t ^ n * f.coeff n := by
  simp [rescaleX, Polynomial.comp_C_mul_X_coeff]; ring

theorem isCurveOfLevelDegree_map_rescaleX {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {F : Type u} [Field F] (T : κ →+* F) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) (t : F) : IsCurveOfLevelDegree S T (c.map (rescaleX t)) := by
  refine ⟨memUnitriangularStabilizer_map_of_comp_C T _ (RingHom.ext fun a => by simp [rescaleX]) hc.1, ?_, isLevelAtLeast_map _ hc.2.2.1, ?_⟩
  · rw [← hc.2.1]; ext a l; simp [coeff_rescaleX]
  · intro a l h
    have h1 := hc.2.2.2 a l h
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at h1 ⊢
    intro N hN; simp [coeff_rescaleX, h1 N hN]

theorem map_coeff_map_rescaleX {F : Type u} [CommRing F] (t : F) (c : Matrix (Fin m) (Fin m) (Polynomial F))
    (k : ℕ) : (c.map (rescaleX t)).map (fun f => f.coeff k) = t ^ k • c.map (fun f => f.coeff k) := by
  ext a l; simp [coeff_rescaleX]

theorem map_coeff_one_mul {F : Type u} [CommRing F] (g h : Matrix (Fin m) (Fin m) (Polynomial F)) :
    (g * h).map (fun f => f.coeff 1) = g.map (fun f => f.coeff 0) * h.map (fun f => f.coeff 1) +
      g.map (fun f => f.coeff 1) * h.map (fun f => f.coeff 0) := by
  ext a l
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem map_coeff_one_mul_of_coeff_zero_eq_one {F : Type u} [CommRing F] {g h : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hg : g.map (fun f => f.coeff 0) = 1) (hh : h.map (fun f => f.coeff 0) = 1) :
    (g * h).map (fun f => f.coeff 1) = g.map (fun f => f.coeff 1) + h.map (fun f => f.coeff 1) := by
  rw [map_coeff_one_mul, hg, hh, Matrix.one_mul, Matrix.mul_one, add_comm]

theorem map_coeff_one_inv_eq_neg {F : Type u} [CommRing F] {g : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hg : IsLowerUnitriangular g) (h0 : g.map (fun f => f.coeff 0) = 1) :
    (g⁻¹).map (fun f => f.coeff 1) = - g.map (fun f => f.coeff 1) := by
  have hi0 : (g⁻¹).map (fun f => f.coeff 0) = 1 := by rw [map_coeff_zero_inv hg, h0, inv_one]
  have := map_coeff_one_mul_of_coeff_zero_eq_one h0 hi0
  rw [mul_inv_eq_one_of_isLowerUnitriangular hg] at this
  have h1 : (1 : Matrix (Fin m) (Fin m) (Polynomial F)).map (fun f => f.coeff 1) = 0 := by
    ext a l; by_cases h : a = l <;> simp [Matrix.one_apply, h, Polynomial.coeff_one]
  rw [h1] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem map_coeff_map_C_mul_mul_map_C {F : Type u} [CommRing F] (P Q : Matrix (Fin m) (Fin m) F)
    (c : Matrix (Fin m) (Fin m) (Polynomial F)) (k : ℕ) :
    ((P.map Polynomial.C) * c * (Q.map Polynomial.C)).map (fun f => f.coeff k) =
      P * c.map (fun f => f.coeff k) * Q := by
  ext a l
  simp [Matrix.mul_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    Finset.sum_mul]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end RescaleCurve

section PositionRank

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

def positionRank (a l : Fin m) : ℕ := a * m + (m - 1 - l)

theorem positionRank_lt_of_row_lt {a b : Fin m} (h : b < a) (k l : Fin m) : positionRank b k < positionRank a l := by
  unfold positionRank
  have h1 : (b : ℕ) + 1 ≤ a := h
  have h2 := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  have := k.2
  generalize (b : ℕ) * m = X at *
  generalize (a : ℕ) * m = Y at *
  omega

theorem positionRank_lt_of_column_lt (a : Fin m) {k l : Fin m} (h : l < k) : positionRank a k < positionRank a l := by
  unfold positionRank
  have h1 : (l : ℕ) < k := h
  have := k.2
  omega

theorem positionRank_lt_mul_self (a l : Fin m) : positionRank a l < m * m := by
  unfold positionRank
  have h1 : (a : ℕ) + 1 ≤ m := a.2
  have h2 := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  have := l.2
  generalize (a : ℕ) * m = X at *
  generalize m * m = Y at *
  omega

theorem eq_and_eq_of_positionRank_eq {a l a' l' : Fin m} (h : positionRank a l = positionRank a' l') : a = a' ∧ l = l' := by
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact absurd h (ne_of_lt (positionRank_lt_of_row_lt h1 l l'))
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy l l' with h2 | h2 | h2
    · exact absurd h (ne_of_gt (positionRank_lt_of_column_lt a h2))
    · exact h2
    · exact absurd h (ne_of_lt (positionRank_lt_of_column_lt a h2))
  · exact absurd h (ne_of_gt (positionRank_lt_of_row_lt h1 l' l))

theorem exists_ne_zero_forall_positionRank_lt_eq_zero {F : Type u} [Zero F] {M : Matrix (Fin m) (Fin m) F} (hM : M ≠ 0) :
    ∃ a l, M a l ≠ 0 ∧ ∀ a' l', positionRank a' l' < positionRank a l → M a' l' = 0 := by
  classical
  have hne : (Finset.univ.filter fun al : Fin m × Fin m => M al.1 al.2 ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hM; ext a l; simpa using h (Finset.mem_univ (a, l))
  obtain ⟨⟨a, l⟩, hal, hmin⟩ :=
    Finset.exists_min_image _ (fun al : Fin m × Fin m => positionRank al.1 al.2) hne
  refine ⟨a, l, (Finset.mem_filter.mp hal).2, fun a' l' hlt => ?_⟩
  by_contra h
  have := hmin (a', l') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp only at this; omega

theorem lowerTriangular_mul_mul_apply_of_positionRank {F : Type u} [CommRing F] {P M Q : Matrix (Fin m) (Fin m) F}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) {n : ℕ}
    (hM : ∀ a l, positionRank a l < n → M a l = 0) :
    (∀ a l, positionRank a l < n → (P * M * Q) a l = 0) ∧
    ∀ a l, positionRank a l = n → (P * M * Q) a l = P a a * M a l * Q l l := by
  have hPM : ∀ a k : Fin m, (positionRank a k < n → (P * M) a k = 0) ∧
      (positionRank a k = n → (P * M) a k = P a a * M a k) := by
    intro a k
    constructor
    · intro h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro b _
      rcases lt_or_ge a b with hb | hb
      · rw [hP a b hb, zero_mul]
      · rcases eq_or_lt_of_le hb with rfl | hb
        · rw [hM _ _ h, mul_zero]
        · rw [hM b k ((positionRank_lt_of_row_lt hb k k).trans h), mul_zero]
    · intro h; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with hb | hb
        · rw [hM b k (h ▸ positionRank_lt_of_row_lt hb k k), mul_zero]
        · rw [hP a b hb, zero_mul]
      · simp
  constructor
  · intro a l h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases lt_or_ge k l with hk | hk
    · rw [hQ k l hk, mul_zero]
    · rcases eq_or_lt_of_le hk with rfl | hk
      · rw [(hPM a _).1 h, zero_mul]
      · rw [(hPM a k).1 ((positionRank_lt_of_column_lt a hk).trans h), zero_mul]
  · intro a l h; rw [Matrix.mul_apply, Finset.sum_eq_single l, (hPM a l).2 h]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hQ k l hk, mul_zero]
      · rw [(hPM a k).1 (h ▸ positionRank_lt_of_column_lt a hk), zero_mul]
    · simp

theorem mul_apply_self_of_lowerTriangular {F : Type u} [CommRing F] {P Q : Matrix (Fin m) (Fin m) F}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) (a : Fin m) :
    (P * Q) a a = P a a * Q a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hb | hb
    · rw [hQ b a hb, mul_zero]
    · rw [hP a b hb, zero_mul]
  · simp

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end PositionRank

section MaximalPositionRankCurve

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem exists_curveOfLevelDegree_maximal_positionRank {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : TotalDegreeBounded J)
    (hγ : ∃ γ : Matrix (Fin m) (Fin m) (Polynomial κ), MemUnitriangularStabilizer Polynomial.C J γ ∧
      γ.map (fun f => f.coeff 0) = 1 ∧ γ ≠ 1) :
    ∃ (S : StabilizerCurveLevelData p J) (_ : ReducedEchelonBasis J) (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (a₀ l₀ : Fin m),
      IsCurveOfLevelDegree S (RingHom.id κ) γ ∧ (γ a₀ l₀).coeff 1 = 1 ∧
      (∀ a l, positionRank a l < positionRank a₀ l₀ → (γ a l).coeff 1 = 0) ∧
      ∀ c, IsCurveOfLevelDegree S (RingHom.id κ) c → ∀ a l, (c a l).coeff 1 ≠ 0 →
        (∀ a' l', positionRank a' l' < positionRank a l → (c a' l').coeff 1 = 0) → positionRank a l ≤ positionRank a₀ l₀ := by
  classical
  obtain ⟨S⟩ := nonempty_stabilizerCurveLevelData hS hJ hγ
  obtain ⟨EB⟩ := nonempty_reducedEchelonBasis_of_totalDegreeBounded J hJ
  haveI := infinite_of_isSepClosed p κ
  have hid : IsSeparableHom p (RingHom.id κ) := isSeparableHom_of_surjective p _ Function.surjective_id
  let Qs : ℕ → Prop := fun n => ∃ c, IsCurveOfLevelDegree S (RingHom.id κ) c ∧ ∃ a l, positionRank a l = n ∧
    (c a l).coeff 1 ≠ 0 ∧ ∀ a' l', positionRank a' l' < n → (c a' l').coeff 1 = 0
  have hQ : ∃ n, Qs n := by
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := S.ex
    have hc : IsCurveOfLevelDegree S (RingHom.id κ) c := ⟨by rwa [RingHom.comp_id], h2, h3, h4⟩
    have hX : c.map (fun f => f.coeff 1) ≠ 0 := fun h => h5 (eq_one_of_map_coeff_one_eq_zero S EB _ hid hc h)
    obtain ⟨a, l, hne, hmin⟩ := exists_ne_zero_forall_positionRank_lt_eq_zero hX
    exact ⟨positionRank a l, c, hc, a, l, rfl, hne, fun a' l' h => hmin a' l' h⟩
  obtain ⟨n1, hn1⟩ := hQ
  have hbd : ∀ n, Qs n → n ≤ m * m := fun n ⟨c, _, a, l, h, _⟩ => h ▸ (positionRank_lt_mul_self a l).le
  have hn₀ : Qs (Nat.findGreatest Qs (m * m)) := Nat.findGreatest_spec (hbd n1 hn1) hn1
  obtain ⟨γ₀, hγ₀, a₀, l₀, hrk, hx, hz⟩ := hn₀
  refine ⟨S, EB, γ₀.map (rescaleX ((γ₀ a₀ l₀).coeff 1)⁻¹), a₀, l₀, isCurveOfLevelDegree_map_rescaleX S _ hγ₀ _, ?_, ?_, ?_⟩
  · simp only [Matrix.map_apply, coeff_rescaleX, pow_one]
    exact inv_mul_cancel₀ hx
  · intro a l h
    simp only [Matrix.map_apply, coeff_rescaleX]
    rw [hz a l (by rw [← hrk]; exact h), mul_zero]
  · intro c hc a l hne hmin
    rw [hrk]
    exact Nat.le_findGreatest (positionRank_lt_mul_self a l).le ⟨c, hc, a, l, rfl, hne, hmin⟩

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

end MaximalPositionRankCurve
