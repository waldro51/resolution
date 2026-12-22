module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PointsNearCoordinates
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialLogJacobian
public import Desingularization.LogResolution.ThickLocalUniformization.UnitBallSubring
public import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation

@[expose] public section

section FieldLiftNear

open Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.NearMonomialApproximation
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization


variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_isDominatedBy_isMonomial_isMonomial {κ : Subfield Ω} (hE : HasLocalMonomialization κ w K) (C : ValuationChart w K) (hG : C.IsCenterOfFiniteType κ) {g h' : Ω} (hg : g ∈ C.R) (hh : h' ∈ C.R)
    (hg0 : g ≠ 0) (hh0 : h' ≠ 0) : ∃ C' : ValuationChart w K, C.IsDominatedBy C' ∧ C'.IsMonomial g ∧ C'.IsMonomial h' := by
  classical
  obtain ⟨B, hB, hRB'⟩ := hG
  have hRB : C.R = centerSubalgebra w B := SetLike.coe_injective (hRB'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨C', -, hC'B, hC'S⟩ := hE B hB (insert g (insert h' (Finset.univ.image C.x))) (by
    intro ψ hψ
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨C.mem_of_mem_centerRing hg, hg0⟩
    · exact ⟨C.mem_of_mem_centerRing hh, hh0⟩
    · exact ⟨C.mem_of_mem_centerRing (C.x_mem i).1, C.monomialCoords_ne_zero i⟩)
  have hle : C.R ≤ C'.R := by rw [hRB, ← C'.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hC'B.1
  refine ⟨C', ⟨hC'B.mono (by rw [hRB]; exact le_centerSubalgebra B) hle, fun i => (hC'S _ (by simp)).1⟩,
    (hC'S g (by simp)).1, (hC'S h' (by simp)).1⟩

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

theorem exists_valuation_sub_le_of_isNear_of_isMonomial (hv : Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation v) (hB : ExistsExtendNearOfLE k Ω w) (hL : NearPointLipschitz k Ω w) (hJ : LogJacUniqueMultiplicative k Ω w)
    (C C' : ValuationChart w K) (hLE : C.IsDominatedBy C') (hK : C.R ≤ K.toSubalgebra) (P : K →ₐ[k] F)
    (Q : C.R →ₐ[k] F) (δ : ℝ≥0) (hPw : ∀ f : K, v (P f) = w f)
    (hN : IsNear v C (P.comp (Subalgebra.inclusion hK)) Q δ) (hδ : δ < C.infLogJacobianNorm ^ 2) :
    ∃ J : Ω, C.infLogJacobianNorm ≤ w J ∧ w J ≤ 1 ∧ 0 < w J ∧ ∀ g : C.R, C'.IsMonomial g →
      v (Q g - P ⟨g, hK g.2⟩) ≤ δ / w J * v (P ⟨g, hK g.2⟩) := by
  obtain ⟨⟨J, hJL⟩, hJall⟩ := hJ K C C' hLE
  obtain ⟨-, hJR, -⟩ := hJall J hJL
  have hJe : C.infLogJacobianNorm ≤ w J := csInf_le (OrderBot.bddBelow _) ⟨C', J, hLE, hJL, rfl⟩
  have he0 : 0 < C.infLogJacobianNorm := by
    rcases eq_or_lt_of_le (zero_le (a := C.infLogJacobianNorm)) with h0 | h0
    · rw [← h0] at hδ; simp at hδ
    · exact h0
  have hJ0 : 0 < w J := lt_of_lt_of_le he0 hJe
  have hJ1 : w J ≤ 1 := C'.valuation_le_one hJR
  have hK' : C'.R ≤ K.toSubalgebra := fun f hf => C'.mem_of_mem_centerRing hf
  let P' : C'.R →ₐ[k] F := P.comp (Subalgebra.inclusion hK')
  have hP'w : ∀ f : C'.R, v (P' f) = w f := fun f => hPw _
  have hcent : ∀ f : C'.R, v (P' f) ≤ 1 ∧ (w f < 1 → v (P' f) < 1) := fun f => by
    rw [hP'w]; exact ⟨C'.valuation_le_one f.2, id⟩
  have hδJ2 : δ < w J ^ 2 := lt_of_lt_of_le hδ (pow_le_pow_left₀ (zero_le (a := _)) hJe 2)
  have hδJ : δ < v (P' ⟨J, hJR⟩) ^ 2 := by rw [hP'w]; exact hδJ2
  obtain ⟨Q', hQ'e, hQ'n, hQ'b⟩ := hB K C C' hLE.centerRing_le hLE ⟨J, hJR⟩ hJL F v hv P' Q δ hcent
    (fun i f hf h0 => by
      have := hP'w f
      rw [h0, map_zero, hf, eq_comm, Valuation.zero_iff] at this
      exact C'.monomialCoords_ne_zero i this)
    hN hδJ
  have hδ' : δ / w J ≤ 1 := by
    rw [div_le_one₀ hJ0]
    refine le_trans hδJ2.le ?_
    calc w J ^ 2 ≤ w J ^ 1 := pow_le_pow_of_le_one (zero_le (a := _)) hJ1 (by norm_num)
      _ = w J := pow_one _
  have hN' : IsNear v C' P' Q' (δ / w J) := ⟨hQ'n, fun i f n hf hn => by
    have := hQ'b i f n hf hn
    rw [hP'w ⟨J, hJR⟩] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]; exact this⟩
  have hlip := (hL K C' F v P' Q' (δ / w J) hcent hN' hδ').2
  refine ⟨J, hJe, hJ1, hJ0, fun g hg => ?_⟩
  have := hlip ⟨g, hLE.centerRing_le g.2⟩ hg
  rw [hQ'e g] at this
  exact this

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.NearMonomialApproximation

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization

open Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.NearMonomialApproximation Desingularization.LogResolution.LocalMonomialization

theorem existsFieldLiftNear_of_existsExtendNearOfLE {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hB : ExistsExtendNearOfLE k Ω w) (hL : NearPointLipschitz k Ω w) (hJ : LogJacUniqueMultiplicative k Ω w) : ExistsFieldLiftNear k Ω w := by
  intro κ K hE C hG hK F _ _ v hv P Q δ hPw hN hδ
  have key : ∀ g (hg : g ∈ C.R) h' (hh : h' ∈ C.R), g ≠ 0 → h' ≠ 0 → ∃ δ' : ℝ≥0, δ' < 1 ∧
      δ' * C.infLogJacobianNorm ≤ δ ∧ v (Q ⟨g, hg⟩ - P ⟨g, hK hg⟩) ≤ δ' * v (P ⟨g, hK hg⟩) ∧
      v (Q ⟨h', hh⟩ - P ⟨h', hK hh⟩) ≤ δ' * v (P ⟨h', hK hh⟩) := by
    intro g hg h' hh hg0 hh0
    obtain ⟨C', hLE, hmg, hmh⟩ := exists_isDominatedBy_isMonomial_isMonomial hE C hG hg hh hg0 hh0
    obtain ⟨J, hJe, hJ1, hJ0, hb⟩ := exists_valuation_sub_le_of_isNear_of_isMonomial v hv hB hL hJ C C' hLE hK P Q δ hPw hN hδ
    refine ⟨δ / w J, ?_, ?_, hb ⟨g, hg⟩ hmg, hb ⟨h', hh⟩ hmh⟩
    · rw [div_lt_one₀ hJ0]
      refine lt_of_lt_of_le hδ ?_
      calc C.infLogJacobianNorm ^ 2 ≤ w J ^ 2 := pow_le_pow_left₀ (zero_le (a := _)) hJe 2
        _ ≤ w J ^ 1 := pow_le_pow_of_le_one (zero_le (a := _)) hJ1 (by norm_num)
        _ = w J := pow_one _
    · calc δ / w J * C.infLogJacobianNorm ≤ δ / w J * w J := mul_le_mul' le_rfl hJe
        _ = δ := div_mul_cancel₀ _ hJ0.ne'
  have hPpos : ∀ g (hg : g ∈ K), g ≠ 0 → 0 < v (P ⟨g, hg⟩) := fun g hg hg0 => by
    rw [hPw]; exact (Valuation.pos_iff _).2 hg0
  have hQeq : ∀ g (hg : g ∈ C.R), g ≠ 0 → v (Q ⟨g, hg⟩) = v (P ⟨g, hK hg⟩) := by
    intro g hg hg0
    obtain ⟨δ', hδ'1, -, hb, -⟩ := key g hg g hg hg0 hg0
    have hp := hPpos g (hK hg) hg0
    have hlt : v (Q ⟨g, hg⟩ - P ⟨g, hK hg⟩) < v (P ⟨g, hK hg⟩) := lt_of_le_of_lt hb (by
      calc δ' * v (P ⟨g, hK hg⟩) < 1 * v (P ⟨g, hK hg⟩) := mul_lt_mul_of_pos_right hδ'1 hp
        _ = _ := one_mul _)
    have e : Q ⟨g, hg⟩ = P ⟨g, hK hg⟩ + (Q ⟨g, hg⟩ - P ⟨g, hK hg⟩) := by ring
    rw [e, v.map_add_eq_of_lt_left hlt]
  have hinj : ∀ g : C.R, Q g = 0 → g = 0 := by
    intro g hQg
    by_contra hg
    have hg0 : (g : Ω) ≠ 0 := fun h => hg (Subtype.ext h)
    have := hQeq g g.2 hg0
    rw [hQg, map_zero] at this
    exact (hPpos g (hK g.2) hg0).ne this
  let _ : Algebra C.R K := (Subalgebra.inclusion hK).toRingHom.toAlgebra
  have : IsLocalization (nonZeroDivisors C.R) K := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy0 : ((y : C.R) : Ω) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero y (Subtype.ext h)
      refine isUnit_iff_ne_zero.2 fun h => hy0 ?_
      exact congrArg Subtype.val h
    · obtain ⟨g, hg, h', hh, hh0, e⟩ := C.exists_eq_div z.2
      refine ⟨(⟨g, hg⟩, ⟨⟨h', hh⟩, mem_nonZeroDivisors_of_ne_zero
        (fun h => hh0 (congrArg Subtype.val h))⟩), Subtype.ext ?_⟩
      change (z : Ω) * h' = g
      rw [e, div_mul_cancel₀ _ hh0]
    · have hxy' : ((algebraMap C.R K x : K) : Ω) = algebraMap C.R K y := congrArg Subtype.val hxy
      have : x = y := Subtype.ext hxy'
      rw [this]
  have hunit : ∀ y : nonZeroDivisors C.R, IsUnit ((Q : C.R →+* F) y) := fun y =>
    isUnit_iff_ne_zero.2 (fun h => nonZeroDivisors.coe_ne_zero y (hinj _ h))
  let Q0 : K →+* F := IsLocalization.lift (M := nonZeroDivisors C.R) (S := K) hunit
  have hQ0 : ∀ g : C.R, Q0 ⟨g, hK g.2⟩ = Q g := fun g => IsLocalization.lift_eq hunit g
  have hcomm : ∀ c : k, Q0 (algebraMap k K c) = algebraMap k F c := by
    intro c
    have e : algebraMap k K c = ⟨((algebraMap k C.R c : C.R) : Ω), hK (algebraMap k C.R c).2⟩ :=
      Subtype.ext rfl
    rw [e, hQ0, AlgHom.commutes]
  refine ⟨{ toRingHom := Q0, commutes' := hcomm }, fun f => hQ0 f, fun f => ?_⟩
  change v (Q0 f - P f) * C.infLogJacobianNorm ≤ δ * v (P f)
  by_cases hf0 : (f : Ω) = 0
  · have : f = 0 := Subtype.ext hf0
    rw [this]; simp
  obtain ⟨g, hg, h', hh, hh0, e⟩ := C.exists_eq_div f.2
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_div] at e; exact hf0 e
  obtain ⟨δ', -, hδe, hbg, hbh⟩ := key g hg h' hh hg0 hh0
  have eK : f * ⟨h', hK hh⟩ = ⟨g, hK hg⟩ := Subtype.ext (by
    change (f : Ω) * h' = g
    rw [e, div_mul_cancel₀ _ hh0])
  have eQ : Q0 f * Q ⟨h', hh⟩ = Q ⟨g, hg⟩ := by
    rw [← hQ0 ⟨h', hh⟩, ← hQ0 ⟨g, hg⟩, ← map_mul, eK]
  have eP : P f * P ⟨h', hK hh⟩ = P ⟨g, hK hg⟩ := by rw [← map_mul, eK]
  have hBpos := hPpos h' (hK hh) hh0
  have hbB : v (Q ⟨h', hh⟩) = v (P ⟨h', hK hh⟩) := hQeq h' hh hh0
  have key2 : (Q0 f - P f) * (Q ⟨h', hh⟩ * P ⟨h', hK hh⟩) =
      (Q ⟨g, hg⟩ - P ⟨g, hK hg⟩) * P ⟨h', hK hh⟩ - P ⟨g, hK hg⟩ * (Q ⟨h', hh⟩ - P ⟨h', hK hh⟩) := by
    linear_combination (P ⟨h', hK hh⟩) * eQ - (Q ⟨h', hh⟩) * eP
  have hnum : v ((Q ⟨g, hg⟩ - P ⟨g, hK hg⟩) * P ⟨h', hK hh⟩ -
      P ⟨g, hK hg⟩ * (Q ⟨h', hh⟩ - P ⟨h', hK hh⟩)) ≤
      δ' * v (P ⟨g, hK hg⟩) * v (P ⟨h', hK hh⟩) := by
    rw [sub_eq_add_neg]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hbg le_rfl
    · rw [v.map_neg, map_mul]
      calc _ ≤ v (P ⟨g, hK hg⟩) * (δ' * v (P ⟨h', hK hh⟩)) := mul_le_mul' le_rfl hbh
        _ = _ := by ring
  rw [← key2, map_mul, map_mul, hbB, ← eP, map_mul] at hnum
  have h1 : v (Q0 f - P f) ≤ δ' * v (P f) := by
    have hpos : 0 < v (P ⟨h', hK hh⟩) * v (P ⟨h', hK hh⟩) := mul_pos hBpos hBpos
    refine le_of_mul_le_mul_right ?_ hpos
    calc _ ≤ δ' * (v (P f) * v (P ⟨h', hK hh⟩)) * v (P ⟨h', hK hh⟩) := hnum
      _ = δ' * v (P f) * (v (P ⟨h', hK hh⟩) * v (P ⟨h', hK hh⟩)) := by ring
  calc v (Q0 f - P f) * C.infLogJacobianNorm ≤ δ' * v (P f) * C.infLogJacobianNorm := mul_le_mul' h1 le_rfl
    _ = δ' * C.infLogJacobianNorm * v (P f) := by ring
    _ ≤ δ * v (P f) := mul_le_mul' hδe le_rfl

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end FieldLiftNear

section LogJacobianNormBounds

open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem infLogJacobianNorm_eq_sInf (C : ValuationChart w K) : C.infLogJacobianNorm =
    sInf {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J} := rfl

theorem exists_valuation_derivation_le_mul_of_isThick [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] {n : ℕ} (hn : HasPDegree K n) (hT : IsThick w K)
    (D : Derivation k K Ω) : ∃ M : ℝ≥0, ∀ f : K, w (D f) ≤ M * w f := by
  haveI : CharP K (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap K Ω) _).2 inferInstance
  obtain ⟨t, ht⟩ := hn
  obtain ⟨d, M, hd, hM⟩ := existsBoundedDualDerivationsOfThick (ringExpChar Ω) K (Desingularization.restrict w K) n t ht hT
  have hsp : DualDerivations.SpansByPMonomials (ringExpChar Ω) t := fun f => (ht f).exists
  have key : ∀ f : K, D f = ∑ j, D (t j) * (d j f : Ω) := by
    refine DualDerivations.induction_of_spansByPMonomials hsp (fun f => D f = ∑ j, D (t j) * (d j f : Ω)) (by simp) (by simp) ?_ ?_ ?_ ?_
    · intro x y hx hy
      simp only [map_add, hx, hy, IntermediateField.coe_add, mul_add, Finset.sum_add_distrib]
    · intro x y hx hy
      rw [Derivation.leibniz, hx, hy]
      simp only [Derivation.leibniz, Algebra.smul_def, IntermediateField.algebraMap_apply, smul_eq_mul,
        IntermediateField.coe_add, IntermediateField.coe_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        Algebra.algebraMap_self, RingHom.id_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro i
      rw [Finset.sum_eq_single i]
      · rw [hd i i]; simp
      · intro j _ hj; rw [hd j i]; simp [hj]
      · simp
    · intro a
      simp only [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero]
      simp
  refine ⟨(Finset.univ.sup fun j => w (D (t j))) * M, fun f => ?_⟩
  rw [key f]
  refine w.map_sum_le fun j _ => ?_
  rw [map_mul, mul_assoc]
  exact mul_le_mul' (Finset.le_sup (f := fun j => w (D (t j))) (Finset.mem_univ j)) (hM j f)

theorem valuation_det_le_pow_card {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι Ω) (M : ℝ≥0) (h : ∀ i j, w (B i j) ≤ M) :
    w B.det ≤ M ^ Fintype.card ι := by
  rw [det_apply]
  refine w.map_sum_le fun σ _ => ?_
  have e : w (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = w (∏ i, B (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [e, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ => h _ _

theorem infLogJacobianNorm_pos [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (hS : ChartCoordsSpanPBasis k Ω w) (hD : ExistsUniqueDualDerivations k Ω w)
    (hT : IsThick w K) (C : ValuationChart w K) : 0 < C.infLogJacobianNorm := by
  obtain ⟨d, hd⟩ := (hD K C).1
  choose M hM using fun i => exists_valuation_derivation_le_mul_of_isThick (hS K C).2 hT (d i)
  set M₀ : ℝ≥0 := max 1 (Finset.univ.sup M) with hM₀
  have hpos : 0 < M₀ ^ Fintype.card C.CoordinateIndex := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  refine lt_of_lt_of_le (inv_pos.2 hpos) (le_infLogJacobianNorm ?_ ?_)
  · obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
    exact ⟨C, J, ValuationChart.IsDominatedBy.refl C, hJ⟩
  · rintro C' J - ⟨e, d', τ, hd', hτ, rfl⟩
    obtain rfl : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
    rw [of_div_logNormalizer_eq_submatrix_derivMatrix]
    set A₀ := (derivMatrix C d' (coordInField C)).submatrix id e
    set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logNormalizer (e l)
    have hAB : A₀ᵀ * B₀ = 1 := by
      ext j l
      simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, submatrix_apply, derivMatrix, of_apply, id]
      have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coords i) (d' (e j))
        (coordInField C' (e l)) (C'.logNormalizer (e l))
      rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
      by_cases h : j = l
      · subst h
        simp [logNormalizer_ne_zero]
      · simp [h]
    have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
    have hB : w B₀.det ≤ M₀ ^ Fintype.card C.CoordinateIndex := valuation_det_le_pow_card B₀ M₀ fun i l => by
      have h0 : 0 < w (C'.logNormalizer (e l)) := (Valuation.pos_iff w).2 (logNormalizer_ne_zero C' _)
      have h1 : w (C'.coords (e l)) ≤ w (C'.logNormalizer (e l)) := by
        rcases hl : e l with m | m
        · exact le_rfl
        · rw [show C'.logNormalizer (Sum.inr m) = 1 from rfl, map_one]; exact C'.valuation_le_one (C'.coords_mem _)
      simp only [B₀, of_apply]
      rw [map_div₀, div_le_iff₀ h0]
      exact (hM i _).trans (mul_le_mul' ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans (le_max_right _ _)) h1)
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ≥0) = w A₀.det * w B₀.det := by rw [← map_mul, hdet, map_one]
      _ ≤ _ := mul_le_mul' le_rfl hB

theorem expNegEpsBounds_of_chartCoordsSpanPBasis (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) (hD : ExistsUniqueDualDerivations k Ω w)
    (hJ : ExistsMonomialLogJac k Ω w) (hJ' : LogJacUniqueMultiplicative k Ω w) : ExpNegEpsBounds k Ω w := by
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  intro κ K hK C hG
  have pos : IsThick w K → 0 < C.infLogJacobianNorm := fun hT => infLogJacobianNorm_pos hS hD hT C
  refine ⟨?_, ?_, pos, ?_⟩
  · obtain ⟨J, hl, -, hm, -⟩ := hJ κ K hK C C hG (ValuationChart.IsDominatedBy.refl C)
    exact (infLogJacobianNorm_le_of_isLogJacobian (ValuationChart.IsDominatedBy.refl C) hl).trans (C.valuation_le_one hm)
  · intro C' hCC'
    obtain ⟨J, -, -, hm, e⟩ := hJ κ K hK C C' hG hCC'
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (C'.valuation_le_one hm)
  · intro hF θ hθ
    have h0 := pos hF
    rcases eq_zero_or_pos θ with rfl | hθ0
    · exact ⟨C, ValuationChart.IsDominatedBy.refl C, h0⟩
    have hlt : C.infLogJacobianNorm < C.infLogJacobianNorm / θ := by
      rw [lt_div_iff₀ hθ0]
      exact mul_lt_of_lt_one_right h0 hθ
    have hne : {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}.Nonempty := by
      obtain ⟨J, hl, -⟩ := hJ κ K hK C C hG (ValuationChart.IsDominatedBy.refl C)
      exact ⟨_, C, J, ValuationChart.IsDominatedBy.refl C, hl, rfl⟩
    rw [infLogJacobianNorm_eq_sInf] at hlt
    obtain ⟨_, ⟨C', J', hCC', hl', rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    rw [← infLogJacobianNorm_eq_sInf] at hlt'
    obtain ⟨J, hl, hm, -, e⟩ := hJ κ K hK C C' hG hCC'
    have hw : w J' = w J := by
      rcases ((hJ' K C C' hCC').2 J hl).2.2.1 J' hl' with h | h
      · rw [h]
      · rw [h, Valuation.map_neg]
    rw [hw, lt_div_iff₀ hθ0, e] at hlt'
    exact ⟨C', hCC', lt_of_mul_lt_mul_left hlt' (by positivity)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end LogJacobianNormBounds

open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logJacobian_and_point_properties_of_perfectField [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) (hM : MonomialProperties k Ω w)
    (hD : ExistsUniqueDualDerivations k Ω w) (hO : LocalUniformizationIffMonomialCharts k Ω w) (hG : ChartGroundedOfDenOverOrLE k Ω w) :
    LogJacUniqueMultiplicative k Ω w ∧ ExistsMonomialLogJac k Ω w ∧ ExpNegEpsBounds k Ω w ∧ UniformlyCloseOfGroundClose k Ω w ∧ ExistsUniquePointOfCoords k Ω w ∧ NearPointLipschitz k Ω w ∧ NearRestrictOfLE k Ω w ∧
      ExistsExtendNearOfLE k Ω w ∧ ExistsFieldLiftNear k Ω w :=
  have hJ' := logJacUniqueMultiplicative_of_charP p hD hM
  have hJ := existsMonomialLogJac_of_logJacUniqueMultiplicative hJ' hO hG
  have hL := nearPointLipschitz_of_chartCoordsSpanPBasis p hS hM
  have hB := existsExtendNearOfLE_of_chartCoordsSpanPBasis p hS hM hD
  ⟨hJ', hJ, expNegEpsBounds_of_chartCoordsSpanPBasis p hS hD hJ hJ', uniformlyClose_of_groundClose, existsUniquePointOfCoords_of_chartCoordsSpanPBasis p hS, hL, nearRestrictOfLE_of_nearPointLipschitz hL, hB,
    existsFieldLiftNear_of_existsExtendNearOfLE hB hL hJ'⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
