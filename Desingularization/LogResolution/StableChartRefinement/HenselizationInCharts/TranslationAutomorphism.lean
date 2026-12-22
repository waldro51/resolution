module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SpecializationApproximation
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedTaylorMap
public import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasis
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ResidueIntegrality
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra

@[expose] public section

section InverseParameter

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem hasSum_map_isometric_algEquiv (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) {s : ℕ → Ω} {x : Ω} (h : HasSum s x) :
    HasSum (fun e => g (s e)) (g x) :=
  h.map g (AddMonoidHomClass.isometry_of_norm g hg).continuous

theorem evalSeries_zero (A : PowerSeriesFlow L) (f : L) : evalSeries A 0 f = f := by
  unfold evalSeries
  rw [tsum_eq_single 0]
  · simp [coeff_zero_apply]
  · intro e he; simp [zero_pow he]

theorem evalSeries_eq_sum_range (A : PowerSeriesFlow L) (β : Ω) {f : L} {d : ℕ} (hd : ∀ e, d < e → A.coeff e f = 0) :
    evalSeries A β f = ∑ e ∈ Finset.range (d + 1), A.coeff e f * β ^ e := by
  unfold evalSeries
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1)) fun e he => ?_).tsum_eq
  rw [Finset.mem_range, not_lt] at he
  rw [hd e (by omega), zero_mul]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

noncomputable def inverseParameter : Ω := -((z' : Ω) * a j) / (1 + (A.lawc : Ω) * ((z' : Ω) * a j))

include hG hz in
theorem nnnorm_one_add_lawConst_mul_eq_one : ‖1 + (A.lawc : Ω) * ((z' : Ω) * a j)‖₊ = 1 := by
  have h : ‖(A.lawc : Ω) * ((z' : Ω) * a j)‖₊ < 1 := by
    rw [nnnorm_mul, nnnorm_mul_coord_eq hG]
    calc ‖(A.lawc : Ω)‖₊ * ‖(z' : Ω)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by gcongr; exact nnnorm_lawConst_le_one A
      _ < 1 := by rw [one_mul]; exact nnnorm_param_lt_one A z' hz
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by rw [nnnorm_one]; exact h.ne'), nnnorm_one]
  exact max_eq_left h.le

include hG hz in
theorem nnnorm_inverseParameter_le : ‖inverseParameter A z' j (a := a)‖₊ ≤ ‖(z' : Ω)‖₊ := by
  unfold inverseParameter
  rw [nnnorm_div, nnnorm_neg, nnnorm_one_add_lawConst_mul_eq_one A hG z' j hz, div_one, nnnorm_mul_coord_eq hG]

include hG hz in
theorem inverseParameter_law_eq_zero : inverseParameter A z' j (a := a) + (z' : Ω) * a j + (A.lawc : Ω) * inverseParameter A z' j (a := a) * ((z' : Ω) * a j) = 0 := by
  have h1 : (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) ≠ 0 := by
    intro h; have := nnnorm_one_add_lawConst_mul_eq_one A hG z' j hz; rw [h, nnnorm_zero] at this; exact zero_ne_one this
  have h2 : inverseParameter A z' j (a := a) * (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) = -((z' : Ω) * a j) := by
    unfold inverseParameter; exact div_mul_cancel₀ _ h1
  calc inverseParameter A z' j (a := a) + (z' : Ω) * a j + (A.lawc : Ω) * inverseParameter A z' j (a := a) * ((z' : Ω) * a j)
      = inverseParameter A z' j (a := a) * (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) + (z' : Ω) * a j := by ring
    _ = 0 := by rw [h2]; ring

include hG hz in
theorem hasSum_specializationAlgHom_inverseParameter {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => specializationAlgHom A hG z' j hz (coeffElem A e f) * inverseParameter A z' j (a := a) ^ e) (f : Ω) := by
  have h := hasSum_evalSeries_coeffElem_law A hf (X := (z' : Ω) * a j) (Y := inverseParameter A z' j (a := a)) (nnnorm_param_lt_one A z' hz)
    (by rw [nnnorm_mul_coord_eq hG]) (nnnorm_inverseParameter_le A hG z' j hz)
  rw [inverseParameter_law_eq_zero A hG z' j hz, evalSeries_zero] at h
  convert h using 2 with e
  rw [specializationAlgHom_of_mem_axisRing A hG z' j hz (f := coeffElem A e f) (A.Sg_co f e hf)]

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end InverseParameter

section AutomorphismExpansion

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

include hG hz in
theorem hasSum_map_aut (Φ : IsometricAutFixing L a) (hΦ : ∀ f : L, Φ.g f = specializationAlgHom A hG z' j hz f)
    (J : Ω ≃ₐ[k] Ω) (hJ : ∀ x, ‖J x‖ = ‖x‖) (P : L →ₐ[k] Ω) (hP : ∀ f : L, J f = P f)
    (hPz : P z' = z') {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => P (coeffElem A e f) * ((z' : Ω) * J (a j)) ^ e) (J (Φ.g f)) := by
  have hs := hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)
  have hc : Continuous J := (AddMonoidHomClass.isometry_of_norm J hJ).continuous
  have hm := hs.map J hc
  rw [hΦ, specializationAlgHom_of_mem_axisRing A hG z' j hz hf]
  convert hm using 1
  funext e
  simp only [Function.comp_apply, map_mul, map_pow]
  rw [← coe_coeffElem, hP, hP, hPz]

include hG hz in
theorem map_aut_eq_evalSeries_of_fixing (Φ : IsometricAutFixing L a) (hΦ : ∀ f : L, Φ.g f = specializationAlgHom A hG z' j hz f)
    (J : Ω ≃ₐ[k] Ω) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hP : ∀ f : L, J f = f) (hb : ‖J (a j)‖₊ ≤ 1)
    {f : L} (hf : (f : Ω) ∈ A.Sg) : J (Φ.g f) = evalSeries A ((z' : Ω) * J (a j)) f := by
  have h1 := hasSum_map_aut A hG z' j hz Φ hΦ J hJ L.val (fun f => by simpa using hP f) (by simp) hf
  have hb' : ‖(z' : Ω) * J (a j)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by
    rw [nnnorm_mul, one_mul, mul_comm]
    exact mul_le_of_le_one_left zero_le hb
  have h2 := hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) hb' (nnnorm_param_lt_one A z' hz)
  simp only [IntermediateField.coe_val, coe_coeffElem] at h1
  exact h1.unique h2

include hG hz in
theorem respectsLaw_of_aut_eq_specializationAlgHom (hzfix : A.τ z' = PowerSeries.C z') (Φ : IsometricAutFixing L a)
    (hΦ : ∀ f : L, Φ.g f = specializationAlgHom A hG z' j hz f) : Φ.RespectsLaw := by
  have hz1 := nnnorm_param_lt_one A z' hz
  refine ⟨fun i => if i = j then z' * A.lawc else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · push_cast
      rw [norm_mul]
      have h1 : ‖(z' : Ω)‖ ≤ 1 := by
        have : ‖(z' : Ω)‖₊ ≤ 1 := hz1.le
        exact_mod_cast this
      exact mul_le_one₀ h1 (norm_nonneg _) A.law_le
    · simp
  intro a' a'' hG2 Q₁ Q₂ Q₃ h1 h2 h3
  obtain ⟨j₁, hj₁, hP₁, ha₁, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂, hP₂, ha₂, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃, hP₃, ha₃, hQ₃⟩ := h3
  have ha' : ‖a' j‖₊ = 1 := by
    have := hG2.1 (Fin.castAdd N j); simpa [normValuation_apply] using this
  have ha'' : ‖a'' j‖₊ = 1 := by
    have := hG2.1 (Fin.natAdd N j); rw [Fin.append_right] at this; simpa [normValuation_apply] using this
  have hQ1 : ∀ f : L, (f : Ω) ∈ A.Sg → Q₁ f = evalSeries A ((z' : Ω) * a' j) f := fun f hf => by
    rw [hQ₁ f, if_pos rfl, map_aut_eq_evalSeries_of_fixing A hG z' j hz Φ hΦ j₁ hj₁ (fun f => by simpa using hP₁ f)
      (by rw [ha₁, ha']) hf, ha₁]
  have hQ1z : Q₁ z' = z' := by
    rw [hQ₁, if_pos rfl, hΦ, specializationAlgHom_of_toPowerSeries_eq_C A hG z' j hz hzfix, hP₁]; rfl
  have hX : ‖(z' : Ω) * a' j‖₊ ≤ ‖(z' : Ω)‖₊ := by rw [nnnorm_mul, ha', mul_one]
  have hY : ‖(z' : Ω) * a'' j‖₊ ≤ ‖(z' : Ω)‖₊ := by rw [nnnorm_mul, ha'', mul_one]
  have hQ2 : ∀ f : L, (f : Ω) ∈ A.Sg → Q₂ f = evalSeries A ((z' : Ω) * a'' j + (z' : Ω) * a' j +
      (A.lawc : Ω) * ((z' : Ω) * a'' j) * ((z' : Ω) * a' j)) f := fun f hf => by
    have h := hasSum_map_aut A hG z' j hz Φ hΦ j₂ hj₂ Q₁ hP₂ hQ1z hf
    rw [ha₂] at h
    have hfun : (fun e => Q₁ (coeffElem A e f) * ((z' : Ω) * a'' j) ^ e) =
        fun e => evalSeries A ((z' : Ω) * a' j) (coeffElem A e f) * ((z' : Ω) * a'' j) ^ e :=
      funext fun e => by rw [hQ1 (coeffElem A e f) (A.Sg_co f e hf)]
    rw [hfun] at h
    rw [hQ₂ f, if_pos rfl]
    exact h.unique (hasSum_evalSeries_coeffElem_law A hf hz1 hX hY)
  have ha3 : j₃ (a j) = a' j + a'' j + (z' : Ω) * (A.lawc : Ω) * a' j * a'' j := by
    rw [ha₃ j]; simp
  have hb3 : ‖j₃ (a j)‖₊ ≤ 1 := by
    rw [ha3]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ha'.le ha''.le)
    · rw [nnnorm_mul, nnnorm_mul, nnnorm_mul, ha', ha'', mul_one, mul_one]
      exact mul_le_one' hz1.le (nnnorm_lawConst_le_one A)
  have hQ3 : ∀ f : L, (f : Ω) ∈ A.Sg → Q₃ f = evalSeries A ((z' : Ω) * a'' j + (z' : Ω) * a' j +
      (A.lawc : Ω) * ((z' : Ω) * a'' j) * ((z' : Ω) * a' j)) f := fun f hf => by
    rw [hQ₃ f, if_pos rfl, map_aut_eq_evalSeries_of_fixing A hG z' j hz Φ hΦ j₃ hj₃ (fun f => by simpa using hP₃ f) hb3 hf, ha3]
    congr 1; ring
  have hsg : ∀ f : L, (f : Ω) ∈ A.Sg → Q₂ f = Q₃ f := fun f hf => by rw [hQ2 f hf, hQ3 f hf]
  have heq : ∀ f : L, Q₂ f = Q₃ f := by
    intro f
    obtain ⟨n, d, hn, hd, hd0, e⟩ := exists_num_den_mem_axisRing A f
    have hdL : d ≠ 0 := fun h => hd0 (by simp [h])
    have hQd : Q₂ d ≠ 0 := (map_ne_zero Q₂).mpr hdL
    have e2 := congrArg Q₂ e
    have e3 := congrArg Q₃ e
    rw [map_mul] at e2 e3
    rw [← hsg n hn, ← hsg d hd, ← e2] at e3
    exact (mul_right_cancel₀ hQd e3).symm
  exact ⟨0, zero_lt_one, fun f => by rw [heq f, sub_self]; simp⟩

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end AutomorphismExpansion

section IsometricExtension

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_eval₂_le_of_isGaussPoint {N : ℕ} {a a' : Fin N → Ω} {Q Q' : L →ₐ[k] Ω} (hG : IsGaussPoint (normValuation Ω) Q a 1) (hG' : IsGaussPoint (normValuation Ω) Q' a' 1)
    (h : ∀ x, ‖Q x‖₊ = ‖Q' x‖₊) (p : MvPolynomial (Fin N) L) :
    ‖MvPolynomial.eval₂ (Q : L →+* Ω) a p‖₊ ≤ ‖MvPolynomial.eval₂ (Q' : L →+* Ω) a' p‖₊ := by
  rw [MvPolynomial.eval₂_eq' (Q : L →+* Ω) a p]
  refine nnnorm_sum_le_of_forall_le _ _ _ fun d _ => ?_
  have h1 : ∀ i, ‖a i‖₊ = 1 := hG.1
  have h2 := hG'.2 p d
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h2
  rw [nnnorm_mul, nnnorm_prod]
  simp only [nnnorm_pow, h1, one_pow, Finset.prod_const_one, mul_one]
  exact (h _).le.trans h2

theorem mk_adjoinFamily_lt {c : Cardinal.{u}} (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) {N : ℕ} (a : Fin N → Ω) :
    Cardinal.mk (adjoinFamily L a).toSubfield < c := by
  let F : IntermediateField k Ω := (Subfield.closure ((L : Set Ω) ∪ Set.range a)).toIntermediateField fun x =>
    Subfield.subset_closure (Or.inl (L.algebraMap_mem x))
  have hle : adjoinFamily L a ≤ F := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
    (adjoin_le_iff.2 fun x hx => Subfield.subset_closure (Or.inr hx))
  have h1 : Cardinal.mk (adjoinFamily L a).toSubfield ≤ Cardinal.mk (Subfield.closure ((L : Set Ω) ∪ Set.range a)) :=
    Cardinal.mk_le_of_injective (f := fun x => ⟨x.1, hle x.2⟩) fun x y h => Subtype.ext (Subtype.mk.inj h)
  refine (h1.trans (Subfield.cardinalMk_closure_le_max _)).trans_lt (lt_of_le_of_lt ?_ hL)
  refine max_le ((Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le ?_ ?_) ?_))) ?_
  · exact le_max_left _ _
  · exact (Set.finite_range a).lt_aleph0.le.trans (le_max_right _ _)
  · exact le_max_right _ _
  · exact le_max_right _ _

theorem exists_isometric_algEquiv_extending {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) {N : ℕ}
    {a a' : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) {φ : L →ₐ[k] Ω} (hφ : ∀ x, ‖φ x‖₊ = ‖(x : Ω)‖₊)
    (hG' : IsGaussPoint (normValuation Ω) φ a' 1) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ x, ‖g x‖ = ‖x‖) ∧ (∀ f : L, g f = φ f) ∧ ∀ i, g (a i) = a' i := by
  letI := ExpansionCoefficients.mvPolynomialAlgebra (L := L) a
  haveI := ExpansionCoefficients.isFractionRing_adjoinFamily (fun _ => one_pos) hG
  have hn : ∀ p, ‖MvPolynomial.eval₂ (φ : L →+* Ω) a' p‖₊ = ‖((ExpansionCoefficients.evalFamily a p : adjoinFamily L a) : Ω)‖₊ := fun p => by
    rw [ExpansionCoefficients.coe_evalFamily]
    exact le_antisymm (nnnorm_eval₂_le_of_isGaussPoint hG' hG hφ p) (nnnorm_eval₂_le_of_isGaussPoint hG hG' (fun x => (hφ x).symm) p)
  have hinj : Function.Injective (MvPolynomial.eval₂Hom (φ : L →+* Ω) a') := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h := hn p
    rw [show MvPolynomial.eval₂ (φ : L →+* Ω) a' p = 0 from hp, nnnorm_zero, eq_comm, nnnorm_eq_zero] at h
    exact ExpansionCoefficients.evalFamily_injective (fun _ => one_pos) hG (by rw [map_zero]; exact Subtype.ext h)
  let ψ : adjoinFamily L a →+* Ω := IsFractionRing.lift hinj
  have hψ : ∀ p, ψ (ExpansionCoefficients.evalFamily a p) = MvPolynomial.eval₂ (φ : L →+* Ω) a' p := fun p =>
    IsFractionRing.lift_algebraMap hinj p
  have hiso : ∀ x : adjoinFamily L a, ‖ψ x‖ = ‖(x : Ω)‖ := fun x => by
    obtain ⟨p, q, -, rfl⟩ := ExpansionCoefficients.exists_eq_evalFamily_div x
    have e1 := congrArg NNReal.toReal (hn p)
    have e2 := congrArg NNReal.toReal (hn q)
    simp only [coe_nnnorm] at e1 e2
    rw [map_div₀, hψ, hψ, norm_div, e1, e2, ← norm_div]; rfl
  obtain ⟨j, hj, hjψ⟩ := hB.extS (adjoinFamily L a).toSubfield (mk_adjoinFamily_lt hL a) ψ hiso
  have hjL : ∀ f : L, j f = φ f := fun f => by
    have h1 := hjψ (ExpansionCoefficients.evalFamily a (MvPolynomial.C f))
    rw [hψ, ExpansionCoefficients.coe_evalFamily] at h1
    simpa using h1
  refine ⟨AlgEquiv.ofRingEquiv (f := j) fun x => ?_, hj, hjL, fun i => ?_⟩
  · have := hjL (algebraMap k L x)
    rw [AlgHom.commutes] at this; exact this
  · have h1 := hjψ (ExpansionCoefficients.evalFamily a (MvPolynomial.X i))
    rw [hψ, ExpansionCoefficients.coe_evalFamily] at h1
    simpa using h1

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end IsometricExtension

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

abbrev subfieldAlgebra {κ : Subfield Ω} (hκ : ∀ c ∈ κ, c ∈ L) : Algebra κ L :=
  ((κ.subtype).codRestrict L.toSubring fun c => hκ c c.2 : κ →+* L).toAlgebra

theorem finiteType_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {B : Subalgebra k Ω}
    (hB : IsAffineModel κ (normValuation Ω) L B) (hκ : ∀ c ∈ κ, c ∈ L) : letI := subfieldAlgebra hκ; Algebra.EssFiniteType κ L := by
  letI := subfieldAlgebra hκ
  haveI := GaussExtensions.essFiniteType_overGround hk hB
  let f : GaussExtensions.overGround κ L (fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)) →ₐ[κ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact Algebra.EssFiniteType.of_surjective f fun y => ⟨⟨y.1, y.2⟩, rfl⟩

theorem norm_coe_eq_one_of_isAffineModel {κ : Subfield Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B) (c : κ) (hc : c ≠ 0) : ‖(c : Ω)‖ = 1 :=
  congrArg NNReal.toReal (GaussExtensions.valuation_algebraMap_eq_one_of_isAffineModel hB c hc)

theorem isPBasis_coords (A : PowerSeriesFlow L) (p : ℕ) [Fact p.Prime] [CharP Ω p] : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p A.tt := by
  have h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) A.tt := A.pb
  rwa [ringExpChar.eq Ω p] at h

variable [CompleteSpace Ω]

theorem mapsTo_sharpClosureOf_and_norm_sub_le (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ) {N : ℕ} {a : Fin N → Ω} (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hga : ∀ i, g (a i) = a i) {β : Ω} (hβ : β ∈ adjoinFamily L a) {r : ℝ≥0} (hr : r < 1) (hβr : ‖β‖₊ ≤ 1 * r)
    (hev : ∀ f : L, (f : Ω) ∈ A.Sg → g f = evalSeries A β f) :
    g '' sharpClosureOf κ (adjoinFamily L a) ⊆ sharpClosureOf κ (adjoinFamily L a) ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ r := by
  obtain ⟨B, hB, hBS⟩ := hA
  have hκS := mem_axisRing_of_mem_subfield A hB hBS
  have hκL : ∀ c ∈ κ, c ∈ L := fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)
  have hLa : L ≤ adjoinFamily L a := le_sup_left
  have hκa : κ ≤ (adjoinFamily L a).toSubfield := fun c hc => hLa (hκL c hc)
  have hlink : ∀ c ∈ κ, ‖g c - c‖ ≤ r := fun c hc => by
    have h := nnnorm_evalSeries_sub_le A (coeffBounded_of_mem_axisRing A (f := ⟨c, hκL c hc⟩) (hκS c hc)) hβr hr
    rw [← hev ⟨c, hκL c hc⟩ (hκS c hc), one_mul] at h
    exact_mod_cast h
  refine ⟨?_, hlink⟩
  unfold sharpClosureOf
  rw [inf_eq_left.2 hκa]
  have hff : (frobenius κ p).Finite := frobenius_finite_of_isAffineModel hB
  obtain ⟨e, ⟨t₀⟩⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_taylorDatum_of_frobenius_finite p κ hff
  have hpart : ∀ (f : L) n, ∑ e ∈ Finset.range n, A.coeff e f * β ^ e ∈ adjoinFamily L a := fun f n =>
    sum_mem fun e _ => mul_mem (hLa (coeffElem A e f).2) (pow_mem hβ e)
  have hclS : ∀ f : L, (f : Ω) ∈ A.Sg → g f ∈ (adjoinFamily L a).toSubfield.topologicalClosure := fun f hf => by
    rw [hev f hf]
    exact mem_closure_of_tendsto (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) hβr hr).tendsto_sum_nat
      (Eventually.of_forall fun n => hpart f n)
  letI := subfieldAlgebra hκL
  haveI := finiteType_of_isAffineModel hk hB hκL
  have hZ := Desingularization.LogResolution.ThickLocalUniformization.mapMemSharpClosureOfPBasis p e Ω κ (adjoinFamily L a).toSubfield t₀ L hκa (norm_coe_eq_one_of_isAffineModel hB) hff A.D A.tt (isPBasis_coords A p)
    ((g : Ω →+* Ω).comp (L.val : L →+* Ω)) r (by exact_mod_cast hr) (fun c => hlink c c.2)
    (fun x => by
      obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A x
      have hf : (x : Ω) = n / d := by rw [← e]; push_cast; field_simp
      show g x ∈ (adjoinFamily L a).toSubfield.topologicalClosure
      rw [hf, map_div₀]; exact div_mem (hclS n hn) (hclS d hd))
    (fun i => by
      refine Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem ?_
      obtain ⟨d, hd⟩ := A.poly i
      show g (A.tt i) ∈ adjoinFamily L a
      rw [hev _ (A.tt_mem i), evalSeries_eq_sum_range A _ (d := d) fun e he => hd e he]
      exact hpart _ _)
  let U : IntermediateField k Ω := ((Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.sharpClosureSubfield κ (adjoinFamily L a).toSubfield).comap (g : Ω →+* Ω)).toIntermediateField
    fun x => hZ (algebraMap k L x)
  have hU : adjoinFamily L a ≤ U := sup_le (fun x hx => hZ ⟨x, hx⟩) (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    show g (a i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure κ (adjoinFamily L a).toSubfield
    rw [hga]; exact Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (mem_adjoinFamily L a i)))
  refine Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.image_sharpClosure_subset_of_isTwist (norm_coe_eq_one_of_isAffineModel hB) t₀ (fun b => g (t₀.s b) - t₀.s b) (fun b => ⟨?_, ?_⟩) g.toRingEquiv hg
    ⟨fun b => by simp, r, by exact_mod_cast hr, fun c => hlink c c.2⟩ fun x hx => hU hx
  · exact (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.sharpClosureSubfield κ (adjoinFamily L a).toSubfield).sub_mem (hU (hκa (t₀.s b).2))
      (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (hκa (t₀.s b).2))
  · exact (hlink _ (t₀.s b).2).trans_lt (by exact_mod_cast hr)

theorem exists_isometricAutFixing_isTranslationAutomorphism (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) (hL : max (Cardinal.mk L) Cardinal.aleph0 < c)
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
    (hz : ‖(z' : Ω)‖₊ ≤ A.radius) (hzfix : A.τ z' = PowerSeries.C z') :
    ∃ Φ : IsometricAutFixing L a, Φ.PreservesSharpClosure κ ∧ IsTranslationAutomorphism A z' j Φ ∧ Φ.RespectsLaw ∧ (¬ A.IsTightAt ‖(z' : Ω)‖₊ → Φ.IsTrivialOnGraded) := by
  obtain ⟨g, hg, hgL, hga⟩ := exists_isometric_algEquiv_extending hBig hL hG (nnnorm_specializationAlgHom A hG z' j hz) (isGaussPoint_specializationAlgHom A hG z' j hz)
  let Φ : IsometricAutFixing L a := ⟨g, hg, hga⟩
  have hLa : L ≤ adjoinFamily L a := le_sup_left
  have hz1 := nnnorm_param_lt_one A z' hz
  have hβ : (z' : Ω) * a j ∈ adjoinFamily L a := mul_mem (hLa z'.2) (mem_adjoinFamily L a j)
  have h1 := mapsTo_sharpClosureOf_and_norm_sub_le p hk A hA g hg hga hβ hz1 (nnnorm_mul_coord_le_one_mul A hG z' j hz) fun f hf => by
    rw [hgL, specializationAlgHom_of_mem_axisRing A hG z' j hz hf]
  have hg' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by rw [← hg (g.symm y), AlgEquiv.apply_symm_apply]
  have hga' : ∀ i, g.symm (a i) = a i := fun i => by rw [AlgEquiv.symm_apply_eq, hga]
  have hγm : inverseParameter A z' j (a := a) ∈ adjoinFamily L a := div_mem (neg_mem hβ) (add_mem (one_mem _) (mul_mem (hLa A.lawc.2) hβ))
  have hγ : g.symm (inverseParameter A z' j (a := a)) = inverseParameter A z' j (a := a) := by
    rw [AlgEquiv.symm_apply_eq]
    unfold inverseParameter
    rw [map_div₀, map_neg, map_add, map_one, map_mul, map_mul, map_mul, hga, hgL, hgL,
      specializationAlgHom_of_toPowerSeries_eq_C A hG z' j hz hzfix, specializationAlgHom_of_toPowerSeries_eq_C A hG z' j hz A.map_lawConst_eq_C]
  have hγn : ‖inverseParameter A z' j (a := a)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by rw [one_mul]; exact nnnorm_inverseParameter_le A hG z' j hz
  have h2 := mapsTo_sharpClosureOf_and_norm_sub_le p hk A hA g.symm hg' hga' hγm hz1 hγn fun f hf => by
    have h := hasSum_map_isometric_algEquiv g.symm hg' (hasSum_specializationAlgHom_inverseParameter A hG z' j hz hf)
    refine h.unique ?_
    convert hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) hγn hz1 using 2 with e
    rw [map_mul, map_pow, hγ, ← hgL, AlgEquiv.symm_apply_apply, coe_coeffElem]
  refine ⟨Φ, ⟨Set.Subset.antisymm h1.1 fun x hx => ⟨g.symm x, h2.1 ⟨x, hx, rfl⟩, by simp [Φ]⟩,
    _, by exact_mod_cast hz1, h1.2⟩, ⟨fun f hf => ?_, fun f hf => ?_⟩, respectsLaw_of_aut_eq_specializationAlgHom A hG z' j hz hzfix Φ hgL,
    fun hnt f hfL hf0 => ?_⟩
  · show HasSum _ (g f)
    rw [hgL, specializationAlgHom_of_mem_axisRing A hG z' j hz hf]
    exact hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) hz1
  · have hfz : f = z' := Subtype.ext hf
    subst hfz
    refine ⟨hzfix, ?_⟩
    show g f = f
    rw [hgL, specializationAlgHom_of_toPowerSeries_eq_C A hG f j hz hzfix]
  · show ‖g f - f‖ < ‖f‖
    have h1 := nnnorm_specializationAlgHom_sub_lt A hG z' j hz hnt ⟨f, hfL⟩ hf0
    rw [← hgL] at h1
    exact_mod_cast h1

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
