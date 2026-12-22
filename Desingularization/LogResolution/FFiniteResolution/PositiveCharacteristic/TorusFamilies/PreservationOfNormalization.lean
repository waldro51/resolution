module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LexLowestCoeff
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanNonUnits

@[expose] public section

section NormalizationPreservationOfCoeffs

section CoeffsOfNormalMulPow

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {K : Type u} [Field K] {σ : Type}

theorem exists_mul_pow_mem_not_mem [Finite σ] (O : Subring K) {D F : MvPowerSeries σ K} (hD : D ≠ 0)
    (hF : ¬ HasCoeffsIn (O : Set K) F) (h : ∀ n : ℕ, HasCoeffsIn (O : Set K) (D * F ^ n)) :
    ∃ c x : K, c ≠ 0 ∧ x ∉ O ∧ ∀ n : ℕ, c * x ^ n ∈ O := by
  classical
  letI : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have wf : WellFounded (fun a b : σ →₀ ℕ => toLex a < toLex b) :=
    InvImage.wf toLex (Finsupp.Lex.wellFoundedLT_of_finite (α := σ) (N := ℕ)).wf
  let F' : MvPowerSeries σ K := fun d => if coeff d F ∈ O then 0 else coeff d F
  have hF'd : ∀ d, coeff d F' = if coeff d F ∈ O then 0 else coeff d F := fun d => rfl
  let G := F - F'
  have hG : G ∈ (coeffSubring O : Subring (MvPowerSeries σ K)) := fun d => by
    show coeff d (F - F') ∈ O
    rw [map_sub, hF'd]; split_ifs with h1
    · simpa using h1
    · simp [O.zero_mem]
  have hDF : ∀ n, D * F ^ n ∈ (coeffSubring O : Subring (MvPowerSeries σ K)) := h
  have hDF' : ∀ n, D * F' ^ n ∈ (coeffSubring O : Subring (MvPowerSeries σ K)) := by
    intro n
    have : F' = F + -G := by simp only [G]; ring
    rw [this, add_pow, Finset.mul_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [show D * (F ^ m * (-G) ^ (n - m) * (n.choose m : MvPowerSeries σ K)) =
      (D * F ^ m) * ((-G) ^ (n - m) * (n.choose m : MvPowerSeries σ K)) by ring]
    exact Subring.mul_mem _ (hDF m)
      (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ hG) _) (natCast_mem _ _))
  obtain ⟨e, he, hmin⟩ := wf.has_min {d | coeff d F ∉ O} (by
    by_contra h0; apply hF; intro d; by_contra hd; exact h0 ⟨d, hd⟩)
  obtain ⟨a0, ha0⟩ := exists_coeff_ne_zero hD
  obtain ⟨a, ha, amin⟩ := wf.has_min {d | coeff d D ≠ 0} ⟨a0, ha0⟩
  have hM : ∀ x ∈ (⊤ : Subring K), ∀ y ∈ (⊥ : AddSubmonoid K), x * y ∈ (⊥ : AddSubmonoid K) := by
    intro x _ y hy; rw [AddSubmonoid.mem_bot] at hy ⊢; simp [hy]
  have htop : ∀ P : MvPowerSeries σ K, HasCoeffsIn ((⊤ : Subring K) : Set K) P :=
    fun P d => Subring.mem_top _
  have hF'low : ∀ e', toLex e' < toLex e → coeff e' F' ∈ (⊥ : AddSubmonoid K) := by
    intro e' he'
    rw [AddSubmonoid.mem_bot, hF'd, if_pos]
    by_contra hc; exact hmin e' hc he'
  have hDlow : ∀ a', toLex a' < toLex a → coeff a' D ∈ (⊥ : AddSubmonoid K) := by
    intro a' ha'
    rw [AddSubmonoid.mem_bot]; by_contra hc; exact amin a' hc ha'
  refine ⟨coeff a D, coeff e F, ha, he, fun n => ?_⟩
  obtain ⟨p1, p2⟩ := coeff_pow_lex_lowest ⊤ ⊥ hM (htop F') e hF'low n
  obtain ⟨-, m, hm, hmeq⟩ := coeff_mul_lex_lowest ⊤ ⊥ hM (htop D) (htop (F' ^ n)) a (n • e) hDlow p1
  obtain ⟨m', hm', hm'eq⟩ := p2
  rw [AddSubmonoid.mem_bot] at hm hm'
  have := hDF' n (a + n • e)
  rw [hmeq, hm'eq, hm, hm', hF'd, if_neg he] at this
  simpa using this

theorem mem_of_forall_mul_pow_mem {k : Type u} [Field k] [Algebra k K] {N : Subalgebra k K} (hN : IsNoetherianRing N)
    (hn : IsNormal N) {c x : K} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ n ∈ N) : x ∈ N := by
  haveI := hN
  apply hn
  let L : Submodule N K := Submodule.span N {c⁻¹}
  haveI : IsNoetherian N L := isNoetherian_of_fg_of_noetherian L (Submodule.fg_span_singleton _)
  have hle : Subalgebra.toSubmodule (Algebra.adjoin N {x}) ≤ L := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro y hy
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 hy
    refine Submodule.mem_span_singleton.2 ⟨⟨c * x ^ n, h n⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    field_simp
  exact IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) x (Algebra.subset_adjoin rfl)

theorem hasCoeffsIn_of_isNormal_of_mul_pow {k : Type u} [Field k] [Algebra k K] [Finite σ] {N : Subalgebra k K}
    {D F : MvPowerSeries σ K} (hN : IsNoetherianRing N) (hn : IsNormal N) (hD : D ≠ 0)
    (h : ∀ n : ℕ, HasCoeffsIn (N : Set K) (D * F ^ n)) : HasCoeffsIn (N : Set K) F := by
  by_contra hF
  obtain ⟨c, x, hc, hx, hcx⟩ := exists_mul_pow_mem_not_mem N.toSubring hD hF h
  exact hx (mem_of_forall_mul_pow_mem hN hn hc hcx)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation

end CoeffsOfNormalMulPow

section NormalizationPreservationOfCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_of_mem_adjoin (τ : PowerSeriesHom k K σ) (B : Subalgebra k K) {S : Set K}
    (hk : ∀ c : k, algebraMap k K c ∈ S) (h : ∀ f ∈ S, HasCoeffsIn (B : Set K) (τ f)) : ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn (B : Set K) (τ f) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact h _ (hk r)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact hasCoeffsIn_add (O := B.toSubring) hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact hasCoeffsIn_mul (O := B.toSubring) hx hy

theorem preserves_normalization_of_hasCoeffsIn (hB : SubalgebraSpecProperties k) (hN : NormalizationFinite k) [Finite σ] (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}
    (hτ : IsConstantCoeffSection τ) (hA : A.FG) (hF : IsFractionSubalgebra A)
    (h : ∀ f ∈ A, HasCoeffsIn (GlobalPresentations.normalization A : Set K) (τ f)) : Preserves τ (GlobalPresentations.normalization A) := by
  classical
  obtain ⟨hch, T, hT, hTeq⟩ := hN hA hF
  obtain ⟨hnoeth, -, -, -⟩ := hB.chart hch
  choose a ha b hb hb0 hab using hF
  set d := ∏ t ∈ hT.toFinset, b t with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hb0 t
  have hdT : ∀ t ∈ T, d * t ∈ A := by
    intro t ht
    have ht' : t ∈ hT.toFinset := hT.mem_toFinset.2 ht
    rw [hd, ← Finset.mul_prod_erase _ _ ht']
    have hbt : b t * t = a t := by
      have e := hab t
      rw [eq_div_iff (hb0 t)] at e
      rw [mul_comm]
      exact e
    rw [mul_comm (b t), mul_assoc, hbt]
    exact A.mul_mem (Subalgebra.prod_mem _ fun t _ => hb t) (ha t)
  have hdN : ∀ y ∈ GlobalPresentations.normalization A, d * y ∈ A := by
    intro y hy
    rw [← SetLike.mem_coe, hTeq] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact A.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
      exact A.mul_mem r.2 hx
  intro x hx
  have hD : τ d ≠ 0 := by
    intro h0
    apply hd0
    rw [← hτ d, h0, map_zero]
  refine hasCoeffsIn_of_isNormal_of_mul_pow hnoeth hch.2.2 hD fun n => ?_
  rw [← map_pow, ← map_mul]
  exact h _ (hdN _ (Subalgebra.pow_mem _ hx n))

theorem div_mem_of_mem_spanIn {R O : Subalgebra k K} (hRO : R ≤ O) {S' : Set K} {s : K}
    (h : ∀ t ∈ S', t / s ∈ O) : ∀ y ∈ spanIn R S', y / s ∈ O := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact O.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact O.mul_mem (hRO r.2) hx

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation

end NormalizationPreservationOfCoeffs

end NormalizationPreservationOfCoeffs

section NormalizedBlowupChartPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem preserves_normalizedBlowupChart_and_isUnitMultiple (hB : SubalgebraSpecProperties k) (hN : NormalizationFinite k) (hIc : IntegralClosureProperties k) (hA : PowerSeriesMapProperties k) [Finite σ] (τ : PowerSeriesHom k K σ)
    {A : Subalgebra k K} {S : Set K} {s : K} (hτ : IsConstantCoeffSection τ) (hch : GlobalPresentations.IsAffineChart A) (hkA : Preserves τ A)
    (hS : S.Finite) (_hSA : S ⊆ A) (hs : s ∈ S) (hs0 : s ≠ 0)
    (hic : ∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R S)) (τ f)) :
    Preserves τ (normalizedBlowupChart A S s) ∧ IsUnitMultiple (normalizedBlowupChart A S s) τ s := by
  classical
  set B := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S) with hBdef
  have hblc : normalizedBlowupChart A S s = GlobalPresentations.normalization B := rfl
  have hAB : A ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBN : B ≤ GlobalPresentations.normalization B := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral B x from _root_.isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))
  have key : ∀ f ∈ S, ∀ d, coeff d (τ f) / s ∈ normalizedBlowupChart A S s := by
    intro f hf d
    rw [hblc]
    refine Algebra.subset_adjoin (show IsIntegral B (coeff d (τ f) / s) from ?_)
    rw [hB.normal_val]
    intro O hO hBO
    obtain ⟨hOloc, -, -⟩ := hB.val hO
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hOloc (hAB.trans hBO)
    have h1 := (hIc.val.1 (hic R hR f hf d)) O hO hdom.1
    have hSO : ∀ t ∈ S, t / s ∈ O := fun t ht => hBO (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
    exact div_mem_of_mem_spanIn le_rfl (div_mem_of_mem_spanIn hdom.1 hSO) _ h1
  set u : MvPowerSeries σ K := C s⁻¹ * τ s with hu
  have huc : HasCoeffsIn (normalizedBlowupChart A S s : Set K) u := fun d => by
    rw [hu, coeff_C_mul, inv_mul_eq_div]; exact key s hs d
  have hu1 : constantCoeff u = 1 := by
    rw [hu, map_mul, constantCoeff_C, hτ s, inv_mul_cancel₀ hs0]
  have hus : τ s = C s * u := by
    rw [hu, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, map_one, one_mul]
  have hU1 : IsUnitIn (normalizedBlowupChart A S s) (constantCoeff u) := by
    rw [hu1]; exact ⟨(normalizedBlowupChart A S s).one_mem, one_ne_zero, by rw [inv_one]; exact (normalizedBlowupChart A S s).one_mem⟩
  obtain ⟨huinv, huu⟩ := hA.coefIn_inv huc hU1
  have hdiv : ∀ f ∈ S, HasCoeffsIn (normalizedBlowupChart A S s : Set K) (τ (f / s)) := by
    intro f hf
    have hV : HasCoeffsIn (normalizedBlowupChart A S s : Set K) (C s⁻¹ * τ f) := fun d => by
      rw [coeff_C_mul, inv_mul_eq_div]; exact key f hf d
    have h1 : τ (f / s) * u = C s⁻¹ * τ f := by
      have : τ f = τ (f / s) * τ s := by rw [← map_mul, div_mul_cancel₀ _ hs0]
      rw [this, hus, hu]
      rw [show C s⁻¹ * (τ (f / s) * (C s * (C s⁻¹ * τ s))) = τ (f / s) * (C s⁻¹ * τ s) * (C (s⁻¹ * s)) by
        rw [map_mul]; ring]
      rw [inv_mul_cancel₀ hs0, map_one, mul_one]
    have h2 : τ (f / s) = C s⁻¹ * τ f * u⁻¹ := by
      rw [← h1, mul_assoc, huu, mul_one]
    rw [h2]; exact hasCoeffsIn_mul (O := (normalizedBlowupChart A S s).toSubring) hV huinv
  have hgen : ∀ f ∈ B, HasCoeffsIn (GlobalPresentations.normalization B : Set K) (τ f) := by
    refine hasCoeffsIn_of_mem_adjoin τ (GlobalPresentations.normalization B) (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) ?_
    rintro f (hf | ⟨t, ht, rfl⟩)
    · exact fun d => hBN (hAB (hkA f hf d))
    · exact hdiv t ht
  have hBfg : B.FG := by
    rw [hBdef, Algebra.adjoin_union, Algebra.adjoin_eq]
    refine Subalgebra.FG.sup hch.1 ⟨(hS.image (fun f => f / s)).toFinset, by simp⟩
  have hBfrac : IsFractionSubalgebra B := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 x
    exact ⟨a, hAB ha, b, hAB hb, hb0, rfl⟩
  refine ⟨?_, u, huc, hu1, hus⟩
  rw [hblc]
  exact preserves_normalization_of_hasCoeffsIn hB hN τ hτ hBfg hBfrac hgen

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation

end NormalizedBlowupChartPreservation

section IntegralClosureIdealPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem preserves_integralClosureIdeal_of_hasCoeffsIn (hB : SubalgebraSpecProperties k) (hIc : IntegralClosureProperties k) [Finite σ] (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K}
    (hR : IsNoetherianRing R) (hn : IsNormal R) (hk : Preserves τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) (τ f)) : Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) := by
  intro f hf d
  have hfR : f ∈ R := (hIc.sub hn hI hf).1
  rw [hIc.val]
  intro O hO hRO
  obtain ⟨hOloc, -, hOp⟩ := hB.val hO
  have hkO : ∀ r ∈ R, HasCoeffsIn (O : Set K) (τ r) := fun r hr d => hRO (hk r hr d)
  obtain ⟨T, hTSubIdeal, hTfin, hTspan⟩ := hB.fin_span hR hI
  obtain ⟨g, -, hgspan⟩ := hOp (insert 0 T) (hTfin.insert 0) ⟨0, Set.mem_insert _ _⟩
  have hIO : spanIn O I = spanIn O {g} := by
    rw [← hgspan]
    change ((Submodule.span O I : Set K)) = Submodule.span O (insert 0 T)
    congr 1
    refine le_antisymm (Submodule.span_le.2 fun i hi => ?_) (Submodule.span_le.2 ?_)
    · have h1 : i ∈ spanIn R T := by rw [hTspan]; exact Submodule.subset_span hi
      exact Submodule.span_mono (Set.subset_insert _ _) (mem_spanIn_of_le hRO h1)
    · rintro t (rfl | ht)
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span (hTSubIdeal ht)
  have hiclO : ∀ y ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I, y ∈ spanIn O {g} := fun y hy => hIO ▸ (hIc.val.1 hy O hO hRO)
  by_cases hg : g = 0
  · have hf0 : f = 0 := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hiclO f hf)
      rw [← ha, hg, smul_zero]
    rw [hf0, map_zero, map_zero]; exact Submodule.zero_mem _
  have divO : ∀ y ∈ spanIn O {g}, y / g ∈ O := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hg, mul_one]; exact a.2
  have hIg : ∀ i ∈ I, HasCoeffsIn (O : Set K) (C g⁻¹ * τ i) := fun i hi d => by
    rw [coeff_C_mul, inv_mul_eq_div]; exact divO _ (hiclO _ (h i hi d))
  have hE := hasCoeffsIn_C_inv_pow_mul_of_mem_span_pow (R := R) τ hkO hIg
  obtain ⟨e0, he0⟩ := exists_forall_coeff_mem_spanIn hB hR hRO hO (hk f hfR)
  set b := coeff e0 (τ f) with hbdef
  suffices hb : b / g ∈ O by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (he0 d)
    rw [hIO]
    refine Submodule.mem_span_singleton.2 ⟨a * ⟨b / g, hb⟩, ?_⟩
    rw [← ha, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul]
    field_simp
  by_contra hb
  have hb0 : b ≠ 0 := fun h0 => hb (by rw [h0, zero_div]; exact O.zero_mem)
  have hβ : g / b ∈ nonUnitsIn O := by
    refine ⟨?_, ?_⟩
    · rcases hO (b / g) with h1 | h1
      · exact absurd h1 hb
      · rwa [inv_div] at h1
    · rintro ⟨-, -, h3⟩; rw [inv_div] at h3; exact hb h3
  obtain ⟨n, c, -, hc, heq⟩ := hf
  set H1 : MvPowerSeries σ K := C b⁻¹ * τ f with hH1
  have hH1c : HasCoeffsIn (O : Set K) H1 := fun d => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (he0 d)
    rw [hH1, coeff_C_mul, ← ha, Subalgebra.smul_def, smul_eq_mul]
    rw [show b⁻¹ * ((a : K) * b) = a by field_simp]; exact a.2
  have hH1e0 : coeff e0 H1 = 1 := by rw [hH1, coeff_C_mul]; exact inv_mul_cancel₀ hb0
  have term : ∀ i ∈ Finset.range n, -(C (b⁻¹ ^ n) * (τ (c (n - i)) * τ f ^ i)) =
      C (-(g / b) ^ (n - i)) * ((C (g⁻¹ ^ (n - i)) * τ (c (n - i))) * H1 ^ i) := by
    intro i hi
    obtain ⟨m, hm⟩ : ∃ m, n = m + i := ⟨n - i, (Nat.sub_add_cancel (Finset.mem_range.1 hi).le).symm⟩
    have hmi : n - i = m := by omega
    rw [hmi, hm]
    have hs : b⁻¹ ^ (m + i) = (g / b) ^ m * g⁻¹ ^ m * b⁻¹ ^ i := by
      rw [pow_add, div_pow, inv_pow, inv_pow, inv_pow]; field_simp
    rw [hs, hH1]
    simp only [map_mul, map_neg, map_pow, mul_pow]
    ring
  have hτeq : τ f ^ n + ∑ i ∈ Finset.range n, τ (c (n - i)) * τ f ^ i = 0 := by
    have := congrArg τ heq
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  have key : H1 ^ n = ∑ i ∈ Finset.range n,
      C (-(g / b) ^ (n - i)) * ((C (g⁻¹ ^ (n - i)) * τ (c (n - i))) * H1 ^ i) := by
    rw [← Finset.sum_congr rfl term, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have h2 : τ f ^ n = -∑ i ∈ Finset.range n, τ (c (n - i)) * τ f ^ i := eq_neg_of_add_eq_zero_left hτeq
    rw [hH1, mul_pow, ← map_pow, h2]; ring
  refine pow_ne_of_isUnitIn_coeff hB hOloc hH1c e0 (by rw [hH1e0]; exact ⟨O.one_mem, one_ne_zero, by
    rw [inv_one]; exact O.one_mem⟩) n _ (fun d => ?_) key
  rw [← mem_span_nonUnitsIn_iff hB hOloc, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_C_mul]
  have hP : HasCoeffsIn (O : Set K) ((C (g⁻¹ ^ (n - i)) * τ (c (n - i))) * H1 ^ i) :=
    hasCoeffsIn_mul (O := O.toSubring) (hE _ _ (hc _))
      ((mem_coeffSubring (O := O.toSubring)).1 (pow_mem ((mem_coeffSubring (O := O.toSubring)).2 hH1c) i))
  have hpos : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.1 hi)
  have hβn : -(g / b) ^ (n - i) ∈ Submodule.span O (nonUnitsIn O) := by
    refine Submodule.neg_mem _ ?_
    obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    rw [hm, pow_succ]
    have := Submodule.smul_mem (Submodule.span O (nonUnitsIn O)) (⟨(g / b) ^ m, ?_⟩ : O)
      (Submodule.subset_span hβ)
    · rwa [Subalgebra.smul_def, smul_eq_mul] at this
    · exact O.pow_mem hβ.1 m
  have := Submodule.smul_mem (Submodule.span O (nonUnitsIn O)) (⟨_, hP d⟩ : O) hβn
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation

end IntegralClosureIdealPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasCoeffsIn_of_mul_pow_hasCoeffsIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra k K}
    {D F : MvPowerSeries σ K}, IsNoetherianRing N →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F :=
  fun hN hn hD h => hasCoeffsIn_of_isNormal_of_mul_pow hN hn hD h

theorem preserves_normalization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hN : BirationalSubalgebras.NormalizationFinite k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}, IsConstantCoeffSection τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPresentations.normalization A) (τ f)) → Preserves τ (GlobalPresentations.normalization A) :=
  fun τ _ hτ hA hF h => preserves_normalization_of_hasCoeffsIn hB hN τ hτ hA hF h

theorem preserves_integralClosureIdeal (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hIc : BirationalSubalgebras.IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K}, IsNoetherianRing R →
    IsNormal R → Preserves τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) (τ f)) → Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) :=
  fun τ _ _ hR hn hk hI h => preserves_integralClosureIdeal_of_hasCoeffsIn hB hIc τ hR hn hk hI h

theorem preserves_normalizedBlowupChart (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hN : BirationalSubalgebras.NormalizationFinite k) (hIc : BirationalSubalgebras.IntegralClosureProperties k) (hA : PowerSeriesMapProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}
    {S : Set K} {s : K}, IsConstantCoeffSection τ →
    GlobalPresentations.IsAffineChart A → Preserves τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R S)) (τ f)) → Preserves τ (normalizedBlowupChart A S s) ∧ IsUnitMultiple (normalizedBlowupChart A S s) τ s :=
  fun τ _ _ _ hτ hch hk hS hSA hs hs0 hic => preserves_normalizedBlowupChart_and_isUnitMultiple hB hN hIc hA τ hτ hch hk hS hSA hs hs0 hic

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
