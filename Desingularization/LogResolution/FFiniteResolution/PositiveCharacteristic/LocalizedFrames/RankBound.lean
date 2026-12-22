module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.AdmissiblePullbacks

@[expose] public section

section LogValuationIndependence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RankLEForAll
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem algebraicIndependent_of_linearIndependent_log_valuation {k S : Type u} [Field k] [CommRing S] [Algebra k S] (v : Valuation S NNReal) (r : ℕ)
    (f : Fin r → Sˣ) (hk : ∀ a : k, a ≠ 0 → v (algebraMap k S a) = 1)
    (hf : LinearIndependent ℚ (fun i => Real.log (v (f i) : ℝ))) :
    AlgebraicIndependent k (fun i => (f i : S)) := by
  classical
  have hne : ∀ i, v (f i : S) ≠ 0 := fun i h => by
    have e := v.map_mul (f i : S) (↑(f i)⁻¹)
    rw [Units.mul_inv, v.map_one, h, zero_mul] at e
    exact one_ne_zero e
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne'
  let T : (Fin r →₀ ℕ) → S := fun d => algebraMap k S (p.coeff d) * ∏ i, (f i : S) ^ d i
  have hpos : ∀ i, 0 < (v (f i) : ℝ) := fun i =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hne i))
  have hT : ∀ d ∈ p.support, v (T d) = ∏ i, v (f i) ^ d i := fun d hd => by
    simp only [T, map_mul, map_prod, map_pow, hk _ (MvPolynomial.mem_support_iff.1 hd), one_mul]
  have hlog : ∀ d ∈ p.support, Real.log (v (T d) : ℝ) = ∑ i, (d i : ℝ) * Real.log (v (f i) : ℝ) :=
    fun d hd => by
    rw [hT d hd, NNReal.coe_prod, Real.log_prod (fun i _ => by
      rw [NNReal.coe_pow]; exact (pow_pos (hpos i) _).ne')]
    simp [Real.log_pow]
  have hinj : ∀ d ∈ p.support, ∀ d' ∈ p.support, v (T d) = v (T d') → d = d' := fun d hd d' hd' e => by
    have e' := hlog d hd
    rw [e, hlog d' hd'] at e'
    have := Fintype.linearIndependent_iff.1 hf (fun i => (d i : ℚ) - d' i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      linarith)
    ext i
    exact_mod_cast sub_eq_zero.1 (this i)
  obtain ⟨d, hd, hmax⟩ := p.support.exists_max_image (fun d => v (T d)) (MvPolynomial.support_nonempty.2 hne')
  have hsum : v (∑ d ∈ p.support, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    exact lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 (hinj _ hd'.1 _ hd e)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  rw [show ∑ d ∈ p.support, T d = 0 from hp, map_zero, hT d hd] at hsum
  exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hne i)) hsum.symm

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

noncomputable def valuation (w : SeminormPoint k K) : Valuation w.R NNReal where
  toFun x := (⟨w.v x, w.nonneg _⟩ : NNReal)
  map_zero' := Subtype.ext (show w.v ((0 : w.R) : K) = (0 : ℝ) from toFun_zero w)
  map_one' := Subtype.ext (show w.v ((1 : w.R) : K) = (1 : ℝ) from w.one)
  map_mul' x y := Subtype.ext (show w.v ((x * y : w.R) : K) = w.v x * w.v y from w.mul x x.2 y y.2)
  map_add_le_max' x y := by
    have hs := w.add x x.2 y y.2
    rcases le_total (w.v x) (w.v y) with h | h
    · exact le_max_of_le_right (NNReal.coe_le_coe.1
        (show w.v ((x + y : w.R) : K) ≤ w.v y from hs.trans (max_le h le_rfl)))
    · exact le_max_of_le_left (NNReal.coe_le_coe.1
        (show w.v ((x + y : w.R) : K) ≤ w.v x from hs.trans (max_le le_rfl h)))

theorem coe_valuation_apply (w : SeminormPoint k K) (x : w.R) : ((valuation w x : NNReal) : ℝ) = w.v x := rfl

theorem toFun_algebraMap (w : SeminormPoint k K) (a : k) (ha : a ≠ 0) : w.v (algebraMap k K a) = 1 := by
  have h1 := w.mul (algebraMap k K a) (w.R.algebraMap_mem a) (algebraMap k K a⁻¹) (w.R.algebraMap_mem _)
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, w.one] at h1
  have := w.triv a
  have := w.triv a⁻¹
  have := w.nonneg (algebraMap k K a)
  have := w.nonneg (algebraMap k K a⁻¹)
  nlinarith

theorem valuation_algebraMap (w : SeminormPoint k K) (a : k) (ha : a ≠ 0) : valuation w (algebraMap k w.R a) = 1 := by
  ext; exact toFun_algebraMap w a ha

noncomputable def toUnit (w : SeminormPoint k K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) : w.Rˣ := by
  have h : IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  exact ⟨⟨f, hf⟩, ⟨f⁻¹, h.2.2⟩, by ext; simp [mul_inv_cancel₀ h.2.1], by ext; simp [inv_mul_cancel₀ h.2.1]⟩

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RankLEForAll

end LogValuationIndependence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace RankLEForAll

theorem exists_mem_support_idealNorm_eq_of_isStable (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    ∃ f ∈ w.R, A.idealNorm J w = w.v f ∧ 0 < w.v f := by
  obtain ⟨hwX, h1, R, hR, c⟩ := hw
  have hv := A.F.var
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := L.idls.at_pt (PrincipalLocus.isOpenIn_self L hv) hJ.1.1 hR
  have hTR : T ⊆ R := fun t ht => hsub (by rw [hT]; exact Submodule.subset_span ht)
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
  have hpos := L.model.pos (L.model.self A.F).1 (PrincipalLocus.isOpenIn_self L hv) hJ.1.1 hJ.1.2.2 ⟨hwX, h1, R, hR, c⟩
  exact ⟨g, c.1 (hTR hgT), hg, hg ▸ hpos⟩

theorem toFun_inv_of_pos {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) :
    w.v f⁻¹ = (w.v f)⁻¹ := by
  have hu : IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  have e := w.mul f hf f⁻¹ hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, w.one] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem trdeg_eq_effectiveDim_add_rank (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) : Algebra.trdeg k A.K = ((A.effectiveDim + A.rank : ℕ) : Cardinal) := by
  have h11 := (L.residueGradingTrdeg A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.topEquiv : (⊤ : Subalgebra k A.K) ≃ₐ[k] A.K).toAlgHom
    (PrincipalLocus.top_mem_space L A.F) (Subalgebra.topEquiv : (⊤ : Subalgebra k A.K) ≃ₐ[k] A.K).surjective
    (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)).2
  have hfin : A.F.G.effectiveDimension < Cardinal.aleph0 := by
    obtain ⟨⟨s, -, ⟨B, hB⟩, hs, -⟩, -⟩ := A.F.var
    have := Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra (hs B hB).1 (hs B hB).2.1
    obtain ⟨d, h2⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := A.K)
    rw [h11] at h2
    have h3 : A.F.G.effectiveDimension + (A.F.G.rank : Cardinal) < Cardinal.aleph0 := h2 ▸ Cardinal.natCast_lt_aleph0
    exact lt_of_le_of_lt le_self_add h3
  rw [h11, LocalizedFrame.effectiveDim, LocalizedFrame.rank, Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 hfin]

end RankLEForAll

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RankLEForAll in
theorem rankLEForAll_of_orderCalculus (L : CommutativeAlgebraHypotheses k) (_C : OrderCalculus k) : RankLEForAll k := by
  intro A w hw r a b hab hli
  choose f hfR hf hfpos using fun l => exists_mem_support_idealNorm_eq_of_isStable L A (hab l).1 hw.1
  choose g hgR hg hgpos using fun l => exists_mem_support_idealNorm_eq_of_isStable L A (hab l).2 hw.1
  let u : Fin r → w.Rˣ := fun l => toUnit w (hfR l) (hfpos l) * (toUnit w (hgR l) (hgpos l))⁻¹
  have hu : ∀ l, ((u l : w.R) : A.K) = f l * (g l)⁻¹ := fun l => rfl
  have hlog : ∀ l, Real.log ((valuation w (u l : w.R) : NNReal) : ℝ) = A.logIdealNorm (a l) w - A.logIdealNorm (b l) w := fun l => by
    have hgi : (g l)⁻¹ ∈ w.R := ((toUnit w (hgR l) (hgpos l))⁻¹ : w.Rˣ).1.2
    rw [coe_valuation_apply, hu, w.mul _ (hfR l) _ hgi, toFun_inv_of_pos w (hgR l) (hgpos l),
      Real.log_mul (hfpos l).ne' (inv_pos.2 (hgpos l)).ne', Real.log_inv, LocalizedFrame.logIdealNorm, LocalizedFrame.logIdealNorm, hf l, hg l]
    ring
  have hli' : LinearIndependent ℚ (fun l => Real.log ((valuation w (u l : w.R) : NNReal) : ℝ)) := by
    simpa only [hlog] using hli
  have hind := algebraicIndependent_of_linearIndependent_log_valuation (valuation w) r u (valuation_algebraMap w) hli'
  have hK : AlgebraicIndependent k (fun l => ((u l : w.R) : A.K)) := hind.map' (f := w.R.val) Subtype.val_injective
  have hle := hK.lift_cardinalMk_le_trdeg
  rw [trdeg_eq_effectiveDim_add_rank L A, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast] at hle
  exact_mod_cast hle

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
