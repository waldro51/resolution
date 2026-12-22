module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogJacobian
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCubePoints

@[expose] public section

section LogSmoothWordExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem mem_monomials_of_pow_mem_spanIn {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {z : Subalgebra k K} {g m : K}
    (hC : π z = spanIn z {g}) (hg : g ∈ z) (hm : m ∈ z) (hm0 : m ≠ 0) (n : ℕ) (hn : g ^ n ∈ spanIn z {m}) :
    m ∈ monomials π z := by
  refine ⟨hm, hm0, ?_⟩
  rw [hC]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  refine ⟨z.mul_mem hr hg, n, ?_⟩
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton_iff.1 hn
  rw [mul_pow, hs']
  exact mem_spanIn_singleton_iff.2 ⟨r ^ n * s, z.mul_mem (z.pow_mem hr n) hs, by ring⟩

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isLogSmooth_wordExpansion_torus_ball [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k) (hK : PreservationProperties k)
    (hA : PowerSeriesMapProperties k) (hT : TorusPresentationProperties k) (hCh : ChainProperties k) (hTC : TorusActsOnCube k) (hBallTranslationProperties : BallTranslationProperties k) (hSm : LogSubmersiveOfLogJacobianUnit k)
    (hS : IsBallLocalization A B i T N s V C c J') (hgood : ∀ z ∈ C.X, IsUnitIn z T → IsLogRegular B.boundaryIdeal z) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i))
    {σ : Type} [Fintype σ] {x : σ → A.K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k A.K σ} (hL : IsLogCoordinateSystem A.boundaryIdeal y x ε τ₀)
    (q : LocalPresentation k B.K) (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e) (hqz : Preserves q.τ z) (hTu : IsUnitIn z q.T) :
    IsLogSubmersive (pullback C.X C.π) z (wordExpansion [c.tor, q]) := by
  classical
  obtain ⟨g0, hg0M, hAy, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have hTUnit : IsUnitIn z T := hq.1 ▸ hTu
  have hyz : y.map i ≤ z := hzy.1
  have hCB : pullback C.X C.π z = B.boundaryIdeal z := by rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz]
  have hgz : IsLogRegular (pullback C.X C.π) z := by
    show Nonempty (LogCoordinates z (pullback C.X C.π z)); rw [hCB]; exact hgood z hz hTUnit
  have hig0z : i g0 ∈ z := hyz (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)
  have hπz : pullback C.X C.π z ⊆ z := by
    rw [hC]; intro f hf; obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf; exact z.mul_mem hr hig0z
  have hne : ∃ f ∈ pullback C.X C.π z, f ≠ 0 :=
    ⟨i g0, by rw [hC]; exact subset_spanIn rfl, (map_ne_zero i).2 hg0M.2.1⟩
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [c.tor, q]
  have hkt : Preserves c.tor.τ z := (hCh.mapsCoeffsInto_of_isMember c C.var C.inv hz (Or.inl rfl)).1
  have hkl : ∀ p ∈ [c.tor, q], Preserves p.τ z := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hkt
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hqz
      · exact absurd hp (List.not_mem_nil)
  have hkw : Preserves (wordExpansion [c.tor, q]).τ z := hA.word_keeps [c.tor, q] z.zero_mem hkl
  have hkτ : Preserves τ z := fun f hf => by rw [hτ]; exact hkw f hf
  have hGt := keepsAndScalesMonomials_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy
  have hst : IsUnitMultiple z c.tor.τ (i g0) := isUnitMultiple_mono hyz (hGt.2.1 g0 hg0M)
  have hsq : IsUnitMultiple z q.τ (i g0) := isUnitMultiple_map_of_isBallTranslation hBallTranslationProperties i A.boundaryIdeal T y z hyz hTz hL q e hq (hL.scales g0 hg0M)
  have hsl : ∀ p ∈ [c.tor, q], IsUnitMultiple z p.τ (i g0) := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hst
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hsq
      · exact absurd hp (List.not_mem_nil)
  obtain ⟨u, hu, -, hwu⟩ := hA.word_scales [c.tor, q] hkl hsl
  have hcoef : HasCoeffsIn (spanIn z {i g0}) (τ (i g0)) := by
    intro d; rw [hτ, hwu, coeff_C_mul]; exact mem_spanIn_singleton_iff.2 ⟨coeff d u, hu d, mul_comm _ _⟩
  have hrad : ∀ f ∈ pullback C.X C.π z, HasCoeffsIn (radicalIn z (pullback C.X C.π z)) (τ f) := by
    rw [hC]; intro f hf
    have := hK.kspan τ hkτ (by rintro f rfl; exact hcoef) f hf
    have hsr : spanIn z {i g0} ⊆ radicalIn z (spanIn z {i g0}) := by
      intro w hw
      refine ⟨?_, 1, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hw; exact z.mul_mem hr hig0z
      · rw [pow_one]; exact subset_spanIn hw
    exact hasCoeffsIn_mono hsr this
  have htr : HasPDegree (ringExpChar B.K) B.K (Fintype.card (σ ⊕ Unit)) := by
    obtain ⟨affineChart, hA0, hyA0, -⟩ := hS.op.2 y hy
    haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.essFiniteType_of_isPoint hB (⟨affineChart, hA0, hyA0⟩ : IsPoint y)
    haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.essFiniteType_of_isPoint hB (isPoint_of_mem_of_isNormalSeparatedVariety hV C.var hz)
    have e1 : Algebra.trdeg k B.K = ((1 : ℕ) : Cardinal) + Algebra.trdeg k A.K := by
      rw [trdeg_eq_trdeg_add_one_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen, add_comm, Nat.cast_one]
    have h1 := ((pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add (K := B.K) (K' := A.K) (m := 1) e1).2 hL.card
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
    exact h1
  have hmono : ∀ m ∈ monomials A.boundaryIdeal y, i m ∈ monomials (pullback C.X C.π) z := by
    intro m hm
    have hg0π : g0 ∈ A.boundaryIdeal y := by rw [hAy]; exact subset_spanIn rfl
    obtain ⟨-, n', hn'⟩ := hm.2.2 hg0π
    obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton_iff.1 hn'
    refine mem_monomials_of_pow_mem_spanIn hC hig0z (hyz (Subalgebra.mem_map.2 ⟨m, hm.1, rfl⟩)) ((map_ne_zero i).2 hm.2.1) n' ?_
    rw [← map_pow, hr', map_mul]
    exact mem_spanIn_singleton_iff.2 ⟨i r, hyz (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
  have hεc : ∀ r : σ ⊕ Unit, if Sum.elim ε (fun _ => true) r then
      ∃ m ∈ monomials (pullback C.X C.π) z, ∃ m' ∈ monomials (pullback C.X C.π) z, Sum.elim (fun j => i (x j)) (fun _ => T) r = m / m'
      else Sum.elim (fun j => i (x j)) (fun _ => T) r ∈ z := by
    rintro (j | _)
    · have hm := hL.mem j
      show if ε j = true then ∃ m ∈ monomials (pullback C.X C.π) z, ∃ m' ∈ monomials (pullback C.X C.π) z, i (x j) = m / m'
        else i (x j) ∈ z
      by_cases hε : ε j = true
      · rw [if_pos hε] at hm ⊢
        obtain ⟨m, hm1, m', hm2, hx⟩ := hm
        exact ⟨i m, hmono m hm1, i m', hmono m' hm2, by rw [hx, map_div₀]⟩
      · rw [if_neg hε] at hm ⊢
        exact hyz (Subalgebra.mem_map.2 ⟨_, hm, rfl⟩)
    · show ∃ m ∈ monomials (pullback C.X C.π) z, ∃ m' ∈ monomials (pullback C.X C.π) z, T = m / m'
      exact ⟨T, mem_monomials_of_pow_mem_spanIn hC hig0z hTz hT0 n hn, 1, mem_monomials_of_pow_mem_spanIn hC hig0z z.one_mem one_ne_zero 1
        (by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨i g0, hig0z, (mul_one _).symm⟩), (div_one T).symm⟩
  have hx0 : ∀ j, ε j = true → i (x j) ≠ 0 := by
    intro j hε
    have hm := hL.mem j
    rw [if_pos hε] at hm
    obtain ⟨m, hm1, m', hm2, hx⟩ := hm
    rw [hx, map_div₀]
    exact div_ne_zero ((map_ne_zero i).2 hm1.2.1) ((map_ne_zero i).2 hm2.2.1)
  have hqfix : q.τ T = MvPowerSeries.C T := by have := q.apply_radius; rw [hq.1] at this; exact this
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨-, -, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have h3' : ∃ s1 : Fin c.tor.N, c.tor.τ T = MvPowerSeries.C T * (1 + MvPowerSeries.X s1) := by
    rw [htor]; exact ⟨s0 (), h3 ()⟩
  obtain ⟨s1, htT⟩ := h3'
  have hdet := isUnitIn_det_logJacobian_wordExpansion c.tor q e (fun j => i (x j)) ε T z s1 hTUnit hx0 hq.2 hqfix htT τ hτ
  exact hSm (pullback C.X C.π) z (wordExpansion [c.tor, q]) τ (Sum.elim (fun j => i (x j)) (fun _ => T))
    (Sum.elim ε (fun _ => true)) (Sum.elim (fun j => wordBallVar c.tor q (e.symm j)) (fun _ => wordTorusVar c.tor q s1))
    (isPoint_of_mem_of_isNormalSeparatedVariety hV C.var hz) hgz hπz hne (fun f => hτ f) hτm hkτ hrad htr hεc hdet
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end LogSmoothWordExpansion

section BallTranslationRationality

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem comap_dominates_of_dominates_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {y : Subalgebra k K} {z : Subalgebra k K'} (h : Dominates z (y.map i)) : Dominates (z.comap i) y := by
  refine ⟨fun f hf => h.1 ⟨f, hf, rfl⟩, fun f hf => ⟨h.1 ⟨f, hf.1, rfl⟩, fun hu => ?_⟩⟩
  refine (h.2 ⟨⟨f, hf.1, rfl⟩, fun hu' => hf.2 ⟨hf.1, hu.2.1, ?_⟩⟩).2
    ⟨hu.1, (map_ne_zero i).2 hu.2.1, by rw [← map_inv₀]; exact hu.2.2⟩
  obtain ⟨g, hg, e⟩ := hu'.2.2
  have : g = f⁻¹ := i.injective (e.trans (map_inv₀ i f).symm)
  exact this ▸ hg

theorem isRationalAt_of_isBallTranslation (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k) (hBallTranslationProperties : BallTranslationProperties k)
    (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hCubePointGoodOfGood : CubePointGoodOfGood k) (hQM : MonomialOverCubePoints k) (hML : MonomialOverNormalizedChart k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    {s : IdealSheaf k A.K} {V : BirationalSpace k A.K} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K} (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V)
    (hzy : Dominates z (y.map i)) {σ : Type} [Fintype σ] {x : σ → A.K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k A.K σ}
    (hL : IsLogCoordinateSystem A.boundaryIdeal y x ε τ₀) (q : LocalPresentation k B.K) (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e) {y' : Subalgebra k B.K}
    (hy' : y' ∈ normalizedBlowup B.space (pullbackIdeal i A.space s)) (hlb : IsLogBlowupPoint B.boundaryIdeal y' z) : IsRationalAt (pullback C.X C.π) z q.τ := by
  have hc := hS.cube
  have hv : IsCubeVariables i (fun _ : Unit => T) (fun _ => N) := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨y0, hy0, hd0, -, ⟨g, hg, hg0, hπg, hspec⟩, hpull⟩ :=
    hCubeBlowupLiesOver i Unit (fun _ => T) (fun _ => N) A.F hv A.pp s hS.st.1 y' (hc.X_eq ▸ hy')
  have hzl := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV C.var hz
  obtain rfl : y = y0 := hV.dom_eq (isNormalSeparatedVariety_normalizedBlowup hN hS) (hS.op.1 hy) hy0 (CubePointGoodOfGood.isLocalSubalgebra_comap hB i hzl) (comap_dominates_of_dominates_map i hzy)
    (comap_dominates_of_dominates_map i ⟨hd0.1.trans hlb.1.1, hd0.2.trans hlb.1.2⟩)
  have hst := (hCF A B i Unit _ _ hc).2.2.2.1 s hS.st
  have hvar' := (hN.var B.F.var hst.1.1).1
  have pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {R}, IsNormalSeparatedVariety W → R ∈ W → IsPoint R :=
    fun hW hR => by obtain ⟨D, hD, hRD, -⟩ := hV.pt hW hR; exact ⟨D, hD, hRD⟩
  have hPy := pt (isNormalSeparatedVariety_normalizedBlowup hN hS) hy0
  have hPy' := pt hvar' hy'
  have hPz := pt C.var hz
  have hig : i g ∈ y' := hd0.1 ⟨g, hg, rfl⟩
  have hπ' : B.boundaryIdeal y' = spanIn y' {i g} := by
    have e1 : B.boundaryIdeal y' = pullback (monomialCube i A.F.X A.F.π (fun _ : Unit => T) fun _ => N) (pullbackIdeal i A.F.X A.F.π) y' := by
      show spanIn y' _ = spanIn y' _
      congr 1
      ext x
      constructor
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, hc.π_eq R hR ▸ hx⟩
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, (hc.π_eq R (hc.X_eq ▸ hR)).symm ▸ hx⟩
    rw [e1, hpull A.F.π, hπg]
    apply Set.Subset.antisymm
    · refine Submodule.span_le.2 ?_
      rintro x ⟨x0, hx0, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx0
      exact Submodule.mem_span_singleton.2 ⟨⟨i t, hd0.1 ⟨t, t.2, rfl⟩⟩, (map_mul i (t : A.K) g).symm⟩
    · refine Submodule.span_le.2 ?_
      rintro x rfl
      exact Submodule.subset_span ⟨g, Submodule.subset_span rfl, rfl⟩
  have hgood := hS.good y hy
  have hT' : T ∈ y' := (hB.spec_iff.1 hspec).2.1 (CubePointGoodOfGood.le_normalization _
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))))
  have h1 : IsRationalAt B.boundaryIdeal y' q.τ := RationalScaling.isRationalAt_of_monomialOverCube i (fun f hf => hd0.1 ⟨f, hf, rfl⟩) q.τ q.id0 e hT'
    (hBallTranslationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq)
    (fun _ => RationalScaling.ScalesRational.of_eq_C (hc.indep.ne_zero ()) (by rw [← hq.1]; exact q.apply_radius)) hL.rat
    (hQM i Unit _ _ y A.boundaryIdeal g B.boundaryIdeal hv hPy hg hg0 hπg hgood y' hspec hPy' hd0 hπ')
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdR0⟩ := id hy'
  have hdz : Dominates z R0 := ⟨hdR0.1.trans hlb.1.1, hdR0.2.trans hlb.1.2⟩
  have e' : B.boundaryIdeal y' = spanIn y' (B.F.π R0) := hI.pull_at B.F.var hR0 (hB.pt hPy').1 hdR0
  have ez : B.boundaryIdeal z = spanIn z (B.F.π R0) := hI.pull_at B.F.var hR0 hzl hdz
  obtain ⟨-, E, hE, hEm, hsp⟩ := id hlb
  have hM := hML B.K B.boundaryIdeal y' z hPy' hPz (by rw [hπ']; exact CubePointGoodOfGood.spanIn_subset y' (Set.singleton_subset_iff.2 hig))
    (fun f hf => by
      rw [e'] at hf; rw [ez]
      induction hf using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul a x _ hx => exact Submodule.smul_mem (Submodule.span z _) (⟨a, hlb.1.1 a.2⟩ : z) hx)
    (by rw [ez, e']; exact Submodule.span_mono Submodule.subset_span)
    (hCubePointGoodOfGood i Unit _ _ y A.boundaryIdeal g B.boundaryIdeal hv hPy hg hg0 hπg hgood y' hspec hd0 hπ') E hE hEm hsp
  refine RationalScaling.isRationalAt_of_isMonomialLocalizationOver q.τ q.id0 hlb.1.1 h1 hM fun m hm => ?_
  unfold monomials at hm ⊢
  rwa [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz] at hm
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end BallTranslationRationality

section BallExistence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_ball (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hK : PreservationProperties k)
    (hA : PowerSeriesMapProperties k) (hT : TorusPresentationProperties k) (hCh : ChainProperties k) (hCB : CommutesWithBall k) (hSm : LogSubmersiveOfLogJacobianUnit k) (hBallTranslationProperties : BallTranslationProperties k)
    (hTC : TorusActsOnCube k) (hBK : BallsPreservePoints k) (hBFam : ExistsBallFamily k) (hCF : BallAppending.CubeProperties k)
    (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hCubePointGoodOfGood : CubePointGoodOfGood k) (hQM : MonomialOverCubePoints k) (hML : MonomialOverNormalizedChart k) : BallAppending.ExistsBallAppend k := by
  intro A B i T N s V C c J' hS hcond hgood'
  have hgood : ∀ z ∈ C.X, IsUnitIn z T → IsLogRegular B.boundaryIdeal z := fun z hz hu => (hgood' z hz hu).1
  have hkeepAll := hBK A B i T N s V C c J' hS hcond
  obtain ⟨m, hmT, hm⟩ := hBFam A B i T N s V C c J' hS hkeepAll
  have hvars : IsAlgIndepGenerators i ![T] := isAlgIndepGenerators_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen
  have hkq : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, Preserves q.τ z := fun z hz q hq =>
    preserves_of_isBallPresentationAt hA (hm z hz q hq).1 (fun y hy hd p hp => hkeepAll z hz y hy hd p hp)
  have hπst : m.StabilizesIdeal C.X (pullback C.X C.π) := by
    intro z hz p hp f hf
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz p hp).2 y hy hzy
    obtain ⟨g0, hg0M, -, hC, hTz, -, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    obtain ⟨u, hu, -, hpu⟩ := isUnitMultiple_map_of_isBallTranslation hBallTranslationProperties i A.boundaryIdeal T y z hzy.1 hTz hL p e hball (hL.scales g0 hg0M)
    rw [hC] at hf ⊢
    have := hK.kspan p.τ (hkq z hz p hp) (S := {i g0}) (T := {i g0})
      (by rintro f rfl; intro d; rw [hpu, coeff_C_mul]; exact mem_spanIn_singleton_iff.2 ⟨_, hu d, mul_comm _ _⟩) f hf
    have h := hIc.span (R := z) (I := {i g0})
    refine hasCoeffsIn_mono ?_ this
    rw [h.2.1]; exact h.2.2.1
  have hrad : ∀ l, (m.p l).T = 0 ∨ ∀ R ∈ spec (m.A l), (m.p l).T ∈ monomials (pullback C.X C.π) R := by
    intro l
    refine Or.inr fun z hzA => ?_
    have hz : z ∈ C.X := (m.chart l).2.1 hzA
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, hg0M, -, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    rw [hmT l]
    exact mem_monomials_of_pow_mem_spanIn hC (hzy.1 (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)) hTz hT0 n hn
  have hcommT : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, PresentationsCommute z c.tor q := by
    intro z hz q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact seriesCommute_of_isBallTranslation hA hCB hBallTranslationProperties i A.boundaryIdeal T y z hzy.1 hTz hT0 hvars hL q e hball c.tor.τ c.tor.id0
      (keepsAndScalesMonomials_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy)
  have hcomm : ∀ m' ∈ c.M, ∀ z ∈ C.X, ∀ p ∈ m'.presentationsAt z, ∀ q ∈ m.presentationsAt z, PresentationsCommute z p q := by
    intro m' hm' z hz p hp q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact seriesCommute_of_isBallTranslation hA hCB hBallTranslationProperties i A.boundaryIdeal T y z hzy.1 hTz hT0 hvars hL q e hball p.τ p.id0
      (keepsAndScalesMonomials_of_mem_presentationsAt hB hV hI hN hCF hK hIc hCh hS hz hy hzy hm' hp)
  have hunit : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, IsUnitIn z q.T → IsLogSubmersive (pullback C.X C.π) z (wordExpansion [c.tor, q]) := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    exact isLogSmooth_wordExpansion_torus_ball hB hV hI hN hCF hK hA hT hCh hTC hBallTranslationProperties hSm hS hgood hz hy hzy hL q e hball (hkq z hz q hq) hu
  have hrat : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, IsUnitIn z q.T → IsRationalAt (pullback C.X C.π) z q.τ := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨-, u, -, y', -, hy', hlb⟩ := hgood' z hz (hball.1 ▸ hu)
    exact isRationalAt_of_isBallTranslation hB hV hI hN hCF hBallTranslationProperties hCubeBlowupLiesOver hCubePointGoodOfGood hQM hML hS hz hy hzy hL q e hball hy'.1 hlb
  have hle : c.blk ≤ (c.M ++ [m]).length := by have := c.blk_le; simp; omega
  refine ⟨{ tor := c.tor
            isTor := c.isTor
            M := c.M ++ [m]
            πst := ?_
            rad := ?_
            commT := ?_
            blk := c.blk
            blk_le := hle
            comm := ?_
            commB := ?_
            abs := ?_
            unit := ?_
            rat := ?_ },
    m, rfl, fun z hz p hp => (hm z hz p hp).1⟩
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.πst m' h
    · rw [List.mem_singleton] at h; subst h; exact hπst
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.rad m' h
    · rw [List.mem_singleton] at h; subst h; exact hrad
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.commT m' h
    · rw [List.mem_singleton] at h; subst h; exact hcommT
  · rw [List.drop_append_of_le_length c.blk_le, List.pairwise_append]
    refine ⟨c.comm, List.pairwise_singleton _ _, ?_⟩
    intro m' hm' m'' hm''
    rw [List.mem_singleton] at hm''
    subst hm''
    exact hcomm m' (List.mem_of_mem_drop hm')
  · intro m1 hm1 m2 hm2
    rw [List.take_append_of_le_length c.blk_le] at hm1
    rw [List.drop_append_of_le_length c.blk_le] at hm2
    rcases List.mem_append.1 hm2 with h | h
    · exact c.commB m1 hm1 m2 h
    · rw [List.mem_singleton] at h
      subst h
      exact hcomm m1 (List.mem_of_mem_take hm1)
  · intro hb R hR l' hl'
    rw [List.take_append_of_le_length c.blk_le] at hl'
    exact c.abs hb R hR l' hl'
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.unit m' h
    · rw [List.mem_singleton] at h; subst h; exact hunit
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.rat m' h
    · rw [List.mem_singleton] at h; subst h; exact hrat
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end BallExistence
