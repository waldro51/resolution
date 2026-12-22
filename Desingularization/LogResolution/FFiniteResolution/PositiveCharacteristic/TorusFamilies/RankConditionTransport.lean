module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadiusUnit
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeRenameCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeMonomialPullback

@[expose] public section

section LocalizationPresentationWord

section NormalizedBlowupDomination

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    BirationalSubalgebras.IsLocalSubalgebra R' ∧ ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hsp, hd⟩ := h
  exact ⟨(hB.spec_iff.1 hsp).1, R, hR, hd⟩

theorem pullback_subset_of_dominates (W : BirationalSpace k K) (J : IdealSheaf k K) {R z : Subalgebra k K} (h : Dominates z R) :
    pullback W J R ⊆ pullback W J z := by
  intro x hx
  have h1 : x ∈ spanIn z {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} := by
    show x ∈ Submodule.span z _
    have hx' : x ∈ Submodule.span R {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span h
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx1 hy1 => exact Submodule.add_mem _ hx1 hy1
    | smul a x _ hx1 =>
      have : a • x = (⟨(a : K), h.1 a.2⟩ : z) • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx1
  have h2 : {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} ⊆
      {f | ∃ R₀ ∈ W, Dominates z R₀ ∧ f ∈ J R₀} := by
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact ⟨R₀, hR₀, CubePullbackMonomials.dominates_trans h hd, hf⟩
  exact Submodule.span_mono h2 h1

theorem mem_monomials_of_subset {π π' : IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ π' z) {m : K} (hm : m ∈ monomials π' z) :
    m ∈ monomials π z :=
  ⟨hm.1, hm.2.1, h.trans hm.2.2⟩

theorem pullback_boundaryIdeal_subset (hV : BirationalSubalgebras.VarietyProperties k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) (z : Subalgebra k K) : pullback F.X F.π z ⊆ z := by
  apply CubePullbackMonomials.spanIn_subset_of_le z z le_rfl
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 (CubePullbackMonomials.boundaryIdeal_subset_of_mem_space hV F hR hf)

theorem one_mem_monomials_pullback (hV : BirationalSubalgebras.VarietyProperties k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) (z : Subalgebra k K) :
    (1 : K) ∈ monomials (pullback F.X F.π) z := by
  refine ⟨z.one_mem, one_ne_zero, fun f hf => ⟨pullback_boundaryIdeal_subset hV F z hf, 1, ?_⟩⟩
  rw [pow_one]
  exact Submodule.mem_span_singleton.2 ⟨⟨f, pullback_boundaryIdeal_subset hV F z hf⟩, mul_one f⟩

theorem mem_presentationsAt_of_dominates {V : BirationalSpace k K} (M : PresentationFamily V) {R R' : Subalgebra k K} (h : Dominates R' R)
    {p : LocalPresentation k K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, CubePullbackMonomials.dominates_trans h hd⟩
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_map_of_dominates (i : K →ₐ[k] K') {R y : Subalgebra k K} {z : Subalgebra k K'} (hz : Dominates z (y.map i))
    (hy : Dominates y R) : Dominates z (R.map i) := by
  refine ⟨(Subalgebra.map_mono hy.1).trans hz.1, ?_⟩
  rintro x ⟨⟨r, hr, rfl⟩, hnu⟩
  apply hz.2
  have hrR : ¬ IsUnitIn R r := fun hu => hnu (CubePullbackMonomials.isUnitIn_map i R (R.map i) le_rfl r hu)
  have hry : r ∈ nonUnitsIn y := hy.2 ⟨hr, hrR⟩
  refine ⟨⟨r, hry.1, rfl⟩, ?_⟩
  rintro ⟨-, h2, h3⟩
  apply hry.2
  refine ⟨hry.1, fun h0 => h2 (by simp [h0]), ?_⟩
  obtain ⟨s, hs, hsr⟩ := h3
  have : s = r⁻¹ := by
    apply i.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
    exact hsr
  rw [← this]
  exact hs
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination

end NormalizedBlowupDomination

section LocalizationPresentationWord

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem mem_monomials_of_isLocalization {B : LocalizedFrame k} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K} (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization B.F C B.c c J')
    {z : Subalgebra k B.K} {m : B.K} (hm : m ∈ monomials (pullback B.F.X B.F.π) z) : m ∈ monomials (pullback C.X C.π) z := by
  apply mem_monomials_of_subset _ hm
  intro x hx
  unfold pullback spanIn at hx ⊢
  refine (Submodule.span_le.2 ?_) hx
  rintro f ⟨R, hR, hd, hf⟩
  rw [hloc.π_eq R hR] at hf
  exact pullback_subset_of_dominates _ _ hd hf

theorem map_mem_monomials_of_isCubeOneVariable (hV : BirationalSubalgebras.VarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i T N)
    {y R : Subalgebra k A.K} (hR : R ∈ A.F.X) (hyR : Dominates y R) {z : Subalgebra k B.K}
    (hz : Dominates z (y.map i)) (hlocz : BirationalSubalgebras.IsLocalSubalgebra z) {n : A.K} (hn : n ∈ monomials (pullback A.F.X A.F.π) y) :
    i n ∈ monomials (pullback B.F.X B.F.π) z := by
  apply CubePullbackMonomials.mem_monomials_pull_of_forall_mem_radical i A.F.X A.F.π B.F.X B.F.π hc.π_eq z (hz.1 ⟨n, hn.1, rfl⟩) ((map_ne_zero i).2 hn.2.1)
  intro R'' hR'' hd'' f hf
  have hzR := dominates_map_of_dominates i hz hyR
  obtain rfl := CubePullbackMonomials.eq_of_dominates_map hV i hlocz hR hR'' hzR hd''
  have hfy : f ∈ pullback A.F.X A.F.π y := Submodule.subset_span ⟨R'', hR'', hyR, hf⟩
  exact CubePullbackMonomials.map_mem_radicalIn_singleton_of_map_le i y z hz.1 (hn.2.2 hfy)

theorem isPresentationWordAt_of_isLocalization (hT : TorusPresentationProperties k) {B : LocalizedFrame k} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}
    (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization B.F C B.c c J') {z : Subalgebra k B.K} (hz : z ∈ C.X) {l : List (LocalPresentation k B.K)}
    (hl : B.c.IsPresentationWordAt z l) : c.IsPresentationWordAt z l := by
  obtain ⟨l', rfl, h2⟩ := hl
  have htor : c.tor = B.c.tor := by
    have h1 := c.isTor
    rw [hloc.G_eq] at h1
    exact hT.congr h1 B.c.isTor
  refine ⟨l', by rw [htor], ?_⟩
  have key : ∀ (M : List (PresentationFamily B.F.X)) (M' : List (PresentationFamily C.X)) (L : List (LocalPresentation k B.K)),
      List.Forall₂ (fun (m : PresentationFamily B.F.X) (m' : PresentationFamily C.X) => ∀ R ∈ C.X, m'.presentationsAt R = m.presentationsAt R) M M' →
      List.Forall₂ (fun (m : PresentationFamily B.F.X) p => p ∈ m.presentationsAt z) M L →
      List.Forall₂ (fun (m : PresentationFamily C.X) p => p ∈ m.presentationsAt z) M' L := by
    intro M
    induction M with
    | nil => intro M' L h1 h2; cases h1; cases h2; exact List.Forall₂.nil
    | cons a M ih =>
      intro M' L h1 h2
      cases h1 with
      | cons ha h1' =>
        cases h2 with
        | cons hb h2' =>
          exact List.Forall₂.cons (by rw [ha z hz]; exact hb) (ih _ _ h1' h2')
  exact key _ _ _ hloc.lifts h2

theorem isPresentationWordAt_of_dominates (hCh : ChainProperties k) {A : LocalizedFrame k} {y R : Subalgebra k A.K} (hR : R ∈ A.F.X) (hy : BirationalSubalgebras.IsLocalSubalgebra y)
    (hyR : Dominates y R) {l : List (LocalPresentation k A.K)} (hl : A.c.IsPresentationWordAt y l) : A.c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨l', rfl, h2.imp ?_⟩
  intro m p hp
  rw [hCh.at_dom m A.F.var hR hy hyR] at hp
  exact hp
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination

end LocalizationPresentationWord

end LocalizationPresentationWord

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rankConditionTransport_of_ratiosAlgIndependent (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hCh : ChainProperties k) (hT : TorusPresentationProperties k) (hWC : CubeWordsExist k)
    (hRM : RatiosAlgIndependentMap k) (hRA : RatiosAlgIndependentAppendVariables k) : BallRankConditions.RankConditionTransport k := by
  intro A B i T N s V C c J' m hset y hy z hz hdz hcod
  obtain ⟨hlocy, R, hR, hyR⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hset.op.1 hy)
  obtain ⟨hlocz, z₀, hz₀, hzz₀⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hset.loc.op.1 hz)
  obtain ⟨R₁, hR₁, hd₁, -, hvz, hpow⟩ := CubePullbackMonomials.exists_mem_space_dominated_of_isCube hB hset.cube hz₀
  have hzR := dominates_map_of_dominates i hdz hyR
  have hRR := CubePullbackMonomials.eq_of_dominates_map hV i hlocz hR hR₁ hzR (CubePullbackMonomials.dominates_trans hzz₀ hd₁)
  subst hRR
  have hTm : T ∈ monomials (pullback C.X C.π) z :=
    mem_monomials_of_isLocalization hset.loc (CubePullbackMonomials.mem_monomials_pullback_of_isCube hV hset.cube hR hzR hlocz () (hzz₀.1 (hvz ()))
      (fun g hg => hzz₀.1 (hpow () g hg)))
  rcases hcod with ⟨mm, hmm, q, hq, hqU⟩ | ⟨l, hl, ρ, n, u, n', u', htr, hw, hrank⟩
  · rw [hCh.at_dom mm A.F.var hR hlocy hyR] at hq
    obtain ⟨m', hm', hlift⟩ := exists_mem_right_of_forall₂ hset.cube.lifts hmm
    obtain ⟨q', hq', hind⟩ := (hlift z₀ hz₀).2 q (mem_presentationsAt_of_dominates _ (CubePullbackMonomials.dominates_comap i _ z₀ hd₁) hq)
    obtain ⟨m'', hm'', he⟩ := exists_mem_right_of_forall₂ hset.loc.lifts hm'
    obtain ⟨-, -, ⟨hT', hT''⟩, -⟩ := hind.1
    refine ⟨hTm, Or.inl ⟨m'', hm'', q', by rw [he z hz]; exact mem_presentationsAt_of_dominates _ hzz₀ hq', ?_⟩⟩
    rw [hT'']
    exact CubePullbackMonomials.isUnitIn_map i y z hdz.1 _ hqU
  have hlR := isPresentationWordAt_of_dominates hCh hR hlocy hyR hl
  obtain ⟨l', hl', e, e', he, he', hdisj, hτ, hτv⟩ :=
    hWC A B i Unit (fun _ => T) (fun _ => N) hset.cube z₀ hz₀ R₁ hR hd₁ l hlR
  have hlz : c.IsPresentationWordAt z l' := by
    apply isPresentationWordAt_of_isLocalization hT hset.loc hz
    obtain ⟨l'', h1, h2⟩ := hl'
    exact ⟨l'', h1, h2.imp (fun _ _ hp => mem_presentationsAt_of_dominates _ hzz₀ hp)⟩
  have hT0 : T ≠ 0 := hset.cube.indep.ne_zero ()
  have hr1 := hRM i y z hdz hlocz _ _ hrank
  have hr2 := hRA z e (e' ∘ (Fintype.equivFin Unit).symm) he
    (he'.comp (Fintype.equivFin Unit).symm.injective) (fun x a => hdisj x _) hlocz _ _ hr1
  refine ⟨hTm, Or.inr ⟨l', hlz, ρ + Fintype.card Unit, Fin.append (fun j => i (n j)) (fun _ => T),
    Fin.append (fun j => i (u j)) (fun _ => 1), Fin.append (fun j => i (n' j)) (fun _ => 1),
    Fin.append (fun j => i (u' j)) (fun _ => 1), ?_, ?_, ?_, ?_⟩⟩
  · calc Algebra.trdeg k B.K ≤ Algebra.trdeg k A.K + Fintype.card Unit :=
          CubePullbackMonomials.trdeg_le_trdeg_add_card i (fun _ : Unit => T) hset.cube.gen
      _ ≤ ((ρ + (m + 1) : ℕ) : Cardinal) + Fintype.card Unit := by gcongr
      _ = ((ρ + Fintype.card Unit + (m + 1) : ℕ) : Cardinal) := by push_cast; ring
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hw j
      refine ⟨mem_monomials_of_isLocalization hset.loc (map_mem_monomials_of_isCubeOneVariable hV hset.cube hR hyR hdz hlocz hn),
        mem_monomials_of_isLocalization hset.loc (map_mem_monomials_of_isCubeOneVariable hV hset.cube hR hyR hdz hlocz hn'), hdz.1 ⟨_, hu, rfl⟩,
        hdz.1 ⟨_, hu', rfl⟩, ?_, ?_⟩
      · rw [hτ]; exact CubePullbackMonomials.hasUnitCoeff_rename_map i he y z hdz.1 _ hU
      · rw [hτ]; exact CubePullbackMonomials.hasUnitCoeff_rename_map i he y z hdz.1 _ hU'
    · simp only [Fin.append_right]
      refine ⟨hTm, one_mem_monomials_pullback hV C z, z.one_mem, z.one_mem, ?_, ?_⟩
      · rw [CubePullbackMonomials.word_apply_one]; exact CubePullbackMonomials.hasUnitCoeff_one z
      · rw [CubePullbackMonomials.word_apply_one]; exact CubePullbackMonomials.hasUnitCoeff_one z
  · convert hr2 using 1
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact CubePullbackMonomials.C_inv_mul_apply_eq_rename_map i e _ _ hτ (n j) (u j)
      · simp only [Fin.append_right, Function.comp_apply]
        exact CubePullbackMonomials.C_inv_mul_eq_one_add_X _ _ _ hT0 (hτv _)
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact CubePullbackMonomials.C_inv_mul_apply_eq_rename_map i e _ _ hτ (n' j) (u' j)
      · simp only [Fin.append_right]
        rw [mul_one, CubePullbackMonomials.word_apply_one, inv_one, map_one, one_mul]
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', -, -⟩ := hw j
      exact ⟨Or.inl ⟨n j, hn, u j, hu, rfl, rfl⟩, Or.inl ⟨n' j, hn', u' j, hu', rfl, rfl⟩⟩
    · simp only [Fin.append_right]
      exact ⟨Or.inr ⟨rfl, rfl⟩,
        Or.inl ⟨1, one_mem_monomials_pullback hV A.F y, 1, y.one_mem, (map_one i).symm, (map_one i).symm⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
