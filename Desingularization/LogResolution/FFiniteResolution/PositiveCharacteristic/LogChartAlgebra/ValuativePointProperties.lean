module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter

@[expose] public section

section IdealNorm

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_eq_sSup {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W)
    (c : w.HasCenterOn R) : idealNorm W J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_mem hW hR' hR c' c
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem idealNorm_eq_of_forall_le {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W)
    (c : w.HasCenterOn R) {g : K} (hg : g ∈ J R) (hb : ∀ f ∈ J R, w.v f ≤ w.v g) : idealNorm W J w = w.v g := by
  rw [idealNorm_eq_sSup hW hR c]
  refine IsGreatest.csSup_eq ⟨⟨g, hg, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hb f hf

theorem exists_finite_spanIn_eq {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = spanIn R S := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have sub : spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, hS, hSA, hne, hJS⟩ := hJ A (hs A hA) sub
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨S, hS, hSA.trans (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A p), hne, hJS _ ⟨p, hp, rfl⟩⟩

theorem exists_mem_forall_toFun_le_of_spanIn {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {S : Set K} (hS : S.Finite) (hne : S.Nonempty)
    (hSR : S ⊆ R) : ∃ g ∈ S, ∀ f ∈ spanIn R S, f ∈ R ∧ w.v f ≤ w.v g := by
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image S w.v hS hne
  exact ⟨g, hg, Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c hSR (w.nonneg g) hmax⟩

theorem exists_mem_isMax_idealNorm_eq_toFun {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J)
    (hR : R ∈ W) (c : w.HasCenterOn R) : ∃ g ∈ J R, ∃ S : Set K, J R = spanIn R S ∧
      (∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g) ∧ idealNorm W J w = w.v g := by
  obtain ⟨S, hS, hSR, ⟨f0, hf0, -⟩, hJS⟩ := exists_finite_spanIn_eq hW hJ hR
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_toFun_le_of_spanIn c hS ⟨f0, hf0⟩ hSR
  have hgJ : g ∈ J R := by rw [hJS]; exact Submodule.subset_span hg
  have hb' : ∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g := fun f hf => hb f (hJS ▸ hf)
  exact ⟨g, hgJ, S, hJS, hb', idealNorm_eq_of_forall_le hW hR c hgJ fun f hf => (hb' f hf).2⟩

theorem exists_mem_gens_idealNorm_eq_toFun_and_le {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} {T : Set K} (hW : IsNormalSeparatedVariety W)
    (hR : R ∈ W) (c : w.HasCenterOn R) (hT : T.Finite) (hne : T.Nonempty) (hTR : T ⊆ R) (hJ : J R = spanIn R T) :
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w := by
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_toFun_le_of_spanIn c hT hne hTR
  have hgJ : g ∈ J R := by rw [hJ]; exact Submodule.subset_span hg
  have e := idealNorm_eq_of_forall_le hW hR c hgJ fun f hf => (hb f (hJ ▸ hf)).2
  exact ⟨⟨g, hg, e⟩, fun f hf => e ▸ (hb f (hJ ▸ hf)).2⟩

theorem idealNorm_of_subset {V W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (h : ∃ R ∈ V, w.HasCenterOn R) : idealNorm V J w = idealNorm W J w := by
  obtain ⟨R, hR, c⟩ := h
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    exact ⟨R', hVW hR', c', f, hf, rfl⟩
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_mem hW hR' (hVW hR) c' c
    exact ⟨R', hR, c', f, hf, rfl⟩

theorem idealNorm_pullback_eq_of_liesOver {W W' : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} (hW : IsNormalSeparatedVariety W) (hW' : IsNormalSeparatedVariety W')
    (hO : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LiesOver W' W) (hJ : IsCoherentIdeal W J) (h : ∃ R ∈ W', w.HasCenterOn R) : idealNorm W' (pullback W J) w = idealNorm W J w := by
  obtain ⟨R', hR', c'⟩ := h
  obtain ⟨R, hR, hd⟩ := hO R' hR'
  have c := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates c' hd
  obtain ⟨g, hg, S, -, hb, e⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hJ hR c
  rw [e]
  have hX : {f | ∃ R₀ ∈ W, Dominates R' R₀ ∧ f ∈ J R₀} ⊆ J R := by
    rintro f ⟨R₀, hR₀, hd₀, hf⟩
    obtain rfl := eq_of_hasCenter_of_mem hW hR₀ hR (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates c' hd₀) c
    exact hf
  refine idealNorm_eq_of_forall_le hW' hR' c' (Submodule.subset_span ⟨R, hR, hd, hg⟩) fun f hf => ?_
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c' (fun x hx => hd.1 (hb x (hX hx)).1) (w.nonneg g)
    (fun x hx => (hb x (hX hx)).2) f hf).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end IdealNorm

section IdealNormIntegralClosure

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_mul_add_pow_integralClosure (hIcl : IntegralClosureProperties k) {W : BirationalSpace k K} {I J : IdealSheaf k K} {w : SeminormPoint k K} (hW : IsNormalSeparatedVariety W)
    (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) (h : ∃ R ∈ W, w.HasCenterOn R) :
    idealNorm W (mulIdeal I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.addIdeal I J) w = max (idealNorm W I w) (idealNorm W J w) ∧
    (∀ n, idealNorm W (powIdeal I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenterOn R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R) := by
  obtain ⟨R, hR, c⟩ := h
  obtain ⟨a, ha, SI, hIS, hbI, eI⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hI hR c
  obtain ⟨b, hb, SJ, hJS, hbJ, eJ⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hJ hR c
  have haR := (hbI a ha).1
  have hbR := (hbJ b hb).1
  have hva1 : w.v a ≤ 1 := (c.2 a haR).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eI, eJ, ← w.mul _ (c.1 haR) _ (c.1 hbR)]
    refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩) fun f hf => ?_
    rw [w.mul _ (c.1 haR) _ (c.1 hbR)]
    refine (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c ?_ (mul_nonneg (w.nonneg a) (w.nonneg b)) ?_ f hf).2
    · rintro _ ⟨x, hx, y, hy, rfl⟩; exact mul_mem (hbI x hx).1 (hbJ y hy).1
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [w.mul _ (c.1 (hbI x hx).1) _ (c.1 (hbJ y hy).1)]
      exact mul_le_mul (hbI x hx).2 (hbJ y hy).2 (w.nonneg _) (w.nonneg _)
  · have sub : I R ∪ J R ⊆ R := by rintro x (hx | hx); exacts [(hbI x hx).1, (hbJ x hx).1]
    rcases le_total (w.v a) (w.v b) with hab | hab
    · rw [eI, eJ, max_eq_right hab]
      refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span (Or.inr hb)) fun f hf =>
        (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c sub (w.nonneg b) ?_ f hf).2
      rintro x (hx | hx); exacts [(hbI x hx).2.trans hab, (hbJ x hx).2]
    · rw [eI, eJ, max_eq_left hab]
      refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span (Or.inl ha)) fun f hf =>
        (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c sub (w.nonneg a) ?_ f hf).2
      rintro x (hx | hx); exacts [(hbI x hx).2, (hbJ x hx).2.trans hab]
  · have hspan : ∀ y ∈ Submodule.span R (I R), y ∈ R ∧ w.v y ≤ w.v a :=
      Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c (fun x hx => (hbI x hx).1) (w.nonneg a) (fun x hx => (hbI x hx).2)
    have hpow : ∀ n : ℕ, ∀ f ∈ (Submodule.span R (I R)) ^ n, f ∈ R ∧ w.v f ≤ w.v a ^ n := by
      intro n
      induction n with
      | zero =>
        intro f hf
        rw [pow_zero] at hf
        obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hf
        exact ⟨r.2, by rw [pow_zero]; exact (c.2 r r.2).1⟩
      | succ n ih =>
        intro f hf
        rw [pow_succ] at hf
        refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
        · have h1 := ih x hx
          have h2 := hspan y hy
          refine ⟨mul_mem h1.1 h2.1, ?_⟩
          rw [w.mul _ (c.1 h1.1) _ (c.1 h2.1), pow_succ]
          exact mul_le_mul h1.2 h2.2 (w.nonneg _) (pow_nonneg (w.nonneg _) _)
        · exact ⟨add_mem hx.1 hy.1, (w.add _ (c.1 hx.1) _ (c.1 hy.1)).trans (max_le hx.2 hy.2)⟩
    have hvpow : ∀ n : ℕ, w.v (a ^ n) = w.v a ^ n := by
      intro n
      induction n with
      | zero => simp [w.one]
      | succ n ih => rw [pow_succ, pow_succ, w.mul _ (c.1 (pow_mem haR n)) _ (c.1 haR), ih]
    intro n
    rw [eI, ← hvpow n]
    exact idealNorm_eq_of_forall_le hW hR c (Submodule.pow_mem_pow _ (Submodule.subset_span ha) n)
      fun f hf => hvpow n ▸ (hpow n f hf).2
  · rw [eI]
    refine idealNorm_eq_of_forall_le hW hR c (hIcl.span.2.2.1 (Submodule.subset_span ha)) fun f hf => ?_
    by_cases hfw : f ∈ w.R
    · exact hIcl.norm c (fun x hx => c.1 (hbI x hx).1) hfw hf (w.nonneg a) (fun x hx => (hbI x hx).2)
    · rw [w.junk f hfw]; exact w.nonneg a
  · rw [eI]; exact w.nonneg a
  · rw [eI]; exact hva1
  · intro R' hR' c'
    have e := eq_of_hasCenter_of_mem hW hR' hR c' c
    subst e
    rw [eI]
    constructor
    · intro h1
      have hu : IsUnitIn R' a := by
        by_contra hn
        have := ((c.2 a haR).2).2 hn
        linarith
      rw [hIS] at ha ⊢
      have e1 : (1 : K) = (⟨a⁻¹, hu.2.2⟩ : R') • a := by
        show (1 : K) = a⁻¹ * a
        rw [inv_mul_cancel₀ hu.2.1]
      rw [e1]
      exact Submodule.smul_mem _ _ ha
    · intro h1
      have := (hbI 1 h1).2
      rw [w.one] at this
      linarith

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end IdealNormIntegralClosure

section ValuativePointPower

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def rpow (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) : SeminormPoint k K where
  R := w.R
  v x := w.v x ^ t
  junk x hx := by simp only [w.junk x hx, Real.zero_rpow ht.ne']
  nonneg x := Real.rpow_nonneg (w.nonneg x) t
  one := by simp only [w.one, Real.one_rpow]
  mul x hx y hy := by simp only [w.mul x hx y hy, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  add x hx y hy := by
    have := w.add x hx y hy
    rcases le_total (w.v x) (w.v y) with h | h
    · rw [max_eq_right h] at this
      exact (Real.rpow_le_rpow (w.nonneg _) this ht.le).trans (le_max_right _ _)
    · rw [max_eq_left h] at this
      exact (Real.rpow_le_rpow (w.nonneg _) this ht.le).trans (le_max_left _ _)
  triv c := Real.rpow_le_one (w.nonneg _) (w.triv c) ht.le
  supp x hx := by rw [Real.rpow_eq_zero (w.nonneg x) ht.ne']; exact w.supp x hx

theorem rpow_hasCenter_iff (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) (R : Subalgebra k K) :
    (rpow w t ht).HasCenterOn R ↔ w.HasCenterOn R := by
  have kle : ∀ x, w.v x ^ t ≤ 1 ↔ w.v x ≤ 1 := fun x => by
    have := Real.rpow_le_rpow_iff (w.nonneg x) zero_le_one ht
    rwa [Real.one_rpow] at this
  have klt : ∀ x, w.v x ^ t < 1 ↔ w.v x < 1 := fun x => by
    have := Real.rpow_lt_rpow_iff (w.nonneg x) zero_le_one ht
    rwa [Real.one_rpow] at this
  unfold SeminormPoint.HasCenterOn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    have := h2 f hf
    exact ⟨(kle f).1 this.1, (klt f).symm.trans this.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    have := h2 f hf
    exact ⟨(kle f).2 this.1, (klt f).trans this.2⟩

theorem exists_isRpow_idealNorm_eq_rpow (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) : ∃ w', IsRpow w w' t ∧
    (∀ R, w'.HasCenterOn R ↔ w.HasCenterOn R) ∧ ∀ W J, IsNormalSeparatedVariety W → IsCoherentIdeal W J → idealNorm W J w' = idealNorm W J w ^ t := by
  refine ⟨rpow w t ht, ⟨rfl, fun _ => rfl⟩, rpow_hasCenter_iff w t ht, fun W J hW hJ => ?_⟩
  by_cases h : ∃ R ∈ W, w.HasCenterOn R
  · obtain ⟨R, hR, c⟩ := h
    obtain ⟨g, hg, S, -, hb, e⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hJ hR c
    rw [e]
    exact idealNorm_eq_of_forall_le hW hR ((rpow_hasCenter_iff w t ht R).2 c) hg fun f hf =>
      Real.rpow_le_rpow (w.nonneg _) (hb f hf).2 ht.le
  · have e1 : ∀ w₀ : SeminormPoint k K, (∀ R, w₀.HasCenterOn R → w.HasCenterOn R) → idealNorm W J w₀ = 0 := by
      intro w₀ hw₀
      unfold idealNorm
      have : {s | ∃ R ∈ W, w₀.HasCenterOn R ∧ ∃ f ∈ J R, s = w₀.v f} = ∅ := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R, hR, c, -⟩
        exact h ⟨R, hR, hw₀ R c⟩
      rw [this, Real.sSup_empty]
    rw [e1 _ fun R c => (rpow_hasCenter_iff w t ht R).1 c, e1 w fun _ c => c, Real.zero_rpow ht.ne']

theorem mem_iff_not_isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    a ∈ p ↔ ¬ IsUnitIn (localizationAt A p) (a : K) := by
  constructor
  · intro ha hu
    obtain ⟨x, y, hy, hxy⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt hp).1 hu.2.2
    have hy0 := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.coe_ne_zero_of_notMem hy
    have e : (y : K) = a * x := by
      rw [eq_div_iff hy0] at hxy
      field_simp [hu.2.1] at hxy
      linear_combination hxy
    have : y = a * x := Subtype.ext (by rw [e]; rfl)
    exact hy (this ▸ p.mul_mem_right x ha)
  · intro hn
    by_contra ha
    exact hn (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.isUnitIn_localizationAt ha)

theorem ext_of_mem_spec {w w' : SeminormPoint k K} {A : Subalgebra k K} (h : w.R ∈ spec A) (h' : w'.R ∈ spec A)
    (hv : ∀ f ∈ A, w.v f = w'.v f) : w = w' := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨p', hp', e'⟩ := h'
  have key : ∀ (u : SeminormPoint k K) (q : Ideal A), q.IsPrime → u.R = localizationAt A q → ∀ a : A, a ∈ q ↔ u.v a = 0 := by
    intro u q hq hu a
    have ha : (a : K) ∈ u.R := by rw [hu]; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A q a.2
    rw [mem_iff_not_isUnitIn_localizationAt hq, ← hu]
    exact (u.supp a ha).symm
  have hpp : p = p' := Ideal.ext fun a => by rw [key w p hp e, key w' p' hp' e', hv a a.2]
  subst hpp
  have hR : w.R = w'.R := e.trans e'.symm
  have hvv : w.v = w'.v := by
    funext x
    by_cases hx : x ∈ w.R
    · have hx' := hx
      rw [e] at hx'
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt hp).1 hx'
      have hbw : IsUnitIn w.R (b : K) := by rw [e]; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.isUnitIn_localizationAt hb
      have hbw' : IsUnitIn w'.R (b : K) := by rw [e']; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.isUnitIn_localizationAt hb
      have hx2 : (a : K) / b ∈ w'.R := hR ▸ hx
      have m1 := w.mul _ hx _ hbw.1
      have m2 := w'.mul _ hx2 _ hbw'.1
      rw [div_mul_cancel₀ _ hbw.2.1] at m1 m2
      have n2 : w'.v b ≠ 0 := fun h0 => ((w'.supp _ hbw'.1).1 h0) hbw'
      rw [hv b b.2, hv a a.2] at m1
      exact mul_right_cancel₀ n2 (m1.symm.trans m2)
    · rw [w.junk x hx, w'.junk x (hR ▸ hx)]
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  dsimp only at hR hvv
  subst hR hvv
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end ValuativePointPower

section ValuativePointProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

theorem valuativePointProperties_of_integralClosureProperties (hIcl : IntegralClosureProperties k) : ValuativePointProperties k where
  loc w := ValuativePointProperties.isLocalSubalgebra_support w
  cen_loc c := ValuativePointProperties.isLocalSubalgebra_of_hasCenter c
  cen_ex hA h1 := ValuativePointProperties.exists_mem_spec_hasCenter hA h1
  cen_val w := ValuativePointProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := ValuativePointProperties.eq_of_hasCenter_of_mem hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := ValuativePointProperties.exists_mem_gens_idealNorm_eq_toFun_and_le hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := ValuativePointProperties.idealNorm_mul_add_pow_integralClosure hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := ValuativePointProperties.idealNorm_pullback_eq_of_liesOver hW hW' hO hJ h
  norm_res hW hVW h := ValuativePointProperties.idealNorm_of_subset hW hVW h
  pow w t ht := ValuativePointProperties.exists_isRpow_idealNorm_eq_rpow w t ht
  ext h h' hv := ValuativePointProperties.ext_of_mem_spec h h' hv

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end ValuativePointProperties
