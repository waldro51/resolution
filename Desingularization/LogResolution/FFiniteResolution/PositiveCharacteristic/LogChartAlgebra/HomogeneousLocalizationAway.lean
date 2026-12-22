module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealRadicalSpan
public import Mathlib.RingTheory.GradedAlgebra.Radical

@[expose] public section

section ChartGrading

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def chartGrading {j} (G : TorusGrading k K j) (A : Subalgebra k K) (l : Lex (Fin j → ℤ)) : Submodule k A :=
  (G.pc (ofLex l)).comap A.val.toLinearMap

theorem mem_chartGrading {j} {G : TorusGrading k K j} {A : Subalgebra k K} {l} {x : A} : x ∈ chartGrading G A l ↔ (x : K) ∈ G.pc (ofLex l) :=
  Iff.rfl

instance instGradedMonoidChartGrading {j} (G : TorusGrading k K j) (A : Subalgebra k K) : SetLike.GradedMonoid (chartGrading G A) where
  one_mem := by rw [mem_chartGrading]; simpa using G.one
  mul_mem := fun i i' a b ha hb => by
    rw [mem_chartGrading] at *
    simpa using G.mul _ _ _ _ ha hb

theorem iSupIndep_chartGrading {j} (G : TorusGrading k K j) (A : Subalgebra k K) : iSupIndep (chartGrading G A) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (⨆ (l : Lex (Fin j → ℤ)) (_ : l ≠ i), chartGrading G A l) ≤
      (⨆ (l : Fin j → ℤ) (_ : l ≠ ofLex i), G.pc l).comap A.val.toLinearMap := by
    refine iSup₂_le fun l hl => Submodule.comap_mono ?_
    exact le_iSup₂ (f := fun (l' : Fin j → ℤ) (_ : l' ≠ ofLex i) => G.pc l') (ofLex l)
      (fun h => hl (by simpa using congrArg toLex h))
  have := (Submodule.disjoint_def.1 ((iSupIndep_def.1 G.indep) (ofLex i))) (x : K) hx (h1 hx')
  exact Subtype.ext this

theorem iSup_homogeneousParts_eq_top (hG : GradedSubalgebraProperties k) {j} {G : TorusGrading k K j} {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) :
    iSup (chartGrading G A) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨s, c, hc, hx⟩ := hG.decomp hA x.2
  have e : x = ∑ l ∈ s, (⟨c l, (hc l).2⟩ : A) := Subtype.ext (by simp [hx])
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (toLex l) (show c l ∈ G.pc (ofLex (toLex l)) from (hc l).1)

theorem radicalIn_eq_spanIn_homogeneous (hG : GradedSubalgebraProperties k) {j} {G : TorusGrading k K j} {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) {T : Set K}
    (hT : T ⊆ A) (hTh : ∀ t ∈ T, IsHomogeneous G t) : radicalIn A T = spanIn A {y | y ∈ radicalIn A T ∧ IsHomogeneous G y} := by
  let _ : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
  have hInt : DirectSum.IsInternal (chartGrading G A) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_chartGrading G A) (iSup_homogeneousParts_eq_top hG hA)
  let _ : GradedRing (chartGrading G A) := { toGradedMonoid := instGradedMonoidChartGrading G A, toDecomposition := hInt.chooseDecomposition }
  have hH : {y | y ∈ radicalIn A T ∧ IsHomogeneous G y} ⊆ A := fun y hy => hy.1.1
  apply Set.Subset.antisymm _ (by
    calc spanIn A {y | y ∈ radicalIn A T ∧ IsHomogeneous G y} ⊆ spanIn A (radicalIn A T) := spanIn_subset_spanIn_of_le le_rfl fun y hy => subset_spanIn _ _ hy.1
      _ = radicalIn A T := spanIn_radicalIn hT)
  intro x hx
  have hxA : x ∈ A := hx.1
  have hx' : (⟨x, hxA⟩ : A) ∈ (spanIdeal A T).radical := (mem_radicalIn_iff hT).1 hx
  have hhom : (spanIdeal A T).IsHomogeneous (chartGrading G A) := Ideal.homogeneous_span (chartGrading G A) _ fun y hy => by
    obtain ⟨l, hl⟩ := hTh y hy
    exact ⟨toLex l, hl⟩
  have hrad := hhom.radical
  rw [← hrad.toIdeal_homogeneousCore_eq_self] at hx'
  show x ∈ spanIn A _
  rw [show x = ((⟨x, hxA⟩ : A) : K) from rfl, mem_spanIn_iff hH]
  refine (Ideal.span_le.2 ?_) hx'
  rintro _ ⟨⟨z, hz⟩, hzI, rfl⟩
  obtain ⟨i, hi⟩ := hz
  exact Ideal.subset_span (show ((z : A) : K) ∈ {y | y ∈ radicalIn A T ∧ IsHomogeneous G y} from ⟨(mem_radicalIn_iff hT).2 hzI, ofLex i, hi⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings

end ChartGrading

section RadicalPowerContainment

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_pow_spanIn_subset_of_subset_radicalIn (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {Sπ SJ : Set K} (fπ : Sπ.Finite) (sπ : Sπ ⊆ A)
    (sJ : SJ ⊆ A) (hcos : ∀ R ∈ spec A, spanIn R Sπ ⊆ radicalIn R (spanIn R SJ)) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ R ∈ spec A, spanIn R (Sπ ^ M) ⊆ spanIn R SJ := by
  have hle : spanIdeal A Sπ ≤ (spanIdeal A SJ).radical := by
    unfold spanIdeal; rw [Ideal.span_le]; intro t ht
    rw [SetLike.mem_coe, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP1, hP⟩
    have hR : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
    obtain ⟨-, n, hn⟩ := hcos _ hR (subset_spanIn _ _ ht)
    rw [spanIn_spanIn] at hn
    obtain ⟨c, hc, hcU, hcn⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 hn
    have h1 : (⟨c, hc⟩ : A) * t ^ n ∈ spanIdeal A SJ := (mem_spanIn_iff sJ).1 (by simpa using hcn)
    have hcP : (⟨c, hc⟩ : A) ∉ P := not_mem_of_isUnitIn_localizationAt hP hcU
    exact hP.mem_of_pow_mem n ((hP.mem_or_mem (hP1 h1)).resolve_left hcP)
  have hfg : (spanIdeal A Sπ).FG := by
    unfold spanIdeal Ideal.span
    exact Submodule.fg_span (fπ.preimage Subtype.val_injective.injOn)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
  refine ⟨N, fun M hM R hR => ?_⟩
  have hsub : Sπ ^ M ⊆ spanIn A SJ := by
    intro x hx
    have h1 : x ∈ span A Sπ ^ M := by rw [span_pow]; exact subset_span hx
    have h2 : span A Sπ ^ M ≤ span A SJ := by
      rw [← map_spanIdeal A sπ, ← map_spanIdeal A sJ, ← Submodule.map_pow]
      exact Submodule.map_mono ((Ideal.pow_le_pow_right hM).trans hN)
    exact h2 h1
  exact spanIn_subset_spanIn_of_le le_rfl fun x hx => spanIn_subset_spanIn_of_le (le_of_mem_spec hR) (subset_spanIn R SJ) (hsub hx)

theorem radicalIn_subset_radicalIn {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : radicalIn R X ⊆ radicalIn R Y :=
  fun _ ⟨hf, n, hn⟩ => ⟨hf, n, spanIn_subset_spanIn_of_le le_rfl h hn⟩

theorem subset_radicalIn {R : Subalgebra k K} {X : Set K} (h : X ⊆ R) : X ⊆ radicalIn R X :=
  fun f hf => ⟨h hf, 1, by simpa using subset_spanIn R X hf⟩

theorem idealSheaf_apply_subset {W : BirationalSpace k K} {I : IdealSheaf k K} (hW : IsOpenIn W W) (hI : IsCoherentIdeal W I) {R} (hR : R ∈ W) :
    I R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, -, hS, -, e⟩ := hI A hA hAW
  rw [e R hRA]
  exact spanIn_subset fun x hx => le_of_mem_spec hRA (hS hx)

theorem finite_pow {S : Set K} (h : S.Finite) : ∀ n : ℕ, (S ^ n).Finite := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings

end RadicalPowerContainment

section HomogeneousLocalizationAway

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAway (A : Subalgebra k K) (f : K) : A ≤ localizationAway A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAway_mul {A : Subalgebra k K} {a g : K} (ha0 : a ≠ 0) (hg : g ∈ A) (hg0 : g ≠ 0) :
    a⁻¹ ∈ localizationAway A (a * g) := by
  have e : a⁻¹ = g * (a * g)⁻¹ := by field_simp
  rw [e]
  exact mul_mem (le_localizationAway A _ hg) (Algebra.subset_adjoin (Or.inr rfl))

theorem localizationAway_le_localizationAway_mul {A : Subalgebra k K} {f₁ f₂ : K} (h1 : f₁ ≠ 0) (h2 : f₂ ∈ A) (h20 : f₂ ≠ 0) :
    localizationAway A f₁ ≤ localizationAway A (f₁ * f₂) := by
  unfold localizationAway
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact le_localizationAway A _ hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact inv_mem_localizationAway_mul h1 h2 h20

theorem mem_spanIn_of_mul_mem {R : Subalgebra k K} {X : Set K} {b x : K} (hb0 : b ≠ 0) (hbi : b⁻¹ ∈ R)
    (h : b * x ∈ spanIn R X) : x ∈ spanIn R X := by
  have := Submodule.smul_mem (span R X) (⟨b⁻¹, hbi⟩ : R) h
  have e : ((⟨b⁻¹, hbi⟩ : R) • (b * x) : K) = x := by
    show b⁻¹ * (b * x) = x
    rw [inv_mul_cancel_left₀ hb0]
  rw [e] at this
  exact this

theorem isUnitIn_prod {R : Subalgebra k K} (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsUnitIn R (b t)) :
    IsUnitIn R (∏ t ∈ T, b t) :=
  Finset.prod_induction b (IsUnitIn R)
    (fun x y hx hy => ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by
      rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩)
    ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩ h

theorem isHomogeneous_prod {j} (G : TorusGrading k K j) (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsHomogeneous G (b t)) :
    IsHomogeneous G (∏ t ∈ T, b t) :=
  Finset.prod_induction b (IsHomogeneous G)
    (fun x y ⟨l, hx⟩ ⟨l', hy⟩ => ⟨l + l', G.mul l l' x y hx hy⟩) ⟨0, G.one⟩ h

theorem isHomogeneous_inv {j} {G : TorusGrading k K j} {f : K} (h : IsHomogeneous G f) : IsHomogeneous G f⁻¹ := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, G.inv l f hl⟩

theorem prod_mem_isUnitIn_and_mem_spanIn_of_le {A R : Subalgebra k K} (T : Finset K) (b : K → K) (X : Set K)
    (hb : ∀ t ∈ T, b t ∈ A ∧ IsUnitIn R (b t) ∧ b t * t ∈ spanIn A X) :
    (∏ t ∈ T, b t) ∈ A ∧ IsUnitIn R (∏ t ∈ T, b t) ∧
      ∀ R' : Subalgebra k K, localizationAway A (∏ t ∈ T, b t) ≤ R' → ∀ t ∈ T, t ∈ spanIn R' X := by
  classical
  refine ⟨prod_mem fun t ht => (hb t ht).1, isUnitIn_prod T b fun t ht => (hb t ht).2.1,
    fun R' hR' t ht => ?_⟩
  have e := (Finset.mul_prod_erase T b ht).symm
  have hg : (∏ t' ∈ T.erase t, b t') ∈ A :=
    prod_mem fun t' ht' => (hb t' (Finset.mem_of_mem_erase ht')).1
  have hg0 : (∏ t' ∈ T.erase t, b t') ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t' ht' => (hb t' (Finset.mem_of_mem_erase ht')).2.1.2.1
  have hb0 : b t ≠ 0 := (hb t ht).2.1.2.1
  have hinv : (b t)⁻¹ ∈ R' := hR' (by rw [e]; exact inv_mem_localizationAway_mul hb0 hg hg0)
  refine mem_spanIn_of_mul_mem hb0 hinv ?_
  exact spanIn_subset_spanIn_of_le ((le_localizationAway A _).trans hR') (subset_spanIn R' X) (hb t ht).2.2

theorem isAffineChart_localizationAway_and_spec_subset (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {A R : Subalgebra k K} (hA : IsAffineChart A)
    (hAW : spec A ⊆ W)
    (hRA : R ∈ spec A) {f : K} (hf : f ∈ A) (hfU : IsUnitIn R f) (P : Subalgebra k K → Prop)
    (hP : ∀ R' ∈ spec A, localizationAway A f ≤ R' → P R') :
    IsAffineChart (localizationAway A f) ∧ R ∈ spec (localizationAway A f) ∧ spec (localizationAway A f) ⊆ {R ∈ W | P R} := by
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hf hfU.2.1
  refine ⟨hc, by rw [hsp]; exact ⟨hRA, hfU⟩, fun R' hR' => ?_⟩
  have hR'A : R' ∈ spec A := by
    rw [hsp] at hR'
    exact hR'.1
  exact ⟨hAW hR'A, hP R' hR'A (le_of_mem_spec hR')⟩

theorem isHomogeneousSubalgebra_localizationAway (hG : GradedSubalgebraProperties k) {j} {G : TorusGrading k K j} {A : Subalgebra k K} (hGA : G.IsGradedSubalgebra A)
    {f : K} (hf : IsHomogeneous G f) :
    G.IsGradedSubalgebra (localizationAway A f) :=
  hG.adjoin hGA fun g hg => by
    rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact isHomogeneous_inv hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings

end HomogeneousLocalizationAway
