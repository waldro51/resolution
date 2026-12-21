module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdeal

@[expose] public section

section RelativeSpanMonotonicity

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S :=
  fun _ h => Submodule.subset_span h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := add_mem hx hy

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S := zero_mem _

theorem spanIn_subset_of_le {R O : Subalgebra k K} {S : Set K} (h : R ≤ O) : spanIn R S ⊆ spanIn O S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact mul_mem_spanIn (h r.2) hy

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

theorem spanIn_le {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_spanIn_of_le {R O : Subalgebra k K} {S : Set K} (h : R ≤ O) :
    spanIn O (spanIn R S) = spanIn O S := by
  apply Set.Subset.antisymm
  · exact spanIn_le (spanIn_subset_of_le h)
  · exact spanIn_mono (subset_spanIn R S)

theorem spanIn_spanIn {R : Subalgebra k K} {S : Set K} : spanIn R (spanIn R S) = spanIn R S :=
  spanIn_spanIn_of_le le_rfl

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} :
    x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, by simp [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by simp [Subalgebra.smul_def, smul_eq_mul]⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end RelativeSpanMonotonicity

section InverseUnitImageAdjunction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinInvUnitImages (i : K →ₐ[k] K') (D R₀ : Subalgebra k K) (E : Subalgebra k K') : Subalgebra k K' :=
  Algebra.adjoin k ((E : Set K') ∪ {x | ∃ t ∈ D, IsUnitIn R₀ t ∧ x = (i t)⁻¹})

theorem isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by simpa using one_mem R⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem hx.2.2 hy.2.2

theorem le_adjoinInvUnitImages (i : K →ₐ[k] K') (D R₀ : Subalgebra k K) (E : Subalgebra k K') : E ≤ adjoinInvUnitImages i D R₀ E :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_map_mem_adjoinInvUnitImages (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} (E : Subalgebra k K') {t : K} (ht : t ∈ D)
    (hu : IsUnitIn R₀ t) : (i t)⁻¹ ∈ adjoinInvUnitImages i D R₀ E :=
  Algebra.subset_adjoin (Or.inr ⟨t, ht, hu, rfl⟩)

theorem exists_eq_div_of_mem_adjoinInvUnitImages (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E)
    {x : K'} (hx : x ∈ adjoinInvUnitImages i D R₀ E) : ∃ a ∈ E, ∃ t ∈ D, IsUnitIn R₀ t ∧ x = a / i t := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨t, ht, hu, rfl⟩
    · exact ⟨x, h, 1, one_mem _, isUnitIn_one, by simp⟩
    · exact ⟨1, one_mem _, t, ht, hu, by simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k K' r, Subalgebra.algebraMap_mem _ r, 1, one_mem _, isUnitIn_one, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht, hu, rfl⟩ := hx
    obtain ⟨b, hb, s, hs, hv, rfl⟩ := hy
    have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
    have h2 : i s ≠ 0 := (map_ne_zero i).2 hv.2.1
    refine ⟨a * i s + b * i t, add_mem (mul_mem ha (hDE _ hs)) (mul_mem hb (hDE _ ht)), t * s,
      mul_mem ht hs, isUnitIn_mul hu hv, ?_⟩
    rw [map_mul]
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht, hu, rfl⟩ := hx
    obtain ⟨b, hb, s, hs, hv, rfl⟩ := hy
    have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
    have h2 : i s ≠ 0 := (map_ne_zero i).2 hv.2.1
    refine ⟨a * b, mul_mem ha hb, t * s, mul_mem ht hs, isUnitIn_mul hu hv, ?_⟩
    rw [map_mul]
    field_simp

theorem isLocalizationOf_adjoinInvUnitImages (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E) :
    IsLocalizationOf E (adjoinInvUnitImages i D R₀ E) := by
  refine ⟨le_adjoinInvUnitImages i D R₀ E, fun x hx => ?_⟩
  obtain ⟨a, ha, t, ht, hu, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnitImages i hDE hx
  have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
  exact ⟨a, ha, i t, hDE t ht, ⟨le_adjoinInvUnitImages i D R₀ E (hDE t ht), h1, inv_map_mem_adjoinInvUnitImages i E ht hu⟩, rfl⟩

theorem exists_isUnitIn_mul_mem_of_mem_spanIn (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E)
    {Y : Set K'} (hY : spanIn E Y = Y) {x : K'} (hx : x ∈ spanIn (adjoinInvUnitImages i D R₀ E) Y) :
    ∃ t ∈ D, IsUnitIn R₀ t ∧ i t * x ∈ Y := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_mem _, isUnitIn_one, by simpa using hy⟩
  | zero => exact ⟨1, one_mem _, isUnitIn_one, by rw [mul_zero, ← hY]; exact zero_mem_spanIn⟩
  | add y z _ _ hy hz =>
    obtain ⟨t, ht, hu, hty⟩ := hy
    obtain ⟨s, hs, hv, hsz⟩ := hz
    refine ⟨t * s, mul_mem ht hs, isUnitIn_mul hu hv, ?_⟩
    rw [← hY]
    have e : i (t * s) * (y + z) = i s * (i t * y) + i t * (i s * z) := by
      rw [map_mul]; ring
    rw [e]
    refine add_mem_spanIn (mul_mem_spanIn (hDE _ hs) ?_) (mul_mem_spanIn (hDE _ ht) ?_)
    · rw [hY]; exact hty
    · rw [hY]; exact hsz
  | smul r y _ hy =>
    obtain ⟨t, ht, hu, hty⟩ := hy
    obtain ⟨a, ha, s, hs, hv, hr⟩ := exists_eq_div_of_mem_adjoinInvUnitImages i hDE r.2
    have h2 : i s ≠ 0 := (map_ne_zero i).2 hv.2.1
    refine ⟨s * t, mul_mem hs ht, isUnitIn_mul hv hu, ?_⟩
    rw [Subalgebra.smul_def, hr, map_mul, smul_eq_mul]
    have e : i s * i t * (a / i s * y) = a * (i t * y) := by field_simp
    rw [e, ← hY]
    exact mul_mem_spanIn ha (by rw [hY]; exact hty)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end InverseUnitImageAdjunction

section ValuationSetSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_adjoinInvUnitImages (hB : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'}
    (hR₀ : R₀ ∈ spec D) (hDE : ∀ d ∈ D, i d ∈ E) {r : K} (hr : r ∈ R₀) : i r ∈ adjoinInvUnitImages i D R₀ E := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := ((hB.spec_iff.mp hR₀).2).2 r hr
  rw [map_div₀, div_eq_mul_inv]
  exact mul_mem (le_adjoinInvUnitImages i D R₀ E (hDE a ha)) (inv_map_mem_adjoinInvUnitImages i E hb hu)

theorem setOf_forall_mem_valuation_eq_spanIn (hB : SubalgebraSpecProperties k) (hIc : IntegralClosureProperties k) (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'}
    {I : Set K'} (P : Subalgebra k K' → Set K') (W : Set (Subalgebra k K')) (S : Set K)
    (hR₀ : R₀ ∈ spec D) (hDE : ∀ d ∈ D, i d ∈ E) (hEc : ∀ y, i y ∈ E → y ∈ D) (hEn : IsNormal E)
    (hIE : I ⊆ E) (hW : ∀ O, O ∈ W ↔ IsValuationSubalgebra O ∧ adjoinInvUnitImages i D R₀ E ≤ O)
    (hP : ∀ O, IsValuationSubalgebra O → E ≤ O → P O = spanIn O I)
    (hS : spanIn D S = {d | d ∈ D ∧ i d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal E I}) :
    {h | h ∈ R₀ ∧ ∀ O ∈ W, i h ∈ P O} = spanIn R₀ S := by
  have hDR : D ≤ R₀ := ((hB.spec_iff.mp hR₀).2).1
  have hPW : ∀ O ∈ W, P O = spanIn O I := fun O hO =>
    hP O ((hW O).1 hO).1 ((le_adjoinInvUnitImages i D R₀ E).trans ((hW O).1 hO).2)
  apply Set.Subset.antisymm
  · rintro h ⟨hh, hO⟩
    have h1 : i h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (adjoinInvUnitImages i D R₀ E) I := by
      rw [hIc.val]
      intro O hv hle
      have hOW : O ∈ W := (hW O).2 ⟨hv, hle⟩
      rw [← hPW O hOW]; exact hO O hOW
    rw [hIc.loc (isLocalizationOf_adjoinInvUnitImages i hDE)] at h1
    obtain ⟨t, ht, hu, hth⟩ := exists_isUnitIn_mul_mem_of_mem_spanIn i hDE (hIc.span.1) h1
    have hE : i (t * h) ∈ E := by
      rw [map_mul]; exact (hIc.sub hEn hIE hth).1
    have hd : t * h ∈ D := hEc _ hE
    have hJ : t * h ∈ spanIn D S := by rw [hS]; exact ⟨hd, by rw [map_mul]; exact hth⟩
    have hJ' : t * h ∈ spanIn R₀ S := spanIn_subset_of_le hDR hJ
    have e : h = t⁻¹ * (t * h) := by field_simp [hu.2.1]
    rw [e]; exact mul_mem_spanIn hu.2.2 hJ'
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      have hs' : s ∈ spanIn D S := subset_spanIn D S hs
      rw [hS] at hs'
      refine ⟨hDR hs'.1, fun O hO => ?_⟩
      rw [hPW O hO]
      exact hIc.val.1 hs'.2 O ((hW O).1 hO).1 ((le_adjoinInvUnitImages i D R₀ E).trans ((hW O).1 hO).2)
    | zero => exact ⟨zero_mem _, fun O hO => by rw [hPW O hO, map_zero]; exact zero_mem_spanIn⟩
    | add y z _ _ hy hz =>
      exact ⟨add_mem hy.1 hz.1, fun O hO => by
        rw [hPW O hO, map_add]
        exact add_mem_spanIn (by rw [← hPW O hO]; exact hy.2 O hO) (by rw [← hPW O hO]; exact hz.2 O hO)⟩
    | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem r.2 hy.1, fun O hO => ?_⟩
      rw [hPW O hO, map_mul]
      refine mul_mem_spanIn (((hW O).1 hO).2 (map_mem_adjoinInvUnitImages hB i hR₀ hDE r.2)) ?_
      rw [← hPW O hO]; exact hy.2 O hO

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end ValuationSetSpans

section NormalizationByValuations

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have : (x : K) = algebraMap A K ⟨x, hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem mem_normalization_of_forall_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {x : K}
    (h : ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O) : x ∈ GlobalPresentations.normalization A :=
  Algebra.subset_adjoin (hB.normal_val.2 h)

theorem normalization_le_normalization_of_forall_valuation (hB : SubalgebraSpecProperties k) {A C : Subalgebra k K} (h : ∀ O, IsValuationSubalgebra O → C ≤ O → A ≤ O) :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization C := by
  apply Algebra.adjoin_le
  intro x hx
  exact mem_normalization_of_forall_isValuationSubalgebra hB fun O hO hC => hB.normal_val.1 hx O hO (h O hO hC)

theorem normalization_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    GlobalPresentations.normalization A ≤ O := by
  apply Algebra.adjoin_le
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem normalization_le_of_isNormal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (hR : BirationalSubalgebras.IsNormal R) (h : A ≤ R) :
    GlobalPresentations.normalization A ≤ R := by
  apply Algebra.adjoin_le
  intro x hx
  apply hR
  exact hB.normal_val.2 fun O hO hRO => hB.normal_val.1 hx O hO (h.trans hRO)

theorem normalization_eq_self_of_isAffineChart {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) : GlobalPresentations.normalization A = A := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    exact hA.2.2 x hx
  · exact le_normalization A

theorem isNormal_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) : BirationalSubalgebras.IsNormal (GlobalPresentations.normalization A) := by
  intro x hx
  apply mem_normalization_of_forall_isValuationSubalgebra hB
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalization_le_of_isValuationSubalgebra hB hO hAO)

theorem mem_of_pow_mem_of_isNormal {R : Subalgebra k K} (hR : BirationalSubalgebras.IsNormal R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ R) : x ∈ R := by
  apply hR
  apply IsIntegral.of_pow hn
  have : x ^ n = algebraMap R K ⟨_, h⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_comap_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K'} {x : K} (h : IsUnitIn R (i x)) : IsUnitIn (R.comap i) x := by
  refine ⟨h.1, fun hx => h.2.1 (by rw [hx, map_zero]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]; exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} (hR : IsLocalSubalgebra R) : IsLocalSubalgebra (R.comap i) := by
  intro x hx
  rcases hR (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap_of_isUnitIn_map i h)
  · right; apply isUnitIn_comap_of_isUnitIn_map i; rw [map_sub, map_one]; exact h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end NormalizationByValuations

section GradedSubalgebras

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_component_iff_hasWeight {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {l : Fin 1 → ℤ} {x : K'} :
    x ∈ G.pc l ↔ HasWeight i μ (l 0) x := by
  have h := hG l
  rw [Set.ext_iff] at h
  exact h x

theorem isHomogeneous_of_hasWeight {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {e : ℤ} {x : K'} (h : HasWeight i μ e x) : IsHomogeneous G x :=
  ⟨fun _ => e, (mem_component_iff_hasWeight hG).2 h⟩

theorem exists_hasWeight_of_isHomogeneous {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {x : K'} (h : IsHomogeneous G x) : ∃ e, HasWeight i μ e x := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l 0, (mem_component_iff_hasWeight hG).1 hl⟩

theorem isGradedSubalgebra_map {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (D : Subalgebra k K) : G.IsGradedSubalgebra (D.map i) := by
  intro x hx
  have hx0 : x ∈ G.pc 0 := by
    rw [mem_component_iff_hasWeight hG]
    obtain ⟨y, _, rfl⟩ := Subalgebra.mem_map.1 hx
    exact ⟨y, by simp⟩
  exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule (D.map i)) 0) ⟨hx0, hx⟩

theorem isGradedSubalgebra_of_isGradedSubalgebra_of_refines {j : ℕ} {G : TorusGrading k K' 1} {G' : TorusGrading k K' j}
    (hconv : ∀ L x, x ∈ G'.pc L → ∃ l, x ∈ G.pc l) {A : Subalgebra k K'} (h : G'.IsGradedSubalgebra A) : G.IsGradedSubalgebra A := by
  intro x hx
  have hx' := h hx
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) hx'
    (fun L y hy => ?_) (zero_mem _) (fun y z hy hz => add_mem hy hz)
  obtain ⟨l, hl⟩ := hconv L y hy.1
  exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule A) l) ⟨hl, hy.2⟩

theorem isWeightInvariant_of_isGradedSubalgebra {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra k K'} (h : G.IsGradedSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro x hx
  have hx' := h hx
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ Submodule.span k {g | g ∈ E ∧ IsWeightHomogeneous i μ g}) hx'
    (fun l y hy => ?_) (zero_mem _) (fun y z hy hz => add_mem hy hz)
  exact Submodule.subset_span ⟨hy.2, l 0, (mem_component_iff_hasWeight hG).1 hy.1⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end GradedSubalgebras

section NormalizedUnitAndElementAdjunction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinUnitAndElem (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K') : Subalgebra k K' :=
  Algebra.adjoin k ((D.map i : Set K') ∪ {w, w⁻¹, μ})

def normalizedAdjoinUnitAndElem (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K') : Subalgebra k K' := GlobalPresentations.normalization (adjoinUnitAndElem i D w μ)

variable (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K')

theorem adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem : adjoinUnitAndElem i D w μ ≤ normalizedAdjoinUnitAndElem i D w μ := le_normalization _

theorem map_mem_normalizedAdjoinUnitAndElem {d : K} (hd : d ∈ D) : i d ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨d, hd, rfl⟩))

theorem unit_mem_normalizedAdjoinUnitAndElem : w ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inr (by simp))

theorem inv_unit_mem_normalizedAdjoinUnitAndElem : w⁻¹ ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inr (by simp))

theorem elem_mem_normalizedAdjoinUnitAndElem : μ ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inr (by simp))

theorem unit_zpow_mem_normalizedAdjoinUnitAndElem (n : ℤ) : w ^ n ∈ normalizedAdjoinUnitAndElem i D w μ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem (unit_mem_normalizedAdjoinUnitAndElem i D w μ) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ) m

theorem isNormal_normalizedAdjoinUnitAndElem (hB : SubalgebraSpecProperties k) : BirationalSubalgebras.IsNormal (normalizedAdjoinUnitAndElem i D w μ) := isNormal_normalization hB _

theorem adjoinUnitAndElem_le_of_mem {O : Subalgebra k K'} (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O) (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) :
    adjoinUnitAndElem i D w μ ≤ O := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hD y hy
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hw
    · exact hw'
    · exact hμ

theorem normalizedAdjoinUnitAndElem_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O)
    (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) : normalizedAdjoinUnitAndElem i D w μ ≤ O :=
  normalization_le_of_isValuationSubalgebra hB hO (adjoinUnitAndElem_le_of_mem i D w μ hD hw hw' hμ)

theorem fg_adjoinUnitAndElem (hD : D.FG) : (adjoinUnitAndElem i D w μ).FG := by
  unfold adjoinUnitAndElem
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact (hD.map i).sup (Subalgebra.fg_def.2 ⟨_, by simp, rfl⟩)

theorem isFractionSubalgebra_adjoinUnitAndElem (hDf : ∀ x : K, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ x = a / b)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : IsFractionSubalgebra (adjoinUnitAndElem i D w μ) := by
  intro x
  have htop : IntermediateField.adjoin k (adjoinUnitAndElem i D w μ : Set K') = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | hy)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hDf z
      rw [map_div₀]
      refine div_mem (IntermediateField.subset_adjoin k _ ?_) (IntermediateField.subset_adjoin k _ ?_)
      · exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩))
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inr (by simp)))
  have hx : x ∈ IntermediateField.adjoin k (adjoinUnitAndElem i D w μ : Set K') := by
    rw [htop]
    trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isAffineChart_normalizedAdjoinUnitAndElem (hNF : NormalizationFinite k) (hD : GlobalPresentations.IsAffineChart D)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : GlobalPresentations.IsAffineChart (normalizedAdjoinUnitAndElem i D w μ) :=
  (hNF (fg_adjoinUnitAndElem i D w μ hD.1) (isFractionSubalgebra_adjoinUnitAndElem i D w μ hD.2.1 hgen)).1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end NormalizedUnitAndElementAdjunction

section WeightInvarianceOfNormalizedAdjunction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K')

theorem isInvariant_weight_normalizedAdjoin {G : TorusGrading k K' 1} (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (hGr : GradedSubalgebraProperties k)
    (hNI : NormalizationInvariant k) (hD : GlobalPresentations.IsAffineChart D) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {e e' : ℤ} (hw : HasWeight i μ e w) (hw' : HasWeight i μ e' w⁻¹) : G.IsGradedSubalgebra (normalizedAdjoinUnitAndElem i D w μ) := by
  have hAp : G.IsGradedSubalgebra (adjoinUnitAndElem i D w μ) := by
    apply hGr.adjoin (isGradedSubalgebra_map hG D)
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact isHomogeneous_of_hasWeight hG hw
    · exact isHomogeneous_of_hasWeight hG hw'
    · exact isHomogeneous_of_hasWeight hG (e := 1) ⟨1, by simp⟩
  exact hNI hAp (fg_adjoinUnitAndElem i D w μ hD.1) (isFractionSubalgebra_adjoinUnitAndElem i D w μ hD.2.1 hgen)

theorem mem_of_map_mem_normalizedAdjoinUnitAndElem (hB : SubalgebraSpecProperties k) (hD : GlobalPresentations.IsAffineChart D) {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (hcD : c⁻¹ ∈ D) (hwd : w = μ ^ M * i c)
    (h4 : (GlobalPresentations.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹}))).comap i = GlobalPresentations.normalization D)
    {y : K} (hy : i y ∈ normalizedAdjoinUnitAndElem i D w μ) : y ∈ D := by
  have hle : normalizedAdjoinUnitAndElem i D w μ ≤ GlobalPresentations.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹})) := by
    apply normalization_le_normalization_of_forall_valuation hB
    intro O hO hOle
    have hDO : ∀ d ∈ D, i d ∈ O := fun d hd =>
      hOle (Algebra.subset_adjoin (Or.inl ⟨d, hd, rfl⟩))
    have hwO : w ∈ O := hOle (Algebra.subset_adjoin (Or.inr (by simp)))
    have hwiO : w⁻¹ ∈ O := hOle (Algebra.subset_adjoin (Or.inr (by simp)))
    have hμO : μ ∈ O := by
      apply mem_of_pow_mem_of_isNormal (hB.val hO).2.1 hM
      have hic : i c ≠ 0 := (map_ne_zero i).2 hc
      have hpow : μ ^ M = w * i c⁻¹ := by rw [hwd, map_inv₀]; field_simp
      rw [hpow]
      exact mul_mem hwO (hDO _ hcD)
    exact adjoinUnitAndElem_le_of_mem i D w μ hDO hwO hwiO hμO
  have hmem := hle hy
  have hy' : y ∈ (GlobalPresentations.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹}))).comap i := hmem
  rw [h4, normalization_eq_self_of_isAffineChart hD] at hy'
  exact hy'

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end WeightInvarianceOfNormalizedAdjunction
