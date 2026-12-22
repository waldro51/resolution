module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula

@[expose] public section

section LocalRingAtCenter

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K)

lemma apply_zero : w.v 0 = 0 := by
  have h := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)
  exact h

lemma isUnitIn_of_apply_ne_zero {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra h'
  exact h ((w.supp x hx).2 h')

lemma apply_mul_apply_inv_eq_one_of_isUnitIn {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x hx.1 _ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

lemma apply_eq_one_of_le_one_of_inv_le_one {x : K} (hx : x ∈ w.R) (h1 : w.v x ≤ 1) (hi : x⁻¹ ∈ w.R) (h2 : w.v x⁻¹ ≤ 1)
    (hne : x ≠ 0) : w.v x = 1 := by
  have := apply_mul_apply_inv_eq_one_of_isUnitIn w ⟨hx, hne, hi⟩
  have h0 := w.nonneg x
  have h0' := w.nonneg x⁻¹
  nlinarith
end


section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint k K} {η' : SeminormPoint k K'}

def adjoinVars (C : LogRegularLocalRing η) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') : Subalgebra k K' :=
  Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)

variable (C : LogRegularLocalRing η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}

lemma le_one_of_mem_adjoinVars (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) :
    ∀ b ∈ adjoinVars C i v, b ∈ η'.R ∧ η'.v b ≤ 1 := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · have hcR : c ∈ η.R := C.cen.1 hc
      rw [hres.1] at hcR
      refine ⟨hcR, ?_⟩
      rw [← hres.2]; exact (C.cen.2 c hc).1
    · exact ⟨(hv a).1.1, (hv a).2.le⟩
  | algebraMap c => exact ⟨η'.R.algebraMap_mem c, η'.triv c⟩
  | add x y _ _ hx hy =>
    exact ⟨η'.R.add_mem hx.1 hy.1, (η'.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  | mul x y _ _ hx hy =>
    refine ⟨η'.R.mul_mem hx.1 hy.1, ?_⟩
    rw [η'.mul x hx.1 y hy.1]
    exact mul_le_one₀ hx.2 (η'.nonneg y) hy.2

variable (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1)
include hres hv

def centerIdeal : Ideal (adjoinVars C i v) where
  carrier := {b | η'.v b < 1}
  add_mem' := by
    intro a b ha hb
    have h := η'.add a (le_one_of_mem_adjoinVars C hres hv a a.2).1 b (le_one_of_mem_adjoinVars C hres hv b b.2).1
    exact lt_of_le_of_lt h (max_lt ha hb)
  zero_mem' := by
    show η'.v ((0 : adjoinVars C i v) : K') < 1
    simp [apply_zero]
  smul_mem' := by
    intro a b hb
    show η'.v ((a : K') * b) < 1
    rw [η'.mul a (le_one_of_mem_adjoinVars C hres hv a a.2).1 b (le_one_of_mem_adjoinVars C hres hv b b.2).1]
    calc η'.v a * η'.v b ≤ 1 * η'.v b := mul_le_mul_of_nonneg_right (le_one_of_mem_adjoinVars C hres hv a a.2).2 (η'.nonneg _)
      _ < 1 := by simpa using hb

lemma mem_centerIdeal_iff (b : adjoinVars C i v) : b ∈ centerIdeal C hres hv ↔ η'.v b < 1 := Iff.rfl

lemma centerIdeal_isPrime : (centerIdeal C hres hv).IsPrime := by
  constructor
  · intro h
    have : (1 : adjoinVars C i v) ∈ centerIdeal C hres hv := by rw [h]; trivial
    rw [mem_centerIdeal_iff] at this
    simp [η'.one] at this
  · intro a b hab
    rw [mem_centerIdeal_iff] at hab ⊢
    rw [mem_centerIdeal_iff]
    have h := hab
    push_cast at h
    rw [η'.mul a (le_one_of_mem_adjoinVars C hres hv a a.2).1 b (le_one_of_mem_adjoinVars C hres hv b b.2).1] at h
    by_contra hc
    push_neg at hc
    have ha1 : η'.v a = 1 := le_antisymm (le_one_of_mem_adjoinVars C hres hv a a.2).2 hc.1
    have hb1 : η'.v b = 1 := le_antisymm (le_one_of_mem_adjoinVars C hres hv b b.2).2 hc.2
    rw [ha1, hb1] at h; norm_num at h

def localRingAtCenter : Subalgebra k K' := localizationAt (adjoinVars C i v) (centerIdeal C hres hv)

lemma localRingAtCenter_mem_spec : localRingAtCenter C hres hv ∈ spec (adjoinVars C i v) := ⟨centerIdeal C hres hv, centerIdeal_isPrime C hres hv, rfl⟩

lemma adjoinVars_le_localRingAtCenter : adjoinVars C i v ≤ localRingAtCenter C hres hv := fun x hx => Algebra.subset_adjoin (Or.inl hx)

lemma le_one_of_mem_localRingAtCenter : ∀ f ∈ localRingAtCenter C hres hv, f ∈ η'.R ∧ η'.v f ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact le_one_of_mem_adjoinVars C hres hv x hx
    · have hb1 : η'.v b = 1 := by
        rw [mem_centerIdeal_iff] at hb; exact le_antisymm (le_one_of_mem_adjoinVars C hres hv b b.2).2 (not_lt.1 hb)
      have hbU : IsUnitIn η'.R b := isUnitIn_of_apply_ne_zero η' (le_one_of_mem_adjoinVars C hres hv b b.2).1 (by rw [hb1]; norm_num)
      have := apply_mul_apply_inv_eq_one_of_isUnitIn η' hbU
      rw [hb1, one_mul] at this
      exact ⟨hbU.2.2, this.le⟩
  | algebraMap c => exact ⟨η'.R.algebraMap_mem c, η'.triv c⟩
  | add x y _ _ hx hy =>
    exact ⟨η'.R.add_mem hx.1 hy.1, (η'.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  | mul x y _ _ hx hy =>
    refine ⟨η'.R.mul_mem hx.1 hy.1, ?_⟩
    rw [η'.mul x hx.1 y hy.1]
    exact mul_le_one₀ hx.2 (η'.nonneg y) hy.2

lemma isUnitIn_localRingAtCenter_of_apply_eq_one {b : K'} (hb : b ∈ adjoinVars C i v) (h1 : η'.v b = 1) : IsUnitIn (localRingAtCenter C hres hv) b := by
  have hb0 : b ≠ 0 := by rintro rfl; rw [apply_zero] at h1; norm_num at h1
  refine ⟨adjoinVars_le_localRingAtCenter C hres hv hb, hb0, Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩)⟩
  rw [mem_centerIdeal_iff]; simp [h1]

lemma apply_eq_one_of_isUnitIn_localRingAtCenter {f : K'} (hf : IsUnitIn (localRingAtCenter C hres hv) f) : η'.v f = 1 :=
  apply_eq_one_of_le_one_of_inv_le_one η' (le_one_of_mem_localRingAtCenter C hres hv f hf.1).1 (le_one_of_mem_localRingAtCenter C hres hv f hf.1).2 (le_one_of_mem_localRingAtCenter C hres hv _ hf.2.2).1
    (le_one_of_mem_localRingAtCenter C hres hv _ hf.2.2).2 hf.2.1

lemma hasCenter_localRingAtCenter (hB : SubalgebraSpecProperties k) : η'.HasCenterOn (localRingAtCenter C hres hv) := by
  refine ⟨fun f hf => (le_one_of_mem_localRingAtCenter C hres hv f hf).1, fun f hf => ⟨(le_one_of_mem_localRingAtCenter C hres hv f hf).2, ?_⟩⟩
  constructor
  · intro hlt hU
    rw [apply_eq_one_of_isUnitIn_localRingAtCenter C hres hv hU] at hlt; exact lt_irrefl _ hlt
  · intro hnU
    by_contra hge
    have h1 : η'.v f = 1 := le_antisymm (le_one_of_mem_localRingAtCenter C hres hv f hf).2 (not_lt.1 hge)
    apply hnU
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf
    have hb1 := apply_eq_one_of_isUnitIn_localRingAtCenter C hres hv hbU
    have hbR := (le_one_of_mem_localRingAtCenter C hres hv b hbU.1).1
    have haR := (le_one_of_mem_adjoinVars C hres hv a ha).1
    have hbi := (le_one_of_mem_localRingAtCenter C hres hv _ hbU.2.2).1
    have : η'.v (a / b) = η'.v a * η'.v b⁻¹ := by rw [div_eq_mul_inv, η'.mul a haR _ hbi]
    have hbinv : η'.v b⁻¹ = 1 := by
      have := apply_mul_apply_inv_eq_one_of_isUnitIn η' ⟨hbR, hbU.2.1, hbi⟩; rw [hb1, one_mul] at this; exact this
    rw [this, hbinv, mul_one] at h1
    have haU := isUnitIn_localRingAtCenter_of_apply_eq_one C hres hv ha h1
    refine ⟨hf, ?_, ?_⟩
    · exact div_ne_zero haU.2.1 hbU.2.1
    · rw [inv_div, div_eq_mul_inv]; exact Subalgebra.mul_mem _ hbU.1 haU.2.2

lemma mem_nonUnitsIn_localRingAtCenter_iff (hB : SubalgebraSpecProperties k) (f : K') : f ∈ nonUnitsIn (localRingAtCenter C hres hv) ↔ f ∈ localRingAtCenter C hres hv ∧ η'.v f < 1 := by
  constructor
  · rintro ⟨hf, hn⟩; exact ⟨hf, ((hasCenter_localRingAtCenter C hres hv hB).2 f hf).2.2 hn⟩
  · rintro ⟨hf, hlt⟩; exact ⟨hf, ((hasCenter_localRingAtCenter C hres hv hB).2 f hf).2.1 hlt⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter

end LocalRingAtCenter

section BaseAdjoinVars

section LocalRingAtCenterNonUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R)
include hB hL

lemma mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn : ∀ x ∈ spanIn R (nonUnitsIn R), x ∈ nonUnitsIn R := fun x hx => by
  rwa [hB.nonU_add hL] at hx

lemma add_mem_nonUnitsIn {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) : x + y ∈ nonUnitsIn R :=
  mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn hB hL _ (Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))

lemma mul_mem_nonUnitsIn {x y : K} (hx : x ∈ R) (hy : y ∈ nonUnitsIn R) : x * y ∈ nonUnitsIn R := by
  have : (⟨x, hx⟩ : R) • y ∈ spanIn R (nonUnitsIn R) := Submodule.smul_mem _ _ (Submodule.subset_span hy)
  exact mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn hB hL _ this

lemma neg_mem_nonUnitsIn {y : K} (hy : y ∈ nonUnitsIn R) : -y ∈ nonUnitsIn R := by
  have := mul_mem_nonUnitsIn hB hL (R.neg_mem R.one_mem) hy
  simpa using this

lemma sub_mem_nonUnitsIn {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) : x - y ∈ nonUnitsIn R := by
  rw [sub_eq_add_neg]; exact add_mem_nonUnitsIn hB hL hx (neg_mem_nonUnitsIn hB hL hy)

lemma zero_mem_nonUnitsIn : (0 : K) ∈ nonUnitsIn R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

end

lemma zero_mem_spanIn {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    (0 : K) ∈ spanIn R S := (Submodule.span R S).zero_mem

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint k K} {η' : SeminormPoint k K'}
  (C : LogRegularLocalRing η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}
  (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) (hB : SubalgebraSpecProperties k)
include hres hv

lemma lt_one_of_mem_spanIn_vars : ∀ e ∈ spanIn (adjoinVars C i v) (Set.range v), e ∈ adjoinVars C i v ∧ η'.v e < 1 := by
  intro e he
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩), (hv a).2⟩
  | zero => exact ⟨(adjoinVars C i v).zero_mem, by rw [apply_zero]; norm_num⟩
  | add x y _ _ hx hy =>
    refine ⟨(adjoinVars C i v).add_mem hx.1 hy.1, ?_⟩
    exact lt_of_le_of_lt (η'.add x (le_one_of_mem_adjoinVars C hres hv x hx.1).1 y (le_one_of_mem_adjoinVars C hres hv y hy.1).1) (max_lt hx.2 hy.2)
  | smul a x _ hx =>
    refine ⟨(adjoinVars C i v).mul_mem a.2 hx.1, ?_⟩
    show η'.v ((a : K') * x) < 1
    rw [η'.mul _ (le_one_of_mem_adjoinVars C hres hv a a.2).1 x (le_one_of_mem_adjoinVars C hres hv x hx.1).1]
    calc η'.v a * η'.v x ≤ 1 * η'.v x := mul_le_mul_of_nonneg_right (le_one_of_mem_adjoinVars C hres hv a a.2).2 (η'.nonneg _)
      _ < 1 := by simpa using hx.2

omit hres hv in
lemma exists_sub_algHom_mem_spanIn_vars : ∀ b ∈ adjoinVars C i v, ∃ c ∈ C.R, b - i c ∈ spanIn (adjoinVars C i v) (Set.range v) := by
  intro b hb
  have hB' : ∀ x ∈ i '' (C.R : Set K), x ∈ adjoinVars C i v := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨c, hc, by rw [sub_self]; exact zero_mem_spanIn _ _⟩
    · refine ⟨0, C.R.zero_mem, ?_⟩
      simp only [map_zero, sub_zero]
      exact Submodule.subset_span ⟨a, rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap k K c, C.R.algebraMap_mem c, by rw [AlgHom.commutes, sub_self]; exact zero_mem_spanIn _ _⟩
  | add x y hx' hy' hx hy =>
    obtain ⟨c₁, hc₁, h₁⟩ := hx
    obtain ⟨c₂, hc₂, h₂⟩ := hy
    refine ⟨c₁ + c₂, C.R.add_mem hc₁ hc₂, ?_⟩
    have : x + y - i (c₁ + c₂) = (x - i c₁) + (y - i c₂) := by rw [map_add]; ring
    rw [this]; exact Submodule.add_mem _ h₁ h₂
  | mul x y hx' hy' hx hy =>
    obtain ⟨c₁, hc₁, h₁⟩ := hx
    obtain ⟨c₂, hc₂, h₂⟩ := hy
    refine ⟨c₁ * c₂, C.R.mul_mem hc₁ hc₂, ?_⟩
    have : x * y - i (c₁ * c₂) = y * (x - i c₁) + i c₁ * (y - i c₂) := by rw [map_mul]; ring
    rw [this]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ (⟨y, hy'⟩ : adjoinVars C i v) h₁
    · exact Submodule.smul_mem _ (⟨i c₁, hB' _ ⟨c₁, hc₁, rfl⟩⟩ : adjoinVars C i v) h₂

include hB

lemma isLocalSubalgebra_localRingAtCenter : IsLocalSubalgebra (localRingAtCenter C hres hv) := (hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).1

omit hB in
lemma algHom_mem_localRingAtCenter {c : K} (hc : c ∈ C.R) : i c ∈ localRingAtCenter C hres hv :=
  adjoinVars_le_localRingAtCenter C hres hv (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩))

lemma algHom_mem_nonUnitsIn_localRingAtCenter {c : K} (hc : c ∈ nonUnitsIn C.R) : i c ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
  rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB]
  refine ⟨algHom_mem_localRingAtCenter C hres hv hc.1, ?_⟩
  rw [← hres.2]; exact ((C.cen.2 c hc.1).2).2 hc.2

omit hB in
lemma isUnitIn_algHom_localRingAtCenter {c : K} (hc : IsUnitIn C.R c) : IsUnitIn (localRingAtCenter C hres hv) (i c) := by
  refine ⟨algHom_mem_localRingAtCenter C hres hv hc.1, by simpa using hc.2.1, ?_⟩
  rw [← map_inv₀]; exact algHom_mem_localRingAtCenter C hres hv hc.2.2

lemma mem_nonUnitsIn_of_mem_spanIn_vars {e : K'} (he : e ∈ spanIn (adjoinVars C i v) (Set.range v)) : e ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
  rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB]
  exact ⟨adjoinVars_le_localRingAtCenter C hres hv (lt_one_of_mem_spanIn_vars C hres hv e he).1, (lt_one_of_mem_spanIn_vars C hres hv e he).2⟩

lemma exists_sub_algHom_mem_nonUnitsIn : ∀ f ∈ localRingAtCenter C hres hv, ∃ r ∈ C.R, f - i r ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
  intro f hf
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf
  obtain ⟨ca, hca, hea⟩ := exists_sub_algHom_mem_spanIn_vars C a ha
  obtain ⟨cb, hcb, heb⟩ := exists_sub_algHom_mem_spanIn_vars C b hb
  have hea' := mem_nonUnitsIn_of_mem_spanIn_vars C hres hv hB hea
  have heb' := mem_nonUnitsIn_of_mem_spanIn_vars C hres hv hB heb
  have hicb : IsUnitIn (localRingAtCenter C hres hv) (i cb) := by
    rcases hL (i cb) (algHom_mem_localRingAtCenter C hres hv hcb) with h | h
    · exact h
    · by_contra hn
      have h1 : i cb ∈ nonUnitsIn (localRingAtCenter C hres hv) := ⟨algHom_mem_localRingAtCenter C hres hv hcb, hn⟩
      have : b = (b - i cb) + i cb := by ring
      have h2 := (add_mem_nonUnitsIn hB hL heb' h1).2
      rw [← this] at h2
      exact h2 hbU
  have hcbU : IsUnitIn C.R cb := by
    have h1 := apply_eq_one_of_isUnitIn_localRingAtCenter C hres hv hicb
    rw [← hres.2] at h1
    by_contra hn
    have := ((C.cen.2 cb hcb).2).2 hn
    rw [h1] at this; exact lt_irrefl _ this
  refine ⟨ca * cb⁻¹, C.R.mul_mem hca hcbU.2.2, ?_⟩
  have hbi : b⁻¹ ∈ localRingAtCenter C hres hv := hbU.2.2
  have hcbi : (i cb)⁻¹ ∈ localRingAtCenter C hres hv := hicb.2.2
  have heq : a / b - i (ca * cb⁻¹) = b⁻¹ * (a - i ca) + (i ca * (b⁻¹ * (i cb)⁻¹)) * (-(b - i cb)) := by
    rw [map_mul, map_inv₀]
    field_simp [hbU.2.1, hicb.2.1]
    ring
  rw [heq]
  refine add_mem_nonUnitsIn hB hL (mul_mem_nonUnitsIn hB hL hbi hea') (mul_mem_nonUnitsIn hB hL ?_ (neg_mem_nonUnitsIn hB hL heb'))
  exact (localRingAtCenter C hres hv).mul_mem (algHom_mem_localRingAtCenter C hres hv hca) ((localRingAtCenter C hres hv).mul_mem hbi hcbi)

omit hB in
lemma algHom_mem_spanIn_image {S : Set K} {c : K} (hc : c ∈ spanIn C.R S) : i c ∈ spanIn (localRingAtCenter C hres hv) (i '' S) := by
  induction hc using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem_spanIn _ _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : i (a • x) = (⟨i a, algHom_mem_localRingAtCenter C hres hv a.2⟩ : localRingAtCenter C hres hv) • i x := by
      show i ((a : K) * x) = i a * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

omit hB in
lemma mem_spanIn_localRingAtCenter_of_mem_spanIn {S : Set K'} {e : K'} (he : e ∈ spanIn (adjoinVars C i v) S) : e ∈ spanIn (localRingAtCenter C hres hv) S := by
  induction he using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem_spanIn _ _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, adjoinVars_le_localRingAtCenter C hres hv a.2⟩ : localRingAtCenter C hres hv) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma nonUnitsIn_localRingAtCenter_eq_spanIn : nonUnitsIn (localRingAtCenter C hres hv) =
    spanIn (localRingAtCenter C hres hv) (Set.range (Fin.append (fun b => i (C.x b)) v) ∪ Set.range fun a => i (C.y a)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  set S := Set.range (Fin.append (fun b => i (C.x b)) v) ∪ Set.range fun a => i (C.y a) with hS
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf.1
    obtain ⟨ca, hca, hea⟩ := exists_sub_algHom_mem_spanIn_vars C a ha
    have haN : a ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
      have : a = b * (a / b) := by field_simp [hbU.2.1]
      rw [this]; exact mul_mem_nonUnitsIn hB hL hbU.1 hf
    have hicaN : i ca ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
      have : i ca = a - (a - i ca) := by ring
      rw [this]; exact sub_mem_nonUnitsIn hB hL haN (mem_nonUnitsIn_of_mem_spanIn_vars C hres hv hB hea)
    have hcaN : ca ∈ nonUnitsIn C.R := by
      rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB, ← hres.2] at hicaN
      exact ⟨hca, ((C.cen.2 ca hca).2).1 hicaN.2⟩
    have hS1 : i '' (Set.range C.x ∪ Set.range C.y) ⊆ S := by
      rintro z ⟨c, (⟨j, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl ⟨Fin.castAdd s j, by simp⟩
      · exact Or.inr ⟨j, rfl⟩
    have hS2 : Set.range v ⊆ S := by
      rintro z ⟨j, rfl⟩
      exact Or.inl ⟨Fin.natAdd C.r j, by simp⟩
    have h1 : i ca ∈ spanIn (localRingAtCenter C hres hv) S := by
      rw [C.maxl] at hcaN
      exact Submodule.span_mono hS1 (algHom_mem_spanIn_image C hres hv hcaN)
    have h2 : a - i ca ∈ spanIn (localRingAtCenter C hres hv) S := Submodule.span_mono hS2 (mem_spanIn_localRingAtCenter_of_mem_spanIn C hres hv hea)
    have h3 : a ∈ spanIn (localRingAtCenter C hres hv) S := by
      have : a = i ca + (a - i ca) := by ring
      rw [this]; exact Submodule.add_mem _ h1 h2
    have : a / b = (⟨b⁻¹, hbU.2.2⟩ : localRingAtCenter C hres hv) • a := by
      show a / b = b⁻¹ * a
      ring
    rw [this]; exact Submodule.smul_mem _ _ h3
  · intro hf
    refine mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn hB hL f (Submodule.span_mono ?_ hf)
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        refine algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB ?_
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, rfl⟩)
      · simp only [Fin.append_right]
        rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB]
        exact ⟨adjoinVars_le_localRingAtCenter C hres hv (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)), (hv a).2⟩
    · refine algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB ?_
      rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

lemma isResiduePBasisLift_localRingAtCenter : IsResiduePBasisLift (localRingAtCenter C hres hv) (fun l => i (C.W l)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  have he : ringExpChar K' = ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  have hp' : 1 < ringExpChar K' := he ▸ C.dim.1
  obtain ⟨hpp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K' hp'
  have : Fact (ringExpChar K').Prime := ⟨hpp⟩
  have hrefl : ∀ c ∈ C.R, i c ∈ nonUnitsIn (localRingAtCenter C hres hv) → c ∈ nonUnitsIn C.R := fun c hc h => by
    rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB, ← hres.2] at h; exact ⟨hc, ((C.cen.2 c hc).2).1 h.2⟩
  have hres0 := C.res
  unfold IsResiduePBasisLift at hres0 ⊢
  rw [← he] at hres0
  obtain ⟨hW, h2, h3⟩ := hres0
  have hsum : ∀ c : (Fin C.d → Fin (ringExpChar K')) → K,
      i (∑ β, (∏ l, C.W l ^ (β l : ℕ)) * c β ^ ringExpChar K') =
        ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * i (c β) ^ ringExpChar K' := fun c => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  have hprod : ∀ β : Fin C.d → Fin (ringExpChar K'), (∏ l, i (C.W l) ^ (β l : ℕ)) ∈ localRingAtCenter C hres hv :=
    fun β => Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (algHom_mem_localRingAtCenter C hres hv (hW l)) _
  refine ⟨fun l => algHom_mem_localRingAtCenter C hres hv (hW l), fun f hf => ?_, fun c hc hs β => ?_⟩
  · obtain ⟨r, hr, hfr⟩ := exists_sub_algHom_mem_nonUnitsIn C hres hv hB f hf
    obtain ⟨c, hcR, hc⟩ := h2 r hr
    refine ⟨fun β => i (c β), fun β => algHom_mem_localRingAtCenter C hres hv (hcR β), ?_⟩
    have e : f - ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * i (c β) ^ ringExpChar K' =
        (f - i r) + i (r - ∑ β, (∏ l, C.W l ^ (β l : ℕ)) * c β ^ ringExpChar K') := by
      rw [map_sub, hsum]; ring
    rw [e]; exact add_mem_nonUnitsIn hB hL hfr (algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB hc)
  · choose r hr hcr using fun β => exists_sub_algHom_mem_nonUnitsIn C hres hv hB (c β) (hc β)
    obtain ⟨q, hq⟩ : ∃ q, ringExpChar K' = q + 1 := ⟨ringExpChar K' - 1, by omega⟩
    have hdiff : ∀ β, c β ^ ringExpChar K' - i (r β) ^ ringExpChar K' ∈ nonUnitsIn (localRingAtCenter C hres hv) := fun β => by
      rw [← sub_pow_char, hq, pow_succ]
      exact mul_mem_nonUnitsIn hB hL (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (hc β) (algHom_mem_localRingAtCenter C hres hv (hr β))) _) (hcr β)
    have hRsum : (∑ β, (∏ l, C.W l ^ (β l : ℕ)) * r β ^ ringExpChar K') ∈ C.R :=
      Subalgebra.sum_mem _ fun β _ => Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (hW l) _) (Subalgebra.pow_mem _ (hr β) _)
    have hs' : i (∑ β, (∏ l, C.W l ^ (β l : ℕ)) * r β ^ ringExpChar K') ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
      rw [hsum]
      have e : ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * i (r β) ^ ringExpChar K' =
          ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * c β ^ ringExpChar K' -
            ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * (c β ^ ringExpChar K' - i (r β) ^ ringExpChar K') := by
        rw [← Finset.sum_sub_distrib]; congr 1; funext β; ring
      rw [e]
      refine sub_mem_nonUnitsIn hB hL hs ?_
      exact Finset.sum_induction _ (· ∈ nonUnitsIn (localRingAtCenter C hres hv)) (fun x y hx hy => add_mem_nonUnitsIn hB hL hx hy)
        (zero_mem_nonUnitsIn hB hL) (fun β _ => mul_mem_nonUnitsIn hB hL (hprod β) (hdiff β))
    have hrN := h3 r hr (hrefl _ hRsum hs') β
    have e : c β = (c β - i (r β)) + i (r β) := by ring
    rw [e]; exact add_mem_nonUnitsIn hB hL (hcr β) (algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB hrN)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter

end LocalRingAtCenterNonUnits

section BaseAdjoinVars

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial_fin R n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (A₀ : Subalgebra k K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')

def baseAdjoinVars : Subalgebra k K' := Algebra.adjoin k (i '' (A₀ : Set K) ∪ Set.range v)

noncomputable def evalVarsHom : MvPolynomial (Fin s) A₀ →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp A₀.val.toRingHom) v

lemma evalVarsHom_injective (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalVarsHom A₀ i v) := by
  let ψ : A₀ →+* i.fieldRange := (i.toRingHom.comp A₀.val.toRingHom).codRestrict i.fieldRange.toSubfield
    (fun c => ⟨c, rfl⟩)
  have hψ : Function.Injective ψ := by
    intro a b h
    apply Subtype.ext
    have := congrArg (fun z : i.fieldRange => (z : K')) h
    simpa [ψ] using i.toRingHom.injective this
  have heq : ∀ p, evalVarsHom A₀ i v p = MvPolynomial.aeval v (MvPolynomial.map ψ p) := by
    intro p
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  intro p q h
  rw [heq, heq] at h
  exact MvPolynomial.map_injective ψ hψ (hv h)

lemma algHom_mem_baseAdjoinVars {c : K} (hc : c ∈ A₀) : i c ∈ baseAdjoinVars A₀ i v := Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)
lemma var_mem_baseAdjoinVars (a : Fin s) : v a ∈ baseAdjoinVars A₀ i v := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

lemma mem_baseAdjoinVars_iff_exists_evalVarsHom (x : K') : x ∈ baseAdjoinVars A₀ i v ↔ ∃ p, evalVarsHom A₀ i v p = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C ⟨c, hc⟩, by simp [evalVarsHom]⟩
      · exact ⟨MvPolynomial.X a, by simp [evalVarsHom]⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap k A₀ c), by simp [evalVarsHom]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => simpa [evalVarsHom] using algHom_mem_baseAdjoinVars A₀ i v a.2
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      simpa [evalVarsHom] using var_mem_baseAdjoinVars A₀ i v j
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (A₀ : Subalgebra k K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')

lemma exists_mul_mem_baseAdjoinVars_of_mem_adjoin (P : K → Prop) (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) (hA : ∀ a, P a → a ∈ A₀)
    (S : Set K) (hS : ∀ y ∈ S, ∃ d, P d ∧ d * y ∈ A₀) :
    ∀ x ∈ Algebra.adjoin k (i '' S ∪ Set.range v), ∃ d, P d ∧ i d * x ∈ baseAdjoinVars A₀ i v := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨d, hd, hdy⟩ := hS y hy
      exact ⟨d, hd, by rw [← map_mul]; exact algHom_mem_baseAdjoinVars A₀ i v hdy⟩
    · exact ⟨1, h1, by rw [map_one, one_mul]; exact var_mem_baseAdjoinVars A₀ i v a⟩
  | algebraMap c => exact ⟨1, h1, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx⟩ := hx; obtain ⟨d₂, hd₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hmul _ _ hd₁ hd₂, ?_⟩
    have : i (d₁ * d₂) * (x + y) = i d₂ * (i d₁ * x) + i d₁ * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (algHom_mem_baseAdjoinVars A₀ i v (hA _ hd₂)) hx)
      (Subalgebra.mul_mem _ (algHom_mem_baseAdjoinVars A₀ i v (hA _ hd₁)) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx⟩ := hx; obtain ⟨d₂, hd₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hmul _ _ hd₁ hd₂, ?_⟩
    have : i (d₁ * d₂) * (x * y) = (i d₁ * x) * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]; exact Subalgebra.mul_mem _ hx hy

lemma exists_eq_div_of_mem_baseAdjoinVars (hA₀ : GlobalPresentations.IsAffineChart A₀) (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : K', ∃ a ∈ baseAdjoinVars A₀ i v, ∃ b ∈ baseAdjoinVars A₀ i v, b ≠ 0 ∧ x = a / b := by
  have hcd := exists_mul_mem_baseAdjoinVars_of_mem_adjoin A₀ i v (fun d => d ∈ A₀ ∧ d ≠ 0) ⟨A₀.one_mem, one_ne_zero⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩) (fun a ha => ha.1) Set.univ
    (fun y _ => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₀.2.1 y
      exact ⟨b, ⟨hb, hb0⟩, by field_simp; exact ha⟩)
  rw [Set.image_univ] at hcd
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases ht0 : t = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [ht0]⟩
  obtain ⟨d₁, hd₁, h₁⟩ := hcd r hr
  obtain ⟨d₂, hd₂, h₂⟩ := hcd t ht
  have hi1 : i d₁ ≠ 0 := by simpa using hd₁.2
  have hi2 : i d₂ ≠ 0 := by simpa using hd₂.2
  refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (algHom_mem_baseAdjoinVars A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * t), Subalgebra.mul_mem _ (algHom_mem_baseAdjoinVars A₀ i v hd₁.1) h₂, by simp [hi1, hi2, ht0], ?_⟩
  field_simp

lemma baseAdjoinVars_fg (hA₀ : A₀.FG) : (baseAdjoinVars A₀ i v).FG := by
  classical
  obtain ⟨S₀, hS₀⟩ := hA₀
  refine ⟨S₀.image i ∪ Finset.univ.image v, ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
    rcases hz with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · exact algHom_mem_baseAdjoinVars A₀ i v (hS₀ ▸ Algebra.subset_adjoin hc)
    · exact var_mem_baseAdjoinVars A₀ i v a
  · unfold baseAdjoinVars
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨c, hc, rfl⟩ | ⟨a, rfl⟩)
    · have hc' : c ∈ Algebra.adjoin k (S₀ : Set K) := by rw [hS₀]; exact hc
      have : i c ∈ (Algebra.adjoin k (S₀ : Set K)).map i := ⟨c, hc', rfl⟩
      rw [AlgHom.map_adjoin] at this
      refine Algebra.adjoin_mono ?_ this
      intro w hw
      simp only [Finset.coe_union, Finset.coe_image]
      exact Or.inl hw
    · refine Algebra.subset_adjoin ?_
      simp
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isNormal_baseAdjoinVars (hB : SubalgebraSpecProperties k) (A₀ : Subalgebra k K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')
    (hA₀ : GlobalPresentations.IsAffineChart A₀) (hV : IsPureTranscendentalBy i v) : IsNormal (baseAdjoinVars A₀ i v) := by
  haveI : IsIntegrallyClosed A₀ := (hB.chart hA₀).2.2.1
  haveI := isIntegrallyClosed_mvPolynomial_fin A₀ s
  let f : MvPolynomial (Fin s) A₀ →+* baseAdjoinVars A₀ i v :=
    (evalVarsHom A₀ i v).codRestrict (baseAdjoinVars A₀ i v) (fun p => (mem_baseAdjoinVars_iff_exists_evalVarsHom A₀ i v _).2 ⟨p, rfl⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      apply evalVarsHom_injective A₀ i v hV.1
      have := congrArg (fun z : baseAdjoinVars A₀ i v => (z : K')) h
      simpa [f] using this
    · rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := (mem_baseAdjoinVars_iff_exists_evalVarsHom A₀ i v x).1 hx
      exact ⟨p, rfl⟩
  haveI : IsIntegrallyClosed (baseAdjoinVars A₀ i v) := IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hbij)
  haveI : IsFractionRing (baseAdjoinVars A₀ i v) K' := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_eq_div_of_mem_baseAdjoinVars A₀ i v hA₀ hV.2 z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K')).1 hx
  exact y.2

lemma isAffineChart_baseAdjoinVars (hB : SubalgebraSpecProperties k) (A₀ : Subalgebra k K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')
    (hA₀ : GlobalPresentations.IsAffineChart A₀) (hV : IsPureTranscendentalBy i v) : GlobalPresentations.IsAffineChart (baseAdjoinVars A₀ i v) :=
  ⟨baseAdjoinVars_fg A₀ i v hA₀.1, exists_eq_div_of_mem_baseAdjoinVars A₀ i v hA₀ hV.2, isNormal_baseAdjoinVars hB A₀ i v hA₀ hV⟩
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint k K} {η' : SeminormPoint k K'}
  (C : LogRegularLocalRing η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}
  (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) (hB : SubalgebraSpecProperties k)

include hB in
lemma isPoint_localRingAtCenter (hV : IsPureTranscendentalBy i v) : IsPoint (localRingAtCenter C hres hv) := by
  obtain ⟨A₀, hA₀, hRA₀⟩ := C.pt
  have hA₀R : A₀ ≤ C.R := ((hB.spec_iff.1 hRA₀).2).1
  have hloc₀ := ((hB.spec_iff.1 hRA₀).2).2
  have hAvR : baseAdjoinVars A₀ i v ≤ localRingAtCenter C hres hv := by
    refine le_trans ?_ (adjoinVars_le_localRingAtCenter C hres hv)
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hA₀R))
  have hcd := exists_mul_mem_baseAdjoinVars_of_mem_adjoin A₀ i v (fun d => d ∈ A₀ ∧ IsUnitIn C.R d) ⟨A₀.one_mem, C.R.one_mem, one_ne_zero, by simp [C.R.one_mem]⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, C.R.mul_mem ha.2.1 hb.2.1, mul_ne_zero ha.2.2.1 hb.2.2.1,
      by rw [mul_inv]; exact C.R.mul_mem ha.2.2.2 hb.2.2.2⟩) (fun a ha => ha.1) (C.R : Set K)
    (fun y hy => by
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc₀ y hy
      exact ⟨b, ⟨hb, hbU⟩, by field_simp [hbU.2.1]; exact ha⟩)
  refine ⟨baseAdjoinVars A₀ i v, isAffineChart_baseAdjoinVars hB A₀ i v hA₀ hV, hB.spec_iff.2 ⟨isLocalSubalgebra_localRingAtCenter C hres hv hB, hAvR, fun f hf => ?_⟩⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf
  obtain ⟨d₁, hd₁, h₁⟩ := hcd a ha
  obtain ⟨d₂, hd₂, h₂⟩ := hcd b hb
  have u₁ := isUnitIn_algHom_localRingAtCenter C hres hv hd₁.2
  have u₂ := isUnitIn_algHom_localRingAtCenter C hres hv hd₂.2
  refine ⟨i d₂ * (i d₁ * a), Subalgebra.mul_mem _ (algHom_mem_baseAdjoinVars A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * b), Subalgebra.mul_mem _ (algHom_mem_baseAdjoinVars A₀ i v hd₁.1) h₂, ?_, ?_⟩
  · refine ⟨(localRingAtCenter C hres hv).mul_mem u₁.1 ((localRingAtCenter C hres hv).mul_mem u₂.1 hbU.1),
      mul_ne_zero u₁.2.1 (mul_ne_zero u₂.2.1 hbU.2.1), ?_⟩
    rw [mul_inv, mul_inv]
    exact (localRingAtCenter C hres hv).mul_mem u₁.2.2 ((localRingAtCenter C hres hv).mul_mem u₂.2.2 hbU.2.2)
  · field_simp [u₁.2.1, u₂.2.1, hbU.2.1]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter

end BaseAdjoinVars

end BaseAdjoinVars

section TranscendenceDegreeAdd

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem trdeg_eq_add_of_isPureTranscendentalBy {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') (hV : IsPureTranscendentalBy i v) :
    Algebra.trdeg k K' = Algebra.trdeg k K + s := by
  set L := i.fieldRange with hL
  have h1 : Algebra.trdeg k L = Algebra.trdeg k K := (AlgEquiv.ofInjectiveField i).trdeg_eq.symm
  have hmem : ∀ x : K', x ∈ IntermediateField.adjoin L (Set.range v) := by
    intro x
    have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
    have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
        (IntermediateField.adjoin L (Set.range v)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (⟨y, rfl⟩ | ⟨a, rfl⟩)
      · exact (IntermediateField.adjoin L (Set.range v)).algebraMap_mem (⟨i y, y, rfl⟩ : L)
      · exact IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
    exact hle hx
  have halg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range v)) K' := by
    constructor
    intro x
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hmem x)
    by_cases ht0 : t = 0
    · rw [ht0, div_zero]; exact isAlgebraic_zero
    refine ⟨Polynomial.C (⟨t, ht⟩ : Algebra.adjoin L (Set.range v)) * Polynomial.X -
      Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => AddMonoidAlgebra.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simp at this
      exact ht0 (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show t * (r / t) - r = 0
      field_simp; ring
  have hT : IsTranscendenceBasis L v := hV.1.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have h2 : Algebra.trdeg L K' = s := by
    have := hT.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  rw [← trdeg_add_eq k L (A := K'), h1, h2]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter

end TranscendenceDegreeAdd

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem LocalRingAtCenter.exists_logRegularLocalRing_adjoin_vars (hB : SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K']
    {η : SeminormPoint k K} {η' : SeminormPoint k K'} (C : LogRegularLocalRing η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPureTranscendentalBy i v → IsRestriction i η' η → (∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : LogRegularLocalRing η') (hr : C'.r = C.r + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = Fin.append (fun b => i (C.x b)) v (Fin.cast hr a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a)) := by
  intro K _ _ K' _ _ η η' C i s v hV hres hv
  let C' : LogRegularLocalRing η' :=
    { r := C.r + s, c := C.c, d := C.d, R := LocalRingAtCenter.localRingAtCenter C hres hv,
      x := Fin.append (fun b => i (C.x b)) v, y := fun a => i (C.y a), W := fun a => i (C.W a),
      pt := LocalRingAtCenter.isPoint_localRingAtCenter C hres hv hB hV
      cen := LocalRingAtCenter.hasCenter_localRingAtCenter C hres hv hB
      x_ne := fun j => by
        refine Fin.addCases (fun b => ?_) (fun a => ?_) j
        · simp only [Fin.append_left]; exact (map_ne_zero i).2 (C.x_ne b)
        · simp only [Fin.append_right]; exact (hv a).1.2.1
      maxl := LocalRingAtCenter.nonUnitsIn_localRingAtCenter_eq_spanIn C hres hv hB
      res := LocalRingAtCenter.isResiduePBasisLift_localRingAtCenter C hres hv hB
      dim := by
        have hess : ∀ {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L}, IsPoint R →
            Algebra.EssFiniteType k L := fun {L _ _ R} h => by
          obtain ⟨A, hA, -⟩ := h; exact Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hA.1 hA.2.1
        haveI := hess C.pt
        haveI := hess (LocalRingAtCenter.isPoint_localRingAtCenter C hres hv hB hV)
        have e : Algebra.trdeg k K' = ((s : ℕ) : Cardinal) + Algebra.trdeg k K := by
          rw [LocalRingAtCenter.trdeg_eq_add_of_isPureTranscendentalBy i v hV, add_comm]
        have := ((Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add e).2 C.dim
        rwa [show s + (C.r + C.c + C.d) = C.r + s + C.c + C.d by ring] at this }
  refine ⟨C', rfl, rfl, rfl, (hB.spec_iff.1 (LocalRingAtCenter.localRingAtCenter_mem_spec C hres hv)).2, fun a => by simp [C'],
    fun a => by simp [C'], fun a => by simp [C']⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
