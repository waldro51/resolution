module

public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms

@[expose] public section

section HomogeneousParts

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.GradingProperties
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

def homogeneousPart (G : Desingularization.LogRegularModels.TorusGrading k K j) (P : Submodule k K) : Submodule k K := ⨆ l, G.pc l ⊓ P

theorem eq_zero_of_sum_component_eq_zero (G : Desingularization.LogRegularModels.TorusGrading k K j) (u : Finset (Fin j → ℤ)) (e : (Fin j → ℤ) → K)
    (he : ∀ l ∈ u, e l ∈ G.pc l) (hs0 : ∑ l ∈ u, e l = 0) : ∀ l ∈ u, e l = 0 := by
  classical
  intro l hl
  have h1 : e l = -∑ m ∈ u.erase l, e m := by
    rw [← Finset.add_sum_erase u e hl] at hs0
    exact eq_neg_of_add_eq_zero_left hs0
  have h2 : e l ∈ ⨆ (m) (_ : m ≠ l), G.pc m := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm => ?_)
    have hml : m ≠ l := Finset.ne_of_mem_erase hm
    exact (le_iSup₂ (f := fun m (_ : m ≠ l) => G.pc m) m hml) (he m (Finset.mem_of_mem_erase hm))
  exact Submodule.disjoint_def.mp (G.indep l) _ (he l hl) h2

theorem mem_homogeneousPart_of_mem_component (G : Desingularization.LogRegularModels.TorusGrading k K j) {P : Submodule k K} {l : Fin j → ℤ} {x : K} (h1 : x ∈ G.pc l)
    (h2 : x ∈ P) : x ∈ homogeneousPart G P :=
  (le_iSup (fun m => G.pc m ⊓ P) l) (Submodule.mem_inf.mpr ⟨h1, h2⟩)

theorem mul_mem_homogeneousPart (G : Desingularization.LogRegularModels.TorusGrading k K j) {P Q Z : Submodule k K}
    (h : ∀ x y, x ∈ P → y ∈ Q → x * y ∈ Z) {x y : K} (hx : x ∈ homogeneousPart G P) (hy : y ∈ homogeneousPart G Q) :
    x * y ∈ homogeneousPart G Z := by
  unfold homogeneousPart at hx hy
  refine Submodule.iSup_induction (motive := fun x => x * y ∈ homogeneousPart G Z) _ hx ?_ (by simp) ?_
  · intro l x hx
    refine Submodule.iSup_induction (motive := fun y => x * y ∈ homogeneousPart G Z) _ hy ?_ (by simp) ?_
    · intro l' y hy
      exact mem_homogeneousPart_of_mem_component G (G.mul l l' x y (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hy).1)
        (h x y (Submodule.mem_inf.mp hx).2 (Submodule.mem_inf.mp hy).2)
    · intro y y' h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro x x' h1 h2; rw [add_mul]; exact add_mem h1 h2

theorem exists_eq_sum_component_of_mem_homogeneousPart (G : Desingularization.LogRegularModels.TorusGrading k K j) {P : Submodule k K} {x : K} (hx : x ∈ homogeneousPart G P) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ P) ∧
      (∀ l ∉ s, c l = 0) ∧ x = ∑ l ∈ s, c l := by
  unfold homogeneousPart at hx
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
  exact ⟨f.support, f, fun l => Submodule.mem_inf.mp (hf l),
    fun l hl => Finsupp.notMem_support_iff.mp hl, rfl⟩

theorem component_mem_of_sum_mem (G : Desingularization.LogRegularModels.TorusGrading k K j) {N : Submodule k K} (hN : N ≤ homogeneousPart G N)
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ l, c l ∈ G.pc l)
    (hy : (∑ l ∈ s, c l) ∈ N) : ∀ l ∈ s, c l ∈ N := by
  classical
  obtain ⟨t, d, hd, hd0, hsum⟩ := exists_eq_sum_component_of_mem_homogeneousPart G (hN hy)
  have key := eq_zero_of_sum_component_eq_zero G (s ∪ t) (fun l => (if l ∈ s then c l else 0) - d l)
    (fun l _ => Submodule.sub_mem _ (by split_ifs; exact hc l; exact Submodule.zero_mem _) (hd l).1)
    (by
      have h2 : ∑ l ∈ s ∪ t, d l = ∑ l ∈ t, d l :=
        (Finset.sum_subset Finset.subset_union_right fun l _ hl => hd0 l hl).symm
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left, h2, ← hsum,
        sub_self])
  intro l hl
  have := key l (Finset.mem_union_left _ hl)
  simp only [hl, if_true, sub_eq_zero] at this
  rw [this]; exact (hd l).2

theorem span_le_homogeneousPart (G : Desingularization.LogRegularModels.TorusGrading k K j) {A : Subalgebra k K} {S : Set K} (hA : G.IsInvariant A)
    (hS : ∀ f ∈ S, IsHomogeneous G f) :
    (Submodule.span A S).restrictScalars k ≤ homogeneousPart G ((Submodule.span A S).restrictScalars k) := by
  intro x hx
  rw [Submodule.restrictScalars_mem] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl⟩ := hS x hx
    exact mem_homogeneousPart_of_mem_component G hl (Submodule.subset_span hx)
  | zero => exact zero_mem _
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ h =>
    have ha : (a : K) ∈ homogeneousPart G (Subalgebra.toSubmodule A) := hA a.2
    have := mul_mem_homogeneousPart G (P := Subalgebra.toSubmodule A)
      (Q := (Submodule.span A S).restrictScalars k) (Z := (Submodule.span A S).restrictScalars k)
      (fun x y hx hy => by
        have := Submodule.smul_mem (Submodule.span A S) (⟨x, hx⟩ : A) hy
        simpa [Subalgebra.smul_def] using this) ha h
    simpa [Subalgebra.smul_def] using this

theorem exists_finite_isHomogeneous_adjoin_eq (G : Desingularization.LogRegularModels.TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsInvariant A) (hfg : A.FG) :
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin k T := by
  classical
  obtain ⟨t, ht⟩ := hfg
  have hmem : ∀ x : t, (x : K) ∈ Subalgebra.toSubmodule A := fun x => by
    rw [Subalgebra.mem_toSubmodule, ← ht]; exact Algebra.subset_adjoin x.2
  choose s c hc _ hsum using fun x : t => exists_eq_sum_component_of_mem_homogeneousPart G (hA (hmem x))
  refine ⟨⋃ x : t, (fun l => c x l) '' (s x : Set _),
    Set.finite_iUnion fun x => (s x).finite_toSet.image _, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_iUnion, Set.mem_image] at hf
    obtain ⟨x, l, -, rfl⟩ := hf
    exact ⟨l, (hc x l).1⟩
  · apply le_antisymm
    · rw [← ht, Algebra.adjoin_le_iff]
      intro x hx
      rw [show x = _ from hsum ⟨x, hx⟩]
      exact Subalgebra.sum_mem _ fun l hl =>
        Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨⟨x, hx⟩, l, hl, rfl⟩)
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Set.mem_iUnion, Set.mem_image] at hf
      obtain ⟨x, l, -, rfl⟩ := hf
      exact (hc x l).2

theorem isInvariant_adjoin_union (G : Desingularization.LogRegularModels.TorusGrading k K j) {A : Subalgebra k K} {S : Set K} (hA : G.IsInvariant A)
    (hS : ∀ f ∈ S, IsHomogeneous G f) : G.IsInvariant (Algebra.adjoin k ((A : Set K) ∪ S)) := by
  intro x hx
  change x ∈ homogeneousPart G _
  rw [Subalgebra.mem_toSubmodule] at hx
  have hAB : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule (Algebra.adjoin k ((A : Set K) ∪ S)) :=
    fun y hy => (Algebra.subset_adjoin (Or.inl hy) : y ∈ Algebra.adjoin k ((A : Set K) ∪ S))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact (iSup_mono fun l => inf_le_inf_left _ hAB) (hA hx)
    · obtain ⟨l, hl⟩ := hS x hx
      exact mem_homogeneousPart_of_mem_component G hl (Algebra.subset_adjoin (Or.inr hx))
  | algebraMap r =>
    have : algebraMap k K r ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r G.one
    exact mem_homogeneousPart_of_mem_component G this (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_homogeneousPart G (fun x y hx hy => Subalgebra.mul_mem _ hx hy) h1 h2

theorem exists_eq_sum_component_of_mem {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {x : K}
    (hA : G.IsInvariant A) (hx : x ∈ A) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l := by
  obtain ⟨s, c, hc, -, h⟩ := exists_eq_sum_component_of_mem_homogeneousPart G (hA hx)
  exact ⟨s, c, hc, h⟩

theorem component_mem_spanIn_of_sum_mem {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hA : G.IsInvariant A) (hS : ∀ f ∈ S, IsHomogeneous G f)
    (hc : ∀ l, c l ∈ G.pc l) (h : (∑ l ∈ s, c l) ∈ Desingularization.LogRegularModels.spanIn A S) : ∀ l ∈ s, c l ∈ Desingularization.LogRegularModels.spanIn A S :=
  component_mem_of_sum_mem G (span_le_homogeneousPart G hA hS) s c hc h

end Desingularization.LogResolution.BirationalAlgebra.GradingProperties

end HomogeneousParts

section GradedCharts

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.GradingProperties
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isHomogeneous_one (G : Desingularization.LogRegularModels.TorusGrading k K j) : IsHomogeneous G 1 := ⟨0, G.one⟩

theorem isHomogeneous_mul {G : Desingularization.LogRegularModels.TorusGrading k K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨l + m, G.mul l m a b hl hm⟩

theorem isHomogeneous_inv {G : Desingularization.LogRegularModels.TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) : IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨-l, G.inv l a hl⟩

theorem isHomogeneous_pow {G : Desingularization.LogRegularModels.TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) (n : ℕ) : IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => simpa using isHomogeneous_one G
  | succ n ih =>
    rw [pow_succ]
    exact isHomogeneous_mul ih ha

theorem isHomogeneous_prod {G : Desingularization.LogRegularModels.TorusGrading k K j} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsHomogeneous G (f i)) :
    IsHomogeneous G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one G
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHomogeneous_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_spanIn_singleton_one_iff {R : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {1} ↔ x ∈ R := by
  show x ∈ Submodule.span R {(1 : K)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Subalgebra.smul_def]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem sum_mem_nonUnits (hB : LocalizationAxioms k) {R : Subalgebra k K} (hR : IsLocalSubring R) {ι : Type*} (s : Finset ι)
    (c : ι → K) (h : ∀ i ∈ s, c i ∈ Desingularization.LogRegularModels.nonUnits R) : (∑ i ∈ s, c i) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [← hB.nonU_add hR]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (h i hi)

theorem isInvariant_away (G : Desingularization.LogRegularModels.TorusGrading k K j) {A : Subalgebra k K} {f : K} (hA : G.IsInvariant A) (hf : IsHomogeneous G f) :
    G.IsInvariant (away A f) :=
  isInvariant_adjoin_union G hA (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_inv hf)

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem away_le_of_inv_mem {A C : Subalgebra k K} {f : K} (h1 : A ≤ C) (h2 : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h1 (Set.singleton_subset_iff.mpr h2))

end

theorem exists_isHomogeneous_isUnitIn_mul_mem_spanIn (hB : LocalizationAxioms k) {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j}
    {A R : Subalgebra k K} {S : Set K} {x : K}
    (hA : G.IsInvariant A) (hR : R ∈ Desingularization.LogRegularModels.spec A) (hS : ∀ f ∈ S, IsHomogeneous G f) (hx : IsHomogeneous G x) (hxS : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ h * x ∈ Desingularization.LogRegularModels.spanIn A S := by
  classical
  obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR
  obtain ⟨b, hbA, hbU, hbx⟩ := (hB.span_loc hlocof).mp hxS
  obtain ⟨s, c, hc, hbs⟩ := exists_eq_sum_component_of_mem hA hbA
  obtain ⟨m, hm⟩ := hx
  have hcomp : ∀ l ∈ s, c l * x ∈ Desingularization.LogRegularModels.spanIn A S := by
    have key := component_mem_spanIn_of_sum_mem (s.image (· + m)) (fun n => c (n - m) * x) hA hS
      (fun n => by
        have := G.mul (n - m) m _ x (hc (n - m)).1 hm
        rwa [sub_add_cancel] at this)
      (by
        rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
        simp only [add_sub_cancel_right]
        rw [← Finset.sum_mul, ← hbs]
        exact hbx)
    intro l hl
    have := key (l + m) (Finset.mem_image_of_mem _ hl)
    simpa only [add_sub_cancel_right] using this
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hnon : ∀ l ∈ s, c l ∈ Desingularization.LogRegularModels.nonUnits R := fun l hl =>
    ⟨hlocof.1 (hc l).2, fun hU => hno (c l) (hc l).2 ⟨l, (hc l).1⟩ hU (hcomp l hl)⟩
  have := sum_mem_nonUnits hB hloc s c hnon
  rw [← hbs] at this
  exact this.2 hbU

theorem exists_isHomogeneous_le_away (hB : LocalizationAxioms k) {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j}
    {A B R : Subalgebra k K} (hA : G.IsInvariant A) (hBi : G.IsInvariant B) (hfg : B.FG) (hR : R ∈ Desingularization.LogRegularModels.spec A)
    (hBR : B ≤ R) : ∃ f ∈ A, IsHomogeneous G f ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ B ≤ away A f := by
  classical
  obtain ⟨T, hT, hTh, hBT⟩ := exists_finite_isHomogeneous_adjoin_eq G hBi hfg
  have hone : ∀ g ∈ ({1} : Set K), IsHomogeneous G g := fun g hg => by
    rw [Set.mem_singleton_iff.mp hg]
    exact isHomogeneous_one G
  have key : ∀ t ∈ T, ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ h * t ∈ A := by
    intro t ht
    have htR : t ∈ R := hBR (by rw [hBT]; exact Algebra.subset_adjoin ht)
    obtain ⟨h, hA', hh, hU, hmem⟩ := exists_isHomogeneous_isUnitIn_mul_mem_spanIn hB hA hR hone (hTh t ht) (mem_spanIn_singleton_one_iff.mpr htR)
    exact ⟨h, hA', hh, hU, mem_spanIn_singleton_one_iff.mp hmem⟩
  choose! hf hfA hfh hfU hft using key
  have hfA' : (∏ t ∈ hT.toFinset, hf t) ∈ A :=
    Subalgebra.prod_mem _ fun t ht => hfA t (hT.mem_toFinset.mp ht)
  have hfU' : Desingularization.LogRegularModels.IsUnitIn R (∏ t ∈ hT.toFinset, hf t) := isUnitIn_prod _ _ fun t ht => hfU t (hT.mem_toFinset.mp ht)
  refine ⟨_, hfA', isHomogeneous_prod _ _ fun t ht => hfh t (hT.mem_toFinset.mp ht), hfU', ?_⟩
  rw [hBT, Algebra.adjoin_le_iff]
  intro t ht
  refine (hB.mem_away hfA' hfU'.2.1).mpr ⟨1, ?_⟩
  have hmem : t ∈ hT.toFinset := hT.mem_toFinset.mpr ht
  rw [pow_one, ← Finset.mul_prod_erase _ _ hmem,
    show hf t * (∏ t' ∈ hT.toFinset.erase t, hf t') * t =
      (∏ t' ∈ hT.toFinset.erase t, hf t') * (hf t * t) by ring]
  exact A.mul_mem (Subalgebra.prod_mem _ fun t' ht' =>
    hfA t' (hT.mem_toFinset.mp (Finset.mem_of_mem_erase ht'))) (hft t ht)

theorem exists_away_eq_away_isInvariant (hB : LocalizationAxioms k) {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j}
    {A B R : Subalgebra k K} (hAc : Desingularization.LogRegularModels.IsAffineChart A) (hBc : Desingularization.LogRegularModels.IsAffineChart B) (hA : G.IsInvariant A) (hBi : G.IsInvariant B)
    (hRA : R ∈ Desingularization.LogRegularModels.spec A) (hRB : R ∈ Desingularization.LogRegularModels.spec B) :
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g ∧
      G.IsInvariant (away A f) := by
  have hAR : A ≤ R := (hB.spec_iff.mp hRA).2.1
  have hBR : B ≤ R := (hB.spec_iff.mp hRB).2.1
  obtain ⟨f1, hf1A, hf1h, hf1U, hB1⟩ := exists_isHomogeneous_le_away hB hA hBi hBc.1 hRA hBR
  obtain ⟨hA1c, -⟩ := hB.away_chart hAc hf1A hf1U.2.1
  have hA1R : away A f1 ≤ R := away_le_of_inv_mem hAR hf1U.2.2
  obtain ⟨g1, hg1B, hg1h, hg1U, h1B⟩ := exists_isHomogeneous_le_away hB hBi (isInvariant_away G hA hf1h) hA1c.1 hRB hA1R
  obtain ⟨n, hn⟩ := (hB.mem_away hf1A hf1U.2.1).mp (hB1 hg1B)
  have hf1 := hf1U.2.1
  have hg1 := hg1U.2.1
  refine ⟨f1 ^ (n + 1) * g1, ?_, g1, hg1B, isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h, hg1h,
    isUnitIn_mul (isUnitIn_pow hf1U _) hg1U, hg1U, ?_, isInvariant_away G hA (isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h)⟩
  · rw [pow_succ, mul_comm (f1 ^ n) f1, mul_assoc]
    exact A.mul_mem hf1A hn
  · apply le_antisymm
    · refine away_le_of_inv_mem ((le_away A f1).trans h1B) ?_
      rw [mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (h1B (inv_mem_away A f1)) _)
        (inv_mem_away B g1)
    · have hle : away A f1 ≤ away A (f1 ^ (n + 1) * g1) := by
        refine away_le_of_inv_mem (le_away _ _) ?_
        have : f1⁻¹ = (f1 ^ n * g1) * (f1 ^ (n + 1) * g1)⁻¹ := by field_simp; ring
        rw [this]
        exact Subalgebra.mul_mem _ (le_away _ _ hn) (inv_mem_away _ _)
      refine away_le_of_inv_mem (hB1.trans hle) ?_
      have : g1⁻¹ = f1 ^ (n + 1) * (f1 ^ (n + 1) * g1)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf1), one_mul]
      rw [this]
      exact Subalgebra.mul_mem _ (le_away _ _ (A.pow_mem hf1A _)) (inv_mem_away _ _)

theorem invariantInterClosed (hB : LocalizationAxioms k) : Desingularization.LogResolution.Patching.ResolutionConditions.InvariantInterClosed k := by
  intro K _ _ j G V V' hV hV' R hR
  obtain ⟨A, hAc, hAi, hRA, hAV⟩ := hV R hR.1
  obtain ⟨B, hBc, hBi, hRB, hBV⟩ := hV' R hR.2
  obtain ⟨f, hfA, g, hgB, -, -, hfU, hgU, heq, hinv⟩ := exists_away_eq_away_isInvariant hB hAc hBc hAi hBi hRA hRB
  obtain ⟨hCc, hCs⟩ := hB.away_chart hAc hfA hfU.2.1
  obtain ⟨-, hDs⟩ := hB.away_chart hBc hgB hgU.2.1
  refine ⟨away A f, hCc, hinv, by rw [hCs]; exact ⟨hRA, hfU⟩, fun R' hR' => ⟨?_, ?_⟩⟩
  · rw [hCs] at hR'
    exact hAV hR'.1
  · rw [heq, hDs] at hR'
    exact hBV hR'.1

end Desingularization.LogResolution.BirationalAlgebra.GradingProperties

namespace Desingularization.LogResolution.BirationalAlgebra
universe u
variable (k : Type u) [Field k]

theorem gradingProperties (hB : LocalizationAxioms k) : GradingProperties k where
  decomp := GradingProperties.exists_eq_sum_component_of_mem
  comp := GradingProperties.component_mem_spanIn_of_sum_mem
  gens := fun hA hfg => GradingProperties.exists_finite_isHomogeneous_adjoin_eq _ hA hfg
  adjoin := fun hA hS => GradingProperties.isInvariant_adjoin_union _ hA hS
  denom := GradingProperties.exists_isHomogeneous_isUnitIn_mul_mem_spanIn hB
  refine := GradingProperties.exists_away_eq_away_isInvariant hB
  spread := GradingProperties.exists_isHomogeneous_le_away hB
  interInv := GradingProperties.invariantInterClosed hB

end Desingularization.LogResolution.BirationalAlgebra

end GradedCharts
