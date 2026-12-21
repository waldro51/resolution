module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties

@[expose] public section

section HomogeneousSubmodule

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

def homogeneousSubmodule (G : TorusGrading k K j) (P : Submodule k K) : Submodule k K := ⨆ l, G.pc l ⊓ P

theorem component_eq_zero_of_sum_eq_zero (G : TorusGrading k K j) (u : Finset (Fin j → ℤ)) (e : (Fin j → ℤ) → K)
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

theorem mem_homogeneousSubmodule (G : TorusGrading k K j) {P : Submodule k K} {l : Fin j → ℤ} {x : K} (h1 : x ∈ G.pc l)
    (h2 : x ∈ P) : x ∈ homogeneousSubmodule G P :=
  (le_iSup (fun m => G.pc m ⊓ P) l) (Submodule.mem_inf.mpr ⟨h1, h2⟩)

theorem mul_mem_homogeneousSubmodule (G : TorusGrading k K j) {P Q Z : Submodule k K}
    (h : ∀ x y, x ∈ P → y ∈ Q → x * y ∈ Z) {x y : K} (hx : x ∈ homogeneousSubmodule G P) (hy : y ∈ homogeneousSubmodule G Q) :
    x * y ∈ homogeneousSubmodule G Z := by
  unfold homogeneousSubmodule at hx hy
  refine Submodule.iSup_induction (motive := fun x => x * y ∈ homogeneousSubmodule G Z) _ hx ?_ (by simp) ?_
  · intro l x hx
    refine Submodule.iSup_induction (motive := fun y => x * y ∈ homogeneousSubmodule G Z) _ hy ?_ (by simp) ?_
    · intro l' y hy
      exact mem_homogeneousSubmodule G (G.mul l l' x y (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hy).1)
        (h x y (Submodule.mem_inf.mp hx).2 (Submodule.mem_inf.mp hy).2)
    · intro y y' h1 h2
      rw [mul_add]
      exact add_mem h1 h2
  · intro x x' h1 h2
    rw [add_mul]
    exact add_mem h1 h2

theorem exists_sum_component_of_mem_homogeneousSubmodule (G : TorusGrading k K j) {P : Submodule k K} {x : K} (hx : x ∈ homogeneousSubmodule G P) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ P) ∧
      (∀ l ∉ s, c l = 0) ∧ x = ∑ l ∈ s, c l := by
  unfold homogeneousSubmodule at hx
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
  exact ⟨f.support, f, fun l => Submodule.mem_inf.mp (hf l),
    fun l hl => Finsupp.notMem_support_iff.mp hl, rfl⟩

theorem component_mem_of_le_homogeneousSubmodule (G : TorusGrading k K j) {N : Submodule k K} (hN : N ≤ homogeneousSubmodule G N)
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ l, c l ∈ G.pc l)
    (hy : (∑ l ∈ s, c l) ∈ N) : ∀ l ∈ s, c l ∈ N := by
  classical
  obtain ⟨t, d, hd, hd0, hsum⟩ := exists_sum_component_of_mem_homogeneousSubmodule G (hN hy)
  have key := component_eq_zero_of_sum_eq_zero G (s ∪ t) (fun l => (if l ∈ s then c l else 0) - d l)
    (fun l _ => Submodule.sub_mem _ (by split_ifs; exact hc l; exact Submodule.zero_mem _) (hd l).1)
    (by
      have h2 : ∑ l ∈ s ∪ t, d l = ∑ l ∈ t, d l :=
        (Finset.sum_subset Finset.subset_union_right fun l _ hl => hd0 l hl).symm
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left, h2, ← hsum,
        sub_self])
  intro l hl
  have := key l (Finset.mem_union_left _ hl)
  simp only [hl, if_true, sub_eq_zero] at this
  rw [this]
  exact (hd l).2

theorem span_le_homogeneousSubmodule (G : TorusGrading k K j) {A : Subalgebra k K} {S : Set K} (hA : G.IsGradedSubalgebra A)
    (hS : ∀ f ∈ S, IsHomogeneous G f) :
    (Submodule.span A S).restrictScalars k ≤ homogeneousSubmodule G ((Submodule.span A S).restrictScalars k) := by
  intro x hx
  rw [Submodule.restrictScalars_mem] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl⟩ := hS x hx
    exact mem_homogeneousSubmodule G hl (Submodule.subset_span hx)
  | zero => exact zero_mem _
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ h =>
    have ha : (a : K) ∈ homogeneousSubmodule G (Subalgebra.toSubmodule A) := hA a.2
    have := mul_mem_homogeneousSubmodule G (P := Subalgebra.toSubmodule A)
      (Q := (Submodule.span A S).restrictScalars k) (Z := (Submodule.span A S).restrictScalars k)
      (fun x y hx hy => by
        have := Submodule.smul_mem (Submodule.span A S) (⟨x, hx⟩ : A) hy
        simpa [Subalgebra.smul_def] using this) ha h
    simpa [Subalgebra.smul_def] using this

theorem exists_finite_homogeneous_adjoin_eq (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) (hfg : A.FG) :
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin k T := by
  classical
  obtain ⟨t, ht⟩ := hfg
  have hmem : ∀ x : t, (x : K) ∈ Subalgebra.toSubmodule A := fun x => by
    rw [Subalgebra.mem_toSubmodule, ← ht]
    exact Algebra.subset_adjoin x.2
  choose s c hc _ hsum using fun x : t => exists_sum_component_of_mem_homogeneousSubmodule G (hA (hmem x))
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

theorem isGradedSubalgebra_adjoin_union (G : TorusGrading k K j) {A : Subalgebra k K} {S : Set K} (hA : G.IsGradedSubalgebra A)
    (hS : ∀ f ∈ S, IsHomogeneous G f) : G.IsGradedSubalgebra (Algebra.adjoin k ((A : Set K) ∪ S)) := by
  intro x hx
  change x ∈ homogeneousSubmodule G _
  rw [Subalgebra.mem_toSubmodule] at hx
  have hAB : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule (Algebra.adjoin k ((A : Set K) ∪ S)) :=
    fun y hy => (Algebra.subset_adjoin (Or.inl hy) : y ∈ Algebra.adjoin k ((A : Set K) ∪ S))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact (iSup_mono fun l => inf_le_inf_left _ hAB) (hA hx)
    · obtain ⟨l, hl⟩ := hS x hx
      exact mem_homogeneousSubmodule G hl (Algebra.subset_adjoin (Or.inr hx))
  | algebraMap r =>
    have : algebraMap k K r ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r G.one
    exact mem_homogeneousSubmodule G this (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_homogeneousSubmodule G (fun x y hx hy => Subalgebra.mul_mem _ hx hy) h1 h2

theorem exists_sum_component_eq_of_mem {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {x : K}
    (hA : G.IsGradedSubalgebra A) (hx : x ∈ A) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l := by
  obtain ⟨s, c, hc, -, h⟩ := exists_sum_component_of_mem_homogeneousSubmodule G (hA hx)
  exact ⟨s, c, hc, h⟩

theorem component_mem_spanIn_of_sum_mem {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hA : G.IsGradedSubalgebra A) (hS : ∀ f ∈ S, IsHomogeneous G f)
    (hc : ∀ l, c l ∈ G.pc l) (h : (∑ l ∈ s, c l) ∈ spanIn A S) : ∀ l ∈ s, c l ∈ spanIn A S :=
  component_mem_of_le_homogeneousSubmodule G (span_le_homogeneousSubmodule G hA hS) s c hc h

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties

end HomogeneousSubmodule

section GradedChartLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isHomogeneous_one (G : TorusGrading k K j) : IsHomogeneous G 1 := ⟨0, G.one⟩

theorem isHomogeneous_mul {G : TorusGrading k K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨l + m, G.mul l m a b hl hm⟩

theorem isHomogeneous_inv {G : TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) : IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨-l, G.inv l a hl⟩

theorem isHomogeneous_pow {G : TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) (n : ℕ) : IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => simpa using isHomogeneous_one G
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul ih ha

theorem isHomogeneous_prod {G : TorusGrading k K j} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsHomogeneous G (f i)) :
    IsHomogeneous G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one G
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHomogeneous_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_spanIn_singleton_one {R : Subalgebra k K} {x : K} : x ∈ spanIn R {1} ↔ x ∈ R := by
  show x ∈ Submodule.span R {(1 : K)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [Subalgebra.smul_def]
  · intro hx; exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem sum_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {ι : Type*} (s : Finset ι)
    (c : ι → K) (h : ∀ i ∈ s, c i ∈ nonUnitsIn R) : (∑ i ∈ s, c i) ∈ nonUnitsIn R := by
  rw [← hB.nonU_add hR]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (h i hi)

theorem isGradedSubalgebra_localizationAway (G : TorusGrading k K j) {A : Subalgebra k K} {f : K} (hA : G.IsGradedSubalgebra A) (hf : IsHomogeneous G f) :
    G.IsGradedSubalgebra (localizationAway A f) :=
  isGradedSubalgebra_adjoin_union G hA (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_inv hf)

theorem le_localizationAway (A : Subalgebra k K) (f : K) : A ≤ localizationAway A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAway (A : Subalgebra k K) (f : K) : f⁻¹ ∈ localizationAway A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem localizationAway_le {A C : Subalgebra k K} {f : K} (h1 : A ≤ C) (h2 : f⁻¹ ∈ C) : localizationAway A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h1 (Set.singleton_subset_iff.mpr h2))

end

theorem exists_homogeneous_isUnitIn_mul_mem_spanIn (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j}
    {A R : Subalgebra k K} {S : Set K} {x : K}
    (hA : G.IsGradedSubalgebra A) (hR : R ∈ spec A) (hS : ∀ f ∈ S, IsHomogeneous G f) (hx : IsHomogeneous G x) (hxS : x ∈ spanIn R S) :
    ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * x ∈ spanIn A S := by
  classical
  obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR
  obtain ⟨b, hbA, hbU, hbx⟩ := (hB.span_loc hlocof).mp hxS
  obtain ⟨s, c, hc, hbs⟩ := exists_sum_component_eq_of_mem hA hbA
  obtain ⟨m, hm⟩ := hx
  have hcomp : ∀ l ∈ s, c l * x ∈ spanIn A S := by
    have key := component_mem_spanIn_of_sum_mem (s.image (· + m)) (fun n => c (n - m) * x) hA hS
      (fun n => by
        have := G.mul (n - m) m _ x (hc (n - m)).1 hm
        rwa [sub_add_cancel] at this)
      (by
        rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
        simp only [add_sub_cancel_right]
        rw [← Finset.sum_mul, ← hbs]; exact hbx)
    intro l hl
    have := key (l + m) (Finset.mem_image_of_mem _ hl)
    simpa only [add_sub_cancel_right] using this
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hnon : ∀ l ∈ s, c l ∈ nonUnitsIn R := fun l hl =>
    ⟨hlocof.1 (hc l).2, fun hU => hno (c l) (hc l).2 ⟨l, (hc l).1⟩ hU (hcomp l hl)⟩
  have := sum_mem_nonUnitsIn hB hloc s c hnon
  rw [← hbs] at this
  exact this.2 hbU

theorem exists_homogeneous_le_localizationAway (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j}
    {A B R : Subalgebra k K} (hA : G.IsGradedSubalgebra A) (hBi : G.IsGradedSubalgebra B) (hfg : B.FG) (hR : R ∈ spec A)
    (hBR : B ≤ R) : ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ B ≤ localizationAway A f := by
  classical
  obtain ⟨T, hT, hTh, hBT⟩ := exists_finite_homogeneous_adjoin_eq G hBi hfg
  have hone : ∀ g ∈ ({1} : Set K), IsHomogeneous G g := fun g hg => by
    rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_one G
  have key : ∀ t ∈ T, ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * t ∈ A := by
    intro t ht
    have htR : t ∈ R := hBR (by rw [hBT]; exact Algebra.subset_adjoin ht)
    obtain ⟨h, hA', hh, hU, hmem⟩ := exists_homogeneous_isUnitIn_mul_mem_spanIn hB hA hR hone (hTh t ht) (mem_spanIn_singleton_one.mpr htR)
    exact ⟨h, hA', hh, hU, mem_spanIn_singleton_one.mp hmem⟩
  choose! hf hfA hfh hfU hft using key
  have hfA' : (∏ t ∈ hT.toFinset, hf t) ∈ A :=
    Subalgebra.prod_mem _ fun t ht => hfA t (hT.mem_toFinset.mp ht)
  have hfU' : IsUnitIn R (∏ t ∈ hT.toFinset, hf t) := isUnitIn_prod _ _ fun t ht => hfU t (hT.mem_toFinset.mp ht)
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

theorem exists_homogeneous_localizationAway_eq (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j}
    {A B R : Subalgebra k K} (hAc : IsAffineChart A) (hBc : IsAffineChart B) (hA : G.IsGradedSubalgebra A) (hBi : G.IsGradedSubalgebra B)
    (hRA : R ∈ spec A) (hRB : R ∈ spec B) :
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g ∧
      G.IsGradedSubalgebra (localizationAway A f) := by
  have hAR : A ≤ R := (hB.spec_iff.mp hRA).2.1
  have hBR : B ≤ R := (hB.spec_iff.mp hRB).2.1
  obtain ⟨f1, hf1A, hf1h, hf1U, hB1⟩ := exists_homogeneous_le_localizationAway hB hA hBi hBc.1 hRA hBR
  obtain ⟨hA1c, -⟩ := hB.away_chart hAc hf1A hf1U.2.1
  have hA1R : localizationAway A f1 ≤ R := localizationAway_le hAR hf1U.2.2
  obtain ⟨g1, hg1B, hg1h, hg1U, h1B⟩ := exists_homogeneous_le_localizationAway hB hBi (isGradedSubalgebra_localizationAway G hA hf1h) hA1c.1 hRB hA1R
  obtain ⟨n, hn⟩ := (hB.mem_away hf1A hf1U.2.1).mp (hB1 hg1B)
  have hf1 := hf1U.2.1
  have hg1 := hg1U.2.1
  refine ⟨f1 ^ (n + 1) * g1, ?_, g1, hg1B, isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h, hg1h,
    isUnitIn_mul (isUnitIn_pow hf1U _) hg1U, hg1U, ?_, isGradedSubalgebra_localizationAway G hA (isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h)⟩
  · rw [pow_succ, mul_comm (f1 ^ n) f1, mul_assoc]; exact A.mul_mem hf1A hn
  · apply le_antisymm
    · refine localizationAway_le ((le_localizationAway A f1).trans h1B) ?_
      rw [mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (h1B (inv_mem_localizationAway A f1)) _)
        (inv_mem_localizationAway B g1)
    · have hle : localizationAway A f1 ≤ localizationAway A (f1 ^ (n + 1) * g1) := by
        refine localizationAway_le (le_localizationAway _ _) ?_
        have : f1⁻¹ = (f1 ^ n * g1) * (f1 ^ (n + 1) * g1)⁻¹ := by field_simp; ring
        rw [this]; exact Subalgebra.mul_mem _ (le_localizationAway _ _ hn) (inv_mem_localizationAway _ _)
      refine localizationAway_le (hB1.trans hle) ?_
      have : g1⁻¹ = f1 ^ (n + 1) * (f1 ^ (n + 1) * g1)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf1), one_mul]
      rw [this]; exact Subalgebra.mul_mem _ (le_localizationAway _ _ (A.pow_mem hf1A _)) (inv_mem_localizationAway _ _)

theorem gradedChartsInter_of_spec (hB : SubalgebraSpecProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.GradedChartsInter k := by
  intro K _ _ j G V V' hV hV' R hR
  obtain ⟨A, hAc, hAi, hRA, hAV⟩ := hV R hR.1
  obtain ⟨B, hBc, hBi, hRB, hBV⟩ := hV' R hR.2
  obtain ⟨f, hfA, g, hgB, -, -, hfU, hgU, heq, hinv⟩ := exists_homogeneous_localizationAway_eq hB hAc hBc hAi hBi hRA hRB
  obtain ⟨hCc, hCs⟩ := hB.away_chart hAc hfA hfU.2.1
  obtain ⟨-, hDs⟩ := hB.away_chart hBc hgB hgU.2.1
  refine ⟨localizationAway A f, hCc, hinv, by rw [hCs]; exact ⟨hRA, hfU⟩, fun R' hR' => ⟨?_, ?_⟩⟩
  · rw [hCs] at hR'; exact hAV hR'.1
  · rw [heq, hDs] at hR'; exact hBV hR'.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem homogeneousDecomposition_of_spec (hB : SubalgebraSpecProperties k) : GradedSubalgebraProperties k where
  decomp := GradedSubalgebraProperties.exists_sum_component_eq_of_mem
  comp := GradedSubalgebraProperties.component_mem_spanIn_of_sum_mem
  gens := fun hA hfg => GradedSubalgebraProperties.exists_finite_homogeneous_adjoin_eq _ hA hfg
  adjoin := fun hA hS => GradedSubalgebraProperties.isGradedSubalgebra_adjoin_union _ hA hS
  denom := GradedSubalgebraProperties.exists_homogeneous_isUnitIn_mul_mem_spanIn hB
  refine := GradedSubalgebraProperties.exists_homogeneous_localizationAway_eq hB
  spread := GradedSubalgebraProperties.exists_homogeneous_le_localizationAway hB
  interInv := GradedSubalgebraProperties.gradedChartsInter_of_spec hB

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end GradedChartLocalization
