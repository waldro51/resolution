import Desingularization.LogResolution.LogChartAlgebra.LogCharts

section LogChartMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  simp only [laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem mem_spanIn_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.spanIn R T ↔ (⟨x, hx⟩ : R) ∈ Ideal.span ((Subtype.val : R → K) ⁻¹' T) := by
  have key : (Submodule.span R T : Submodule R K) =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R ((Subtype.val : R → K) ⁻¹' T)) := by
    rw [Submodule.map_span]
    congr 1
    ext y; constructor
    · intro hy; exact ⟨⟨y, hT hy⟩, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  unfold Desingularization.LogRegularModels.spanIn
  rw [key]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = ⟨x, hx⟩ := Subtype.ext (by simpa using hzx)
    rwa [← this]
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_radical_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.radical R T ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span ((Subtype.val : R → K) ⁻¹' T)).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    have := (mem_spanIn_iff hT hxn).1 hn
    convert this using 1
    exact Subtype.ext (by simp)
  · rintro ⟨n, hn⟩
    refine ⟨hx, n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    rw [mem_spanIn_iff hT hxn]
    convert hn using 1
    exact Subtype.ext (by simp)

theorem radical_eq_of_subset_radical {R : Subalgebra k K} {T₁ T₂ : Set K} (h₁ : T₁ ⊆ R) (h₂ : T₂ ⊆ R)
    (a : ∀ t ∈ T₁, t ∈ Desingularization.LogRegularModels.radical R T₂) (b : ∀ t ∈ T₂, t ∈ Desingularization.LogRegularModels.radical R T₁) : Desingularization.LogRegularModels.radical R T₁ = Desingularization.LogRegularModels.radical R T₂ := by
  have le : ∀ {U V : Set K}, U ⊆ R → V ⊆ R → (∀ t ∈ U, t ∈ Desingularization.LogRegularModels.radical R V) →
      (Ideal.span ((Subtype.val : R → K) ⁻¹' U)).radical ≤
        (Ideal.span ((Subtype.val : R → K) ⁻¹' V)).radical := by
    intro U V hU hV h
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro z hz
    exact (mem_radical_iff hV z.2).1 (h z hz)
  ext x
  constructor
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radical_iff h₁ hxR] at hx
    rw [mem_radical_iff h₂ hxR]
    exact le h₁ h₂ a hx
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radical_iff h₂ hxR] at hx
    rw [mem_radical_iff h₁ hxR]
    exact le h₂ h₁ b hx

section
variable {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR)

theorem monomials_union_range_freeParam_subset_nonUnits : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ⊆ Desingularization.LogRegularModels.nonUnits R := by
  intro x hx; rw [C.maxl]; exact Submodule.subset_span hx

theorem laurentMonomial_mem_nonUnits {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R :=
  monomials_union_range_freeParam_subset_nonUnits C (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1

theorem freeParam_mem_nonUnits (i : Fin C.c) : C.y i ∈ Desingularization.LogRegularModels.nonUnits R := monomials_union_range_freeParam_subset_nonUnits C (Or.inr ⟨i, rfl⟩)

theorem freeParam_mem (i : Fin C.c) : C.y i ∈ R := (freeParam_mem_nonUnits C i).1

theorem residueBasis_mem (i : Fin C.d) : C.W i ∈ R := by
  have := (C.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
  simpa using this

theorem mul_mem_nonUnits (C : Desingularization.LogRegularModels.LogCoordinates R πR) {x f : K} (hx : x ∈ R) (hf : f ∈ Desingularization.LogRegularModels.nonUnits R) : x * f ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl] at hf ⊢
  have := Submodule.smul_mem _ (⟨x, hx⟩ : R) hf
  rw [Subalgebra.smul_def] at this
  exact this

theorem eq_zero_of_neg_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (hna : -a ∈ C.Q) : a = 0 := by
  by_contra h0
  have h1 := mul_mem_nonUnits C (laurentMonomial_mem C hna) (laurentMonomial_mem_nonUnits C ha h0)
  rw [← laurentMonomial_add, neg_add_cancel, laurentMonomial_zero] at h1
  exact h1.2 ⟨R.one_mem, one_ne_zero, by simp⟩
end

theorem laurentMonomial_mem_of_closure_eq {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (B : Subalgebra k K)
    {G : Set (Fin r → ℤ)} (hG : AddSubmonoid.closure G = Q) (h : ∀ g ∈ G, laurentMonomial e g ∈ B) :
    ∀ a ∈ Q, laurentMonomial e a ∈ B := by
  intro a ha
  rw [← hG] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [laurentMonomial_zero]; exact B.one_mem
  | add x y _ _ hx hy => rw [laurentMonomial_add]; exact B.mul_mem hx hy

theorem monomialSubalgebra_le {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (B : Subalgebra k K) (hQ : ∀ a ∈ Q, laurentMonomial e a ∈ B) (hy : ∀ i, y i ∈ B) (hW : ∀ i, W i ∈ B) :
    monomialSubalgebra e Q y W ≤ B := by
  unfold monomialSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hQ a ha
  · exact hy i
  · exact hW i

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec (hB : LocalizationAxioms k) {B R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec B) : B ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem exists_away_away_eq_away (hB : LocalizationAxioms k) {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (hs0 : s ≠ 0)
    (ht : t ∈ away A s) (ht0 : t ≠ 0) :
    ∃ n : ℕ, s ^ n * t ∈ A ∧ away (away A s) t = away A (s * (s ^ n * t)) := by
  obtain ⟨n, hn⟩ := (hB.mem_away hs hs0).1 ht
  refine ⟨n, hn, ?_⟩
  have hu : s * (s ^ n * t) ∈ A := A.mul_mem hs hn
  have hu0 : s * (s ^ n * t) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ hs0) ht0)
  ext x
  rw [hB.mem_away ht ht0, hB.mem_away hu hu0]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨j, hj⟩ := (hB.mem_away hs hs0).1 hm
    refine ⟨m + j, ?_⟩
    have e : (s * (s ^ n * t)) ^ (m + j) * x =
        (s ^ (m + n * m) * (s ^ n * t) ^ j) * (s ^ j * (t ^ m * x)) := by ring
    rw [e]
    exact A.mul_mem (A.mul_mem (pow_mem hs _) (pow_mem hn _)) hj
  · rintro ⟨m, hm⟩
    refine ⟨m, (hB.mem_away hs hs0).2 ⟨m + n * m, ?_⟩⟩
    have e : s ^ (m + n * m) * (t ^ m * x) = (s * (s ^ n * t)) ^ m * x := by ring
    rw [e]; exact hm

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint

end LogChartMonomials

section EtaleLogCharts

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.spanIn R X := by
  simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem radical_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.radical R X := by
  simp only [Desingularization.LogRegularModels.radical, spanIn_spanIn]

theorem exists_monomialSubalgebra_le_away_radical_eq (hB : LocalizationAxioms k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A R : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hR : R ∈ Desingularization.LogRegularModels.spec A)
    {S : Set K} (hSf : S.Finite) (hS : IsGeneratedOn A π S) (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) {a₀ : Fin C.r → ℤ}
    (ha₀ : a₀ ∈ C.Q) (hrad : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial C.e a₀}) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ away A f ∧
      ∀ R' ∈ Desingularization.LogRegularModels.spec (away A f), Desingularization.LogRegularModels.radical R' (π R') = Desingularization.LogRegularModels.radical R' {laurentMonomial C.e a₀} := by
  have hAR : A ≤ R := le_of_mem_spec hB hR
  have hSR : S ⊆ R := fun x hx => hAR (hS.1 hx)
  have hm0 : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀
  have hπR : π R = Desingularization.LogRegularModels.spanIn R S := hS.2 R hR
  have h1 : ∀ s ∈ S, ∃ t ∈ R, ∃ n : ℕ, s ^ n = t * laurentMonomial C.e a₀ := by
    intro s hs
    have : s ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hSR hs, 1, by rw [pow_one, hπR, spanIn_spanIn]; exact Submodule.subset_span hs⟩
    rw [hrad] at this
    obtain ⟨-, n, hn⟩ := this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨a, a.2, n, by rw [← ha]; exact Subalgebra.smul_def a _⟩
  have h2 : laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
    rw [hrad]; exact ⟨hm0, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, N, hN⟩ := h2
  have hN2 : laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R S := by
    have := (congrArg (fun X => laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R X) hπR).mp hN
    rwa [spanIn_spanIn] at this
  have hN' : laurentMonomial C.e a₀ ^ N ∈ Submodule.span R S := hN2
  obtain ⟨L, fc, g, hfg⟩ := Submodule.mem_span_set'.1 hN'
  choose! tt htt nn hnn using h1
  obtain ⟨G, hG⟩ := C.fg
  let T : Set K := (laurentMonomial C.e '' (G : Set (Fin C.r → ℤ))) ∪ Set.range C.y ∪ Set.range C.W ∪ {laurentMonomial C.e a₀} ∪
    (tt '' S) ∪ Set.range (fun i => (fc i : K))
  have hTf : T.Finite :=
    ((((G.finite_toSet.image _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_singleton _)).union (hSf.image _) |>.union (Set.finite_range _)
  have hTR : T ⊆ R := by
    rintro x (((((⟨g, hg, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hx) | ⟨s, hs, rfl⟩) | ⟨i, rfl⟩)
    · exact laurentMonomial_mem C (hG ▸ AddSubmonoid.subset_closure hg)
    · exact freeParam_mem C i
    · exact residueBasis_mem C i
    · rw [hx]; exact hm0
    · exact htt s hs
    · exact (fc i).2
  obtain ⟨f, hfA, hfU, hTf'⟩ := hB.spread hR hTf hTR
  refine ⟨f, hfA, hfU, ?_, ?_⟩
  · refine monomialSubalgebra_le _ _ _ _ _ (laurentMonomial_mem_of_closure_eq _ _ hG fun g hg => hTf' ?_) (fun i => hTf' ?_)
      (fun i => hTf' ?_)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨g, hg, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  · intro R' hR'
    have hf0 : f ≠ 0 := hfU.2.1
    have hR'A : R' ∈ Desingularization.LogRegularModels.spec A := by
      rw [(hB.away_chart hA hfA hf0).2] at hR'; exact hR'.1
    have hle : away A f ≤ R' := le_of_mem_spec hB hR'
    have hSR' : S ⊆ R' := fun x hx => hle (le_away A f (hS.1 hx))
    have hm0' : laurentMonomial C.e a₀ ∈ R' := hle (hTf' (Or.inl (Or.inl (Or.inr rfl))))
    rw [hS.2 R' hR'A, radical_spanIn]
    refine radical_eq_of_subset_radical hSR' (by simpa using hm0') ?_ ?_
    · intro s hs
      refine ⟨hSR' hs, nn s, Submodule.mem_span_singleton.2 ⟨⟨tt s, hle (hTf' ?_)⟩, ?_⟩⟩
      · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      · rw [Subalgebra.smul_def, hnn s hs]; rfl
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      refine ⟨hm0', N, ?_⟩
      rw [← hfg]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hfi : (fc i : K) ∈ R' := hle (hTf' (Or.inr ⟨i, rfl⟩))
      have := Submodule.smul_mem (Submodule.span R' S) (⟨fc i, hfi⟩ : R') (Submodule.subset_span (g i).2)
      rw [Subalgebra.smul_def] at this ⊢
      exact this
end

section
variable (k : Type u) [Field k]

def MonomialsLinearIndependentAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A R : Subalgebra k K) (πR : Set K),
  Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A → ∀ C : Desingularization.LogRegularModels.LogCoordinates R πR, monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ A →
  MonomialsLinearIndependent (k := k) C.e C.Q C.y C.W

def LocallyEtaleOverMonomialAlgebra : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A R : Subalgebra k K) (πR : Set K),
  Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A → ∀ C : Desingularization.LogRegularModels.LogCoordinates R πR, ∀ h : monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ A,
  MonomialsLinearIndependent (k := k) C.e C.Q C.y C.W →
  ∃ t ∈ A, Desingularization.LogRegularModels.IsUnitIn R t ∧ IsEtaleOver (monomialSubalgebra (k := k) C.e C.Q C.y C.W) (away A t) (h.trans (le_away A t))

theorem existsLogChartNearPoint_of_linearIndependent_of_etale (hB : LocalizationAxioms k) (hI : MonomialsLinearIndependentAtPoint k) (hE : LocallyEtaleOverMonomialAlgebra k) : ExistsLogChartNearPoint k := by
  intro K _ _ π A R hA hR ⟨S, hSf, hS⟩ C
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  obtain ⟨f, hfA, hfU, hP, hrad'⟩ := exists_monomialSubalgebra_le_away_radical_eq hB hA hR hSf hS C ha₀ hrad
  have hf0 : f ≠ 0 := hfU.2.1
  have hBc := hB.away_chart hA hfA hf0
  have hRB : R ∈ Desingularization.LogRegularModels.spec (away A f) := by rw [hBc.2]; exact ⟨hR, hfU⟩
  have hInd := hI K (away A f) R (π R) hBc.1 hRB C hP
  obtain ⟨t, htB, htU, hEt⟩ := hE K (away A f) R (π R) hBc.1 hRB C hP hInd
  obtain ⟨n, hn, heq⟩ := exists_away_away_eq_away hB hfA hf0 htB htU.2.1
  refine ⟨f * (f ^ n * t), A.mul_mem hfA hn, isUnitIn_mul hfU (isUnitIn_mul (isUnitIn_pow hfU n) htU), a₀, ?_⟩
  rw [← heq]
  have hBt := hB.away_chart hBc.1 htB htU.2.1
  refine ⟨hBt.1, C.fg, C.sat, C.gen, ⟨_, hEt⟩, hInd, ha₀, hord, fun R' hR' => ?_⟩
  rw [hBt.2] at hR'
  exact hrad' R' hR'.1
end

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint

end EtaleLogCharts
