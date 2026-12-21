module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety

@[expose] public section

section IdealProductPower

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_forall_ge_forall_mem_of_finite {ι : Type*} {s : Set ι} (hs : s.Finite) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, ∃ n, ∀ m ≥ n, P i m) : ∃ n, ∀ m ≥ n, ∀ i ∈ s, P i m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ i hi => absurd hi (Set.notMem_empty i)⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, h₁⟩ := h a (Set.mem_insert _ _)
    obtain ⟨n₂, h₂⟩ := ih fun i hi => h i (Set.mem_insert_of_mem _ hi)
    refine ⟨max n₁ n₂, fun m hm i hi => ?_⟩
    rcases hi with rfl | hi
    · exact h₁ m (le_of_max_le_left hm)
    · exact h₂ m (le_of_max_le_right hm) i hi

theorem mulIdeal_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((span R (I R) * span R (J R) : Submodule R K) : Set K) := by
  rw [← span_mulIdeal le_rfl I J]
  unfold mulIdeal spanIn
  rw [span_eq]

theorem powIdeal_eq_span_pow (I : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) :
    powIdeal I n R = ((span R (I R) ^ n : Submodule R K) : Set K) := rfl

theorem span_coe_eq (R : Subalgebra k K) (N : Submodule R K) : span R (N : Set K) = N :=
  span_eq N

theorem mulIdeal_congr_right (I : IdealSheaf k K) {J₁ J₂ : IdealSheaf k K} {R : Subalgebra k K} (h : J₁ R = J₂ R) :
    mulIdeal I J₁ R = mulIdeal I J₂ R := by
  unfold mulIdeal
  rw [h]

theorem mulIdeal_mulIdeal_powIdeal (I J : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) :
    mulIdeal I (mulIdeal (powIdeal I n) J) R = mulIdeal (powIdeal I (n + 1)) J R := by
  rw [mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, powIdeal_eq_span_pow, powIdeal_eq_span_pow, span_coe_eq, span_coe_eq, span_coe_eq, pow_succ',
    mul_assoc]

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  mem_normalization.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {B R : Subalgebra k K} (h : R ∈ spec B) : B ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpecProperties k) {B R : Subalgebra k K} (h : R ∈ spec B) : IsLocalSubalgebra R :=
  ((hB.spec_iff).1 h).1

theorem isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact isLocalSubalgebra_of_mem_spec hB hRA

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem mem_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} {x : K} (hx : x ∈ spanIn R A) :
    x ∈ spanIn S A := by
  unfold spanIn at *
  rw [← span_span_of_le h A]
  exact subset_span hx

theorem span_singleton_pow (R : Subalgebra k K) (g : K) (n : ℕ) :
    (span R {g} : Submodule R K) ^ n = span R {g ^ n} := by
  rw [span_pow, Set.singleton_pow]

theorem normalizedBlowup_eq_self_of_isPrincipalAt (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {V : BirationalSpace k K} {Q : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V)
    (hQ : IsCoherentIdeal V Q) (hP : ∀ R ∈ V, IsPrincipalAt Q R) : normalizedBlowup V Q = V := by
  obtain ⟨hv, hm, -, -⟩ := hN.var hVv hQ
  refine hV.eq_of_over hv hVv hm.1 fun R hR => ⟨R, ?_, dominates_refl R⟩
  exact (hN.of_princ hVv hQ hR).2 (hP R hR)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

end IdealProductPower

section NormalizedBlowupChartLocalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem adjoin_div_le_normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) :
    Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S) ≤ normalizedBlowupChart A S s := le_normalization _

theorem le_normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) : A ≤ normalizedBlowupChart A S s := fun _ hx =>
  adjoin_div_le_normalizedBlowupChart A S s (Algebra.subset_adjoin (Or.inl hx))

theorem div_mem_normalizedBlowupChart (A : Subalgebra k K) {S : Set K} (s : K) {f : K} (hf : f ∈ S) : f / s ∈ normalizedBlowupChart A S s :=
  adjoin_div_le_normalizedBlowupChart A S s (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))

theorem mul_mem_submodule_of_mem {R : Subalgebra k K} {N : Submodule R K} {a x : K} (ha : a ∈ R) (hx : x ∈ N) :
    a * x ∈ N := by
  have := N.smul_mem ⟨a, ha⟩ hx
  simpa [Subalgebra.smul_def] using this

theorem normalizedBlowupChart_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A O : Subalgebra k K} {S : Set K} {g : K} (hO : IsValuationSubalgebra O) (hA : A ≤ O)
    (hg : g ≠ 0) (hS : S ⊆ spanIn O {g}) : normalizedBlowupChart A S g ≤ O := by
  have hC : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / g) '' S) ≤ O := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hA hx
    · obtain ⟨a, ha⟩ := mem_span_singleton.1 (hS hf)
      show f / g ∈ O
      rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hg, mul_one]
      exact a.2
  intro x hx
  exact (hB.normal_val).1 (mem_normalization.1 hx) O hO hC

theorem localizationAway_normalizedBlowupChart_div_le (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {A : Subalgebra k K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    {s s' : K} (_hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) :
    localizationAway (normalizedBlowupChart A S s') (s / s') ≤ localizationAway (normalizedBlowupChart A S s) (s' / s) := by
  set E := localizationAway (normalizedBlowupChart A S s) (s' / s)
  have hBE : normalizedBlowupChart A S s ≤ E := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : (s' / s)⁻¹ ∈ E := Algebra.subset_adjoin (Or.inr rfl)
  have hE : IsAffineChart E := (hB.away_chart (hN.blc_chart hA hSf).1 (div_mem_normalizedBlowupChart A s hs') (div_ne_zero h0' h0)).1
  have hC : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s') '' S) ≤ E := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hBE (le_normalizedBlowupChart A S s hx)
    · have : f / s' = (f / s) * (s' / s)⁻¹ := by field_simp
      show f / s' ∈ E
      rw [this]
      exact E.mul_mem (hBE (div_mem_normalizedBlowupChart A s hf)) hinv
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · refine hE.2.2 x ((hB.normal_val).2 fun O hO hEO => ?_)
    exact (hB.normal_val).1 (mem_normalization.1 hx) O hO (hC.trans hEO)
  · rw [Set.mem_singleton_iff.1 hx, inv_div]
    exact hBE (div_mem_normalizedBlowupChart A s hs')

theorem localizationAway_normalizedBlowupChart_div_eq (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {A : Subalgebra k K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    {s s' : K} (hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) :
    localizationAway (normalizedBlowupChart A S s') (s / s') = localizationAway (normalizedBlowupChart A S s) (s' / s) :=
  le_antisymm (localizationAway_normalizedBlowupChart_div_le hB hN hA hSf hs hs' h0 h0') (localizationAway_normalizedBlowupChart_div_le hB hN hA hSf hs' hs h0' h0)

theorem exists_div_pow_mul_mem_spanIn (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {A : Subalgebra k K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    (_hSA : S ⊆ A) {s s' : K} (hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) {J' : IdealSheaf k K}
    {T T' : Set K} (hT : ∀ R ∈ spec (normalizedBlowupChart A S s), J' R = spanIn R T)
    (hT' : ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = spanIn R T') {t : K} (ht : t ∈ T) :
    ∃ n, ∀ m ≥ n, (s / s') ^ m * t ∈ spanIn (normalizedBlowupChart A S s') T' := by
  have hf : s / s' ∈ normalizedBlowupChart A S s' := div_mem_normalizedBlowupChart A s' hs
  have hf0 : s / s' ≠ 0 := div_ne_zero h0 h0'
  have hD := (hB.away_chart (hN.blc_chart hA hSf).1 hf hf0).2
  have hE := (hB.away_chart (hN.blc_chart (s := s) hA hSf).1 (div_mem_normalizedBlowupChart A s hs') (div_ne_zero h0' h0)).2
  have heq := localizationAway_normalizedBlowupChart_div_eq hB hN hA hSf hs hs' h0 h0'
  have htD : t ∈ spanIn (localizationAway (normalizedBlowupChart A S s') (s / s')) T' := by
    refine (hB.span_local).2 fun R hR => ?_
    have h1 : R ∈ spec (normalizedBlowupChart A S s') := by rw [hD] at hR; exact hR.1
    have h2 : R ∈ spec (normalizedBlowupChart A S s) := by rw [heq, hE] at hR; exact hR.1
    rw [← hT' R h1, hT R h2]
    exact subset_span ht
  obtain ⟨n, hn⟩ := (hB.span_away hf hf0).1 htD
  refine ⟨n, fun m hm => ?_⟩
  have := mul_mem_submodule_of_mem (N := span (normalizedBlowupChart A S s') T') (pow_mem hf (m - n)) hn
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at this

theorem pow_mul_mem_of_forall_div_pow_mul_mem_spanIn (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A)
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) (T : K → Set K) (hT : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s') {t : K} {d : ℕ}
    (h : ∀ s' ∈ S, s' ≠ 0 → (s / s') ^ d * t ∈ spanIn (normalizedBlowupChart A S s') (T s')) : s ^ d * t ∈ A := by
  refine hA.2.2 _ ((hB.normal_val).2 fun O hO hAO => ?_)
  obtain ⟨-, -, hv⟩ := hB.val hO
  obtain ⟨g, hg, hgS⟩ := hv S hSf ⟨s, hs⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : s ∈ spanIn O {(0 : K)} := by rw [← hgS]; exact subset_span hs
    obtain ⟨a, ha⟩ := mem_span_singleton.1 this
    exact h0 (by rw [← ha, smul_zero])
  have hle : normalizedBlowupChart A S g ≤ O := normalizedBlowupChart_le_of_isValuationSubalgebra hB hO hAO hg0 (by rw [← hgS]; exact subset_span)
  have h1 : (s / g) ^ d * t ∈ normalizedBlowupChart A S g := mem_of_mem_span_of_subset (hT g hg hg0) _ (h g hg hg0)
  have h2 : s ^ d * t = g ^ d * ((s / g) ^ d * t) := by rw [div_pow]; field_simp
  rw [h2]
  exact hle ((normalizedBlowupChart A S g).mul_mem (pow_mem (le_normalizedBlowupChart A S g (hSA hg)) d) h1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

end NormalizedBlowupChartLocalization

section ProductIdealPullback

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_powIdeal_pullback_eq_span_pow_mul (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J J' : IdealSheaf k K}
    {A : Subalgebra k K} (hAX : spec A ⊆ X) {S : Set K} (hGen : IsGeneratedOn A J S) {s' : K} (hs' : s' ∈ S)
    (h0' : s' ≠ 0) {T' : Set K} (hT' : ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = spanIn R T') {R' : Subalgebra k K}
    (hR' : R' ∈ spec (normalizedBlowupChart A S s')) (d : ℕ) :
    mulIdeal (powIdeal (pullback X J) d) J' R' = ((span R' {s' ^ d} * span R' T' : Submodule R' K) : Set K) := by
  have hBR := le_of_mem_spec hB hR'
  have hl := isLocalSubalgebra_of_mem_spec hB hR'
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre hl ((le_normalizedBlowupChart A S s').trans hBR)
  have hpull : pullback X J R' = spanIn R' (J R₀) := hI.pull_at hX (hAX hR₀) hl hdom
  have hS : span R' S = span R' {s'} := by
    refine le_antisymm (span_le.2 fun f hf => ?_) (span_mono (Set.singleton_subset_iff.2 hs'))
    refine mem_span_singleton.2 ⟨⟨f / s', hBR (div_mem_normalizedBlowupChart A s' hf)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show f / s' * s' = f
    field_simp
  have hP : span R' (pullback X J R') = span R' {s'} := by
    rw [hpull, hGen.2 R₀ hR₀]
    unfold spanIn
    rw [span_coe_eq, span_span_of_le hdom.1, hS]
  rw [mulIdeal_eq_span_mul, powIdeal_eq_span_pow, span_coe_eq, hP, span_singleton_pow, hT' R' hR']
  unfold spanIn
  rw [span_coe_eq]

theorem exists_pow_mul_mem_extendFromOpen (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J J' : IdealSheaf k K}
    {A : Subalgebra k K} (hA : IsAffineChart A) (hAX : spec A ⊆ X) {S : Set K} (hSf : S.Finite) (hGen : IsGeneratedOn A J S)
    (T : K → Set K) (hTs : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s')
    (hTg : ∀ s' ∈ S, s' ≠ 0 → ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = spanIn R (T s'))
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) {t : K} (ht : t ∈ T s) :
    ∃ n, ∀ d ≥ n, ∀ R ∈ spec A, s ^ d * t ∈ extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J') R := by
  obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun s' m => s' ≠ 0 → (s / s') ^ m * t ∈ spanIn (normalizedBlowupChart A S s') (T s')) hSf
    (fun s' hs' => by
      by_cases h0' : s' = 0
      · exact ⟨0, fun _ _ h => absurd h0' h⟩
      · obtain ⟨n, hn⟩ := exists_div_pow_mul_mem_spanIn hB hN hA hSf hGen.1 hs hs' h0 h0' (hTg s hs h0) (hTg s' hs' h0') ht
        exact ⟨n, fun m hm _ => hn m hm⟩)
  refine ⟨n, fun d hd R hR => ⟨le_of_mem_spec hB hR (pow_mul_mem_of_forall_div_pow_mul_mem_spanIn hB hA hSf hGen.1 hs h0 T hTs
    fun s' hs' h0' => hn d hd s' hs' h0'), fun R' hR' hRR' => ?_⟩⟩
  obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX hAX hGen).1 ⟨hR', (le_of_mem_spec hB hR).trans hRR'⟩
  rw [mulIdeal_powIdeal_pullback_eq_span_pow_mul hB hI hX hAX hGen hs' h0' (hTg s' hs' h0') hR's d]
  have e : s ^ d * t = s' ^ d * ((s / s') ^ d * t) := by
    rw [div_pow]
    field_simp
  rw [e]
  exact mul_mem_mul (mem_span_singleton_self _)
    (mem_spanIn_of_le (le_of_mem_spec hB hR's) (hn d hd s' hs' h0'))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

end ProductIdealPullback

section NormalizedBlowupComposition

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem eventually_pullback_extendFromOpen_mulIdeal_eq (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} {J J' : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hJ : IsCoherentIdeal X J) (hJ' : IsCoherentIdeal (normalizedBlowup X J) J') : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ R ∈ normalizedBlowup X J,
      pullback X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J')) R = mulIdeal (powIdeal (pullback X J) d) J' R := by
  have hX0 := hX.1
  obtain ⟨cov, hcf, -, hcc, hXeq⟩ := hX0
  have hsub : ∀ A ∈ cov, spec A ⊆ X := fun A hA R hR => by
    rw [hXeq]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hS : ∀ A ∈ cov, ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S := fun A hA => by
    obtain ⟨S, hf, hSA, -, hg⟩ := hJ A (hcc A hA) (hsub A hA)
    exact ⟨S, hf, hSA, hg⟩
  choose! S hSf hSg using hS
  have hT : ∀ A ∈ cov, ∀ s' ∈ S A, s' ≠ 0 → ∃ T : Set K, T.Finite ∧ T ⊆ normalizedBlowupChart A (S A) s' ∧
      ∀ R ∈ spec (normalizedBlowupChart A (S A) s'), J' R = spanIn R T := by
    intro A hA s' hs' h0'
    have hch := (hN.blc_chart (s := s') (hcc A hA) (hSf A hA)).1
    have hsp : spec (normalizedBlowupChart A (S A) s') ⊆ normalizedBlowup X J := fun R hR =>
      ((hN.charts hX (hsub A hA) (hSg A hA)).2 ⟨s', hs', h0', hR⟩).1
    obtain ⟨T, hTf, hTs, -, hTg⟩ := hJ' _ hch hsp
    exact ⟨T, hTf, hTs, hTg⟩
  choose! T hTf hTs hTg using hT
  obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun A d => ∀ s ∈ S A, s ≠ 0 → ∀ t ∈ T A s, ∀ R ∈ spec A,
      s ^ d * t ∈ extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J') R) hcf (fun A hA => by
    obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun s d => s ≠ 0 → ∀ t ∈ T A s, ∀ R ∈ spec A,
        s ^ d * t ∈ extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J') R) (hSf A hA) (fun s hs => by
      by_cases h0 : s = 0
      · exact ⟨0, fun _ _ h => absurd h0 h⟩
      · obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun t d => ∀ R ∈ spec A,
            s ^ d * t ∈ extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J') R) (hTf A hA s hs h0)
          (fun t ht => exists_pow_mul_mem_extendFromOpen hB hN hI hX (hcc A hA) (hsub A hA) (hSf A hA) (hSg A hA) (T A)
            (hTs A hA) (hTg A hA) hs h0 ht)
        exact ⟨n, fun m hm _ => hn m hm⟩)
    exact ⟨n, fun m hm s hs h0 => hn m hm s hs h0⟩)
  refine ⟨n, fun d hd R' hR' => Set.Subset.antisymm ?_ ?_⟩
  · intro f hf
    rw [mulIdeal_eq_span_mul]
    refine (span_le.2 ?_) hf
    rintro g ⟨R₁, -, hdom, hg⟩
    have := hg.2 R' hR' hdom.1
    rwa [mulIdeal_eq_span_mul] at this
  · obtain ⟨R₀, hR₀, hdom⟩ := (hN.var hX hJ).2.1.1 R' hR'
    rw [hXeq] at hR₀
    obtain ⟨A, hA, hR₀A⟩ := Set.mem_iUnion₂.1 hR₀
    obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX (hsub A hA) (hSg A hA)).1
      ⟨hR', (le_of_mem_spec hB hR₀A).trans hdom.1⟩
    rw [mulIdeal_powIdeal_pullback_eq_span_pow_mul hB hI hX (hsub A hA) (hSg A hA) hs' h0' (hTg A hA s' hs' h0') hR's d, span_mul_span,
      Set.singleton_mul]
    intro f hf
    refine (span_le.2 ?_) hf
    rintro g ⟨t, ht, rfl⟩
    exact subset_span ⟨R₀, hsub A hA hR₀A, hdom, hn d hd A hA s' hs' h0' t ht R₀ hR₀A⟩

theorem isPrincipalAt_pullback_powIdeal_of_liesOver (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X W V : BirationalSpace k K} {J : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hVv : IsNormalSeparatedVariety V) (hover : LiesOver V W) (hpr : ∀ R ∈ W, IsPrincipalAt (pullback X J) R) (n : ℕ) :
    ∀ R ∈ V, IsPrincipalAt (pullback W (powIdeal (pullback X J) n)) R := by
  intro R'' hR''
  obtain ⟨R, hRW, hdom⟩ := hover R'' hR''
  have hl := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV hVv hR''
  obtain ⟨g, hg⟩ := hpr R hRW
  refine ⟨g ^ n, ?_⟩
  rw [(hI.pull_ops (J := J) hW hl ⟨R, hRW, hdom⟩).2.2 n, powIdeal_eq_span_pow, hI.pull_at hW hRW hl hdom, hg]
  unfold spanIn
  rw [span_coe_eq, span_span_of_le hdom.1, span_singleton_pow]

theorem normalizedBlowup_extendFromOpen_mulIdeal_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hC : ClosureExtensionOfIdeal k) {X : BirationalSpace k K} {J J' : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hJ : IsCoherentIdeal X J)
    (hJ' : IsCoherentIdeal (normalizedBlowup X J) J') {d₀ : ℕ} (h1 : ∀ d ≥ d₀, ∀ R ∈ normalizedBlowup X J,
      pullback X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J')) R = mulIdeal (powIdeal (pullback X J) d) J' R)
    {d : ℕ} (hd : d ≥ d₀ + 1) :
    normalizedBlowup X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J')) = normalizedBlowup (normalizedBlowup X J) J' := by
  obtain ⟨hW, hmod, hpr, -⟩ := hN.var hX hJ
  have hJW : IsCoherentIdeal (normalizedBlowup X J) (pullback X J) := (hI.pull_idl hX (isOpenIn_self hV hW) hmod.1 hJ).1
  have hP : ∀ n, IsCoherentIdeal (normalizedBlowup X J) (powIdeal (pullback X J) n) := fun n => (hI.ops hJW hJ').2.2.1 n
  have hIn : ∀ n, IsCoherentIdeal (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) n) J') := fun n => (hI.ops (hP n) hJ').1
  have hCn : ∀ n, IsCoherentIdeal X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) n) J')) :=
    fun n => (hC hX hW (hIn n)).1
  have hloc : ∀ R' ∈ normalizedBlowup X J, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV hW hR'
  have hd1 : d - 1 ≥ d₀ := by omega
  have hd' : d - 1 + 1 = d := by omega
  have ha : normalizedBlowup X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J')) =
      normalizedBlowup X (mulIdeal J (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) (d - 1)) J'))) := by
    refine hN2.icl hX (hCn d) (hI.ops hJ (hCn (d - 1))).1 fun R hR => ?_
    ext f
    rw [hN2.icl_test hX hmod hloc hR, hN2.icl_test hX hmod hloc hR]
    refine forall₂_congr fun R' hR' => imp_congr_right fun hdom => ?_
    have hl := hloc R' hR'
    have e1 : GlobalPresentations.integralClosureIdeal R' (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J') R) =
        GlobalPresentations.integralClosureIdeal R' (mulIdeal (powIdeal (pullback X J) d) J' R') := by
      rw [← (hIcl.span (R := R')).2.1, ← hI.pull_at hX hR hl hdom, h1 d (by omega) R' hR']
    have e2 : GlobalPresentations.integralClosureIdeal R' (mulIdeal J (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) (d - 1)) J')) R) =
        GlobalPresentations.integralClosureIdeal R' (mulIdeal (powIdeal (pullback X J) d) J' R') := by
      rw [← (hIcl.span (R := R')).2.1, ← hI.pull_at hX hR hl hdom, (hI.pull_ops hX hl ⟨R, hR, hdom⟩).1,
        mulIdeal_congr_right _ (h1 (d - 1) hd1 R' hR'), mulIdeal_mulIdeal_powIdeal, hd']
    rw [e1, e2]
  rw [ha, (hN2.mul hX hJ (hCn (d - 1))).1, hN.congr (fun R hR => h1 (d - 1) hd1 R hR),
    (hN2.mul hW (hP (d - 1)) hJ').2, (hN2.mul hW hJ' (hP (d - 1))).1]
  obtain ⟨hVv, hVm, -, -⟩ := hN.var hW hJ'
  exact normalizedBlowup_eq_self_of_isPrincipalAt hV hN hVv (hI.pull_idl hW (isOpenIn_self hV hVv) hVm.1 (hP (d - 1))).1
    (isPrincipalAt_pullback_powIdeal_of_liesOver hB hV hI hW hVv hVm.1 hpr (d - 1))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupCompEqBlowupMul_of_integralClosureProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hC : ClosureExtensionOfIdeal k) : NormalizedBlowupCompEqBlowupMul k := by
  intro K _ _ X J J' hX hJ hJ'
  obtain ⟨d₀, h1⟩ := NormalizedBlowupCompEqBlowupMul.eventually_pullback_extendFromOpen_mulIdeal_eq hB hN hI hX hJ hJ'
  exact ⟨d₀ + 1, fun d hd => ⟨h1 d (by omega),
    NormalizedBlowupCompEqBlowupMul.normalizedBlowup_extendFromOpen_mulIdeal_eq hB hV hI hIcl hN hN2 hC hX hJ hJ' h1 hd⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end NormalizedBlowupComposition
