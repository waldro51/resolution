module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedUnitAdjunction
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

section AffineChartsOfUnitAdjunction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma apply_mem_adjoinElemAndUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ u : K'} {x : K} (hx : x ∈ C) : i x ∈ adjoinElemAndUnit i C μ u :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

lemma exists_mul_mem_adjoinElemAndUnit {i : K →ₐ[k] K'} {C : Subalgebra k K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) (μ u : K') {r : K'}
    (hr : r ∈ Algebra.adjoin k (Set.range i ∪ {μ})) : ∃ d ∈ C, d ≠ 0 ∧ i d * r ∈ adjoinElemAndUnit i C μ u := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | hx
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCfrac y
      refine ⟨b, hb, hb0, ?_⟩
      have : b * (a / b) = a := by field_simp
      rw [← map_mul, this]; exact apply_mem_adjoinElemAndUnit ha
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨1, C.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))⟩
  | algebraMap r =>
    exact ⟨1, C.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := hy
    refine ⟨d₁ * d₂, C.mul_mem hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    have : i (d₁ * d₂) * (x + y) = i d₂ * (i d₁ * x) + i d₁ * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₂) h₁) (Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₁) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := hy
    refine ⟨d₁ * d₂, C.mul_mem hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    have : i (d₁ * d₂) * (x * y) = (i d₁ * x) * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ h₁ h₂

lemma isFractionSubalgebra_adjoinElemAndUnit {i : K →ₐ[k] K'} {C : Subalgebra k K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) {μ : K'}
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (u : K') : IsFractionSubalgebra (adjoinElemAndUnit i C μ u) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ {μ}) := by rw [hgen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := exists_mul_mem_adjoinElemAndUnit hCfrac μ u hr
  obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := exists_mul_mem_adjoinElemAndUnit hCfrac μ u hs
  by_cases hs0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by rw [hs0, div_zero, zero_div]⟩
  · have hi1 : i d₁ ≠ 0 := (map_ne_zero i).mpr hd₁0
    have hi2 : i d₂ ≠ 0 := (map_ne_zero i).mpr hd₂0
    refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₂) h₁, i d₁ * (i d₂ * s),
      Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₁) h₂, mul_ne_zero hi1 (mul_ne_zero hi2 hs0), ?_⟩
    field_simp

lemma mem_component_of_hasWeight {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {x : K'} (e : ℤ) (h : HasWeight i μ e x) :
    x ∈ G.pc (fun _ => e) := by
  rw [← SetLike.mem_coe, hGpc]; exact h

lemma isWeightInvariant_of_isGradedSubalgebra {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra k K'} (hE : G.IsGradedSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span k {g | g ∈ E ∧ IsWeightHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  rw [← SetLike.mem_coe, hGpc l] at h1
  exact h1

lemma isGradedSubalgebra_bot {j : ℕ} (G : TorusGrading k K' j) : G.IsGradedSubalgebra (⊥ : Subalgebra k K') := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra k K').algebraMap_mem c

lemma isInvariant_adjoin_of_forall_homogeneous (hGrad : GradedSubalgebraProperties k) {j : ℕ} (G : TorusGrading k K' j) {S : Set K'} (hS : ∀ f ∈ S, IsHomogeneous G f) :
    G.IsGradedSubalgebra (Algebra.adjoin k S) := by
  have h := hGrad.adjoin (isGradedSubalgebra_bot G) hS
  have he : Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ S) = Algebra.adjoin k S := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k K') ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rwa [he] at h

lemma isAffineChart_normalizedAdjoinUnit (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradedSubalgebraProperties k) {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : TorusGrading k K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    {C : Subalgebra k K} (hC : GlobalPresentations.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    GlobalPresentations.IsAffineChart (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ G.IsGradedSubalgebra (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ IsUnitIn (normalizedAdjoinUnit i C (μ ^ M * i c)) (μ ^ M * i c) := by
  have hμ : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hu0 : μ ^ M * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).mpr hc)
  have hfg := adjoinElemAndUnit_fg (i := i) hC.1 μ (μ ^ M * i c)
  have hfr := isFractionSubalgebra_adjoinElemAndUnit (i := i) hC.2.1 hgen (μ ^ M * i c)
  have hinv : G.IsGradedSubalgebra (adjoinElemAndUnit i C μ (μ ^ M * i c)) := by
    apply isInvariant_adjoin_of_forall_homogeneous hGrad
    rintro x (⟨y, -, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨_, mem_component_of_hasWeight G hGpc 0 ⟨y, by rw [zpow_zero, mul_one]⟩⟩
    · exact ⟨_, mem_component_of_hasWeight G hGpc 1 ⟨1, by rw [map_one, zpow_one, one_mul]⟩⟩
    · exact ⟨_, mem_component_of_hasWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩⟩
    · exact ⟨_, G.inv _ _ (mem_component_of_hasWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩)⟩
  rw [normalizedAdjoinUnit_eq_normalization hB hM hc hcinv]
  refine ⟨(hNF hfg hfr).1, hNI hinv hfg hfr, ?_, hu0, ?_⟩
  · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))))
  · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma comap_normalizedAdjoinUnit_eq_and_mem_spec (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradedSubalgebraProperties k) (hGL : InvariantChartDescends k)
    {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : TorusGrading k K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    {C : Subalgebra k K} (hC : GlobalPresentations.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    (normalizedAdjoinUnit i C (μ ^ M * i c)).comap i = C ∧ ∀ P ∈ spec (normalizedAdjoinUnit i C (μ ^ M * i c)), P.comap i ∈ spec C := by
  obtain ⟨hch, hinv, hu⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC hc hcinv
  obtain ⟨-, -, h3, h4⟩ := hGL K K' i μ (normalizedAdjoinUnit i C (μ ^ M * i c)) M c ht hgen hM hch (isWeightInvariant_of_isGradedSubalgebra G hGpc hinv) hu
  have hcm : (normalizedAdjoinUnit i C (μ ^ M * i c)).comap i = C := by
    have := h4 C
    rw [normalization_eq_self hB hC.2.2] at this
    exact this
  refine ⟨hcm, fun P hP => ?_⟩
  have := h3 P hP
  rwa [hcm] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end AffineChartsOfUnitAdjunction

section GeneratedOnDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mem_pow_span_of_subset_spanIn {R S : Subalgebra k K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ spanIn S T') :
    ∀ n : ℕ, ∀ x ∈ (Submodule.span R T) ^ n, x ∈ (Submodule.span S T') ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨⟨_, hRS y.2⟩, rfl⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      exact Submodule.mul_mem_mul (ih y hy) (spanIn_subset_spanIn_of_le hRS h hz)
    · intro y z hy hz
      exact Submodule.add_mem _ hy hz

lemma mem_of_forall_mem_spec (hB : SubalgebraSpecProperties k) {C : Subalgebra k K} {x : K} (h : ∀ R ∈ spec C, x ∈ R) : x ∈ C :=
  hB.mem_local.mpr h
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma inv_div_mem_of_isGeneratedOn (hB : SubalgebraSpecProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K} {C₁ : Subalgebra k A.K}
    (hC₁U : spec C₁ ⊆ quotientOpen A N M a b) {f₀ g₀ : A.K} (hg0 : g₀ ≠ 0)
    (hGa : IsGeneratedOn C₁ (pullback A.space a) {f₀}) (hGb : IsGeneratedOn C₁ (pullback A.space b) {g₀}) : (g₀ / f₀)⁻¹ ∈ C₁ := by
  rw [inv_div]
  apply mem_of_forall_mem_spec hB
  intro R hR
  have h1 : f₀ ∈ pullback A.space a R := by rw [hGa.2 R hR]; exact subset_spanIn rfl
  have h2 := (hC₁U hR).2.1 h1
  rw [hGb.2 R hR] at h2
  exact div_mem_of_mem_spanIn_singleton hg0 h2

lemma exists_dominates_of_mem_spec_normalizedAdjoinUnit (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradedSubalgebraProperties k) (hGL : InvariantChartDescends k)
    (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (G : TorusGrading k B.K 1)
    (hGpc : ∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x}) {C₁ : Subalgebra k A.K} (hC₁ : GlobalPresentations.IsAffineChart C₁)
    (hC₁U : spec C₁ ⊆ quotientOpen A N M a b) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hGa : IsGeneratedOn C₁ (pullback A.space a) {f₀}) (hGb : IsGeneratedOn C₁ (pullback A.space b) {g₀}) :
    ∀ P ∈ spec (normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀))), ∃ R₂ ∈ B.space, Dominates P R₂ := by
  intro P hP
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have hc0 : g₀ / f₀ ≠ 0 := div_ne_zero hg0 hf0
  have hcinv := inv_div_mem_of_isGeneratedOn hB hC₁U hg0 hGa hGb
  obtain ⟨hch, -, hu⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC₁ hc0 hcinv
  obtain ⟨-, hsp⟩ := comap_normalizedAdjoinUnit_eq_and_mem_spec hB hNF hNI hGrad hGL ht hgen hM G hGpc hC₁ hc0 hcinv
  have hPc := hsp P hP
  obtain ⟨hnblc, -, hπc⟩ := hC₁U hPc
  obtain ⟨R, hR, hdR, -, -⟩ := exists_of_mem_normalizedBlowup hB hnblc
  obtain ⟨hPl, hPn, -⟩ := hB.pt ⟨_, hch, hP⟩
  have hDP := le_of_mem_spec hP
  have hdP : Dominates P (R.map i) := dominates_map_of_dominates_comap i hdR
  have hμP : μ ∈ P := hDP (mem_normalizedAdjoinUnit_of_pow_mul hB hM hc0 hcinv)
  have hμ0 : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hpP : ∀ p ∈ powIdeal A.F.π N R, i p / μ ∈ P := by
    intro p hp
    apply mem_of_pow_mem_of_isNormal hPn hM
    have hpM : p ^ M ∈ powIdeal A.boundaryIdeal (N * M) (P.comap i) := by
      have h1 : p ^ M ∈ (Submodule.span R (A.F.π R)) ^ (N * M) := by
        rw [pow_mul]; exact Submodule.pow_mem_pow _ hp M
      have hpi : A.boundaryIdeal (P.comap i) = spanIn (P.comap i) (A.F.π R) :=
        hI.pull_at A.F.var hR (isLocalSubalgebra_comap i hPl) (dominates_comap_of_dominates_map i hdP)
      show p ^ M ∈ ((Submodule.span (P.comap i) (A.boundaryIdeal (P.comap i))) ^ (N * M) : Submodule _ A.K)
      refine mem_pow_span_of_subset_spanIn hdR.1 ?_ (N * M) _ h1
      rw [hpi]; exact subset_spanIn.trans (spanIn_mono le_rfl) |>.trans (fun x hx => subset_spanIn hx)
    have hg : g₀ ∈ pullback A.space b (P.comap i) := by rw [hGb.2 _ hPc]; exact subset_spanIn rfl
    have hm : p ^ M * g₀ ∈ pullback A.space a (P.comap i) := hπc (subset_spanIn ⟨_, hpM, _, hg, rfl⟩)
    rw [hGa.2 _ hPc] at hm
    have hq : p ^ M * g₀ / f₀ ∈ P.comap i := div_mem_of_mem_spanIn_singleton hf0 hm
    have hid : (i p / μ) ^ M = i (p ^ M * g₀ / f₀) * (μ ^ M * i (g₀ / f₀))⁻¹ := by
      have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
      have hg' : i g₀ ≠ 0 := (map_ne_zero i).mpr hg0
      rw [map_div₀, map_mul, map_pow, map_div₀]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hμ0)]
    rw [hid]
    exact P.mul_mem hq (hDP hu.2.2)
  have hNle : GlobalPresentations.normalization (Algebra.adjoin k ((R.map i : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ _ : Unit, (fun f => i f / μ) '' powIdeal A.F.π N R)) ≤ P := by
    refine normalization_le hB hPn (Algebra.adjoin_le ?_)
    rintro x ((hx | ⟨_, rfl⟩) | hx)
    · exact hdP.1 hx
    · exact hμP
    · obtain ⟨_, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact hpP p hp
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre hPl hNle
  refine ⟨R₂, ?_, hd₂⟩
  have hle2 : R.map i ≤ R₂ := fun x hx =>
    le_of_mem_spec hR₂ (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl hx))))
  show R₂ ∈ B.F.X
  rw [hc.X_eq]
  refine ⟨R, hR, ⟨hle2, fun x hx => ⟨hle2 hx.1, fun hu => (hdP.2 hx).2 ⟨hd₂.1 hu.1, hu.2.1, hd₂.1 hu.2.2⟩⟩⟩, hR₂⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end GeneratedOnDomination

section HomogeneousGeneratorsOfPullback

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isInvariant_of_hasWeight_component (hGrad : GradedSubalgebraProperties k) {j : ℕ} (G0 : TorusGrading k K' j) {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasWeight i μ e x) {E : Subalgebra k K'} (hE : G0.IsGradedSubalgebra E) :
    G.IsGradedSubalgebra E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e)
    (Submodule.mem_inf.mpr ⟨mem_component_of_hasWeight G hGpc e he, (hc L).2⟩)

lemma exists_finite_homogeneous_generators_pullback (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hGrad : GradedSubalgebraProperties k) {j : ℕ} {W : BirationalSpace k K'} (hW : IsNormalSeparatedVariety W)
    (G0 : TorusGrading k K' j) (hW0 : G0.IsCoveredByGradedCharts W) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J) (hJ0 : G0.IsHomogeneousIdeal W J)
    (G : TorusGrading k K' 1) (hG0G : ∀ {E : Subalgebra k K'}, G0.IsGradedSubalgebra E → G.IsGradedSubalgebra E)
    (hHom : ∀ L (x : K'), x ∈ G0.pc L → IsHomogeneous G x)
    {D : Subalgebra k K'} (hD : GlobalPresentations.IsAffineChart D) (hDG : G.IsGradedSubalgebra D)
    (hover : ∀ P ∈ spec D, ∃ R₂ ∈ W, Dominates P R₂) :
    ∃ S : Set K', S.Finite ∧ S ⊆ D ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty ∧
      ∀ O : Subalgebra k K', IsLocalSubalgebra O → D ≤ O → pullback W J O = spanIn O S := by
  have hloc : ∀ P ∈ spec D, ∃ A' S', GlobalPresentations.IsAffineChart A' ∧ G.IsGradedSubalgebra A' ∧ P ∈ spec A' ∧ IsGeneratedOn A' (pullback W J) S' ∧
      (∀ f ∈ S', IsHomogeneous G f) ∧ ∃ f ∈ S', f ≠ 0 := by
    intro P hP
    obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
    obtain ⟨A₂, hA₂, hA₂i, hR₂A, hA₂W⟩ := hW0 R₂ hR₂
    obtain ⟨S₂, -, hgen, hS₂h, hS₂0, ⟨f, hf⟩⟩ := hI.inv_fin hJ hJ0 hA₂ hA₂i hA₂W
    have hA₂P : A₂ ≤ P := (le_of_mem_spec hR₂A).trans hd₂.1
    obtain ⟨h, hh, hhG, hhU, hA₂h⟩ := hGrad.spread hDG (hG0G hA₂i) hA₂.1 hP hA₂P
    obtain ⟨hch, hsp⟩ := hB.away_chart hD hh hhU.2.1
    have hinv : G.IsGradedSubalgebra (localizationAway D h) := hGrad.adjoin hDG (by
      rintro x rfl
      obtain ⟨l, hl⟩ := hhG
      exact ⟨-l, G.inv _ _ hl⟩)
    refine ⟨localizationAway D h, S₂, hch, hinv, by rw [hsp]; exact ⟨hP, hhU⟩, ⟨hgen.1.trans hA₂h, ?_⟩,
      fun f hf => let ⟨L, hL⟩ := hS₂h f hf; hHom L f hL, f, hf, hS₂0 f hf⟩
    intro P' hP'
    have hP'l : IsLocalSubalgebra P' := (hB.spec_iff.mp hP').1
    obtain ⟨R₄, ⟨hR₄, hd₄⟩, -⟩ := hB.centre hP'l (hA₂h.trans (le_of_mem_spec hP'))
    rw [hI.pull_at hW (hA₂W hR₄) hP'l hd₄, hgen.2 R₄ hR₄]
    exact spanIn_spanIn hd₄.1
  have hIdl : IsCoherentIdeal (spec D) (pullback W J) := hI.loc fun P hP =>
    let ⟨A', S', h1, _, h3, h4, _, h6⟩ := hloc P hP; ⟨A', S', h1, h3, h4, h6⟩
  have hInv : G.IsHomogeneousIdeal (spec D) (pullback W J) := hI.inv_loc fun P hP =>
    let ⟨A', S', h1, h2, h3, h4, h5, _⟩ := hloc P hP; ⟨A', S', h1, h2, h3, h4, h5⟩
  obtain ⟨S, hSf, hgen, hSh, hS0, hSne⟩ := hI.inv_fin hIdl hInv hD hDG subset_rfl
  refine ⟨S, hSf, hgen.1, hSh, hS0, hSne, fun O hO hDO => ?_⟩
  obtain ⟨P, ⟨hP, hdP⟩, -⟩ := hB.centre hO hDO
  obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
  have hPl : IsLocalSubalgebra P := (hB.spec_iff.mp hP).1
  have e1 := hI.pull_at (J := J) hW hR₂ hO (dominates_trans hdP hd₂)
  have e2 := hI.pull_at (J := J) hW hR₂ hPl hd₂
  rw [e1, ← spanIn_spanIn hdP.1, ← e2, hgen.2 P hP, spanIn_spanIn hdP.1]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end HomogeneousGeneratorsOfPullback

section PowerIdealQuotients

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {R₀ : Subalgebra k K} {O : Subalgebra k K'} (hle : R₀ ≤ O.comap i)
    (φ : K → K') (hφ : ∀ r x, φ (r * x) = i r * φ x) (f : K) :
    spanIn O (φ '' spanIn R₀ {f}) = spanIn O {φ f} := by
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hx
    rw [hφ, mem_spanIn_singleton]
    exact ⟨i r, hle hr, rfl⟩
  · exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr (subset_spanIn ⟨f, subset_spanIn rfl, rfl⟩))

lemma spanIn_singleton_eq_of_isUnitIn_div {O : Subalgebra k K'} {x y : K'} (hy : y ≠ 0) (h : IsUnitIn O (x / y)) :
    spanIn O {x} = spanIn O {y} := by
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy).symm
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr ?_)
    rw [mem_spanIn_singleton]
    exact ⟨x / y, h.1, hx⟩
  · refine spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr ?_)
    rw [mem_spanIn_singleton]
    have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_div])
    refine ⟨(x / y)⁻¹, h.2.2, ?_⟩
    rw [inv_div, div_mul_cancel₀ y hx0]
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma map_div_mem_of_mem_powIdeal (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hM : 0 < M) {Pc R : Subalgebra k A.K} (hPc : Pc ∈ quotientOpen A N M a b) (hR : R ∈ A.space) (hPl : IsLocalSubalgebra Pc)
    (hdR : Dominates Pc R) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.space a Pc = spanIn Pc {f₀}) (hpb : pullback A.space b Pc = spanIn Pc {g₀})
    {Q : Subalgebra k B.K} (hQ : IsNormal Q) (hPQ : ∀ x ∈ Pc, i x ∈ Q) (hμ0 : μ ≠ 0)
    (huQ : (μ ^ M * i (g₀ / f₀))⁻¹ ∈ Q) :
    ∀ p ∈ powIdeal A.F.π N R, i p / μ ∈ Q := by
  intro p hp
  apply mem_of_pow_mem_of_isNormal hQ hM
  have hpM : p ^ M ∈ powIdeal A.boundaryIdeal (N * M) Pc := by
    have h1 : p ^ M ∈ (Submodule.span R (A.F.π R)) ^ (N * M) := by
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ hp M
    have hpi : A.boundaryIdeal Pc = spanIn Pc (A.F.π R) := hI.pull_at A.F.var hR hPl hdR
    show p ^ M ∈ ((Submodule.span Pc (A.boundaryIdeal Pc)) ^ (N * M) : Submodule _ A.K)
    refine mem_pow_span_of_subset_spanIn hdR.1 ?_ (N * M) _ h1
    rw [hpi]
    exact fun x hx => subset_spanIn (subset_spanIn hx)
  have hg : g₀ ∈ pullback A.space b Pc := by
    rw [hpb]
    exact subset_spanIn rfl
  have hm : p ^ M * g₀ ∈ pullback A.space a Pc := hPc.2.2 (subset_spanIn ⟨_, hpM, _, hg, rfl⟩)
  rw [hpa] at hm
  have hq : p ^ M * g₀ / f₀ ∈ Pc := div_mem_of_mem_spanIn_singleton hf0 hm
  have hid : (i p / μ) ^ M = i (p ^ M * g₀ / f₀) * (μ ^ M * i (g₀ / f₀))⁻¹ := by
    have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
    have hg' : i g₀ ≠ 0 := (map_ne_zero i).mpr hg0
    rw [map_div₀, map_mul, map_pow, map_div₀]
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hμ0)]
  rw [hid]
  exact Q.mul_mem (hPQ _ hq) huQ

lemma spanIn_map_pullback_eq_iff_isUnitIn {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : IdealSheaf k A.K}
    {R₀ : Subalgebra k A.K} {O : Subalgebra k B.K} (hle : R₀ ≤ O.comap i) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0)
    (hg0 : g₀ ≠ 0) (hμ0 : μ ≠ 0)
    (hpa : pullback A.space a R₀ = spanIn R₀ {f₀}) (hpb : pullback A.space b R₀ = spanIn R₀ {g₀}) :
    (spanIn O (i '' pullback A.space a R₀) = spanIn O ((fun y => μ ^ M * i y) '' pullback A.space b R₀)) ↔
      IsUnitIn O (μ ^ M * i (g₀ / f₀)) := by
  have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
  have hx0 : μ ^ M * i g₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) ((map_ne_zero i).mpr hg0)
  have e1 : spanIn O (i '' pullback A.space a R₀) = spanIn O {i f₀} := by
    rw [hpa]
    exact spanIn_image_spanIn_singleton i hle i (fun r x => map_mul i r x) f₀
  have e2 : spanIn O ((fun y => μ ^ M * i y) '' pullback A.space b R₀) = spanIn O {μ ^ M * i g₀} := by
    rw [hpb]
    exact spanIn_image_spanIn_singleton i hle _ (fun r x => by simp only [map_mul]; ring) g₀
  have hu : μ ^ M * i (g₀ / f₀) = μ ^ M * i g₀ / i f₀ := by
    rw [map_div₀, mul_div_assoc]
  rw [e1, e2, hu]
  constructor
  · intro h
    exact isUnitIn_div_of_spanIn_eq hx0 hf' h.symm
  · intro h
    exact (spanIn_singleton_eq_of_isUnitIn_div hf' h).symm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end PowerIdealQuotients

section DescentIdealMonomials

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma span_singleton_pow {O : Subalgebra k K'} (y : K') (n : ℕ) :
    (Submodule.span O {y}) ^ n = Submodule.span O {y ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, span_singleton_mul_span_singleton, pow_succ]

lemma map_pow_mul_zpow_neg (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) (M : ℕ) (g c : K) (e : ℤ) :
    i (g ^ M * c ^ (-e)) = (μ ^ M * i c) ^ (-e) * (i g * μ ^ e) ^ M := by
  rw [map_mul, map_pow, map_zpow₀]; exact pow_mul_zpow_neg_eq_zpow_neg_mul_pow (i g) (i c) μ M e hμ
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma pow_mul_zpow_mem_descentIdeal (hB : SubalgebraSpecProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hμ0 : μ ≠ 0) {R₀ C₁ : Subalgebra k A.K} (hR₀C : R₀ ∈ spec C₁) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.space a R₀ = spanIn R₀ {f₀}) (hpb : pullback A.space b R₀ = spanIn R₀ {g₀})
    (hDc : (normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀))).comap i = C₁)
    {S : Set B.K} (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ O →
      pullback B.space Ξ O = spanIn O S) (hSD : S ⊆ normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)))
    {g : A.K} {e : ℤ} (ht : i g * μ ^ e ∈ S) :
    g ^ M * (g₀ / f₀) ^ (-e) ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  have hid := map_pow_mul_zpow_neg i hμ0 M g (g₀ / f₀) e
  rw [← hu₀] at hid
  refine ⟨?_, ?_⟩
  · have : i (g ^ M * (g₀ / f₀) ^ (-e)) ∈ normalizedAdjoinUnit i C₁ u₀ := by
      rw [hid]
      exact Subalgebra.mul_mem _ (zpow_mem_of_inv_mem mem_normalizedAdjoinUnit inv_mem_normalizedAdjoinUnit _) (Subalgebra.pow_mem _ (hSD ht) _)
    have h2 : g ^ M * (g₀ / f₀) ^ (-e) ∈ (normalizedAdjoinUnit i C₁ u₀).comap i := this
    rw [hDc] at h2
    exact le_of_mem_spec hR₀C h2
  · rintro O ⟨hOv, hle, hμO, hspan⟩
    obtain ⟨hOl, hOn, -⟩ := hB.val hOv
    have huO : IsUnitIn O u₀ := (spanIn_map_pullback_eq_iff_isUnitIn hle hf0 hg0 hμ0 hpa hpb).mp hspan
    have hDO : normalizedAdjoinUnit i C₁ u₀ ≤ O := by
      refine normalization_le hB hOn (Algebra.adjoin_le ?_)
      rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
      · exact hle (le_of_mem_spec hR₀C hz)
      · exact huO.1
      · exact huO.2.2
    have htO : i g * μ ^ e ∈ pullback B.space Ξ O := by rw [hS O hOl hDO]; exact subset_spanIn ht
    show i (g ^ M * (g₀ / f₀) ^ (-e)) ∈ ((Submodule.span O (pullback B.space Ξ O)) ^ M : Submodule O B.K)
    rw [hid]
    have hp : (i g * μ ^ e) ^ M ∈ (Submodule.span O (pullback B.space Ξ O)) ^ M :=
      Submodule.pow_mem_pow _ (Submodule.subset_span htO) M
    have := Submodule.smul_mem _ (⟨u₀ ^ (-e), zpow_mem_of_inv_mem huO.1 huO.2.2 _⟩ : O) hp
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma div_mem_comap_of_mem_descentIdeal (hB : SubalgebraSpecProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hμ0 : μ ≠ 0) {R₀ C₁ : Subalgebra k A.K} {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.space a R₀ = spanIn R₀ {f₀}) (hpb : pullback A.space b R₀ = spanIn R₀ {g₀})
    {S : Set B.K} (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ O →
      pullback B.space Ξ O = spanIn O S)
    {R' : Subalgebra k B.K} (hR'n : IsNormal R') (hDR : normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ R')
    (hR₀ : R₀ ≤ R'.comap i) (hμR : μ ∈ R') (huR : IsUnitIn R' (μ ^ M * i (g₀ / f₀)))
    {g : A.K} {e : ℤ} (hy0 : i g * μ ^ e ≠ 0) (hgen : spanIn R' S = spanIn R' {i g * μ ^ e})
    {h : A.K} (hh : h ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀) :
    h / (g ^ M * (g₀ / f₀) ^ (-e)) ∈ R'.comap i := by
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  set y := i g * μ ^ e with hy
  have hid := map_pow_mul_zpow_neg i hμ0 M g (g₀ / f₀) e
  rw [← hu₀, ← hy] at hid
  show i (h / (g ^ M * (g₀ / f₀) ^ (-e))) ∈ R'
  rw [map_div₀, hid]
  apply hR'n
  rw [hB.normal_val]
  intro O hOv hRO
  obtain ⟨hOl, -, -⟩ := hB.val hOv
  have hle : R₀ ≤ O.comap i := fun x hx => hRO (hR₀ hx)
  have huO : IsUnitIn O u₀ := ⟨hRO huR.1, huR.2.1, hRO huR.2.2⟩
  have hW : O ∈ DescentIdeals.wallValuationRings A B i μ M a b R₀ :=
    ⟨hOv, hle, hRO hμR, (spanIn_map_pullback_eq_iff_isUnitIn hle hf0 hg0 hμ0 hpa hpb).mpr huO⟩
  have hhO := hh.2 O hW
  have hpO : pullback B.space Ξ O ⊆ spanIn O {y} := by
    rw [hS O hOl (hDR.trans hRO)]
    refine spanIn_subset_of_subset_spanIn (fun x hx => ?_)
    have hx' : x ∈ spanIn R' {y} := hgen ▸ subset_spanIn hx
    exact spanIn_subset_spanIn_of_le hRO subset_spanIn hx'
  have h1 : i h ∈ (Submodule.span O {y}) ^ M :=
    mem_pow_span_of_subset_spanIn le_rfl (by rw [show spanIn O {y} = spanIn O {y} from rfl]; exact hpO) M _ hhO
  rw [span_singleton_pow] at h1
  obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.mp (show i h ∈ spanIn O {y ^ M} from h1)
  have hyM : y ^ M ≠ 0 := pow_ne_zero _ hy0
  have hu0 : u₀ ≠ 0 := huR.2.1
  have : i h / (u₀ ^ (-e) * y ^ M) = r * u₀ ^ e := by
    rw [hre, zpow_neg]; field_simp
  rw [this]
  exact O.mul_mem hr (zpow_mem_of_inv_mem huO.1 huO.2.2 e)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end DescentIdealMonomials

section NormalDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma le_of_isNormal_of_dominates (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K}
    {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K} (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (hΞ : IsCoherentIdeal B.space Ξ)
    {R₀ : Subalgebra k A.K} (hR₀U : R₀ ∈ quotientOpen A N M a b) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.space a R₀ = spanIn R₀ {f₀}) (hpb : pullback A.space b R₀ = spanIn R₀ {g₀})
    {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ) (hdq : Dominates (R'.comap i) R₀)
    {D : Subalgebra k B.K} (hDR : D ≤ R') {S : Set B.K}
    (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → D ≤ O → pullback B.space Ξ O = spanIn O S)
    {y : B.K} (hyS : y ∈ S) (hy0 : y ≠ 0) (hgen : spanIn R' S = spanIn R' {y})
    {L : Subalgebra k B.K} (hLn : IsNormal L) (hLl : IsLocalSubalgebra L) (hdL : Dominates R' L) (hDL : D ≤ L)
    (hR₀L : ∀ x ∈ R₀, i x ∈ L) (hμL : μ ∈ L) (huL : (μ ^ M * i (g₀ / f₀))⁻¹ ∈ L)
    (hSL : ∀ t ∈ S, t / y ∈ L) : R' ≤ L := by
  have hμ0 : μ ≠ 0 := fun h => hc.indep.transcendental () (h ▸ isAlgebraic_zero)
  obtain ⟨R₁, hR₁, hd₁, hR'l, -⟩ := exists_of_mem_normalizedBlowup hB hR'
  have hR₁' : R₁ ∈ B.F.X := hR₁
  rw [hc.X_eq] at hR₁'
  obtain ⟨R, hR, hdR, hR₁spec⟩ := hR₁'
  obtain ⟨Rb, hRb, hdRb, hR₀l, -⟩ := exists_of_mem_normalizedBlowup hB hR₀U.1
  have hRq1 : Dominates (R'.comap i) R := dominates_comap_of_dominates_map i (dominates_trans hd₁ hdR)
  have hRq2 : Dominates (R'.comap i) Rb := dominates_trans hdq hdRb
  have hRe : R = Rb := hV.dom_eq A.F.var hR hRb (isLocalSubalgebra_comap i hR'l) hRq1 hRq2
  subst hRe
  have hNrL : GlobalPresentations.normalization (Algebra.adjoin k ((R.map i : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ _ : Unit, (fun f => i f / μ) '' powIdeal A.F.π N R)) ≤ L := by
    refine normalization_le hB hLn (Algebra.adjoin_le ?_)
    rintro x ((⟨z, hz, rfl⟩ | ⟨_, rfl⟩) | hx)
    · exact hR₀L z (hdRb.1 hz)
    · exact hμL
    · obtain ⟨_, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact map_div_mem_of_mem_powIdeal hI hM hR₀U hR hR₀l hdRb hf0 hg0 hpa hpb hLn hR₀L hμ0 huL p hp
  have hR₁L : R₁ ≤ L := le_of_mem_spec_of_dominates hB hR₁spec hNrL hdL hd₁.1
  have hLR : L ≤ R' := hdL.1
  have hdL1 : Dominates L R₁ :=
    ⟨hR₁L, fun x hx => ⟨hR₁L hx.1, fun hu => (hd₁.2 hx).2 ⟨hLR hu.1, hu.2.1, hLR hu.2.2⟩⟩⟩
  have hpL : pullback B.space Ξ L = spanIn L (Ξ R₁) := hI.pull_at B.F.var hR₁ hLl hdL1
  have hXiL : Ξ R₁ ⊆ spanIn L S := by
    rw [← hS L hLl hDL, hpL]; exact subset_spanIn
  have hdiv : ∀ x ∈ Ξ R₁, x / y ∈ L := by
    intro x hx
    refine spanIn_induction (p := fun x => x / y ∈ L) ?_ hSL ?_ ?_ (hXiL hx)
    · rw [zero_div]; exact L.zero_mem
    · intro x z hx hz; rw [add_div]; exact L.add_mem hx hz
    · intro r hr x hx; rw [mul_div_assoc]; exact L.mul_mem hr hx
  have hJR : Ξ R₁ = spanIn R₁ (Ξ R₁) := (hI.at_pt (isOpenIn_self hV B.F.var) hΞ hR₁).2.1.symm
  obtain ⟨s', hs', hs'0, hR'blc⟩ := (hN.at_pt B.F.var hΞ hR₁ hJR).mp ⟨hR', hd₁.1⟩
  have hblcR := le_of_mem_spec hR'blc
  have hqR : ∀ x ∈ Ξ R₁, x / s' ∈ R' := fun x hx =>
    hblcR (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hpR' : pullback B.space Ξ R' = spanIn R' (Ξ R₁) := hI.pull_at B.F.var hR₁ hR'l hd₁
  have hyR : y / s' ∈ R' := by
    have : y ∈ spanIn R' (Ξ R₁) := by rw [← hpR', hS R' hR'l hDR]; exact subset_spanIn hyS
    refine spanIn_induction (p := fun x => x / s' ∈ R') ?_ hqR ?_ ?_ this
    · rw [zero_div]; exact R'.zero_mem
    · intro x z hx hz; rw [add_div]; exact R'.add_mem hx hz
    · intro r hr x hx; rw [mul_div_assoc]; exact R'.mul_mem hr hx
  have hsR : s' / y ∈ R' := by
    have : s' ∈ spanIn R' {y} := by
      rw [← hgen, ← hS R' hR'l hDR, hpR']; exact subset_spanIn hs'
    exact div_mem_of_mem_spanIn_singleton hy0 this
  have hU : IsUnitIn R' (s' / y) := ⟨hsR, div_ne_zero hs'0 hy0, by rw [inv_div]; exact hyR⟩
  have hUL : IsUnitIn L (s' / y) := isUnitIn_of_dominates hdL (hdiv s' hs') hU
  have hblcL : normalizedBlowupChart R₁ (Ξ R₁) s' ≤ L := by
    refine normalization_le hB hLn (Algebra.adjoin_le (Set.union_subset (fun x hx => hR₁L hx) ?_))
    rintro _ ⟨x, hx, rfl⟩
    have : x / s' = (x / y) * (s' / y)⁻¹ := by field_simp
    show x / s' ∈ L
    rw [this]
    exact L.mul_mem (hdiv x hx) hUL.2.2
  exact le_of_mem_spec_of_dominates hB hR'blc hblcL hdL le_rfl
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end NormalDomination

section QuotientPointsInBlowup

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem quotientPointMemBlowup_of_wallPrincipal (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hGrad : GradedSubalgebraProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) (hMu : WeightGradingExists k) (hGL : InvariantChartDescends k) (hWP : WallIdealsPrincipal k) (hQU : QuotientOpenLiesOver k) : DescentIdeals.QuotientPointMemBlowup k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' R₀ hR₀ hdq
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have hμ0 : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨G, hGpc, hGhom⟩ := hMu A B i μ N hc
  obtain ⟨hsQ, hUopen, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨C₁, hC₁, hR₀C, hC₁U, f₀, g₀, hf0, hg0, hGa, hGb⟩ :=
    exists_affineChart_isGeneratedOn_pullback hB hI hV hN ha.1.1 hb.1.1 hsQ.1.1 hUopen hR₀
  have hpa := hGa.2 R₀ hR₀C
  have hpb := hGb.2 R₀ hR₀C
  have hc0 : g₀ / f₀ ≠ 0 := div_ne_zero hg0 hf0
  have hcinv := inv_div_mem_of_isGeneratedOn hB hC₁U hg0 hGa hGb
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  obtain ⟨hDch, hDG, -⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC₁ hc0 hcinv
  obtain ⟨hDcomap, -⟩ := comap_normalizedAdjoinUnit_eq_and_mem_spec hB hNF hNI hGrad hGL ht hgen hM G hGpc hC₁ hc0 hcinv
  have hover := exists_dominates_of_mem_spec_normalizedAdjoinUnit hB hNF hNI hGrad hGL hI hc hM G hGpc hC₁ hC₁U hf0 hg0 hGa hGb
  obtain ⟨S, hSf, hSD, hSh, hS0, hSne, hS⟩ := exists_finite_homogeneous_generators_pullback hB hI hGrad B.F.var B.F.G B.F.inv hΞ.1.1 hΞ.1.2.1 G
    (isInvariant_of_hasWeight_component hGrad B.F.G G hGpc hGhom)
    (fun L x hx => let ⟨e, he⟩ := hGhom L x hx; ⟨_, mem_component_of_hasWeight G hGpc e he⟩) hDch hDG hover
  obtain ⟨R₁, hR₁, hd₁, hR'l, -⟩ := exists_of_mem_normalizedBlowup hB hR'.1
  have hRql := isLocalSubalgebra_comap i hR'l
  obtain ⟨A', hA', hR'A', -⟩ := hV.pt (hN.var B.F.var hΞ.1.1).1 hR'.1
  obtain ⟨-, hR'n, -⟩ := hB.pt ⟨A', hA', hR'A'⟩
  have hRqn : IsNormal (R'.comap i) := isNormal_comap i hR'n
  have hμR : μ ∈ R' := by
    have hR₁' : R₁ ∈ B.F.X := hR₁
    rw [hc.X_eq] at hR₁'
    obtain ⟨R, -, -, hsp⟩ := hR₁'
    exact hd₁.1 (mem_of_mem_spec_normalization_adjoin hsp (Or.inl (Or.inr ⟨(), rfl⟩)))
  obtain ⟨Rb, hRb, hdRb, hR₀l, -⟩ := exists_of_mem_normalizedBlowup hB hR₀.1
  have hpq : ∀ (J : IdealSheaf k A.K) (t : A.K), pullback A.space J R₀ = spanIn R₀ {t} →
      pullback A.space J (R'.comap i) = spanIn (R'.comap i) {t} := by
    intro J t hJ
    rw [hI.pull_at A.F.var hRb hRql (dominates_trans hdq hdRb), ← spanIn_spanIn hdq.1,
      ← hI.pull_at A.F.var hRb hR₀l hdRb, hJ, spanIn_spanIn hdq.1]
  obtain ⟨f, g, hf, hg, -, -, hu, hqa, hqb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  have hUf : IsUnitIn (R'.comap i) (f₀ / f) := isUnitIn_div_of_spanIn_eq hf0 hf ((hpq a f₀ hpa).symm.trans hqa)
  have hUg : IsUnitIn (R'.comap i) (g₀ / g) := isUnitIn_div_of_spanIn_eq hg0 hg ((hpq b g₀ hpb).symm.trans hqb)
  have huR : IsUnitIn R' u₀ := by
    have heq : u₀ = (μ ^ M * i g / i f) * i (g₀ / g) * (i (f₀ / f))⁻¹ := by
      have hf' : i f ≠ 0 := (map_ne_zero i).mpr hf
      have hg' : i g ≠ 0 := (map_ne_zero i).mpr hg
      have hf0' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
      rw [hu₀]; simp only [map_div₀]; field_simp
    rw [heq]
    exact isUnitIn_mul (isUnitIn_mul hu ((isUnitIn_comap_iff i).mp hUg)) (isUnitIn_inv ((isUnitIn_comap_iff i).mp hUf))
  have hDR : normalizedAdjoinUnit i C₁ u₀ ≤ R' := normalization_le hB hR'n (Algebra.adjoin_le (by
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    exacts [hdq.1 (le_of_mem_spec hR₀C hz), huR.1, huR.2.2]))
  have hSR : pullback B.space Ξ R' = spanIn R' S := hS R' hR'l hDR
  obtain ⟨gP, hgP⟩ := (hN.var B.F.var hΞ.1.1).2.2.1 R' hR'.1
  have hgP0 : gP ≠ 0 := by
    rintro rfl
    obtain ⟨t₀, ht₀⟩ := hSne
    have : t₀ ∈ spanIn R' {(0 : B.K)} := by rw [← hgP, hSR]; exact subset_spanIn ht₀
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.mp this
    exact hS0 t₀ ht₀ (by rw [hr, mul_zero])
  obtain ⟨y, hyS, hy0, hgenY⟩ := hB.gen_of_princ hR'l hgP0 (hSR.symm.trans hgP)
  obtain ⟨l, hl⟩ := hSh y hyS
  have hwy : HasWeight i μ (l 0) y := by rw [← SetLike.mem_coe, hGpc] at hl; exact hl
  obtain ⟨gy, rfl⟩ := hwy
  set e := l 0 with he
  set s := gy ^ M * (g₀ / f₀) ^ (-e) with hs
  have hgy0 : gy ≠ 0 := by rintro rfl; exact hy0 (by rw [map_zero, zero_mul])
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero _ hgy0) (zpow_ne_zero _ hc0)
  have hsr : s ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := pow_mul_zpow_mem_descentIdeal hB hμ0 hR₀C hf0 hg0 hpa hpb hDcomap hS hSD hyS
  have hq : ∀ h ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀, h / s ∈ R'.comap i := fun h hh =>
    div_mem_comap_of_mem_descentIdeal hB hμ0 hf0 hg0 hpa hpb hS hR'n hDR hdq.1 hμR huR hy0 hgenY hh
  have hw : ∀ t : S, ∃ ge : A.K × ℤ, (t : B.K) = i ge.1 * μ ^ ge.2 := by
    intro t
    obtain ⟨l', hl'⟩ := hSh t t.2
    rw [← SetLike.mem_coe, hGpc] at hl'
    obtain ⟨g', hg'⟩ := hl'
    exact ⟨(g', l' 0), hg'⟩
  choose ge hge using hw
  set T : Set A.K := Set.range (fun t : S => (ge t).1 ^ M * (g₀ / f₀) ^ (-(ge t).2)) with hT
  have hTf : T.Finite := by
    haveI := hSf.to_subtype
    exact Set.finite_range _
  have hTr : T ⊆ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
    rintro _ ⟨t, rfl⟩
    have ht : i (ge t).1 * μ ^ (ge t).2 ∈ S := by rw [← hge t]; exact t.2
    exact pow_mul_zpow_mem_descentIdeal hB hμ0 hR₀C hf0 hg0 hpa hpb hDcomap hS hSD ht
  have hC : GlobalPresentations.IsAffineChart (normalizedBlowupChart C₁ T s) := (hN.blc_chart hC₁ hTf).1
  have hC₁C : C₁ ≤ normalizedBlowupChart C₁ T s := fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
  have hcinvC := hC₁C hcinv
  have hCRq : normalizedBlowupChart C₁ T s ≤ R'.comap i := by
    refine normalization_le hB hRqn (Algebra.adjoin_le (Set.union_subset (fun x hx => hdq.1 (le_of_mem_spec hR₀C hx)) ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact hq x (hTr hx)
  obtain ⟨hEch, -, -⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC hc0 hcinvC
  obtain ⟨-, hEsp⟩ := comap_normalizedAdjoinUnit_eq_and_mem_spec hB hNF hNI hGrad hGL ht hgen hM G hGpc hC hc0 hcinvC
  have hER : normalizedAdjoinUnit i (normalizedBlowupChart C₁ T s) u₀ ≤ R' := normalization_le hB hR'n (Algebra.adjoin_le (by
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    exacts [hCRq hz, huR.1, huR.2.2]))
  obtain ⟨L, ⟨hLE, hdL⟩, -⟩ := hB.centre hR'l hER
  obtain ⟨hLl, hLn, -⟩ := hB.pt ⟨_, hEch, hLE⟩
  have hEL := le_of_mem_spec hLE
  have hDE : normalizedAdjoinUnit i C₁ u₀ ≤ normalizedAdjoinUnit i (normalizedBlowupChart C₁ T s) u₀ :=
    normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hC₁C)))
  have hR₀L : ∀ x ∈ R₀, i x ∈ L := by
    intro x hx
    obtain ⟨a', ha', b', hb', hU, rfl⟩ := (hB.spec_iff.mp hR₀C).2.2 x hx
    have hUR : IsUnitIn R' (i b') := (isUnitIn_comap_iff i).mp ⟨hdq.1 hU.1, hU.2.1, hdq.1 hU.2.2⟩
    have hUL := isUnitIn_of_dominates hdL (hEL (apply_mem_normalizedAdjoinUnit (hC₁C hb'))) hUR
    rw [map_div₀, div_eq_mul_inv]
    exact L.mul_mem (hEL (apply_mem_normalizedAdjoinUnit (hC₁C ha'))) hUL.2.2
  have hμL : μ ∈ L := hEL (mem_normalizedAdjoinUnit_of_pow_mul hB hM hc0 hcinvC)
  have huL : u₀⁻¹ ∈ L := hEL inv_mem_normalizedAdjoinUnit
  have huL' : u₀ ∈ L := hEL mem_normalizedAdjoinUnit
  have hSL : ∀ t ∈ S, t / (i gy * μ ^ e) ∈ L := by
    intro t htS
    have hgt := hge ⟨t, htS⟩
    set gt := (ge ⟨t, htS⟩).1
    set et := (ge ⟨t, htS⟩).2
    have hsT : gt ^ M * (g₀ / f₀) ^ (-et) ∈ T := ⟨⟨t, htS⟩, rfl⟩
    have hsC : (gt ^ M * (g₀ / f₀) ^ (-et)) / s ∈ normalizedBlowupChart C₁ T s :=
      le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨_, hsT, rfl⟩))
    have hid1 := map_pow_mul_zpow_neg i hμ0 M gt (g₀ / f₀) et
    have hid2 := map_pow_mul_zpow_neg i hμ0 M gy (g₀ / f₀) e
    rw [← hu₀, ← hgt] at hid1
    rw [← hu₀] at hid2
    have hu0 : u₀ ≠ 0 := huR.2.1
    have hpow : (t / (i gy * μ ^ e)) ^ M = i ((gt ^ M * (g₀ / f₀) ^ (-et)) / s) * (u₀ ^ et * u₀ ^ (-e)) := by
      rw [map_div₀, hid1, hs, hid2, zpow_neg, zpow_neg, div_pow]
      field_simp
    apply mem_of_pow_mem_of_isNormal hLn hM
    rw [hpow]
    exact L.mul_mem (hEL (apply_mem_normalizedAdjoinUnit hsC)) (L.mul_mem (zpow_mem_of_inv_mem huL' huL _) (zpow_mem_of_inv_mem huL' huL _))
  have hR'L : R' ≤ L := le_of_isNormal_of_dominates hB hI hV hN hc hM hΞ.1.1 hR₀ hf0 hg0 hpa hpb hR'.1 hdq hDR hS hyS hy0 hgenY
    hLn hLl hdL (hDE.trans hEL) hR₀L hμL huL hSL
  have hR'E : R' ∈ spec (normalizedAdjoinUnit i (normalizedBlowupChart C₁ T s) u₀) := by
    rw [le_antisymm hR'L hdL.1]; exact hLE
  have hRqC : R'.comap i ∈ spec (normalizedBlowupChart C₁ T s) := hEsp R' hR'E
  refine ⟨s, hsr, hs0, hB.mid hRqC ?_ ?_⟩
  · exact normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union (fun x hx => le_of_mem_spec hR₀C hx)
      (Set.image_mono hTr)))
  · refine normalization_le hB hRqn (Algebra.adjoin_le (Set.union_subset hdq.1 ?_))
    rintro _ ⟨h, hh, rfl⟩
    exact hq h hh
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end QuotientPointsInBlowup
