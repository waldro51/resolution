import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

section SpanRadicalDeterminant

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem exists_submatrix_det_ne_zero_of_mul_eq_one {F : Type*} [Field F] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ F) (G : Matrix σ S F) (h : M * G = 1) :
    ∃ a : S → σ, (M.submatrix id a).det ≠ 0 := by
  classical
  have hsp : Submodule.span F (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro w
    refine ⟨G.mulVec w, ?_⟩
    simp [Matrix.mulVec_mulVec, h]
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' F M.col
  let b : Module.Basis κ F (S → F) := Module.Basis.mk hli (by rw [hs, hsp])
  let e : S ≃ κ := (Pi.basisFun F S).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent F (M.submatrix id (a ∘ e)).col := by
    have : (M.submatrix id (a ∘ e)).col = (M.col ∘ a) ∘ e := by
      funext i j; rfl
    rw [this]; exact hli.comp e e.injective
  have := Matrix.linearIndependent_cols_iff_isUnit.mp hli'
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  exact this

theorem exists_isUnit_submatrix_det_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ R) (G : Matrix σ S R) (h : M * G = 1) :
    ∃ a : S → σ, IsUnit (M.submatrix id a).det := by
  classical
  let f := IsLocalRing.residue R
  have h' : M.map f * G.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]
  obtain ⟨a, ha⟩ := exists_submatrix_det_ne_zero_of_mul_eq_one _ _ h'
  refine ⟨a, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have : f (M.submatrix id a).det = ((M.map f).submatrix id a).det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact ha

theorem exists_isUnit_det_submatrix_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {N ι σ : Type*} [Fintype N] [DecidableEq N]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (M : Matrix N σ R) (G : Matrix σ N R) (h : M * G = 1) (s : ι → N) (hs : Function.Injective s) :
    ∃ a : ι → σ, IsUnit (Matrix.of fun i l => M (s i) (a l)).det := by
  have h2 : M.submatrix s id * G.submatrix id s = 1 := by
    ext i i'
    have := congrFun (congrFun h (s i)) (s i')
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases hi : i = i'
    · subst hi; simp
    · simp [hi, hs.ne hi]
  obtain ⟨a, ha⟩ := exists_isUnit_submatrix_det_of_mul_eq_one _ _ h2
  exact ⟨a, by simpa [Matrix.submatrix] using ha⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem smul_eq_coe_mul (R : Subalgebra k K) (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem mem_spanIn_of_mem (R : Subalgebra k K) {S : Set K} {x : K} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  exact this

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := Submodule.add_mem _ hx hy

theorem zero_mem_spanIn (R : Subalgebra k K) (S : Set K) : (0 : K) ∈ spanIn R S := Submodule.zero_mem _

theorem spanIn_subset_of_add_mul_closed {R : Subalgebra k K} {S X : Set K} (hS : S ⊆ X) (h0 : (0 : K) ∈ X)
    (hadd : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X) (hmul : ∀ r ∈ R, ∀ x ∈ X, r * x ∈ X) : spanIn R S ⊆ X := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul r x _ hx => exact hmul r r.2 x hx

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

theorem spanIn_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  spanIn_subset_of_add_mul_closed h (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy) (fun _ hr _ hx => mul_mem_spanIn hr hx)

theorem spanIn_mono_subalgebra {R R' : Subalgebra k K} (hR : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S :=
  spanIn_subset_of_add_mul_closed (fun _ h => mem_spanIn_of_mem R' h) (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ hr _ hx => mul_mem_spanIn (hR hr) hx)

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R :=
  spanIn_subset_of_add_mul_closed h R.zero_mem (fun _ hx _ hy => R.add_mem hx hy) (fun _ hr _ hx => R.mul_mem hr hx)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ h ∈ R, x = h * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem add_mem_radicalIn {R : Subalgebra k K} {T : Set K} {f g : K} (hf : f ∈ radicalIn R T) (hg : g ∈ radicalIn R T) :
    f + g ∈ radicalIn R T := by
  obtain ⟨hfR, n, hn⟩ := hf
  obtain ⟨hgR, m, hm⟩ := hg
  refine ⟨R.add_mem hfR hgR, n + m, ?_⟩
  rw [add_pow]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have hc : ((Nat.choose (n + m) i : ℕ) : K) ∈ R := R.natCast_mem _
  by_cases hin : n ≤ i
  · have : f ^ i * g ^ (n + m - i) * ((n + m).choose i : K) = (f ^ (i - n) * g ^ (n + m - i) * ((n + m).choose i : K)) * f ^ n := by
      rw [show f ^ i = f ^ (i - n) * f ^ n by rw [← pow_add, Nat.sub_add_cancel hin]]; ring
    rw [this]
    exact mul_mem_spanIn (R.mul_mem (R.mul_mem (R.pow_mem hfR _) (R.pow_mem hgR _)) hc) hn
  · have hle : m ≤ n + m - i := by omega
    have : f ^ i * g ^ (n + m - i) * ((n + m).choose i : K) = (f ^ i * g ^ (n + m - i - m) * ((n + m).choose i : K)) * g ^ m := by
      rw [show g ^ (n + m - i) = g ^ (n + m - i - m) * g ^ m by rw [← pow_add, Nat.sub_add_cancel hle]]; ring
    rw [this]
    exact mul_mem_spanIn (R.mul_mem (R.mul_mem (R.pow_mem hfR _) (R.pow_mem hgR _)) hc) hm

theorem mul_mem_radicalIn {R : Subalgebra k K} {T : Set K} {r f : K} (hr : r ∈ R) (hf : f ∈ radicalIn R T) : r * f ∈ radicalIn R T := by
  obtain ⟨hfR, n, hn⟩ := hf
  exact ⟨R.mul_mem hr hfR, n, by rw [mul_pow]; exact mul_mem_spanIn (R.pow_mem hr _) hn⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : spanIn R S ⊆ radicalIn R T :=
  spanIn_subset_of_add_mul_closed h ⟨R.zero_mem, 1, by simpa using zero_mem_spanIn R T⟩ (fun _ hx _ hy => add_mem_radicalIn hx hy)
    (fun _ hr _ hx => mul_mem_radicalIn hr hx)

theorem subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun x hx => ⟨h hx, 1, by simpa using mem_spanIn_of_mem R hx⟩

theorem spanIn_subset_radicalIn_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ radicalIn R S :=
  spanIn_subset_radicalIn (subset_radicalIn h)

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn; rw [spanIn_spanIn]

theorem radicalIn_mono_subalgebra {R R' : Subalgebra k K} (hR : R ≤ R') (S : Set K) : radicalIn R S ⊆ radicalIn R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hR hf, n, spanIn_mono_subalgebra hR S hn⟩

theorem radicalIn_singleton_mul_subset {R : Subalgebra k K} {a b : K} (hb : b ∈ R) : radicalIn R {a * b} ⊆ radicalIn R {a} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hn
  exact ⟨hf, n, mem_spanIn_singleton_iff.mpr ⟨h * b, R.mul_mem hh hb, by rw [he]; ring⟩⟩

theorem radicalIn_singleton_one {R : Subalgebra k K} : radicalIn R {1} = R := by
  ext f; constructor
  · exact fun h => h.1
  · intro hf; exact ⟨hf, 1, mem_spanIn_singleton_iff.mpr ⟨f, hf, by ring⟩⟩

def idealOfSpan (R : Subalgebra k K) (S : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R S)

theorem mem_ideal_iff_mem_spanIn {R : Subalgebra k K} {S : Set K} {x : R} : x ∈ idealOfSpan R S ↔ (x : K) ∈ spanIn R S := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ R) :
    f ∈ radicalIn R S ↔ (⟨f, hf⟩ : R) ∈ (idealOfSpan R S).radical := by
  constructor
  · rintro ⟨_, n, hn⟩; exact ⟨n, by rw [mem_ideal_iff_mem_spanIn]; simpa using hn⟩
  · rintro ⟨n, hn⟩; rw [mem_ideal_iff_mem_spanIn] at hn; exact ⟨hf, n, by simpa using hn⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end SpanRadicalDeterminant

section ResidueImageUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_mul_eq_one {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : x * y = 1) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y := inv_eq_of_mul_eq_one_right h
  rw [this]; exact hy

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem mem_residueImage_iff {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {z : K'} :
    z ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = z := by
  unfold residueImage; rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem residueMap_mem_residueImage {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R :=
  mem_residueImage_iff.mpr ⟨f, hf, rfl⟩

theorem residueMap_ne_zero_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : IsUnitIn ξ (f : K)) : ρ f ≠ 0 :=
  fun h0 => ((hρ.2 f).mp h0) h

theorem residueMap_eq_zero_of_not_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : ¬ IsUnitIn ξ (f : K)) : ρ f = 0 :=
  (hρ.2 f).mpr h

theorem isUnitIn_residueImage {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hR : R ≤ ξ) (f : ξ)
    (hf : IsUnitIn R (f : K)) : IsUnitIn (residueImage ρ R) (ρ f) := by
  have hi : (f : K)⁻¹ ∈ ξ := hR hf.2.2
  have h1 : ρ f * ρ ⟨_, hi⟩ = 1 := by
    rw [← map_mul]
    have : f * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hf.2.1])
    rw [this, map_one]
  exact isUnitIn_of_mul_eq_one (residueMap_mem_residueImage ρ f hf.1) (residueMap_mem_residueImage ρ _ hf.2.2) h1

theorem mem_nonUnitsIn_residueImage {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hR : R ≤ ξ) (hL : IsLocalSubalgebra R) (f : ξ)
    (hf : (f : K) ∈ nonUnitsIn R) : ρ f ∈ nonUnitsIn (residueImage ρ R) := by
  refine ⟨residueMap_mem_residueImage ρ f hf.1, fun hu => ?_⟩
  obtain ⟨s, hs, hse⟩ := mem_residueImage_iff.mp hu.2.2
  have hfs : ρ (f * s) = 1 := by rw [map_mul, hse, mul_inv_cancel₀ hu.2.1]
  have hfsR : ((f * s : ξ) : K) ∈ R := R.mul_mem hf.1 hs
  rcases hL _ hfsR with h | h
  · apply hf.2
    have : (f : K) * ((s : K) * ((f * s : ξ) : K)⁻¹) = 1 := by
      have h0 := h.2.1
      simp only [Subalgebra.coe_mul] at h0 ⊢
      rw [← mul_assoc]; exact mul_inv_cancel₀ h0
    exact isUnitIn_of_mul_eq_one hf.1 (R.mul_mem hs h.2.2) this
  · have hu' : IsUnitIn ξ ((1 - f * s : ξ) : K) := by
      have := isUnitIn_mono hR h; simpa using this
    apply residueMap_ne_zero_of_isUnitIn hρ hu'
    rw [map_sub, map_one, hfs, sub_self]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def localizationAtPrime (R : Subalgebra k K) (P : Ideal R) [P.IsPrime] : Subalgebra k K where
  carrier := {z | ∃ a b : R, b ∉ P ∧ z = (a : K) / (b : K)}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * a', b * b', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hb hb', by push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
    have hb0' : (b' : K) ≠ 0 := fun h => hb' (by rw [show b' = 0 from Subtype.ext h]; exact P.zero_mem)
    exact ⟨a * b' + a' * b, b * b', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hb hb', by
      push_cast; field_simp⟩
  algebraMap_mem' := by
    intro c
    exact ⟨algebraMap k R c, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

theorem localizationAt_le_localizationAtPrime (R : Subalgebra k K) (P : Ideal R) [P.IsPrime] : localizationAt R P ≤ localizationAtPrime R P := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact ⟨⟨z, hz⟩, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  · exact ⟨1, b, hb, by simp⟩

theorem isUnitIn_localizationAt_iff (R : Subalgebra k K) (P : Ideal R) [P.IsPrime] (x : R) :
    IsUnitIn (localizationAt R P) (x : K) ↔ x ∉ P := by
  have hR : ∀ y : R, (y : K) ∈ localizationAt R P := fun y => Algebra.subset_adjoin (Or.inl y.2)
  constructor
  · rintro ⟨_, hx0, hinv⟩ hxP
    obtain ⟨a, b, hb, he⟩ := localizationAt_le_localizationAtPrime R P hinv
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
    apply hb
    have : b = a * x := by
      apply Subtype.ext; push_cast
      field_simp at he; rw [he]; ring
    rw [this]; exact P.mul_mem_left a hxP
  · intro hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (by rw [show x = 0 from Subtype.ext h]; exact P.zero_mem)
    exact ⟨hR x, hx0, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end ResidueImageUnits

section RestrictIdealMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isOpenIn_self (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨le_rfl, fun _ hR => hVar.pt hX hR⟩

theorem isEssentiallyFiniteType_of_mem (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsEssentiallyFiniteType R := by
  obtain ⟨A, hA, hRA, -⟩ := hVar.pt hX hR
  exact ⟨A, hA.1, hA.2.1, hRA⟩

theorem isPoint_of_mem (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hVar.pt hX hR
  exact ⟨A, hA, hRA⟩

theorem coherentIdeal_apply_subset (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (hIdealSheafProperties.at_pt (isOpenIn_self hVar hX) hJ hR).1

theorem isLocalSubalgebra_of_mem_restrictSpace (hBase : SubalgebraSpecProperties k) {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R' : Subalgebra k K'}
    (h : R' ∈ restrictSpace X ρ) : IsLocalSubalgebra R' := by
  obtain ⟨_, _, hsp⟩ := h
  exact (hBase.spec_iff.mp hsp).1

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ spanIn R S) (hu : IsUnitIn R g) :
    (1 : K) ∈ spanIn R S := by
  have h1 := mul_mem_spanIn hu.2.2 hg
  rwa [inv_mul_cancel₀ hu.2.1] at h1

theorem residueMap_mem_radicalIn_of_mem_monomials (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hCB : TransverseCutProperties k)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (π₀ φ : IdealSheaf k K) (hπ : IsCoherentIdeal X π₀) (hφ : IsCoherentIdeal X φ)
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    (hcut : ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ φ R → IsCutOutByBoundary π₀ ξ R r c)
    {R' : Subalgebra k K'} {R : Subalgebra k K} (hB : LiesOverInClosure X ρ R' R)
    (a g : ξ) (ha : (a : K) ∈ monomials π₀ R) (haξ : IsUnitIn ξ (a : K)) (hg : (g : K) ∈ φ R) :
    ρ g ∈ radicalIn R' {ρ a} := by
  obtain ⟨hRX, hRξ, hdom⟩ := hB
  have hgR : (g : K) ∈ R := coherentIdeal_apply_subset hVar hIdealSheafProperties hX hφ hRX hg
  have himR : ∀ f : ξ, (f : K) ∈ R → ρ f ∈ R' := fun f hf => hdom.1 (residueMap_mem_residueImage ρ f hf)
  by_contra hcon
  rw [mem_radicalIn_iff (himR g hgR), Ideal.radical_eq_sInf, Ideal.mem_sInf] at hcon
  push Not at hcon
  obtain ⟨P', ⟨hle, hP'⟩, hgP'⟩ := hcon
  let f : R →ₐ[k] R' := AlgHom.codRestrict ((ρ.comp (Subalgebra.inclusion hRξ))) R'
    (fun x => himR _ x.2)
  let P : Ideal R := Ideal.comap f.toRingHom P'
  have : P.IsPrime := Ideal.IsPrime.comap _
  have hfv : ∀ (x : K) (hx : x ∈ R), ((f ⟨x, hx⟩ : R') : K') = ρ ⟨x, hRξ hx⟩ := fun _ _ => rfl
  have haP : (⟨a, ha.1⟩ : R) ∈ P := by
    show f ⟨a, ha.1⟩ ∈ P'
    apply hle; rw [mem_ideal_iff_mem_spanIn]; apply mem_spanIn_of_mem; rw [hfv]; rfl
  have hgP : (⟨g, hgR⟩ : R) ∉ P := by
    intro h; apply hgP'; exact h
  set R₁ := localizationAt R P with hR₁
  have hR₁s : R₁ ∈ spec R := ⟨P, inferInstance, rfl⟩
  have hR₁X : R₁ ∈ X ∧ R ≤ R₁ := (hVar.gen hX hRX).mp hR₁s
  have hR₁ξ : R₁ ≤ ξ := by
    intro z hz
    obtain ⟨a', b, hb, rfl⟩ := localizationAt_le_localizationAtPrime R P hz
    have hbu : IsUnitIn ξ (b : K) := by
      by_contra hbu
      apply hb
      show f b ∈ P'
      have : f b = 0 := Subtype.ext (by rw [show b = ⟨b, b.2⟩ from rfl, hfv]; exact residueMap_eq_zero_of_not_isUnitIn hρ hbu)
      rw [this]; exact P'.zero_mem
    rw [div_eq_mul_inv]
    exact ξ.mul_mem (hRξ a'.2) hbu.2.2
  have hgu : IsUnitIn R₁ (g : K) := (isUnitIn_localizationAt_iff R P ⟨g, hgR⟩).mpr hgP
  have hau : ¬ IsUnitIn R₁ (a : K) := fun h => ((isUnitIn_localizationAt_iff R P ⟨a, ha.1⟩).mp h) haP
  have hφ1 : (1 : K) ∈ φ R₁ := by
    rw [hIdealSheafProperties.gen hX hφ hRX hR₁X.1 hR₁X.2]
    exact one_mem_spanIn_of_isUnitIn (mem_spanIn_of_mem R₁ hg) hgu
  have hC := hCB π₀ ξ R₁ ρ r c (isEssentiallyFiniteType_of_mem hVar hX hR₁X.1) ((hVar.gen hX hR₁X.1).mpr ⟨hξ, hR₁ξ⟩) hρ
    (hcut R₁ hR₁X.1 hR₁ξ hφ1)
  have hπ₁ : π₀ R₁ ⊆ radicalIn R₁ {(a : K)} := by
    rw [hIdealSheafProperties.gen hX hπ hRX hR₁X.1 hR₁X.2]
    exact spanIn_subset_radicalIn ((ha.2.2).trans (radicalIn_mono_subalgebra hR₁X.2 _))
  have hπ₁' : π₀ R₁ ⊆ R₁ := fun x hx => (hπ₁ hx).1
  have hm1 : (a : K) ∈ monomials π₀ R₁ := ⟨hR₁X.2 ha.1, ha.2.1, hπ₁⟩
  have hm2 : (1 : K) ∈ monomials π₀ R₁ := ⟨R₁.one_mem, one_ne_zero, by rw [radicalIn_singleton_one]; exact hπ₁'⟩
  have hfin := hC.2.2.2.2.1 _ hm1 _ hm2 (by rw [div_one]; exact haξ)
  rw [div_one] at hfin
  exact hau hfin
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueMap_mem_monomials_restrictIdeal (hBase : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hCB : TransverseCutProperties k) (hRB : ClosureNormalizationProperties k)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (π₀ φ : IdealSheaf k K) (hπ : IsCoherentIdeal X π₀) (hφ : IsCoherentIdeal X φ)
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    (hcut : ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ φ R → IsCutOutByBoundary π₀ ξ R r c)
    {R' : Subalgebra k K'} {R : Subalgebra k K} (hR' : R' ∈ restrictSpace X ρ) (hB : LiesOverInClosure X ρ R' R)
    (hpr : IsPrincipalAt φ R) (a : ξ) (ha : (a : K) ∈ monomials π₀ R) (ha0 : ρ a ≠ 0) :
    ρ a ∈ monomials (restrictIdeal X ρ φ) R' := by
  have haξ : IsUnitIn ξ (a : K) := by
    by_contra h; exact ha0 (residueMap_eq_zero_of_not_isUnitIn hρ h)
  have hL := isLocalSubalgebra_of_mem_restrictSpace hBase hR'
  have hres := (hRB X ξ ρ hX hξ hρ).2.2.2.2.1 φ R' R hL hB
  obtain ⟨g₀, hg₀⟩ := hpr
  have hg₀R : g₀ ∈ φ R := by rw [hg₀]; exact mem_spanIn_of_mem R rfl
  have hg₀ξ : g₀ ∈ ξ := hB.2.1 (coherentIdeal_apply_subset hVar hIdealSheafProperties hX hφ hB.1 hg₀R)
  have hrad := residueMap_mem_radicalIn_of_mem_monomials hVar hIdealSheafProperties hCB hX π₀ φ hπ hφ hξ hρ hcut hB a ⟨g₀, hg₀ξ⟩ ha haξ hg₀R
  refine ⟨hB.2.2.1 (residueMap_mem_residueImage ρ a ha.1), ha0, ?_⟩
  rw [hres]
  apply spanIn_subset_radicalIn
  rintro z ⟨f, hf, rfl⟩
  rw [hg₀] at hf
  obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hf
  have hhξ : h ∈ ξ := hB.2.1 hh
  have hfe : f = ⟨h, hhξ⟩ * ⟨g₀, hg₀ξ⟩ := Subtype.ext he
  rw [hfe, map_mul]
  exact mul_mem_radicalIn (hB.2.2.1 (residueMap_mem_residueImage ρ _ hh)) hrad
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end RestrictIdealMonomials

section WordExpansionCoeff

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_wordExpansion_singleton (q : LocalPresentation k K) (g : K) (e : (wordExpansion [q]).σ →₀ ℕ) :
    coeff e ((wordExpansion [q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1 (q.τ g) := by
  show coeff _ (q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 (C g))) = _
  have h0 : (Finsupp.sumFinsuppEquivProdFinsupp e).2 = 0 := by
    ext x
    exact x.elim
  rw [h0, coeff_zero_C]

theorem coeff_wordExpansion_pair (p q : LocalPresentation k K) (g : K) (e : (wordExpansion [p, q]).σ →₀ ℕ) :
    coeff e ((wordExpansion [p, q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp e).2).1 (q.τ g))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
    (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 ((wordExpansion [q]).τ g))) = _
  rw [coeff_wordExpansion_singleton]

def wordVarEquiv {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) :
    (wordExpansion [p', q']).σ ≃ (wordExpansion [p, q]).σ :=
  Equiv.sumCongr (finCongr h₁) (Equiv.sumCongr (finCongr h₂) (Equiv.refl Empty))

theorem coeff_wordExpansion_pair_wordVarEquiv {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) (g : K)
    (d : (wordExpansion [p', q']).σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d) ((wordExpansion [p, q]).τ g) =
      coeff (Finsupp.equivMapDomain (finCongr h₁) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (p.τ (coeff (Finsupp.equivMapDomain (finCongr h₂)
          (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1) (q.τ g))) := by
  rw [coeff_wordExpansion_pair]
  congr 2
  · ext x
    rfl
  · congr 2
    ext x
    rfl

theorem exists_coeff_wordExpansion_residueMap {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'}
    (hp : InducesPresentation ξ ρ p p') (hq : InducesPresentation ξ ρ q q') :
    ∃ (h₁ : p'.N = p.N) (h₂ : q'.N = q.N), ∀ f : ξ, ∀ d,
      ∃ hf : coeff (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d) ((wordExpansion [p, q]).τ f) ∈ ξ,
        coeff d ((wordExpansion [p', q']).τ (ρ f)) = ρ ⟨_, hf⟩ := by
  obtain ⟨h₁, -, -, hp⟩ := hp
  obtain ⟨h₂, -, -, hq⟩ := hq
  refine ⟨h₁, h₂, fun f d => ?_⟩
  obtain ⟨hf2, e2⟩ := hq f (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1
  obtain ⟨hf1, e1⟩ := hp ⟨_, hf2⟩ (Finsupp.sumFinsuppEquivProdFinsupp d).1
  have key := coeff_wordExpansion_pair_wordVarEquiv (p := p) (q := q) h₁ h₂ f d
  refine ⟨key ▸ hf1, ?_⟩
  rw [coeff_wordExpansion_pair, e2, e1]
  congr 1
  exact Subtype.ext key.symm
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end WordExpansionCoeff
