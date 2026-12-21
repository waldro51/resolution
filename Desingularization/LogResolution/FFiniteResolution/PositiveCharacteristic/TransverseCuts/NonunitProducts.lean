module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure

@[expose] public section

section UnitsAndRadicalsInSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_nonUnitsIn {ξ : Subalgebra k K} {r x : K} (hr : r ∈ ξ) (hx : x ∈ nonUnitsIn ξ) : r * x ∈ nonUnitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨ξ.mul_mem hr hx1, fun ⟨_, h0, hi⟩ => hx2 ⟨hx1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : x⁻¹ = r * (r * x)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul h0)]
  rw [this]; exact ξ.mul_mem hr hi

theorem zero_mem_nonUnitsIn (ξ : Subalgebra k K) : (0 : K) ∈ nonUnitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonUnitsIn {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ nonUnitsIn ξ) (hy : y ∈ nonUnitsIn ξ) :
    x + y ∈ nonUnitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨ξ.add_mem hx1 hy1, fun ⟨_, h0, hi⟩ => ?_⟩
  rcases hξ (x * (x + y)⁻¹) (ξ.mul_mem hx1 hi) with h | h
  · rw [mul_comm] at h; exact (mul_mem_nonUnitsIn hi ⟨hx1, hx2⟩).2 h
  · have e : 1 - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by field_simp; ring
    rw [e] at h; exact (mul_mem_nonUnitsIn hi ⟨hy1, hy2⟩).2 h

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_mono {B ξ : Subalgebra k K} (h : B ≤ ξ) {a : K} (ha : IsUnitIn B a) : IsUnitIn ξ a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_sub_of_mem_nonUnitsIn {B ξ : Subalgebra k K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {t p : K} (ht : IsUnitIn B t)
    (hp : p ∈ nonUnitsIn ξ) (hpB : p ∈ B) : IsUnitIn B (t - p) := by
  rcases hB (p * t⁻¹) (B.mul_mem hpB ht.2.2) with h | h
  · rw [mul_comm] at h; exact absurd (isUnitIn_mono hBξ h) (mul_mem_nonUnitsIn (hBξ ht.2.2) hp).2
  · have e : t - p = (1 - p * t⁻¹) * t := by field_simp [ht.2.1]
    rw [e]; exact isUnitIn_mul h ht

theorem mem_closureIdeal_iff {ξ B : Subalgebra k K} (h : B ≤ ξ) {x : K} : x ∈ closureIdeal ξ B ↔ x ∈ B ∧ x ∈ nonUnitsIn ξ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩

theorem pow_le_one_of_le_one {O : Subalgebra k K} {J : Submodule O K} (hJ : J ≤ 1) (n : ℕ) : J ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hJ).trans (by simp)

theorem mem_of_mem_one {O : Subalgebra k K} {x : K} (h : x ∈ (1 : Submodule O K)) : x ∈ O := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 h; exact y.2

theorem mem_one_of_mem {O : Subalgebra k K} {x : K} (h : x ∈ O) : x ∈ (1 : Submodule O K) :=
  Submodule.mem_one.2 ⟨⟨x, h⟩, rfl⟩

theorem exists_eq_div_pow_of_mem_adjoin {O : Subalgebra k K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) :
    ∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)),
      ∃ n, ∃ g ∈ J ^ n, z = g / j ^ n := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, x, by rw [pow_zero]; exact mem_one_of_mem hx, by simp⟩
    · exact ⟨1, f, by simpa using hf, by simp⟩
  | algebraMap r => exact ⟨0, algebraMap k K r, by rw [pow_zero]; exact mem_one_of_mem (O.algebraMap_mem r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * j ^ m + g' * j ^ n, add_mem ?_ ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj m)
    · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hg' (Submodule.pow_mem_pow _ hj n)
    · field_simp; ring
  | mul x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * g', ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg hg'
    · rw [pow_add, div_mul_div_comm]

theorem div_pow_mem_adjoin_of_mem_pow {O : Subalgebra k K} {J : Submodule O K} {j : K} :
    ∀ n, ∀ g ∈ J ^ n, g / j ^ n ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [pow_zero, div_one] at hg ⊢
    exact Algebra.subset_adjoin (Or.inl (mem_of_mem_one hg))
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun m hm f hf => ?_) (fun x y a b => ?_)
    · have e : m * f / j ^ (n + 1) = m / j ^ n * (f / j) := by rw [pow_succ, div_mul_div_comm]
      rw [e]; exact Subalgebra.mul_mem _ (ih m hm) (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    · rw [add_div]; exact add_mem a b

theorem le_of_mem_spec {S ξ' : Subalgebra k K} (h : ξ' ∈ spec S) : S ≤ ξ' := by
  obtain ⟨p, _, rfl⟩ := h; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {p x : K} :
    x ∈ spanIn R {p} ↔ ∃ a ∈ R, x = a * p := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {p f : K} :
    f ∈ radicalIn R {p} ↔ f ∈ R ∧ ∃ n : ℕ, ∃ a ∈ R, f ^ n = a * p := by
  unfold radicalIn; simp only [Set.mem_ofPred_eq, mem_spanIn_singleton_iff]

theorem mem_radicalIn_iff_mem_radical {R : Subalgebra k K} {p f : K} (hp : p ∈ R) (hf : f ∈ R) :
    f ∈ radicalIn R {p} ↔ (⟨f, hf⟩ : R) ∈ (Ideal.span {(⟨p, hp⟩ : R)}).radical := by
  rw [mem_radicalIn_singleton_iff, Ideal.mem_radical_iff]
  constructor
  · rintro ⟨_, n, a, ha, h⟩
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
    simp [h]
  · rintro ⟨n, h⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
    refine ⟨hf, n, a, a.2, ?_⟩
    have := congrArg Subtype.val ha
    simpa using this.symm

theorem add_mem_radicalIn {R : Subalgebra k K} {p f g : K} (hp : p ∈ R) (hf : f ∈ radicalIn R {p}) (hg : g ∈ radicalIn R {p}) :
    f + g ∈ radicalIn R {p} := by
  have hf' := (mem_radicalIn_iff_mem_radical hp hf.1).1 hf
  have hg' := (mem_radicalIn_iff_mem_radical hp hg.1).1 hg
  exact (mem_radicalIn_iff_mem_radical hp (R.add_mem hf.1 hg.1)).2 (Ideal.add_mem _ hf' hg')

theorem mul_mem_radicalIn {R : Subalgebra k K} {p a f : K} (hp : p ∈ R) (ha : a ∈ R) (hf : f ∈ radicalIn R {p}) :
    a * f ∈ radicalIn R {p} := by
  have hf' := (mem_radicalIn_iff_mem_radical hp hf.1).1 hf
  exact (mem_radicalIn_iff_mem_radical hp (R.mul_mem ha hf.1)).2 (Ideal.mul_mem_left _ (⟨a, ha⟩ : R) hf')

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {p f : K} (hf : f ∈ R) {n : ℕ} (h : f ^ n ∈ radicalIn R {p}) :
    f ∈ radicalIn R {p} := by
  obtain ⟨_, m, a, ha, e⟩ := mem_radicalIn_singleton_iff.1 h
  exact mem_radicalIn_singleton_iff.2 ⟨hf, n * m, a, ha, by rw [pow_mul, e]⟩

theorem mem_radicalIn_trans {R : Subalgebra k K} {a b f : K} (ha : a ∈ radicalIn R {b}) (hf : f ∈ radicalIn R {a}) :
    f ∈ radicalIn R {b} := by
  obtain ⟨_, n, c, hc, e⟩ := mem_radicalIn_singleton_iff.1 hf
  obtain ⟨_, m, d, hd, e'⟩ := mem_radicalIn_singleton_iff.1 ha
  refine mem_radicalIn_singleton_iff.2 ⟨hf.1, n * m, c ^ m * d, R.mul_mem (R.pow_mem hc m) hd, ?_⟩
  rw [pow_mul, e, mul_pow, e']; ring

theorem radicalIn_eq_of_mem_of_mem {R : Subalgebra k K} {a b : K} (ha : a ∈ radicalIn R {b}) (hb : b ∈ radicalIn R {a}) :
    radicalIn R {a} = radicalIn R {b} :=
  Set.ext fun _ => ⟨fun h => mem_radicalIn_trans ha h, fun h => mem_radicalIn_trans hb h⟩

theorem radicalIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {p f : K} (hf : f ∈ radicalIn R {p}) : f ∈ radicalIn R' {p} := by
  obtain ⟨hf, n, a, ha, e⟩ := mem_radicalIn_singleton_iff.1 hf
  exact mem_radicalIn_singleton_iff.2 ⟨h hf, n, a, h ha, e⟩

theorem exists_pow_mem_spanIn_of_forall_spec (hB : SubalgebraSpecProperties k) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (h : ∀ R ∈ spec O, IsUnitIn R φ → ∃ b ∈ S, IsUnitIn R b) :
    ∃ n : ℕ, φ ^ n ∈ spanIn O S := by
  have hsp := (hB.away_chart hO hφ hφ0).2
  have h1 : (1 : K) ∈ spanIn (localizationAway O φ) S := by
    rw [hB.span_local]
    intro R hR
    rw [hsp] at hR
    obtain ⟨b, hbS, hb⟩ := h R hR.1 hR.2
    have e : (1 : K) = b⁻¹ * b := by rw [inv_mul_cancel₀ hb.2.1]
    rw [e]
    exact (Submodule.span R S).smul_mem (⟨b⁻¹, hb.2.2⟩ : R) (Submodule.subset_span hbS)
  obtain ⟨n, hn⟩ := (hB.span_away hφ hφ0).1 h1
  exact ⟨n, by simpa using hn⟩

theorem le_of_forall_not_isUnitIn (hB : SubalgebraSpecProperties k) {O R ξ : Subalgebra k K} (hR : R ∈ spec O) (hOξ : O ≤ ξ)
    (h : ∀ i ∈ O, ¬ IsUnitIn ξ i → ¬ IsUnitIn R i) : R ≤ ξ := by
  obtain ⟨p, _, hp, hRe, _⟩ := hB.atPrime (le_of_mem_spec hR) hR
  rw [hRe]; unfold localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hOξ hx) ?_)
  rintro x ⟨b, hb, rfl⟩
  have hU : IsUnitIn R b := by by_contra hc; exact hb ((hp b).2 hc)
  by_contra hc
  exact h b b.2 (fun hU' => hc hU'.2.2) hU
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end UnitsAndRadicalsInSubalgebra

section ResidueImage

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_residueImage_iff {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {z : K'} :
    z ∈ residueImage ρ R ↔ ∃ w : ξ, (w : K) ∈ R ∧ ρ w = z := by
  unfold residueImage; simp [Subalgebra.mem_map, Subalgebra.mem_comap]

theorem residueImage_mono {ξ R R' : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (h : R ≤ R') : residueImage ρ R ≤ residueImage ρ R' := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_residueImage_iff.1 hz
  exact mem_residueImage_iff.2 ⟨w, h hw, rfl⟩

theorem isIntegral_of_mem_normalization (hB : SubalgebraSpecProperties k) {A : Subalgebra k K'} {x : K'} (hx : x ∈ GlobalPresentations.normalization A) :
    IsIntegral A x := by
  rw [hB.normal_val]
  intro V hV hAV
  have : GlobalPresentations.normalization A ≤ V := Algebra.adjoin_le (fun y hy => (hB.normal_val.1 hy) V hV hAV)
  exact this hx

theorem isIntegral_mono (hB : SubalgebraSpecProperties k) {A A' : Subalgebra k K'} (h : A ≤ A') {x : K'} (hx : IsIntegral A x) :
    IsIntegral A' x := by
  rw [hB.normal_val] at hx ⊢
  exact fun V hV hA'V => hx V hV (h.trans hA'V)

theorem residueImage_eq_range {ξ O : Subalgebra k K} (ρ : ξ →ₐ[k] K') (h : O ≤ ξ) :
    residueImage ρ O = (ρ.comp (Subalgebra.inclusion h)).range := by
  ext z
  rw [mem_residueImage_iff, AlgHom.mem_range]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨o, rfl⟩; exact ⟨Subalgebra.inclusion h o, o.2, rfl⟩

theorem residueImage_fg {ξ O : Subalgebra k K} (ρ : ξ →ₐ[k] K') (h : O ≤ ξ) (hO : O.FG) : (residueImage ρ O).FG := by
  rw [residueImage_eq_range ρ h, ← Algebra.map_top]
  exact ((Subalgebra.fg_top O).2 hO).map _

theorem map_ne_zero_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {b : ξ} (hb : IsUnitIn ξ (b : K)) :
    ρ b ≠ 0 := fun h => ((hρ.2 b).1 h) hb

theorem map_eq_zero_of_not_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {b : ξ} (hb : ¬ IsUnitIn ξ (b : K)) :
    ρ b = 0 := (hρ.2 b).2 hb

theorem map_div_of_isResidueMap {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {a b w : ξ} (hb : IsUnitIn ξ (b : K))
    (h : (w : K) = a / b) : ρ w = ρ a / ρ b := by
  have hb0 := map_ne_zero_of_isUnitIn hρ hb
  have e : a = w * b := Subtype.ext (by simp [h, hb.2.1])
  rw [e, map_mul, mul_div_cancel_right₀ _ hb0]

theorem isFractionSubalgebra_residueImage (hB : SubalgebraSpecProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ spec O) (hρ : IsResidueMap ξ ρ) :
    IsFractionSubalgebra (residueImage ρ O) := by
  intro z
  obtain ⟨w, rfl⟩ := hρ.1 z
  have hOξ := le_of_mem_spec hξ
  obtain ⟨a, haO, b, hbO, hbU, hw⟩ := (hB.spec_iff.1 hξ).2.2 w w.2
  refine ⟨ρ ⟨a, hOξ haO⟩, mem_residueImage_iff.2 ⟨_, haO, rfl⟩, ρ ⟨b, hOξ hbO⟩, mem_residueImage_iff.2 ⟨_, hbO, rfl⟩,
    map_ne_zero_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbU, map_div_of_isResidueMap hρ (b := ⟨b, hOξ hbO⟩) hbU hw⟩

theorem exists_mul_mem_residueImage_of_mem_spanIn {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hOξ : O ≤ ξ) (τ : K') :
    ∀ f ∈ spanIn O {a | ∃ h : a ∈ ξ, a ∈ O ∧ ρ ⟨a, h⟩ * τ ∈ residueImage ρ O},
      ∃ h : f ∈ ξ, ρ ⟨f, h⟩ * τ ∈ residueImage ρ O := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨h, _, h2⟩ := hx; exact ⟨h, h2⟩
  | zero => exact ⟨ξ.zero_mem, by
      have : ρ ⟨0, ξ.zero_mem⟩ = 0 := map_zero ρ
      rw [this, zero_mul]; exact Subalgebra.zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨hx, ax⟩ := a
    obtain ⟨hy, ay⟩ := b
    refine ⟨ξ.add_mem hx hy, ?_⟩
    have : ρ ⟨x + y, ξ.add_mem hx hy⟩ = ρ ⟨x, hx⟩ + ρ ⟨y, hy⟩ := by rw [← map_add]; rfl
    rw [this, add_mul]; exact Subalgebra.add_mem _ ax ay
  | smul r x _ hx =>
    obtain ⟨h, a⟩ := hx
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hr : (r : K) ∈ ξ := hOξ r.2
    refine ⟨ξ.mul_mem hr h, ?_⟩
    have : ρ ⟨r * x, ξ.mul_mem hr h⟩ = ρ ⟨r, hr⟩ * ρ ⟨x, h⟩ := by rw [← map_mul]; rfl
    rw [this, mul_assoc]
    exact Subalgebra.mul_mem _ (mem_residueImage_iff.2 ⟨_, r.2, rfl⟩) a

theorem exists_pow_mul_mem_residueImage_of_mem_normalization (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hO : GlobalPresentations.IsAffineChart O) (hξ : ξ ∈ spec O) (hρ : IsResidueMap ξ ρ) (φ : ξ) (hφO : (φ : K) ∈ O)
    (hφ : IsUnitIn ξ (φ : K)) (hnorm : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R (φ : K) → IsNormal (residueImage ρ R)) :
    ∃ t : ℕ, ∀ z ∈ GlobalPresentations.normalization (residueImage ρ O), ρ φ ^ t * z ∈ residueImage ρ O := by
  have hOξ := le_of_mem_spec hξ
  obtain ⟨_, T, hTf, hT⟩ := hNF (residueImage_fg ρ hOξ hO.1) (isFractionSubalgebra_residueImage hB hξ hρ)
  have hφbar : ρ φ ∈ residueImage ρ O := mem_residueImage_iff.2 ⟨φ, hφO, rfl⟩
  have key : ∀ τ ∈ T, ∃ n : ℕ, ρ φ ^ n * τ ∈ residueImage ρ O := by
    intro τ hτ
    have hτN : τ ∈ GlobalPresentations.normalization (residueImage ρ O) := by
      rw [← SetLike.mem_coe, hT]; exact Submodule.subset_span hτ
    have hint := isIntegral_of_mem_normalization hB hτN
    obtain ⟨n, hn⟩ := exists_pow_mem_spanIn_of_forall_spec hB hO (φ := (φ : K)) hφO hφ.2.1
      (S := {a | ∃ h : a ∈ ξ, a ∈ O ∧ ρ ⟨a, h⟩ * τ ∈ residueImage ρ O}) (by
      intro R hR hRφ
      by_cases hc : ∃ i ∈ O, ¬ IsUnitIn ξ i ∧ IsUnitIn R i
      · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
        refine ⟨i, ⟨hOξ hiO, hiO, ?_⟩, hiR⟩
        rw [map_eq_zero_of_not_isUnitIn hρ (b := ⟨i, hOξ hiO⟩) hiξ, zero_mul]; exact Subalgebra.zero_mem _
      · push_neg at hc
        have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
        have hτR : τ ∈ residueImage ρ R :=
          hnorm R hR hRξ hRφ τ (isIntegral_mono hB (residueImage_mono (le_of_mem_spec hR)) hint)
        obtain ⟨w, hwR, hwτ⟩ := mem_residueImage_iff.1 hτR
        obtain ⟨a, haO, b, hbO, hbU, hwab⟩ := (hB.spec_iff.1 hR).2.2 w hwR
        refine ⟨b, ⟨hOξ hbO, hbO, ?_⟩, hbU⟩
        have hbξ : IsUnitIn ξ b := isUnitIn_mono hRξ hbU
        have e := map_div_of_isResidueMap hρ (a := ⟨a, hOξ haO⟩) (b := ⟨b, hOξ hbO⟩) hbξ hwab
        rw [← hwτ, e, mul_div_cancel₀ _ (map_ne_zero_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbξ)]
        exact mem_residueImage_iff.2 ⟨_, haO, rfl⟩)
    obtain ⟨h, hρn⟩ := exists_mul_mem_residueImage_of_mem_spanIn hOξ τ _ hn
    refine ⟨n, ?_⟩
    have : ρ ⟨(φ : K) ^ n, h⟩ = ρ φ ^ n := by rw [← map_pow]; rfl
    rwa [this] at hρn
  choose! nf hnf using key
  refine ⟨hTf.toFinset.sup nf, fun z hz => ?_⟩
  rw [← SetLike.mem_coe, hT] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have hle : nf x ≤ hTf.toFinset.sup nf := Finset.le_sup (hTf.mem_toFinset.2 hx)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hφbar _) (hnf x hx)
  | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ a b => rw [mul_add]; exact Subalgebra.add_mem _ a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact Subalgebra.mul_mem _ r.2 hx
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end ResidueImage

section NonunitProducts

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def spanInterNonunits (O ξ : Subalgebra k K) : Submodule O K := Submodule.span O {f | f ∈ O ∧ f ∈ nonUnitsIn ξ}

theorem mem_spanInterNonunits_iff {O ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) {f : K} :
    f ∈ spanInterNonunits O ξ ↔ f ∈ O ∧ f ∈ nonUnitsIn ξ := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨O.zero_mem, zero_mem_nonUnitsIn ξ⟩
    | add x y _ _ a b => exact ⟨O.add_mem a.1 b.1, add_mem_nonUnitsIn hξ a.2 b.2⟩
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨O.mul_mem r.2 hx.1, mul_mem_nonUnitsIn (hOξ r.2) hx.2⟩
  · intro hf
    exact Submodule.subset_span hf

def interSubmodule {O ξ : Subalgebra k K} (hOξ : O ≤ ξ) (I : Submodule O K) (M : Submodule ξ K) : Submodule O K where
  carrier := {f | f ∈ I ∧ f ∈ M}
  add_mem' ha hb := ⟨I.add_mem ha.1 hb.1, M.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨I.zero_mem, M.zero_mem⟩
  smul_mem' r f hf := ⟨I.smul_mem r hf.1, by
    have := M.smul_mem (⟨r, hOξ r.2⟩ : ξ) hf.2
    rw [Subalgebra.smul_def] at this ⊢; exact this⟩

theorem mem_interSubmodule_iff {O ξ : Subalgebra k K} (hOξ : O ≤ ξ) {I : Submodule O K} {M : Submodule ξ K} {f : K} :
    f ∈ interSubmodule hOξ I M ↔ f ∈ I ∧ f ∈ M := Iff.rfl

theorem exists_pow_mul_mem_of_forall_spec (hB : SubalgebraSpecProperties k) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (hS : S ⊆ O) (T : Submodule O K)
    (h : ∀ m ∈ S, ∀ R ∈ spec O, IsUnitIn R φ → ∃ b ∈ O, IsUnitIn R b ∧ b * m ∈ T) :
    ∃ t : ℕ, ∀ m ∈ spanIn O S, φ ^ t * m ∈ T := by
  obtain ⟨F, hFS, hFf, hF⟩ := hB.fin_span (hB.chart hO).1 hS
  have key : ∀ m ∈ F, ∃ n : ℕ, φ ^ n * m ∈ T := by
    intro m hm
    obtain ⟨n, hn⟩ := exists_pow_mem_spanIn_of_forall_spec hB hO hφ hφ0 (S := {a | a ∈ O ∧ a * m ∈ T}) (by
      intro R hR hRφ
      obtain ⟨b, hbO, hbU, hb⟩ := h m (hFS hm) R hR hRφ
      exact ⟨b, ⟨hbO, hb⟩, hbU⟩)
    refine ⟨n, ?_⟩
    have : ∀ f ∈ spanIn O {a | a ∈ O ∧ a * m ∈ T}, f * m ∈ T := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx => exact hx.2
      | zero => rw [zero_mul]; exact T.zero_mem
      | add x y _ _ a b => rw [add_mul]; exact T.add_mem a b
      | smul r x _ hx =>
        have := T.smul_mem r hx
        rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢; rwa [mul_assoc]
    exact this _ hn
  choose! nf hnf using key
  refine ⟨hFf.toFinset.sup nf, fun z hz => ?_⟩
  rw [← hF] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have hle : nf x ≤ hFf.toFinset.sup nf := Finset.le_sup (hFf.mem_toFinset.2 hx)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    have := T.smul_mem (⟨φ ^ (hFf.toFinset.sup nf - nf x), O.pow_mem hφ _⟩ : O) (hnf x hx)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  | zero => rw [mul_zero]; exact T.zero_mem
  | add x y _ _ a b => rw [mul_add]; exact T.add_mem a b
  | smul r x _ hx =>
    have := T.smul_mem r hx
    rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢; rwa [mul_left_comm]

theorem exists_eq_sum_of_mem_spanIn_union_range {R : Subalgebra k K} {r c : ℕ} {x : Fin r → K} {y : Fin c → K} {m : K}
    (h : m ∈ spanIn R (Set.range x ∪ Set.range y)) :
    ∃ (a : Fin r → K) (b : Fin c → K), (∀ i, a i ∈ R) ∧ (∀ l, b l ∈ R) ∧
      m = ∑ i, a i * x i + ∑ l, b l * y l := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at h
  obtain ⟨u, hu, w, hw, rfl⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hw
  refine ⟨fun i => a i, fun l => b l, fun i => (a i).2, fun l => (b l).2, ?_⟩
  simp [Subalgebra.smul_def]

def maximalSqSupSpanRange (ξ : Subalgebra k K) {r : ℕ} (x : Fin r → K) : Submodule ξ K :=
  Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) ⊔ Submodule.span ξ (Set.range x)

def nonunitProducts (O ξ : Subalgebra k K) : Set K :=
  {f | ∃ a a', (a ∈ O ∧ a ∈ nonUnitsIn ξ) ∧ (a' ∈ O ∧ a' ∈ nonUnitsIn ξ) ∧ f = a * a'}

theorem exists_eq_inv_mul_of_isLocalizationOf {O R ξ : Subalgebra k K} (hLoc : IsLocalizationOf O R) (hOξ : O ≤ ξ) {u : K} (hu : u ∈ R)
    (huN : u ∈ nonUnitsIn ξ) : ∃ a ∈ O, ∃ s ∈ O, IsUnitIn R s ∧ a ∈ nonUnitsIn ξ ∧ u = s⁻¹ * a := by
  obtain ⟨a, haO, s, hsO, hsU, rfl⟩ := hLoc.2 u hu
  have e : s * (a / s) = a := by field_simp [hsU.2.1]
  refine ⟨a, haO, s, hsO, hsU, ?_, by rw [div_eq_inv_mul]⟩
  rw [← e]; exact mul_mem_nonUnitsIn (hOξ hsO) huN

theorem mul_mem_spanIn_nonunitProducts {O R ξ : Subalgebra k K} (hLoc : IsLocalizationOf O R) (hOξ : O ≤ ξ) {u v : K} (hu : u ∈ R)
    (huN : u ∈ nonUnitsIn ξ) (hv : v ∈ R) (hvN : v ∈ nonUnitsIn ξ) : u * v ∈ spanIn R (nonunitProducts O ξ) := by
  obtain ⟨a, haO, s, hsO, hsU, haN, rfl⟩ := exists_eq_inv_mul_of_isLocalizationOf hLoc hOξ hu huN
  obtain ⟨a', haO', s', hsO', hsU', haN', rfl⟩ := exists_eq_inv_mul_of_isLocalizationOf hLoc hOξ hv hvN
  have e : s⁻¹ * a * (s'⁻¹ * a') = (s * s')⁻¹ * (a * a') := by rw [mul_inv]; ring
  rw [e]
  have hR : (s * s')⁻¹ ∈ R := (isUnitIn_mul hsU hsU').2.2
  have := (Submodule.span R (nonunitProducts O ξ)).smul_mem (⟨_, hR⟩ : R)
    (Submodule.subset_span (⟨a, a', ⟨haO, haN⟩, ⟨haO', haN'⟩, rfl⟩ : a * a' ∈ nonunitProducts O ξ))
  rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this

theorem exists_pow_mul_mem_sq_sup_span_range (hB : SubalgebraSpecProperties k) {O ξ : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hξ : ξ ∈ spec O) {φ : K}
    (hφ : φ ∈ O) (hφ0 : φ ≠ 0) {r c : ℕ} (x : Fin r → K) (hx : ∀ i, x i ∈ O)
    (hloc : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R φ → ∃ y : Fin c → K,
      closureIdeal ξ R = spanIn R (Set.range x ∪ Set.range y) ∧ IsMinimalGenerators ξ (Fin.append x y)) :
    ∃ t : ℕ, ∀ m ∈ interSubmodule (le_of_mem_spec hξ) (spanInterNonunits O ξ) (maximalSqSupSpanRange ξ x),
      φ ^ t * m ∈ spanInterNonunits O ξ * spanInterNonunits O ξ ⊔ Submodule.span O (Set.range x) := by
  have hOξ := le_of_mem_spec hξ
  have hξl := (hB.spec_iff.1 hξ).1
  have hS : ((interSubmodule hOξ (spanInterNonunits O ξ) (maximalSqSupSpanRange ξ x) : Submodule O K) : Set K) ⊆ O :=
    fun m hm => ((mem_spanInterNonunits_iff hξl hOξ).1 hm.1).1
  obtain ⟨t, ht⟩ := exists_pow_mul_mem_of_forall_spec hB hO hφ hφ0 hS
    (spanInterNonunits O ξ * spanInterNonunits O ξ ⊔ Submodule.span O (Set.range x)) (by
    intro m hm R hR hRφ
    have hmI := (mem_spanInterNonunits_iff hξl hOξ).1 hm.1
    by_cases hc : ∃ i ∈ O, ¬ IsUnitIn ξ i ∧ IsUnitIn R i
    · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
      refine ⟨i, hiO, hiR, Submodule.mem_sup_left (Submodule.mul_mem_mul ?_ hm.1)⟩
      exact (mem_spanInterNonunits_iff hξl hOξ).2 ⟨hiO, hOξ hiO, hiξ⟩
    · push_neg at hc
      have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
      have hLoc := (hB.spec_iff.1 hR).2
      obtain ⟨y, hcl, hMG⟩ := hloc R hR hRξ hRφ
      have hmR : m ∈ closureIdeal ξ R := (mem_closureIdeal_iff hRξ).2 ⟨le_of_mem_spec hR hmI.1, hmI.2⟩
      have hyR : ∀ l, y l ∈ R ∧ y l ∈ nonUnitsIn ξ := fun l => (mem_closureIdeal_iff hRξ).1 (by
        rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩))
      rw [hcl] at hmR
      obtain ⟨a, b, ha, hb, hm'⟩ := exists_eq_sum_of_mem_spanIn_union_range hmR
      obtain ⟨q, hq, u, hu, hqu⟩ := Submodule.mem_sup.1 hm.2
      obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ξ).1 hu
      have hg : ∀ l, Fin.append (fun i => a i - (cc i : K)) b l ∈ ξ := by
        intro l
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l
        · rw [Fin.append_left]; exact ξ.sub_mem (hRξ (ha i)) (cc i).2
        · rw [Fin.append_right]; exact hRξ (hb i)
      have hsum : ∑ l, Fin.append (fun i => a i - (cc i : K)) b l * Fin.append x y l = q := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, sub_mul, Finset.sum_sub_distrib]
        have e2 : ∑ i, (cc i : K) * x i = ∑ i, cc i • x i := by simp [Subalgebra.smul_def]
        rw [e2]
        linear_combination hm'.symm - hqu
      have hbN : ∀ l, b l ∈ nonUnitsIn ξ := by
        intro l
        have := hMG.2 _ hg (by rw [hsum]; exact hq) (Fin.natAdd r l)
        rwa [Fin.append_right] at this
      have hmem : m ∈ spanIn R (Set.range x ∪ nonunitProducts O ξ) := by
        rw [hm']
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun l _ => ?_)
        · have := (Submodule.span R (Set.range x ∪ nonunitProducts O ξ)).smul_mem (⟨a i, ha i⟩ : R)
            (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
          rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this
        · exact Submodule.span_mono Set.subset_union_right
            (mul_mem_spanIn_nonunitProducts hLoc hOξ (hb l) (hbN l) (hyR l).1 (hyR l).2)
      obtain ⟨s, hsO, hsU, hs⟩ := (hB.span_loc hLoc).1 hmem
      refine ⟨s, hsO, hsU, ?_⟩
      refine (Submodule.span_le.2 ?_) hs
      rintro f (⟨i, rfl⟩ | ⟨a1, a2, h1, h2, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.mul_mem_mul ((mem_spanInterNonunits_iff hξl hOξ).2 h1)
          ((mem_spanInterNonunits_iff hξl hOξ).2 h2)))
  exact ⟨t, fun m hm => ht m (Submodule.subset_span hm)⟩

theorem exists_pow_mem_spanIn_of_prod_mem_radicalIn (hB : SubalgebraSpecProperties k) {O ξ : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hξ : ξ ∈ spec O) {φ : K}
    (hφ : φ ∈ O) (hφ0 : φ ≠ 0) {p : K} {r : ℕ} (x : Fin r → K) (hx : ∀ i, x i ∈ O)
    (hloc : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R φ → (∏ i, x i) ∈ radicalIn R {p}) :
    ∃ t : ℕ, φ ^ t ∈ spanIn O ({a | a ∈ O ∧ a * ∏ i, x i ∈ radicalIn O {p}} ∪ {f | f ∈ O ∧ f ∈ nonUnitsIn ξ}) := by
  have hOξ := le_of_mem_spec hξ
  have hP : (∏ i, x i) ∈ O := Subalgebra.prod_mem _ fun i _ => hx i
  refine exists_pow_mem_spanIn_of_forall_spec hB hO hφ hφ0 (fun R hR hRφ => ?_)
  by_cases hc : ∃ i ∈ O, ¬ IsUnitIn ξ i ∧ IsUnitIn R i
  · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
    exact ⟨i, Or.inr ⟨hiO, hOξ hiO, hiξ⟩, hiR⟩
  · push_neg at hc
    have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
    have hLoc := (hB.spec_iff.1 hR).2
    obtain ⟨_, n, w, hw, hn⟩ := mem_radicalIn_singleton_iff.1 (hloc R hR hRξ hRφ)
    obtain ⟨a, haO, s, hsO, hsU, rfl⟩ := hLoc.2 w hw
    refine ⟨s, ?_, hsU⟩
    left
    refine ⟨hsO, mem_radicalIn_singleton_iff.2 ⟨O.mul_mem hsO hP, n + 1, s ^ n * a * ∏ i, x i,
      O.mul_mem (O.mul_mem (O.pow_mem hsO n) haO) hP, ?_⟩⟩
    have hs0 := hsU.2.1
    rw [mul_pow, pow_succ (∏ i, x i), hn]
    field_simp
    ring
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end NonunitProducts
