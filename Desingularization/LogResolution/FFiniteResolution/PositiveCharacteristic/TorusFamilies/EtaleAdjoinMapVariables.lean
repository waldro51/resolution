module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

section CubeChartMonoid

section MonomialSaturation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {r : ℕ}

def saturation (M : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∃ n : ℕ, 0 < n ∧ n • a ∈ M}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : (n * m) • (a + b) = m • (n • a) + n • (m • b) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    rw [this]; exact M.add_mem (M.nsmul_mem ha m) (M.nsmul_mem hb n)

theorem mem_saturation {M : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} : a ∈ saturation M ↔ ∃ n : ℕ, 0 < n ∧ n • a ∈ M :=
  Iff.rfl

theorem le_saturation (M : AddSubmonoid (Fin r → ℤ)) : M ≤ saturation M := fun a ha => ⟨1, one_pos, by simpa using ha⟩

theorem mem_saturation_of_nsmul_mem (M : AddSubmonoid (Fin r → ℤ)) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ saturation M → a ∈ saturation M := by
  rintro a n hn ⟨m, hm, h⟩
  exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_smul]; exact h⟩

theorem saturation_fg (M : AddSubmonoid (Fin r → ℤ)) (hM : M.FG) : (saturation M).FG := by
  classical
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hM
  set B : ℤ := ∑ g ∈ G, ∑ i, |g i| with hBdef
  let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
  have hGenMem : ∀ g ∈ G, g ∈ M := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  refine AddSubmonoid.isAddFG_iff.mpr ⟨G ∪ box.filter (· ∈ saturation M), le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_saturation M (hGenMem x h)
    · exact (Finset.mem_filter.1 h).2
  · rintro a ⟨n, hn, ha⟩
    rw [← hG, AddSubmonoid.mem_closure_finset] at ha
    obtain ⟨f, -, hf⟩ := ha
    have hfi : ∀ i, ∑ g ∈ G, (f g : ℤ) * g i = (n : ℤ) * a i := by
      intro i
      have := congrFun hf i
      simpa only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] using this
    set b : Fin r → ℤ := a - ∑ g ∈ G, (f g / n) • g with hb
    have h2 : ∀ g, ((f g % n : ℕ) : ℤ) = (f g : ℤ) - n * ((f g / n : ℕ) : ℤ) := by
      intro g
      rw [eq_sub_iff_add_eq]
      exact_mod_cast Nat.mod_add_div (f g) n
    have hbi : ∀ i, (n : ℤ) * b i = ∑ g ∈ G, ((f g % n : ℕ) : ℤ) * g i := by
      intro i
      have h1 : b i = a i - ∑ g ∈ G, ((f g / n : ℕ) : ℤ) * g i := by
        simp only [hb, Pi.sub_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      rw [h1, mul_sub, ← hfi i, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      rw [h2]; ring
    have hnb : n • b = ∑ g ∈ G, (f g % n) • g := by
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply]
      exact hbi i
    have hbM : b ∈ saturation M := ⟨n, hn, by rw [hnb]; exact sum_mem fun g hg => nsmul_mem (hGenMem g hg) _⟩
    have hbox : b ∈ box := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc, ← abs_le]
      have hle : (n : ℤ) * |b i| ≤ (n : ℤ) * B := by
        calc (n : ℤ) * |b i| = |(n : ℤ) * b i| := by rw [abs_mul, Nat.abs_cast]
        _ = |∑ g ∈ G, ((f g % n : ℕ) : ℤ) * g i| := by rw [hbi]
        _ ≤ ∑ g ∈ G, |((f g % n : ℕ) : ℤ) * g i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g ∈ G, (n : ℤ) * |g i| := by
            apply Finset.sum_le_sum
            intro g _
            rw [abs_mul, Nat.abs_cast]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact_mod_cast (Nat.mod_lt _ hn).le
        _ = (n : ℤ) * ∑ g ∈ G, |g i| := by rw [Finset.mul_sum]
        _ ≤ (n : ℤ) * B := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro g _
            exact Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      exact le_of_mul_le_mul_left hle (by exact_mod_cast hn)
    have hab : a = ∑ g ∈ G, (f g / n) • g + b := by rw [hb]; abel
    rw [hab]
    refine add_mem (sum_mem fun g hg => nsmul_mem (AddSubmonoid.subset_closure ?_) _)
      (AddSubmonoid.subset_closure ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ hg)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hbox, hbM⟩))

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  unfold laurentMonomial; simp

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := laurentMonomial_add e (-a) a
  rw [neg_add_cancel, laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

def monomialExponents {r : ℕ} (e : Fin r → Kˣ) (D : Subalgebra k K) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | laurentMonomial e a ∈ D}
  zero_mem' := by show laurentMonomial e 0 ∈ D; rw [laurentMonomial_zero]; exact D.one_mem
  add_mem' := by
    intro a b ha hb
    show laurentMonomial e (a + b) ∈ D
    rw [laurentMonomial_add]; exact D.mul_mem ha hb

theorem mem_monomialExponents {r : ℕ} {e : Fin r → Kˣ} {D : Subalgebra k K} {a : Fin r → ℤ} :
    a ∈ monomialExponents e D ↔ laurentMonomial e a ∈ D := Iff.rfl

theorem isIntegral_of_mem (D : Subalgebra k K) {x : K} (hx : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D))

theorem isIntegral_laurentMonomial_of_mem_saturation {r : ℕ} {D : Subalgebra k K} {e : Fin r → Kˣ} {M : AddSubmonoid (Fin r → ℤ)}
    (hM : M ≤ monomialExponents e D) {a : Fin r → ℤ} (ha : a ∈ saturation M) : IsIntegral D (laurentMonomial e a) := by
  obtain ⟨n, hn, hna⟩ := ha
  have h1 : IsIntegral D (laurentMonomial e a ^ n) := by
    rw [← laurentMonomial_nsmul]; exact isIntegral_of_mem D (hM hna)
  exact IsIntegral.of_pow hn h1

theorem le_normalization (D : Subalgebra k K) : D ≤ GlobalPresentations.normalization D :=
  fun _ hx => Algebra.subset_adjoin (isIntegral_of_mem D hx)

theorem spanIn_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem spanIn_idem (R : Subalgebra k K) (X : Set K) : spanIn R (spanIn R X) = spanIn R X := by
  unfold spanIn; rw [Submodule.span_eq]

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

def logCoordOfRadEq {R : Subalgebra k K} {πR πR' : Set K} (C : LogCoordinates R πR) (h : radicalIn R πR = radicalIn R πR') :
    LogCoordinates R πR' :=
  { C with bdry := (by obtain ⟨a, ha, h1, h2⟩ := C.bdry; exact ⟨a, ha, h1, h.symm.trans h2⟩) }

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood

end MonomialSaturation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {r m : ℕ}

def appendZero (r m : ℕ) : (Fin r → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun x := Fin.append x 0
  map_zero' := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp
  map_add' x y := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

def zeroAppend (r m : ℕ) : (Fin m → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun z := Fin.append 0 z
  map_zero' := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp
  map_add' x y := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

def prodNonnegExponents (m : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin (r + m) → ℤ) where
  carrier := {q | (fun i => q (Fin.castAdd m i)) ∈ Q ∧ ∀ b, 0 ≤ q (Fin.natAdd r b)}
  zero_mem' := ⟨Q.zero_mem, fun _ => le_rfl⟩
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    exact ⟨Q.add_mem hp1 hq1, fun b => add_nonneg (hp2 b) (hq2 b)⟩

def toricGenerators (r : ℕ) {m : ℕ} (a : Fin r → ℤ) (N : Fin m → ℕ) : AddSubmonoid (Fin (r + m) → ℤ) :=
  AddSubmonoid.closure (Set.range fun b => appendZero r m (N b • a) - zeroAppend r m (Pi.single b 1))

def cubeChartMonoid (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) : AddSubmonoid (Fin (r + m) → ℤ) :=
  saturation (prodNonnegExponents m Q ⊔ toricGenerators r a N)

@[simp] theorem appendZero_castAdd (x : Fin r → ℤ) (j : Fin r) : appendZero r m x (Fin.castAdd m j) = x j := by
  simp [appendZero]
@[simp] theorem appendZero_natAdd (x : Fin r → ℤ) (b : Fin m) : appendZero r m x (Fin.natAdd r b) = 0 := by
  simp [appendZero]
@[simp] theorem zeroAppend_castAdd (z : Fin m → ℤ) (j : Fin r) : zeroAppend r m z (Fin.castAdd m j) = 0 := by
  simp [zeroAppend]
@[simp] theorem zeroAppend_natAdd (z : Fin m → ℤ) (b : Fin m) : zeroAppend r m z (Fin.natAdd r b) = z b := by
  simp [zeroAppend]

theorem eq_appendZero_add_zeroAppend (q : Fin (r + m) → ℤ) :
    q = appendZero r m (fun j => q (Fin.castAdd m j)) + zeroAppend r m (fun b => q (Fin.natAdd r b)) := by
  funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

theorem single_natCast_eq_nsmul_single_one (b : Fin m) (t : ℕ) : (Pi.single b (t : ℤ) : Fin m → ℤ) = t • Pi.single b 1 := by
  funext c; simp only [Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp

theorem zeroAppend_mem_closure {S : Set (Fin (r + m) → ℤ)} (hS : ∀ b, zeroAppend r m (Pi.single b 1) ∈ S) (z : Fin m → ℤ)
    (hz : ∀ b, 0 ≤ z b) : zeroAppend r m z ∈ AddSubmonoid.closure S := by
  have hz' : z = ∑ b, Pi.single b (((z b).toNat : ℕ) : ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    congr 1; funext b; rw [Int.toNat_of_nonneg (hz b)]
  rw [hz', map_sum]
  exact sum_mem fun b _ => by
    rw [single_natCast_eq_nsmul_single_one, map_nsmul]; exact nsmul_mem (AddSubmonoid.subset_closure (hS b)) _

theorem prodNonnegExponents_fg {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) : (prodNonnegExponents m Q).FG := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hQ
  refine AddSubmonoid.isAddFG_iff.mpr ⟨S.image (appendZero r m) ∪ Finset.univ.image (fun b => zeroAppend r m (Pi.single b 1)), le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
      refine ⟨?_, fun b => by simp⟩
      simp only [appendZero_castAdd]; exact hS ▸ AddSubmonoid.subset_closure hs
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨?_, fun c => ?_⟩
      · simp only [zeroAppend_castAdd]; exact Q.zero_mem
      · simp only [zeroAppend_natAdd, Pi.single_apply]; split_ifs <;> simp
  · intro q ⟨hq1, hq2⟩
    rw [eq_appendZero_add_zeroAppend q]
    refine add_mem ?_ (zeroAppend_mem_closure (fun b => Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩))) _ hq2)
    have h1 : (fun j => q (Fin.castAdd m j)) ∈ (AddSubmonoid.closure (S : Set (Fin r → ℤ))) := hS ▸ hq1
    have h2 : appendZero r m (fun j => q (Fin.castAdd m j)) ∈ (AddSubmonoid.closure (S : Set (Fin r → ℤ))).map (appendZero r m) :=
      AddSubmonoid.mem_map_of_mem _ h1
    rw [AddMonoidHom.map_mclosure] at h2
    refine AddSubmonoid.closure_mono ?_ h2
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, hs, rfl⟩))

theorem mem_prodNonnegExponents_of_nsmul_mem {Q : AddSubmonoid (Fin r → ℤ)} (hQ : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ prodNonnegExponents m Q → a ∈ prodNonnegExponents m Q := by
  rintro q n hn ⟨h1, h2⟩
  refine ⟨hQ _ n hn (by exact h1), fun b => ?_⟩
  have := h2 b
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  by_contra hc
  push_neg at hc
  have : (n : ℤ) * q (Fin.natAdd r b) < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
  linarith

theorem closure_prodNonnegExponents_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    AddSubgroup.closure (prodNonnegExponents m Q : Set (Fin (r + m) → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [eq_appendZero_add_zeroAppend q]
  refine add_mem ?_ ?_
  · have h1 : (fun j => q (Fin.castAdd m j)) ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ trivial
    have h2 := AddSubgroup.mem_map_of_mem (appendZero r m) h1
    rw [AddMonoidHom.map_closure] at h2
    refine AddSubgroup.closure_mono ?_ h2
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨by simpa using hs, fun b => by simp⟩
  · rw [← Finset.univ_sum_single (fun b => q (Fin.natAdd r b)), map_sum]
    refine sum_mem fun b _ => ?_
    have : (Pi.single b (q (Fin.natAdd r b)) : Fin m → ℤ) = q (Fin.natAdd r b) • Pi.single b 1 := by
      funext c; simp only [Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp
    rw [this, map_zsmul]
    refine zsmul_mem (AddSubgroup.subset_closure (show zeroAppend r m (Pi.single b 1) ∈ prodNonnegExponents m Q from
      ⟨by simp only [zeroAppend_castAdd]; exact Q.zero_mem, fun c => ?_⟩)) _
    simp only [zeroAppend_natAdd, Pi.single_apply]; split_ifs <;> simp

theorem exists_nsmul_append_one_sub_mem_prodNonnegExponents {Q : AddSubmonoid (Fin r → ℤ)} {a₀ : Fin r → ℤ} (ha₀ : a₀ ∈ Q)
    (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) :
    Fin.append a₀ 1 ∈ prodNonnegExponents m Q ∧ ∀ a ∈ prodNonnegExponents m Q, ∃ n : ℕ, n • Fin.append a₀ 1 - a ∈ prodNonnegExponents m Q := by
  refine ⟨⟨by simpa using ha₀, fun b => by simp⟩, ?_⟩
  rintro q ⟨h1, h2⟩
  obtain ⟨n₁, hn₁⟩ := hord _ h1
  set t : ℕ := ∑ b, (q (Fin.natAdd r b)).toNat
  refine ⟨n₁ + t, ?_, fun b => ?_⟩
  · have : (fun j => ((n₁ + t) • Fin.append a₀ (1 : Fin m → ℤ) - q) (Fin.castAdd m j)) =
        (n₁ • a₀ - fun j => q (Fin.castAdd m j)) + t • a₀ := by
      funext j
      rw [Pi.sub_apply, Pi.smul_apply, Fin.append_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, add_smul]; abel
    show (fun j => ((n₁ + t) • Fin.append a₀ (1 : Fin m → ℤ) - q) (Fin.castAdd m j)) ∈ Q
    rw [this]; exact Q.add_mem hn₁ (Q.nsmul_mem ha₀ t)
  · show 0 ≤ ((n₁ + t) • Fin.append a₀ (1 : Fin m → ℤ) - q) (Fin.natAdd r b)
    rw [Pi.sub_apply, Pi.smul_apply, Fin.append_right, Pi.one_apply, nsmul_eq_mul, mul_one]
    have h3 : q (Fin.natAdd r b) ≤ ((q (Fin.natAdd r b)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (q (Fin.natAdd r b)).toNat ≤ t :=
      Finset.single_le_sum (f := fun c => (q (Fin.natAdd r c)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have h5 : ((q (Fin.natAdd r b)).toNat : ℤ) ≤ (t : ℤ) := by exact_mod_cast h4
    push_cast; linarith

theorem cubeChartMonoid_fg {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) (a : Fin r → ℤ) (N : Fin m → ℕ) : (cubeChartMonoid Q a N).FG :=
  saturation_fg _ ((prodNonnegExponents_fg hQ).sup
    ((AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.finite_range _⟩))

theorem prodNonnegExponents_le_cubeChartMonoid (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) : prodNonnegExponents m Q ≤ cubeChartMonoid Q a N :=
  le_sup_left.trans (le_saturation _)

theorem appendZero_nsmul_sub_zeroAppend_single_mem_cubeChartMonoid (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) (b : Fin m) :
    appendZero r m (N b • a) - zeroAppend r m (Pi.single b 1) ∈ cubeChartMonoid Q a N :=
  le_saturation _ (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨b, rfl⟩))
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def appendUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0) :
    Fin (r + m) → K'ˣ :=
  Fin.append (fun j => Units.map (i : K →* K') (e j)) (fun b => Units.mk0 (v b) (hv b))

theorem laurentMonomial_appendUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0)
    (q : Fin (r + m) → ℤ) :
    laurentMonomial (appendUnits i e v hv) q = i (laurentMonomial e (fun j => q (Fin.castAdd m j))) * ∏ b, v b ^ q (Fin.natAdd r b) := by
  unfold laurentMonomial appendUnits
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, map_prod, map_zpow₀, Units.val_mul]

theorem laurentMonomial_appendUnits_of_mem_prodNonnegExponents (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    {Q : AddSubmonoid (Fin r → ℤ)} {q : Fin (r + m) → ℤ} (hq : q ∈ prodNonnegExponents m Q) :
    laurentMonomial (appendUnits i e v hv0) q = i (laurentMonomial e (fun j => q (Fin.castAdd m j))) * ∏ b, v b ^ (q (Fin.natAdd r b)).toNat := by
  rw [laurentMonomial_appendUnits]; congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (hq.2 b)]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood

end CubeChartMonoid

section AdjoinMapVariables

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinMapVars (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') : Subalgebra k K' :=
  Algebra.adjoin k ((S.map i : Set K') ∪ Set.range v)

noncomputable def evalHom (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    MvPolynomial (Fin m) S →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp S.val.toRingHom) v

@[simp] theorem evalHom_C (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') (s : S) :
    evalHom i S v (MvPolynomial.C s) = i s := by simp [evalHom]

@[simp] theorem evalHom_X (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') (b : Fin m) :
    evalHom i S v (MvPolynomial.X b) = v b := by simp [evalHom]

def toFieldRange (i : K →ₐ[k] K') (S : Subalgebra k K) : S →+* i.fieldRange where
  toFun s := ⟨i s, AlgHom.mem_fieldRange.2 ⟨s, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem toFieldRange_injective (i : K →ₐ[k] K') (S : Subalgebra k K) : Function.Injective (toFieldRange i S) := by
  intro x y h
  have hxy : i x = i y := congrArg Subtype.val h
  exact Subtype.ext (i.toRingHom.injective hxy)

theorem evalHom_eq (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    evalHom i S v = (MvPolynomial.aeval (R := i.fieldRange) v).toRingHom.comp (MvPolynomial.map (toFieldRange i S)) := by
  apply MvPolynomial.ringHom_ext
  · intro s; simp [toFieldRange]
  · intro b; simp

theorem evalHom_injective (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalHom i S v) := by
  rw [evalHom_eq]
  exact ((algebraicIndependent_iff_injective_aeval).1 hv).comp
    (MvPolynomial.map_injective _ (toFieldRange_injective i S))

theorem range_evalHom (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    Set.range (evalHom i S v) = (adjoinMapVars i S v : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C s => rw [evalHom_C]; exact Algebra.subset_adjoin (Or.inl ⟨s, s.2, rfl⟩)
    | add p q hp hq => rw [map_add]; exact (adjoinMapVars i S v).add_mem hp hq
    | mul_X p b hp =>
      rw [map_mul, evalHom_X]
      exact (adjoinMapVars i S v).mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨MvPolynomial.C ⟨s, hs⟩, by rw [evalHom_C]; rfl⟩
      · exact ⟨MvPolynomial.X b, by rw [evalHom_X]⟩
    | algebraMap c =>
      exact ⟨MvPolynomial.C (algebraMap k S c), by rw [evalHom_C]; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩

noncomputable def mvPolynomialEquivAdjoin (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : MvPolynomial (Fin m) S ≃+* adjoinMapVars i S v :=
  RingEquiv.ofBijective ((evalHom i S v).codRestrict (adjoinMapVars i S v) (fun p => by
      have : evalHom i S v p ∈ Set.range (evalHom i S v) := ⟨p, rfl⟩
      rw [range_evalHom] at this; exact this))
    ⟨fun p q h => evalHom_injective i S v hv (congrArg Subtype.val h), fun x => by
      have : (x : K') ∈ Set.range (evalHom i S v) := by rw [range_evalHom]; exact x.2
      obtain ⟨p, hp⟩ := this
      exact ⟨p, Subtype.ext hp⟩⟩

@[simp] theorem mvPolynomialEquivAdjoin_apply (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) (p : MvPolynomial (Fin m) S) :
    ((mvPolynomialEquivAdjoin i S v hv p : adjoinMapVars i S v) : K') = evalHom i S v p := rfl

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ m : ℕ, IsIntegrallyClosed (MvPolynomial (Fin m) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv.symm
  | m + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial A m
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A m).toRingEquiv.symm

theorem isFractionRing_of_isFractionSubalgebra {A : Subalgebra k K} (h : IsFractionSubalgebra A) : IsFractionRing A K :=
  IsFractionRing.of_field (R := A) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormal {A : Subalgebra k K} (hF : IsFractionRing A K) (hN : IsNormal A) :
    IsIntegrallyClosed A :=
  (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩

theorem adjoinMapVars_fg (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : S.FG) {m : ℕ} (v : Fin m → K') :
    (adjoinMapVars i S v).FG := by
  classical
  obtain ⟨s, hs⟩ := hS
  refine ⟨s.image i ∪ Finset.univ.image v, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Algebra.subset_adjoin (Or.inl ⟨y, hs ▸ Algebra.subset_adjoin hy, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
      exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hmap : S.map i ≤ Algebra.adjoin k ((↑(s.image i ∪ Finset.univ.image v) : Set K')) := by
        rw [← hs, AlgHom.map_adjoin]
        apply Algebra.adjoin_mono
        rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, rfl⟩))
      exact hmap hx
    · exact Algebra.subset_adjoin (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)))

theorem isFractionSubalgebra_adjoinMapVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : IsFractionSubalgebra S) {m : ℕ} (v : Fin m → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) : IsFractionSubalgebra (adjoinMapVars i S v) := by
  intro x
  have htop : IntermediateField.adjoin k ((adjoinMapVars i S v : Subalgebra k K') : Set K') = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS y
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hx : x ∈ IntermediateField.adjoin k ((adjoinMapVars i S v : Subalgebra k K') : Set K') := by
    rw [htop]; trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_eq] at hp hq
  by_cases hq0 : q = 0
  · exact ⟨0, (adjoinMapVars i S v).zero_mem, 1, (adjoinMapVars i S v).one_mem, one_ne_zero,
      by rw [hq0, div_zero, zero_div]⟩
  · exact ⟨p, hp, q, hq, hq0, rfl⟩

theorem isAffineChart_adjoinMapVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : GlobalPresentations.IsAffineChart S) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    GlobalPresentations.IsAffineChart (adjoinMapVars i S v) := by
  obtain ⟨hfg, hfr, hn⟩ := hS
  have hfr' := isFractionSubalgebra_adjoinMapVars i hfr v hgen
  refine ⟨adjoinMapVars_fg i hfg v, hfr', ?_⟩
  haveI := isIntegrallyClosed_of_isNormal (isFractionRing_of_isFractionSubalgebra hfr) hn
  haveI := isIntegrallyClosed_mvPolynomial S m
  haveI : IsIntegrallyClosed (adjoinMapVars i S v) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivAdjoin i S v hv)
  haveI := isFractionRing_of_isFractionSubalgebra hfr'
  intro x hx
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff K').1 inferInstance hx
  exact y.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood

end AdjoinMapVariables

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem monomialAdjoin_appendUnits_eq_adjoinMapVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    monomialAdjoin (k := k) (appendUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) = adjoinMapVars i (monomialAdjoin (k := k) e Q y W) v := by
  have hmem : ∀ z ∈ monomialAdjoin (k := k) e Q y W, i z ∈ adjoinMapVars i (monomialAdjoin (k := k) e Q y W) v :=
    fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvm : ∀ b, v b ∈ adjoinMapVars i (monomialAdjoin (k := k) e Q y W) v :=
    fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, laurentMonomial_appendUnits]
      refine Subalgebra.mul_mem _ (hmem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq.1, rfl⟩))))
        (Subalgebra.prod_mem _ fun b _ => ?_)
      rw [← Int.toNat_of_nonneg (hq.2 b), zpow_natCast]
      exact Subalgebra.pow_mem _ (hvm b) _
    · exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact hmem _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hle : (monomialAdjoin (k := k) e Q y W).map i ≤
          monomialAdjoin (k := k) (appendUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) := by
        rw [monomialAdjoin, AlgHom.map_adjoin]
        apply Algebra.adjoin_le
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · refine Algebra.subset_adjoin
            (Or.inl (Or.inl ⟨appendZero r m a, ⟨by simpa using ha, fun b => by simp⟩, ?_⟩))
          rw [laurentMonomial_appendUnits]; simp
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      exact hle hx
    · classical
      refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨zeroAppend r m (Pi.single b 1),
        ⟨by simp only [zeroAppend_castAdd]; exact Q.zero_mem, fun c => ?_⟩, ?_⟩))
      · simp only [zeroAppend_natAdd, Pi.single_apply]; split_ifs <;> simp
      · rw [laurentMonomial_appendUnits]
        have h0 : (fun j => zeroAppend r m (Pi.single b 1) (Fin.castAdd m j)) = 0 := by
          funext j; simp
        rw [h0, laurentMonomial_zero, map_one, one_mul, Finset.prod_eq_single b]
        · simp
        · intro c _ hc; simp [Pi.single_apply, hc]
        · simp

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
