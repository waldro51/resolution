module

public import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Matrix.CharP

@[expose] public section

section MatrixLevelFiltration

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {M : ℕ} {κ : Type u} [CommRing κ]

def HasLevel (r : ℕ) (n : Matrix (Fin M) (Fin M) κ) : Prop := ∀ a l : Fin M, (a : ℕ) < l + r → n a l = 0

lemma zero_hasLevel (r : ℕ) : HasLevel r (0 : Matrix (Fin M) (Fin M) κ) := fun _ _ _ => rfl

lemma HasLevel.add {r : ℕ} {x y : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) (hy : HasLevel r y) :
    HasLevel r (x + y) := fun a l h => by simp [hx a l h, hy a l h]

lemma HasLevel.neg {r : ℕ} {x : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) : HasLevel r (-x) :=
  fun a l h => by simp [hx a l h]

lemma HasLevel.sub {r : ℕ} {x y : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) (hy : HasLevel r y) :
    HasLevel r (x - y) := fun a l h => by simp [hx a l h, hy a l h]

lemma HasLevel.smul {r : ℕ} (c : κ) {x : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) : HasLevel r (c • x) :=
  fun a l h => by simp [hx a l h]

lemma HasLevel.mono {r s : ℕ} (hrs : r ≤ s) {x : Matrix (Fin M) (Fin M) κ} (hx : HasLevel s x) : HasLevel r x :=
  fun a l h => hx a l (by omega)

lemma HasLevel.mul {r s : ℕ} {x y : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) (hy : HasLevel s y) :
    HasLevel (r + s) (x * y) := by
  intro a l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (a : ℕ) < j + r
  · simp [hx a j hj]
  · simp [hy j l (by omega)]

lemma HasLevel.pow {r : ℕ} {x : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) (n : ℕ) (hn : 1 ≤ n) :
    HasLevel (n * r) (x ^ n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hx
    · rw [pow_succ, Nat.succ_mul]; exact (ih hk).mul hx

lemma HasLevel.eq_zero_of_le {r : ℕ} (hr : M ≤ r) {x : Matrix (Fin M) (Fin M) κ} (hx : HasLevel r x) : x = 0 := by
  ext a l; exact hx a l (by omega)

lemma hasLevel_zero_of_isLowerUnitriangular {g : Matrix (Fin M) (Fin M) κ} (hg : IsLowerUnitriangular g) : HasLevel 0 g := fun a l h => hg.2 a l (Fin.lt_def.mpr (by omega))

lemma sub_one_hasLevel_one_of_isLowerUnitriangular {g : Matrix (Fin M) (Fin M) κ} (hg : IsLowerUnitriangular g) : HasLevel 1 (g - 1) := by
  intro a l h
  rcases Nat.lt_or_ge (a : ℕ) l with h' | h'
  · have : a < l := h'
    simp [hg.2 a l this, Matrix.one_apply_ne (ne_of_lt this)]
  · have : a = l := Fin.ext (by omega)
    subst this; simp [hg.1 a]

lemma one_hasLevel_zero : HasLevel 0 (1 : Matrix (Fin M) (Fin M) κ) := by
  intro a l h
  have : a ≠ l := fun e => by subst e; omega
  simp [Matrix.one_apply_ne this]

end

section

lemma finite_of_finite_image_of_fiber_quotients {G β : Type*} [Group G] {S K : Set G} {F : Set β} (φ : G → β) (hK : K.Finite)
    (hF : F.Finite) (hφ : ∀ x ∈ S, φ x ∈ F) (hfib : ∀ x ∈ S, ∀ x' ∈ S, φ x = φ x' → x⁻¹ * x' ∈ K) :
    S.Finite := by
  classical
  let c : β → G := fun b => if h : ∃ x ∈ S, φ x = b then h.choose else 1
  refine (hF.biUnion fun b _ => hK.image (fun k => c b * k)).subset ?_
  intro x hx
  have hex : ∃ y ∈ S, φ y = φ x := ⟨x, hx, rfl⟩
  have hc : c (φ x) = hex.choose := dif_pos hex
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine Set.mem_biUnion (hφ x hx) ⟨(c (φ x))⁻¹ * x, ?_, by simp⟩
  rw [hc]; exact hfib _ h1 _ hx h2

lemma infinite_setOf_commute_of_finite_commutators {G : Type*} [Group G] (A : Subgroup G) (hA : (A : Set G).Infinite) (F : Set G)
    (hF : F.Finite) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ F) (T : Finset G)
    (hT : ∀ t ∈ T, t ∈ A) : {x | x ∈ A ∧ ∀ t ∈ T, x * t = t * x}.Infinite := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hA
  | insert y T hy ih =>
    have hyA : y ∈ A := hT y (Finset.mem_insert_self _ _)
    have ih' := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    intro hfin
    apply ih'
    refine finite_of_finite_image_of_fiber_quotients (fun x => x * y * x⁻¹ * y⁻¹) hfin hF (fun x hx => hc x hx.1 y hyA) ?_
    intro x hx x' hx' e
    refine ⟨A.mul_mem (A.inv_mem hx.1) hx'.1, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h2 : x * t * x⁻¹ = x' * t * x'⁻¹ := mul_right_cancel e
      calc x⁻¹ * x' * t = x⁻¹ * (x' * t * x'⁻¹) * x' := by group
        _ = x⁻¹ * (x * t * x⁻¹) * x' := by rw [h2]
        _ = t * (x⁻¹ * x') := by group
    · have c1 : Commute x t := hx.2 t ht
      have c2 : Commute x' t := hx'.2 t ht
      exact (c1.inv_left.mul_left c2).eq

lemma exists_infinite_commuting_of_finite_commutators {G : Type*} [Group G] (A : Subgroup G) (hA : (A : Set G).Infinite) (F : Set G)
    (hF : F.Finite) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ F) :
    ∃ T : Set G, T ⊆ A ∧ T.Infinite ∧ ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := by
  classical
  let S : Set (Set G) := {T | T ⊆ A ∧ ∀ x ∈ T, ∀ y ∈ T, x * y = y * x}
  have hch : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hcS hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy
    obtain ⟨s1, hs1, hx1⟩ := hx
    obtain ⟨s2, hs2, hy2⟩ := hy
    rcases hchain.total hs1 hs2 with h | h
    · exact (hcS hs2).2 x (h hx1) y hy2
    · exact (hcS hs1).2 x hx1 y (h hy2)
  obtain ⟨m, -, hmax⟩ := zorn_subset_nonempty S hch ∅ ⟨Set.empty_subset _, by simp⟩
  refine ⟨m, hmax.1.1, ?_, hmax.1.2⟩
  intro hfin
  obtain ⟨x, hx, hxT⟩ := (infinite_setOf_commute_of_finite_commutators A hA F hF hc hfin.toFinset
    (fun t ht => hmax.1.1 (hfin.mem_toFinset.mp ht))).exists_notMem_finset hfin.toFinset
  have hins : insert x m ∈ S := by
    refine ⟨Set.insert_subset hx.1 hmax.1.1, ?_⟩
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact hx.2 b (hfin.mem_toFinset.mpr hb)
    · exact (hx.2 a (hfin.mem_toFinset.mpr ha)).symm
    · exact hmax.1.2 a ha b hb
  have := hmax.2 hins (Set.subset_insert _ _)
  exact hxT (hfin.mem_toFinset.mpr (this (Set.mem_insert _ _)))

lemma exists_infinite_elementary_abelian_of_finite_commutators {G : Type*} [Group G] (p : ℕ) (A : Subgroup G) (hA : (A : Set G).Infinite)
    (F : Set G) (hF : F.Finite) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ F)
    (hp : ∀ x ∈ A, x ^ p ∈ F) :
    ∃ E : Set G, E ⊆ A ∧ E.Infinite ∧ (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ ∀ x ∈ E, x ^ p = 1 := by
  obtain ⟨T, hTA, hTinf, hTc⟩ := exists_infinite_commuting_of_finite_commutators A hA F hF hc
  let B := Subgroup.closure T
  have hBA : B ≤ A := (Subgroup.closure_le A).mpr hTA
  have h1 : B ≤ Subgroup.centralizer T := (Subgroup.closure_le _).mpr fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => hTc y hy x hx
  have h2 : B ≤ Subgroup.centralizer (B : Set G) := (Subgroup.closure_le _).mpr fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  have hBc : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := fun x hx y hy =>
    (Subgroup.mem_centralizer_iff.mp (h2 hy) x hx)
  refine ⟨{x | x ∈ B ∧ x ^ p = 1}, fun x hx => hBA hx.1, ?_, fun x hx y hy => hBc x hx.1 y hy.1,
    fun x hx => hx.2⟩
  intro hfin
  apply hTinf
  refine (finite_of_finite_image_of_fiber_quotients (S := (B : Set G)) (fun x => x ^ p) hfin hF (fun x hx => hp x (hBA hx)) ?_).subset
    Subgroup.subset_closure
  intro x hx x' hx' e
  refine ⟨B.mul_mem (B.inv_mem hx) hx', ?_⟩
  have hcm : Commute x⁻¹ x' := hBc _ (B.inv_mem hx) _ hx'
  rw [hcm.mul_pow, inv_pow, e, inv_mul_cancel]

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end MatrixLevelFiltration

section LevelSubgroup

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {M : ℕ} {κ : Type u} [Field κ]

def levelSubgroup (Γ : Subgroup (GL (Fin M) κ)) (hΓ : ∀ g ∈ Γ, IsLowerUnitriangular (g : Matrix (Fin M) (Fin M) κ)) (r : ℕ) :
    Subgroup (GL (Fin M) κ) where
  carrier := {g | g ∈ Γ ∧ HasLevel r ((g : Matrix (Fin M) (Fin M) κ) - 1)}
  mul_mem' := by
    intro g h hg hh
    refine ⟨Γ.mul_mem hg.1 hh.1, ?_⟩
    have e : ((g * h : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) - 1 =
        ((g : Matrix (Fin M) (Fin M) κ) - 1) * ((h : Matrix (Fin M) (Fin M) κ) - 1) +
          ((g : Matrix (Fin M) (Fin M) κ) - 1) + ((h : Matrix (Fin M) (Fin M) κ) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e]
    exact (((hg.2.mul hh.2).mono (by omega)).add hg.2).add hh.2
  one_mem' := ⟨Γ.one_mem, by simpa using zero_hasLevel r⟩
  inv_mem' := by
    intro g hg
    refine ⟨Γ.inv_mem hg.1, ?_⟩
    have e : ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) - 1 =
        -(((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) * ((g : Matrix (Fin M) (Fin M) κ) - 1)) := by
      rw [mul_sub, Units.inv_mul]; simp
    rw [e]
    simpa using ((hasLevel_zero_of_isLowerUnitriangular (hΓ _ (Γ.inv_mem hg.1))).mul hg.2).neg

variable (Γ : Subgroup (GL (Fin M) κ)) (hΓ : ∀ g ∈ Γ, IsLowerUnitriangular (g : Matrix (Fin M) (Fin M) κ))

lemma commutator_mem_levelSubgroup_succ {r : ℕ} (hr : 1 ≤ r) (x y : GL (Fin M) κ) (hx : x ∈ levelSubgroup Γ hΓ r)
    (hy : y ∈ levelSubgroup Γ hΓ r) : x * y * x⁻¹ * y⁻¹ ∈ levelSubgroup Γ hΓ (r + 1) := by
  refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx.1 hy.1) (Γ.inv_mem hx.1)) (Γ.inv_mem hy.1), ?_⟩
  set X := (x : Matrix (Fin M) (Fin M) κ)
  set Y := (y : Matrix (Fin M) (Fin M) κ)
  set Xi := ((x⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)
  set Yi := ((y⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)
  have hX : X * Xi = 1 := Units.mul_inv x
  have hY : Y * Yi = 1 := Units.mul_inv y
  have e : ((x * y * x⁻¹ * y⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) - 1 =
      ((X - 1) * (Y - 1) - (Y - 1) * (X - 1)) * (Xi * Yi) := by
    simp only [Units.val_mul]
    have : X * Y * Xi * Yi - 1 = (X * Y - Y * X) * (Xi * Yi) + (Y * (X * Xi) * Yi - 1) := by noncomm_ring
    rw [this, hX, mul_one, hY, sub_self, add_zero]; congr 1; noncomm_ring
  rw [e]
  have h1 : HasLevel (r + r) ((X - 1) * (Y - 1) - (Y - 1) * (X - 1)) := (hx.2.mul hy.2).sub (hy.2.mul hx.2)
  have h2 : HasLevel (0 + 0) (Xi * Yi) := (hasLevel_zero_of_isLowerUnitriangular (hΓ _ (Γ.inv_mem hx.1))).mul
    (hasLevel_zero_of_isLowerUnitriangular (hΓ _ (Γ.inv_mem hy.1)))
  exact (h1.mul h2).mono (by omega)

lemma pow_char_mem_levelSubgroup_succ (p : ℕ) [Fact p.Prime] [CharP κ p] {r : ℕ} (hr : 1 ≤ r) (x : GL (Fin M) κ)
    (hx : x ∈ levelSubgroup Γ hΓ r) : x ^ p ∈ levelSubgroup Γ hΓ (r + 1) := by
  refine ⟨Γ.pow_mem hx.1 p, ?_⟩
  rcases M with _ | M
  · intro a; exact a.elim0
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have e : ((x ^ p : GL (Fin (M+1)) κ) : Matrix (Fin (M+1)) (Fin (M+1)) κ) - 1 =
        ((x : Matrix (Fin (M+1)) (Fin (M+1)) κ) - 1) ^ p := by
      rw [Units.val_pow_eq_pow_val]
      have := add_pow_char_of_commute (R := Matrix (Fin (M+1)) (Fin (M+1)) κ) p
        (Commute.one_right ((x : Matrix (Fin (M+1)) (Fin (M+1)) κ) - 1))
      rw [sub_add_cancel, one_pow] at this
      rw [this]; simp
    rw [e]
    exact (hx.2.pow p (by omega)).mono (by nlinarith)

lemma levelSubgroup_one : (levelSubgroup Γ hΓ 1 : Set (GL (Fin M) κ)) = Γ := by
  ext g; exact ⟨fun h => h.1, fun h => ⟨h, sub_one_hasLevel_one_of_isLowerUnitriangular (hΓ g h)⟩⟩

lemma levelSubgroup_succ_dim_finite : (levelSubgroup Γ hΓ (M + 1) : Set (GL (Fin M) κ)).Finite := by
  refine (Set.finite_singleton (1 : GL (Fin M) κ)).subset ?_
  intro g hg
  have := hg.2.eq_zero_of_le (by omega)
  exact Units.ext (sub_eq_zero.mp this)

include hΓ in
theorem exists_infinite_elementary_abelian_subset_generalLinearGroup (p : ℕ) [Fact p.Prime] [CharP κ p] (hinf : (Γ : Set (GL (Fin M) κ)).Infinite) :
    ∃ E : Set (GL (Fin M) κ), E ⊆ Γ ∧ E.Infinite ∧ (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧
      ∀ x ∈ E, x ^ p = 1 := by
  classical
  let P : ℕ → Prop := fun n => ¬ (levelSubgroup Γ hΓ (n + 1) : Set (GL (Fin M) κ)).Infinite
  have hex : ∃ n, P n := ⟨M, fun h => h (levelSubgroup_succ_dim_finite Γ hΓ)⟩
  set n₀ := Nat.find hex with hn₀
  have hspec : P n₀ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
  · exfalso; rw [h0] at hspec; apply hspec; simpa [levelSubgroup_one Γ hΓ] using hinf
  · obtain ⟨k, hk⟩ : ∃ k, n₀ = k + 1 := ⟨n₀ - 1, by omega⟩
    have hmin : ¬ P k := Nat.find_min hex (by omega)
    have hA : (levelSubgroup Γ hΓ (k + 1) : Set (GL (Fin M) κ)).Infinite := by simpa [P] using hmin
    have hF : (levelSubgroup Γ hΓ (k + 1 + 1) : Set (GL (Fin M) κ)).Finite := by
      have := hspec; rw [hk] at this; simpa [P] using this
    obtain ⟨E, hElementaryAbelian, hEinf, hEc, hEp⟩ := exists_infinite_elementary_abelian_of_finite_commutators p (levelSubgroup Γ hΓ (k + 1)) hA _ hF
      (fun x hx y hy => commutator_mem_levelSubgroup_succ Γ hΓ (by omega) x y hx hy)
      (fun x hx => pow_char_mem_levelSubgroup_succ Γ hΓ p (by omega) x hx)
    exact ⟨E, fun x hx => (hElementaryAbelian hx).1, hEinf, hEc, hEp⟩

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end LevelSubgroup

section TruncatedExponentialSeries

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

section
variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]

noncomputable def truncatedExp (x : A) : A := ∑ n ∈ Finset.range p, ((n.factorial : κ))⁻¹ • x ^ n

lemma factorial_ne_zero_of_lt {n : ℕ} (hn : n < p) : ((n.factorial : κ)) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff κ p]
  exact fun h => by have := (Nat.Prime.dvd_factorial (Fact.out)).mp h; omega

lemma truncatedExp_zero : truncatedExp p (κ := κ) (0 : A) = 1 := by
  unfold truncatedExp
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp) h

lemma inv_factorial_mul_choose (k i : ℕ) (hi : i ≤ k) (hk : k < p) :
    ((k.factorial : κ))⁻¹ * (k.choose i : κ) = ((i.factorial : κ))⁻¹ * (((k - i).factorial : κ))⁻¹ := by
  have h1 := factorial_ne_zero_of_lt p (κ := κ) (n := i) (by omega)
  have h2 := factorial_ne_zero_of_lt p (κ := κ) (n := k - i) (by omega)
  have h3 := factorial_ne_zero_of_lt p (κ := κ) (n := k) hk
  have e : (k.choose i : κ) * (i.factorial : κ) * ((k - i).factorial : κ) = (k.factorial : κ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hi]
  have hC : (k.choose i : κ) ≠ 0 := fun h => h3 (by rw [← e, h]; ring)
  rw [← e]; field_simp

lemma truncatedExp_smul_mul_smul (x : A) (hx : x ^ p = 0) (s s' : κ) :
    truncatedExp p (κ := κ) (s • x) * truncatedExp p (κ := κ) (s' • x) = truncatedExp p (κ := κ) ((s + s') • x) := by
  have hz : ∀ n, p ≤ n → x ^ n = 0 := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, hx, zero_mul]
  unfold truncatedExp
  rw [Finset.sum_mul_sum]
  simp_rw [smul_pow, smul_mul_smul, ← pow_add, smul_smul]
  have rhs : ∑ k ∈ Finset.range p, (((k.factorial : κ))⁻¹ * (s + s') ^ k) • x ^ k =
      ∑ k ∈ Finset.range p, ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
        (((ij.1.factorial : κ))⁻¹ * ((ij.2.factorial : κ))⁻¹ * (s ^ ij.1 * s' ^ ij.2)) • x ^ (ij.1 + ij.2) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < p := Finset.mem_range.mp hk
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (((i.factorial : κ))⁻¹ * ((j.factorial : κ))⁻¹ * (s ^ i * s' ^ j)) • x ^ (i + j)),
      Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel' hi']
    congr 1
    have := inv_factorial_mul_choose p (κ := κ) k i hi' hk'
    calc ((k.factorial : κ))⁻¹ * (s ^ i * s' ^ (k - i) * (k.choose i : κ))
        = (((k.factorial : κ))⁻¹ * (k.choose i : κ)) * (s ^ i * s' ^ (k - i)) := by ring
      _ = _ := by rw [this]; try ring
  rw [rhs, Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ => (⟨ij.2.1, ij.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ij hij _
    obtain ⟨k, a, b⟩ := ij
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro ij hij _ ij' hij' _ e
    obtain ⟨k, a, b⟩ := ij
    obtain ⟨k', a', b'⟩ := ij'
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hij hij'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    have : k = k' := by omega
    subst this; rfl
  · intro ab hab hne
    obtain ⟨a, b⟩ := ab
    have hlt : a + b < p := by
      by_contra h
      exact hne (by rw [hz (a + b) (by omega), smul_zero])
    refine ⟨⟨a + b, a, b⟩, by simp [hlt], ?_, rfl⟩
    simpa using hne
  · intro ij _ _
    rfl

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end TruncatedExponentialSeries

section NilpotentFiltration

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]

structure IsMultiplicativeFiltration (L : ℕ → Submodule κ A) (K : ℕ) : Prop where
  top : L 0 = ⊤
  anti : ∀ k, L (k + 1) ≤ L k
  mul : ∀ i j x y, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)
  bot : L K = ⊥

structure IsNilpotentFiltration (L : ℕ → Submodule κ A) (K : ℕ) : Prop extends IsMultiplicativeFiltration L K where
  pz : ∀ x ∈ L 1, x ^ p = 0

variable {p} {L : ℕ → Submodule κ A} {K : ℕ}

lemma IsMultiplicativeFiltration.le_of_le (hL : IsMultiplicativeFiltration L K) {i j : ℕ} (h : i ≤ j) : L j ≤ L i :=
  (antitone_nat_of_succ_le hL.anti) h

lemma IsMultiplicativeFiltration.pow_mem (hL : IsMultiplicativeFiltration L K) {k : ℕ} {y : A} (hy : y ∈ L k) (n : ℕ) (hn : 1 ≤ n) :
    y ^ n ∈ L (n * k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hy
    · rw [pow_succ, Nat.succ_mul]; exact hL.mul _ _ _ _ (ih hm) hy

lemma IsMultiplicativeFiltration.truncatedExp_sub_one_sub_mem (hL : IsMultiplicativeFiltration L K) {k : ℕ} {y : A} (hy : y ∈ L (k + 1)) :
    truncatedExp p (κ := κ) y - 1 - y ∈ L (k + 2) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  unfold truncatedExp
  rw [hq, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
    pow_one]
  have key : ∑ n ∈ Finset.range q, ((((n + 1 + 1).factorial : ℕ) : κ))⁻¹ • y ^ (n + 1 + 1) ∈ L (k + 2) := by
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    exact hL.le_of_le (by nlinarith) (hL.pow_mem hy (n + 1 + 1) (by omega))
  convert key using 1
  abel

lemma IsMultiplicativeFiltration.truncatedExp_sub_one_mem (hL : IsMultiplicativeFiltration L K) {k : ℕ} {y : A} (hy : y ∈ L (k + 1)) :
    truncatedExp p (κ := κ) y - 1 ∈ L (k + 1) := by
  have := (hL.le_of_le (by omega : k + 1 ≤ k + 2)) (hL.truncatedExp_sub_one_sub_mem (κ := κ) hy)
  have h2 := Submodule.add_mem _ this hy
  simpa using h2

lemma IsMultiplicativeFiltration.prod_sub_one_sub_sum_mem (hL : IsMultiplicativeFiltration L K) {ι : Type*} (k : ℕ) (s : Finset ι) (f u : ι → A)
    (hu : ∀ i ∈ s, u i ∈ L (k + 1)) (hf : ∀ i ∈ s, f i - 1 - u i ∈ L (k + 2)) :
    ∏ i ∈ s, f i - 1 - ∑ i ∈ s, u i ∈ L (k + 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hR := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)) (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hua := hu a (Finset.mem_insert_self _ _)
    have hra := hf a (Finset.mem_insert_self _ _)
    have hU : ∑ i ∈ s, u i ∈ L (k + 1) := Submodule.sum_mem _ fun i hi => hu i (Finset.mem_insert_of_mem hi)
    set P := ∏ i ∈ s, f i
    set U := ∑ i ∈ s, u i
    have e : f a * P - 1 - (u a + U) = (P - 1 - U) + u a * U + u a * (P - 1 - U) + (f a - 1 - u a) * P := by ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hR ?_) ?_) ?_
    · exact hL.le_of_le (by omega) (hL.mul _ _ _ _ hua hU)
    · exact hL.le_of_le (by omega) (hL.mul _ _ _ _ hua hR)
    · have hP : P ∈ L 0 := by rw [hL.top]; trivial
      simpa using hL.mul _ _ _ _ hra hP

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end NilpotentFiltration

section GradedExponentialBasis

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] (L : ℕ → Submodule κ A) (K : ℕ)

noncomputable def complLevel (k : ℕ) : Submodule κ A := (Submodule.exists_isCompl (L (k + 2))).choose

lemma isCompl_complLevel (k : ℕ) : IsCompl (L (k + 2)) (complLevel L k) := (Submodule.exists_isCompl (L (k + 2))).choose_spec

noncomputable def gradedPiece (k : ℕ) : Submodule κ A := L (k + 1) ⊓ complLevel L k

noncomputable def gradedPieceBasis (k : ℕ) : Module.Basis (Fin (Module.finrank κ (gradedPiece L k))) κ (gradedPiece L k) :=
  Module.finBasis κ _

abbrev GradedBasisIndex := Σ k : Fin K, Fin (Module.finrank κ (gradedPiece L k))

noncomputable def gradedBasisElem (i : GradedBasisIndex L K) : A := (gradedPieceBasis L i.1 i.2 : A)

noncomputable def prodExpBasis (t : GradedBasisIndex L K → κ) : A := ∏ i, truncatedExp p (κ := κ) (t i • gradedBasisElem L K i)

variable {p L K}

lemma gradedBasisElem_mem (i : GradedBasisIndex L K) : gradedBasisElem L K i ∈ L (i.1 + 1) := (gradedPieceBasis L i.1 i.2).2.1

lemma eq_zero_of_mem_gradedPiece_of_mem_succ_succ (k : ℕ) (w : A) (hw : w ∈ gradedPiece L k) (h2 : w ∈ L (k + 2)) : w = 0 := by
  have := (isCompl_complLevel L k).disjoint
  rw [Submodule.disjoint_def] at this
  exact this w h2 hw.2

lemma prodExpBasis_add (hL : IsNilpotentFiltration p L K) (t t' : GradedBasisIndex L K → κ) : prodExpBasis p L K (t + t') = prodExpBasis p L K t * prodExpBasis p L K t' := by
  unfold prodExpBasis
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [truncatedExp_smul_mul_smul p _ (hL.pz _ (hL.le_of_le (by omega) (gradedBasisElem_mem i)))]
  rfl

lemma prodExpBasis_zero : prodExpBasis p L K (0 : GradedBasisIndex L K → κ) = 1 := by
  unfold prodExpBasis; simp [truncatedExp_zero]

lemma prodExpBasis_neg_mul (hL : IsNilpotentFiltration p L K) (t : GradedBasisIndex L K → κ) : prodExpBasis p L K (-t) * prodExpBasis p L K t = 1 := by
  rw [← prodExpBasis_add hL, neg_add_cancel, prodExpBasis_zero]

lemma prodExpBasis_sub_one_sub_gradedPiece_mem (hL : IsNilpotentFiltration p L K) (k : Fin K) (t : GradedBasisIndex L K → κ)
    (ht : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < k → t i = 0) :
    prodExpBasis p L K t - 1 - ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) ∈ L (k + 2) := by
  classical
  have hsum : ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) =
      ∑ i : GradedBasisIndex L K, (if i.1 = k then t i • gradedBasisElem L K i else 0) := by
    rw [Fintype.sum_sigma, Submodule.coe_sum]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [gradedBasisElem]
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum]
  unfold prodExpBasis
  refine hL.prod_sub_one_sub_sum_mem (k : ℕ) Finset.univ _ _ ?_ ?_
  · intro i _
    split_ifs with h
    · subst h; exact Submodule.smul_mem _ _ (gradedBasisElem_mem i)
    · exact Submodule.zero_mem _
  · intro i _
    split_ifs with h
    · have hm : t i • gradedBasisElem L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (gradedBasisElem_mem i)
      have := hL.truncatedExp_sub_one_sub_mem (κ := κ) hm
      rw [h] at this
      exact hL.le_of_le (by omega) this
    · rcases lt_or_gt_of_ne h with h' | h'
      · rw [ht i h', zero_smul, truncatedExp_zero]; simp
      · have hm : t i • gradedBasisElem L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (gradedBasisElem_mem i)
        have := hL.truncatedExp_sub_one_mem (κ := κ) hm
        rw [sub_zero]
        exact hL.le_of_le (by have : (k : ℕ) < i.1 := h'; omega) this


section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma eq_zero_of_prodExpBasis_eq_one (hL : IsNilpotentFiltration p L K) (t : GradedBasisIndex L K → κ) (h : prodExpBasis p L K t = 1) : t = 0 := by
  classical
  have key : ∀ n, n ≤ K → ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < n → t i = 0 := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      obtain ⟨k, hkn⟩ : ∃ k : Fin K, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      subst hkn
      have hc := prodExpBasis_sub_one_sub_gradedPiece_mem hL k t ih'
      rw [h, sub_self, zero_sub] at hc
      have h0 := eq_zero_of_mem_gradedPiece_of_mem_succ_succ (L := L) (k : ℕ) ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) (Submodule.coe_mem _)
        (by have := Submodule.neg_mem _ hc; rwa [neg_neg] at this)
      have h1 : (∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) = 0 := Submodule.coe_eq_zero.mp h0
      have h2 := Fintype.linearIndependent_iff.mp (gradedPieceBasis L k).linearIndependent _ h1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih' i hi
      · obtain ⟨k', j⟩ := i
        have : k' = k := Fin.ext hi
        subst this
        exact h2 j
  funext i
  exact key K le_rfl i i.1.2

lemma prodExpBasis_injective (hL : IsNilpotentFiltration p L K) : Function.Injective (prodExpBasis p L K) := by
  intro t t' h
  have : prodExpBasis p L K (t - t') = 1 := by
    rw [sub_eq_add_neg, prodExpBasis_add hL, h, ← prodExpBasis_add hL, add_neg_cancel, prodExpBasis_zero]
  exact sub_eq_zero.mp (eq_zero_of_prodExpBasis_eq_one hL _ this)

lemma exists_gradedPiece_sub_mem (k : ℕ) (x : A) (hx : x ∈ L (k + 1)) (hL : IsNilpotentFiltration p L K) :
    ∃ w : gradedPiece L k, x - w ∈ L (k + 2) := by
  have htop : x ∈ L (k + 2) ⊔ complLevel L k := by rw [(isCompl_complLevel L k).sup_eq_top]; trivial
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
  have hcL : c ∈ L (k + 1) := by
    have := Submodule.sub_mem _ hx (hL.le_of_le (by omega) hy); simpa using this
  exact ⟨⟨c, hcL, hc⟩, by simpa using hy⟩

lemma exists_prodExpBasis_eq_one_add (hL : IsNilpotentFiltration p L K) : ∀ x ∈ L 1, ∃ t, prodExpBasis p L K t = 1 + x := by
  classical
  let dec : ∀ k : ℕ, A → gradedPiece L k := fun k x => if h : ∃ w : gradedPiece L k, x - w ∈ L (k + 2) then h.choose else 0
  have hdec : ∀ k x, x ∈ L (k + 1) → x - dec k x ∈ L (k + 2) := by
    intro k x hx
    have h := exists_gradedPiece_sub_mem k x hx hL
    simp only [dec, dif_pos h]; exact h.choose_spec
  have key : ∀ d k, K ≤ k + d → ∀ x ∈ L (k + 1), ∃ t, prodExpBasis p L K t = 1 + x := by
    intro d
    induction d with
    | zero =>
      intro k hk x hx
      have : x ∈ L K := hL.le_of_le (by omega) hx
      rw [hL.bot] at this
      refine ⟨0, ?_⟩
      rw [prodExpBasis_zero, (Submodule.mem_bot κ).mp this, add_zero]
    | succ d ih =>
      intro k hk x hx
      by_cases hkK : K ≤ k
      · exact ih k (by omega) x hx
      · let kk : Fin K := ⟨k, by omega⟩
        let t₀ : GradedBasisIndex L K → κ := fun i => if i.1 = kk then (gradedPieceBasis L i.1).repr (dec i.1 x) i.2 else 0
        have ht₀ : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < kk → t₀ i = 0 := fun i hi => by
          simp only [t₀]; rw [if_neg (fun h => by rw [h] at hi; exact lt_irrefl _ hi)]
        have hneg : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < kk → (-t₀) i = 0 := fun i hi => by
          simp [ht₀ i hi]
        have hw : ((∑ j, t₀ ⟨kk, j⟩ • gradedPieceBasis L kk j : gradedPiece L kk) : A) = dec k x := by
          simp only [t₀, if_pos rfl]; rw [(gradedPieceBasis L kk).sum_repr]
        have hw' : ((∑ j, (-t₀) ⟨kk, j⟩ • gradedPieceBasis L kk j : gradedPiece L kk) : A) = - dec k x := by
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Submodule.coe_neg]; rw [hw]
        have c1 := prodExpBasis_sub_one_sub_gradedPiece_mem hL kk (-t₀) hneg
        rw [hw'] at c1
        have hwL : (dec k x : A) ∈ L (k + 1) := (dec k x).2.1
        set r := prodExpBasis p L K (-t₀) - 1 - -(dec k x : A)
        have hx' : (1 + x) * prodExpBasis p L K (-t₀) - 1 ∈ L (k + 1 + 1) := by
          have e : (1 + x) * prodExpBasis p L K (-t₀) - 1 = (x - dec k x) + r + -(x * dec k x) + x * r := by
            simp only [r]; ring
          rw [e]
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hdec k x hx) c1) ?_) ?_
          · exact Submodule.neg_mem _ (hL.le_of_le (by omega) (hL.mul _ _ _ _ hx hwL))
          · exact hL.le_of_le (by omega) (hL.mul _ _ _ _ hx c1)
        obtain ⟨t', ht'⟩ := ih (k + 1) (by omega) _ hx'
        refine ⟨t' + t₀, ?_⟩
        rw [prodExpBasis_add hL, ht', add_sub_cancel, mul_assoc, prodExpBasis_neg_mul hL, mul_one]
  intro x hx
  exact key K 0 (by omega) x hx

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end GradedExponentialBasis

section ExponentialBasisPolynomial

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma exists_mvPolynomial_prodExpBasis_eq_eval : ∃ P : MvPolynomial (GradedBasisIndex L K) A, ∀ t, prodExpBasis p L K t = eval (fun i => algebraMap κ A (t i)) P := by
  refine ⟨∏ i, ∑ n ∈ Finset.range p, C ((((n.factorial : κ))⁻¹) • gradedBasisElem L K i ^ n) * X i ^ n, fun t => ?_⟩
  simp only [prodExpBasis, truncatedExp, map_prod, map_sum, map_mul, eval_C, map_pow, eval_X]
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow]; ring

lemma eval_sum_monomial_map_coeff {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (φ : B →ₗ[κ] κ)
    (P : MvPolynomial ι B) (t : ι → κ) :
    eval t (∑ u ∈ P.support, monomial u (φ (P.coeff u))) =
      φ (eval (fun i => algebraMap κ B (t i)) P) := by
  rw [map_sum, eval_eq (f := P), map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_monomial, Finsupp.prod]
  simp_rw [← map_pow (algebraMap κ B)]
  rw [← map_prod (algebraMap κ B) (fun i => t i ^ u i), mul_comm (AddMonoidAlgebra.coeff P u),
    ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end ExponentialBasisPolynomial

section CommutingUnitriangularMatrices

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

lemma diag_mul_of_hasLevel_zero {x y : Matrix (Fin M) (Fin M) κ} (hx : HasLevel 0 x) (hy : HasLevel 0 y) (a : Fin M) :
    (x * y) a a = x a a * y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hy j a (by simp; exact h), mul_zero]
    · rw [hx a j (by simp; exact h), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma hasLevel_zero_and_pow_eq_of_mem_adjoin [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ)) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hSut : ∀ x ∈ S, IsLowerUnitriangular x) (hSp : ∀ x ∈ S, x ^ p = 1) {y : Matrix (Fin M) (Fin M) κ}
    (hy : y ∈ Algebra.adjoin κ S) : HasLevel 0 y ∧ ∃ c : κ, (∀ a, y a a = c) ∧ y ^ p = c ^ p • 1 := by
  have hcomm : ∀ y ∈ Algebra.adjoin κ S, ∀ z ∈ Algebra.adjoin κ S, Commute y z := by
    intro y hy z hz
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz fun b hb => ?_
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b' hb' => hSc b hb b' hb').symm
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨hasLevel_zero_of_isLowerUnitriangular (hSut x hx), 1, (hSut x hx).1, by rw [hSp x hx]; simp⟩
  | algebraMap r =>
    refine ⟨?_, r, fun a => by simp [Algebra.algebraMap_eq_smul_one], ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact one_hasLevel_zero.smul r
    · rw [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
  | add x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨hx0.add hz0, c + d, fun a => by simp [hc a, hd a], ?_⟩
    rw [add_pow_char_of_commute p (hcomm x hx z hz), hcp, hdp, add_pow_char, add_smul]
  | mul x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨by simpa using hx0.mul hz0, c * d, fun a => by rw [diag_mul_of_hasLevel_zero hx0 hz0, hc a, hd a], ?_⟩
    rw [(hcomm x hx z hz).mul_pow, hcp, hdp, smul_mul_smul, one_mul, mul_pow]

def subalgebraLevel (A : Subalgebra κ (Matrix (Fin M) (Fin M) κ)) (k : ℕ) : Submodule κ A where
  carrier := {x | HasLevel k (x : Matrix (Fin M) (Fin M) κ)}
  add_mem' := fun hx hy => by simpa using hx.add hy
  zero_mem' := by simpa using zero_hasLevel (κ := κ) (M := M) k
  smul_mem' := fun c x hx => by simpa using hx.smul c

theorem exists_injective_polynomial_hom_of_commute_unitriangular [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ)) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hSut : ∀ x ∈ S, IsLowerUnitriangular x) (hSp : ∀ x ∈ S, x ^ p = 1) :
    ∃ (N : ℕ) (E : (Fin N → κ) → Matrix (Fin M) (Fin M) κ) (P : Fin M → Fin M → MvPolynomial (Fin N) κ),
      (∀ t t', E (t + t') = E t * E t') ∧ E 0 = 1 ∧ Function.Injective E ∧ (∀ g ∈ S, ∃ t, E t = g) ∧
      ∀ t a l, E t a l = eval t (P a l) := by
  classical
  letI : IsMulCommutative (Algebra.adjoin κ S) :=
    Algebra.isMulCommutative_adjoin κ fun x hx y hy _ => hSc x hx y hy
  letI : CommRing (Algebra.adjoin κ S) := by open scoped IsMulCommutative in infer_instance
  set L := subalgebraLevel (Algebra.adjoin κ S)
  have hL : IsNilpotentFiltration p L M := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext x; simp only [Submodule.mem_top, iff_true]
      exact (hasLevel_zero_and_pow_eq_of_mem_adjoin (p := p) S hSc hSut hSp x.2).1
    · intro k x hx; exact HasLevel.mono (Nat.le_succ k) hx
    · intro i j x y hx hy; exact HasLevel.mul hx hy
    · ext x; simp only [Submodule.mem_bot]
      constructor
      · intro hx; exact Subtype.ext (HasLevel.eq_zero_of_le le_rfl hx)
      · rintro rfl; exact zero_hasLevel M
    · intro x hx
      obtain ⟨-, c, hc, hcp⟩ := hasLevel_zero_and_pow_eq_of_mem_adjoin (p := p) S hSc hSut hSp x.2
      have a0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      have : c = 0 := by rw [← hc a0]; exact hx a0 a0 (by omega)
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, hcp, this, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]; rfl
  obtain ⟨P₀, hP₀⟩ := exists_mvPolynomial_prodExpBasis_eq_eval (p := p) (L := L) (K := M)
  let σ := Fintype.equivFin (GradedBasisIndex L M)
  let ent : Fin M → Fin M → (Algebra.adjoin κ S) →ₗ[κ] κ := fun a l =>
    { toFun := fun y => (y : Matrix (Fin M) (Fin M) κ) a l
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine ⟨Fintype.card (GradedBasisIndex L M), fun t => ((prodExpBasis p L M (t ∘ ⇑σ) : Algebra.adjoin κ S) : Matrix (Fin M) (Fin M) κ),
    fun a l => rename σ (∑ u ∈ P₀.support, monomial u (ent a l (P₀.coeff u))), ?_, ?_, ?_, ?_, ?_⟩
  · intro t t'
    beta_reduce
    rw [show (t + t') ∘ ⇑σ = t ∘ ⇑σ + t' ∘ ⇑σ from rfl, prodExpBasis_add hL]; rfl
  · beta_reduce
    rw [show (0 : Fin (Fintype.card (GradedBasisIndex L M)) → κ) ∘ ⇑σ = 0 from rfl, prodExpBasis_zero]; rfl
  · intro t t' h
    beta_reduce at h
    have h1 := prodExpBasis_injective hL (Subtype.ext h)
    funext i
    have := congrFun h1 (σ.symm i)
    simpa using this
  · intro g hg
    have hgA : g ∈ Algebra.adjoin κ S := Algebra.subset_adjoin hg
    have hx : (⟨g, hgA⟩ : Algebra.adjoin κ S) - 1 ∈ L 1 := by
      show HasLevel 1 (g - 1); exact sub_one_hasLevel_one_of_isLowerUnitriangular (hSut g hg)
    obtain ⟨t, ht⟩ := exists_prodExpBasis_eq_one_add hL _ hx
    refine ⟨t ∘ ⇑σ.symm, ?_⟩
    have : (t ∘ ⇑σ.symm) ∘ ⇑σ = t := by funext i; simp
    beta_reduce
    rw [this, ht, add_sub_cancel]
  · intro t a l
    beta_reduce
    rw [eval_rename, eval_sum_monomial_map_coeff, ← hP₀]; rfl

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end CommutingUnitriangularMatrices
