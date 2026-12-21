import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence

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
