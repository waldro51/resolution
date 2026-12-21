module

public import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower

@[expose] public section

section UnipotentTowerCharacters

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem aeval_entries_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (M : Matrix (Fin m) (Fin m) B) (P : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (M.map φ)) P = φ (aeval (entries M) P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl

theorem isLowerUnitriangular_mul {R : Type u} [CommRing R] {g h : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hh : IsLowerUnitriangular h) : IsLowerUnitriangular (g * h) := by
  constructor
  · intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hg.1, hh.1, one_mul]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h1 | h1
      · rw [hh.2 b a h1, mul_zero]
      · rw [hg.2 a b h1, zero_mul]
    · simp
  · intro a l hal
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases lt_or_ge a b with h1 | h1
    · rw [hg.2 a b h1, zero_mul]
    · rw [hh.2 b l (lt_of_le_of_lt h1 hal), mul_zero]

theorem det_eq_one_of_isLowerUnitriangular {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular g (fun i j hij => hg.2 i j hij)]
  simp [hg.1]

theorem isLowerUnitriangular_map {B R : Type u} [CommRing B] [CommRing R] (φ : B →+* R)
    {g : Matrix (Fin m) (Fin m) B} (hg : IsLowerUnitriangular g) : IsLowerUnitriangular (g.map φ) :=
  ⟨fun a => by simp [hg.1 a], fun a l h => by simp [hg.2 a l h]⟩

theorem aeval_zero_eq_algebraMap_aeval_zero {σ : Type} {R : Type u} [CommRing R] [Algebra κ R] (P : MvPolynomial σ κ) :
    aeval (0 : σ → R) P = algebraMap κ R (aeval (0 : σ → κ) P) := by
  have : (aeval (0 : σ → R) : MvPolynomial σ κ →ₐ[κ] R) =
      (Algebra.ofId κ R).comp (aeval (0 : σ → κ)) := by
    rw [comp_aeval]; congr 1; funext i; simp
  rw [this]; rfl

theorem map_aeval_zero_eq_one_of_eq_one {N : ℕ} (S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) κ))
    (h : S.map (aeval (0 : Fin N → κ)) = 1) (R : Type u) [CommRing R] [Algebra κ R] :
    S.map (aeval (0 : Fin N → R)) = 1 := by
  ext a b
  have hab := congrFun (congrFun h a) b
  simp only [Matrix.map_apply] at hab ⊢
  rw [aeval_zero_eq_algebraMap_aeval_zero, hab, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem add_pow_prime_pow {p : ℕ} (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    (a b : R) (i : ℕ) : (a + b) ^ p ^ i = a ^ p ^ i + b ^ p ^ i := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · haveI : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
    haveI : Fact p.Prime := ⟨hp⟩
    exact add_pow_char_pow a b p i

theorem evalAdditivePolynomial_add {p : ℕ} (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    evalAdditivePolynomial p d α (y + y') = evalAdditivePolynomial p d α y + evalAdditivePolynomial p d α y' := by
  simp only [evalAdditivePolynomial, Pi.add_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_prime_pow (κ := κ) hp, mul_add]

theorem evalAdditivePolynomial_sub {p : ℕ} (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    evalAdditivePolynomial p d α (y - y') = evalAdditivePolynomial p d α y - evalAdditivePolynomial p d α y' := by
  have := evalAdditivePolynomial_add hp d α (y - y') y'
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem evalAdditivePolynomial_of_fin_zero {p : ℕ} {R : Type u} [CommRing R] [Algebra κ R]
    (d : Fin 0 → ℕ) (α : Fin 0 → ℕ → κ) (y : Fin 0 → R) : evalAdditivePolynomial p d α y = 0 := by
  simp [evalAdditivePolynomial]

theorem isAnisotropicPrincipalPart_of_fin_zero {p : ℕ} (d : Fin 0 → ℕ) (α : Fin 0 → ℕ → κ) : IsAnisotropicPrincipalPart p d α :=
  fun x _ => funext fun l => l.elim0

end

section
variable {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentCoordinateTower κ m n)

theorem aeval_entries_matrix_map_aeval_coord {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) (i : Fin n) :
    aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  rw [aeval_entries_map, T.retr, aeval_X]

theorem matrix_map_aeval_zero (R : Type u) [CommRing R] [Algebra κ R] : T.S.map (aeval (0 : Fin n → R)) = 1 :=
  map_aeval_zero_eq_one_of_eq_one T.S T.zero R

theorem one_mem (R : Type u) [CommRing R] [Algebra κ R] : (1 : Matrix (Fin m) (Fin m) R) ∈ T.points R :=
  ⟨0, matrix_map_aeval_zero T R⟩

theorem matrix_map_aeval_mem_points {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) : T.S.map (aeval x) ∈ T.points R :=
  ⟨x, rfl⟩

theorem eq_matrix_map_aeval_coord_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : g = T.S.map (aeval fun i => aeval (entries g) (T.ξ i)) := by
  obtain ⟨x, rfl⟩ := hg
  simp only [aeval_entries_matrix_map_aeval_coord]

theorem mul_mem {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) : g * g' ∈ T.points R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, -⟩ := T.mul R x x'
  exact ⟨x'', h.symm⟩

theorem exists_inverse_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : ∃ h ∈ T.points R, g * h = 1 ∧ h * g = 1 := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', h, -⟩ := T.inv R x
  exact ⟨_, ⟨x', rfl⟩, h, mul_eq_one_comm.mp h⟩

theorem isLowerUnitriangular_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : IsLowerUnitriangular g := by
  obtain ⟨x, rfl⟩ := hg
  exact isLowerUnitriangular_map (aeval x).toRingHom T.ut

theorem coord_mul_eq_add_of_forall_lt_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) (i : Fin n)
    (hpre : ∀ l, l < i → aeval (entries g) (T.ξ l) = 0 ∧ aeval (entries g') (T.ξ l) = 0) :
    (∀ l, l < i → aeval (entries (g * g')) (T.ξ l) = 0) ∧
      aeval (entries (g * g')) (T.ξ i) = aeval (entries g) (T.ξ i) + aeval (entries g') (T.ξ i) := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, hx⟩ := T.mul R x x'
  rw [h]
  simp only [aeval_entries_matrix_map_aeval_coord] at hpre ⊢
  exact hx i hpre

theorem aeval_entries_one_eq_zero_of_isCharacter {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) (R : Type u) [CommRing R]
    [Algebra κ R] : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) c = 0 := by
  have h := hc R 1 (one_mem T R) 1 (one_mem T R)
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem isCharacter_of_points_eq {n' : ℕ} {T' : UnipotentCoordinateTower κ m n'} (h : ∀ (R : Type u) [CommRing R] [Algebra κ R],
    T'.points R = T.points R) {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) : T'.IsCharacter c := by
  intro R _ _ g hg g' hg'
  rw [h] at hg hg'
  exact hc R g hg g' hg'

theorem isCharacter_of_points_subset {n' : ℕ} {T' : UnipotentCoordinateTower κ m n'} (h : ∀ (R : Type u) [CommRing R] [Algebra κ R],
    T'.points R ⊆ T.points R) {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) : T'.IsCharacter c :=
  fun R _ _ g hg g' hg' => hc R g (h R hg) g' (h R hg')

end

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem exists_unipotentCoordinateTower_cast {a b : ℕ} (h : a = b) (T : UnipotentCoordinateTower κ m a) : ∃ T' : UnipotentCoordinateTower κ m b,
    (∀ (R : Type u) [CommRing R] [Algebra κ R], T'.points R = T.points R) ∧
      ∀ i, T'.ξ i = T.ξ (Fin.cast h.symm i) := by
  subst h
  exact ⟨T, fun _ _ _ => rfl, fun _ => rfl⟩

theorem exists_unipotentCoordinateTower {N : ℕ} (S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) κ))
    (ξ : Fin N → MvPolynomial (Fin m × Fin m) κ)
    (U : ∀ (R : Type u) [CommRing R] [Algebra κ R], Set (Matrix (Fin m) (Fin m) R))
    (hut : IsLowerUnitriangular S) (hzero : S.map (aeval (0 : Fin N → κ)) = 1)
    (hretr : ∀ i, aeval (entries S) (ξ i) = X i)
    (hS : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin N → R), S.map (aeval x) ∈ U R)
    (hU : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R,
      g = S.map (aeval fun i => aeval (entries g) (ξ i)))
    (hmul : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R, ∀ g' ∈ U R, g * g' ∈ U R)
    (hinv : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R, ∃ h ∈ U R, g * h = 1)
    (hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R, ∀ g' ∈ U R, ∀ i : Fin N,
      (∀ l, l < i → aeval (entries g) (ξ l) = 0 ∧ aeval (entries g') (ξ l) = 0) →
      (∀ l, l < i → aeval (entries (g * g')) (ξ l) = 0) ∧
        aeval (entries (g * g')) (ξ i) = aeval (entries g) (ξ i) + aeval (entries g') (ξ i)) :
    ∃ T : UnipotentCoordinateTower κ m N, T.S = S ∧ T.ξ = ξ ∧
      ∀ (R : Type u) [CommRing R] [Algebra κ R], T.points R = U R := by
  have coordS : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin N → R) i,
      aeval (entries (S.map (aeval x))) (ξ i) = x i := fun R _ _ x i => by
    rw [aeval_entries_map, hretr, aeval_X]
  refine ⟨⟨S, ξ, hut, hzero, hretr, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro R _ _ x x'
    have hm := hmul R _ (hS R x) _ (hS R x')
    refine ⟨fun i => aeval (entries (S.map (aeval x) * S.map (aeval x'))) (ξ i), hU R _ hm,
      fun i hi => ?_⟩
    have := hpre R _ (hS R x) _ (hS R x') i (fun l hl => by rw [coordS, coordS]; exact hi l hl)
    rw [coordS, coordS] at this
    exact this
  · intro R _ _ x
    obtain ⟨h, hh, hgh⟩ := hinv R _ (hS R x)
    refine ⟨fun i => aeval (entries h) (ξ i), by rw [← hU R h hh]; exact hgh, fun i hi => ?_⟩
    have key : ∀ k : ℕ, ∀ l : Fin N, l.val < k → l < i → aeval (entries h) (ξ l) = 0 := by
      intro k
      induction k with
      | zero => intro l hl; exact absurd hl (Nat.not_lt_zero _)
      | succ k ih =>
        intro l hl hli
        have := hpre R _ (hS R x) _ hh l (fun l' hl' => ⟨by rw [coordS]; exact hi l' (lt_trans hl' hli),
          ih l' (by have := Fin.lt_def.mp hl'; omega) (lt_trans hl' hli)⟩)
        have e1 := this.2
        rw [hgh, ← map_aeval_zero_eq_one_of_eq_one S hzero R, coordS, coordS, hi l hli] at e1
        simpa using e1.symm
    exact fun l hl => key (l.val + 1) l (Nat.lt_succ_self _) hl
  · intro R _ _
    ext g
    constructor
    · rintro ⟨x, rfl⟩; exact hS R x
    · intro hg; exact ⟨_, (hU R g hg).symm⟩

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end UnipotentTowerCharacters

section AdditivePolynomialCoeffs

open Polynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {p : ℕ}

theorem exists_eq_pow_of_add_one_pow_eq (hp : p.Prime) [CharP κ p] :
    ∀ k : ℕ, ((X + 1 : κ[X]) ^ k = X ^ k + 1) → ∃ j, k = p ^ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h2 : (1 : κ[X]) = 1 + 1 := by simpa using hk
    have : (1 : κ[X]) = 0 := by
      have := congrArg (fun q => q - 1) h2; simpa using this
    exact one_ne_zero this
  have hc := congrArg (fun q => q.coeff 1) hk
  simp only [coeff_X_add_one_pow, Nat.choose_one_right, coeff_add, coeff_X_pow, coeff_one] at hc
  by_cases h1 : k = 1
  · exact ⟨0, by simp [h1]⟩
  have hk1 : (k : κ) = 0 := by
    rw [hc]; simp [Ne.symm h1]
  rw [CharP.cast_eq_zero_iff κ p] at hk1
  obtain ⟨k', rfl⟩ := hk1
  have hp1 := hp.one_lt
  have hk'0 : k' ≠ 0 := by rintro rfl; simp at hk0
  have hlt : k' < p * k' := by
    have : 1 * k' < p * k' := Nat.mul_lt_mul_of_pos_right hp1 (Nat.pos_of_ne_zero hk'0)
    simpa using this
  haveI : Fact p.Prime := ⟨hp⟩
  have e1 : (X + 1 : κ[X]) ^ (p * k') = expand κ p ((X + 1) ^ k') := by
    rw [pow_mul, add_pow_char, one_pow, map_pow, map_add, expand_X, map_one]
  have e2 : (X ^ (p * k') + 1 : κ[X]) = expand κ p (X ^ k' + 1) := by
    rw [map_add, map_pow, expand_X, map_one, ← pow_mul]
  rw [e1, e2] at hk
  obtain ⟨j, hj⟩ := ih k' hlt ((expand_injective hp.pos) hk)
  exact ⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩

theorem coeff_aeval_C_mul_X (γ : κ[X]) (a : κ[X]) (k : ℕ) :
    (aeval (C a * X : κ[X][X]) γ).coeff k = C (γ.coeff k) * a ^ k := by
  rw [aeval_def, eval₂_eq_sum_range, finsetSum_coeff]
  have : ∀ i, (algebraMap κ κ[X][X] (γ.coeff i) * (C a * X) ^ i) =
      C (C (γ.coeff i) * a ^ i) * X ^ i := fun i => by
    rw [mul_pow, ← C_pow, ← mul_assoc, C_mul]; rfl
  simp only [this, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

end

section
variable {κ : Type u} [Field κ] {p : ℕ}

theorem exists_eq_pow_of_coeff_ne_zero_of_additive (hp : p.Prime) [CharP κ p] (γ : κ[X])
    (h : aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) κ) γ =
      aeval (MvPolynomial.X 0) γ + aeval (MvPolynomial.X 1) γ) (k : ℕ) (hk : γ.coeff k ≠ 0) :
    ∃ j, k = p ^ j := by
  let φ : MvPolynomial (Fin 2) κ →ₐ[κ] κ[X][X] := MvPolynomial.aeval ![C X * X, X]
  have h2 := congrArg φ h
  rw [map_add, ← aeval_algHom_apply, ← aeval_algHom_apply, ← aeval_algHom_apply] at h2
  have e0 : φ (MvPolynomial.X 0 + MvPolynomial.X 1) = C (X + 1) * X := by
    simp only [φ, map_add, MvPolynomial.aeval_X]
    simp [C_add, add_mul]
  have e1 : φ (MvPolynomial.X 0) = C X * X := by simp [φ]
  have e2 : φ (MvPolynomial.X 1) = C 1 * X := by simp [φ]
  rw [e0, e1, e2] at h2
  have h3 := congrArg (fun q => q.coeff k) h2
  simp only [coeff_add, coeff_aeval_C_mul_X, one_pow, mul_one] at h3
  rw [show C (γ.coeff k) * X ^ k + C (γ.coeff k) = C (γ.coeff k) * (X ^ k + 1) by ring] at h3
  exact exists_eq_pow_of_add_one_pow_eq hp k (mul_left_cancel₀ (C_ne_zero.mpr hk) h3)

theorem aeval_eq_sum_coeff_pow_of_additive (hp : p.Prime) [CharP κ p] (γ : κ[X])
    (h : aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) κ) γ =
      aeval (MvPolynomial.X 0) γ + aeval (MvPolynomial.X 1) γ)
    {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval t γ = ∑ i ∈ Finset.range (γ.natDegree + 1), algebraMap κ R (γ.coeff (p ^ i)) * t ^ p ^ i := by
  classical
  have hinj : Function.Injective fun i : ℕ => p ^ i := Nat.pow_right_injective hp.two_le
  rw [aeval_eq_sum_range]
  rw [← Finset.sum_image (f := fun k => algebraMap κ R (γ.coeff k) * t ^ k)
    (fun a _ b _ hab => hinj hab)]
  simp only [← Algebra.smul_def]
  rw [← Finset.sum_filter_of_ne (p := fun k => γ.coeff k ≠ 0)
      (fun k _ hk => by intro h0; apply hk; rw [h0, zero_smul]),
    ← Finset.sum_filter_of_ne (s := Finset.image (fun i => p ^ i) (Finset.range (γ.natDegree + 1)))
      (p := fun k => γ.coeff k ≠ 0) (fun k _ hk => by intro h0; apply hk; rw [h0, zero_smul])]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hk1, hk2⟩
    obtain ⟨j, rfl⟩ := exists_eq_pow_of_coeff_ne_zero_of_additive hp γ h k hk2
    exact ⟨⟨j, by have := Nat.lt_pow_self hp.one_lt (n := j); omega, rfl⟩, hk2⟩
  · rintro ⟨⟨j, _, rfl⟩, hk2⟩
    exact ⟨Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk2), hk2⟩

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end AdditivePolynomialCoeffs

section SectionMatrix

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem map_map_aeval {σ : Type} {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R]
    [Algebra κ R] (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) (y : σ → B) (φ : B →ₐ[κ] R) :
    (M.map (aeval y)).map φ = M.map (aeval fun i => φ (y i)) := by
  ext a b
  simp only [Matrix.map_apply]
  rw [← AlgHom.comp_apply, comp_aeval]

noncomputable def genericMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a b => X (a, b)

theorem genericMatrix_map_aeval {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix (κ := κ)).map (aeval (entries g)) = g := by
  ext a b; simp [genericMatrix, entries]

variable {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n))

def firstIndex (n : ℕ) : Fin (1 + n) := Fin.castAdd n 0

noncomputable def sectionMatrix {R : Type u} [CommRing R] [Algebra κ R] (t : R) : Matrix (Fin m) (Fin m) R :=
  T.S.map (aeval (Pi.single (firstIndex n) t))

theorem sectionMatrix_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (t : B) : (sectionMatrix T t).map φ = sectionMatrix T (φ t) := by
  rw [sectionMatrix, sectionMatrix, map_map_aeval]
  have hf : (fun i : Fin (1 + n) => φ ((Pi.single (firstIndex n) t : Fin (1 + n) → B) i)) =
      Pi.single (firstIndex n) (φ t) := by
    funext i
    by_cases h : i = firstIndex n
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [hf]

theorem sectionMatrix_mem_points {R : Type u} [CommRing R] [Algebra κ R] (t : R) : sectionMatrix T t ∈ T.points R := matrix_map_aeval_mem_points T _

theorem coord_firstIndex_sectionMatrix {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entries (sectionMatrix T t)) (T.ξ (firstIndex n)) = t := by
  rw [sectionMatrix, aeval_entries_matrix_map_aeval_coord]; simp

theorem sectionMatrix_zero (R : Type u) [CommRing R] [Algebra κ R] : sectionMatrix T (0 : R) = 1 := by
  rw [sectionMatrix, Pi.single_zero]; exact matrix_map_aeval_zero T R

theorem coord_firstIndex_mul {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) :
    aeval (entries (g * g')) (T.ξ (firstIndex n)) = aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n)) :=
  (coord_mul_eq_add_of_forall_lt_eq_zero T hg hg' (firstIndex n) (fun l hl => absurd hl (by simp [firstIndex, Fin.lt_def]))).2

theorem isCharacter_coord_firstIndex : T.IsCharacter (T.ξ (firstIndex n)) := fun _ _ _ _ hg _ hg' => coord_firstIndex_mul T hg hg'

theorem adjugate_sectionMatrix_mem_points_and_inverse {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    (sectionMatrix T t).adjugate ∈ T.points R ∧ (sectionMatrix T t).adjugate * sectionMatrix T t = 1 ∧
      sectionMatrix T t * (sectionMatrix T t).adjugate = 1 := by
  have hd : (sectionMatrix T t).det = 1 := det_eq_one_of_isLowerUnitriangular (isLowerUnitriangular_of_mem_points T (sectionMatrix_mem_points T t))
  have h1 : (sectionMatrix T t).adjugate * sectionMatrix T t = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
  have h2 : sectionMatrix T t * (sectionMatrix T t).adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  obtain ⟨h, hh, hs, -⟩ := exists_inverse_mem_points T (sectionMatrix_mem_points T t)
  have : (sectionMatrix T t).adjugate = h := by
    calc (sectionMatrix T t).adjugate = (sectionMatrix T t).adjugate * (sectionMatrix T t * h) := by rw [hs, mul_one]
      _ = h := by rw [← mul_assoc, h1, one_mul]
  exact ⟨this ▸ hh, h1, h2⟩

noncomputable def normalizedMatrix {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))).adjugate * g

theorem normalizedMatrix_mem_points_and_coord_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : normalizedMatrix T g ∈ T.points R ∧ aeval (entries (normalizedMatrix T g)) (T.ξ (firstIndex n)) = 0 := by
  set t := aeval (entries g) (T.ξ (firstIndex n))
  obtain ⟨ha, h1, -⟩ := adjugate_sectionMatrix_mem_points_and_inverse T t
  refine ⟨mul_mem T ha hg, ?_⟩
  have e1 := coord_firstIndex_mul T ha (sectionMatrix_mem_points T t)
  rw [h1, aeval_entries_one_eq_zero_of_isCharacter T (isCharacter_coord_firstIndex T), coord_firstIndex_sectionMatrix] at e1
  rw [normalizedMatrix, coord_firstIndex_mul T ha hg]
  rw [← neg_eq_of_add_eq_zero_left e1.symm]
  simp [t]

theorem eq_sectionMatrix_mul_normalizedMatrix {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    g = sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n))) * normalizedMatrix T g := by
  rw [normalizedMatrix, ← mul_assoc, (adjugate_sectionMatrix_mem_points_and_inverse T _).2.2, one_mul]

theorem normalizedMatrix_eq_self_of_coord_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (h : aeval (entries g) (T.ξ (firstIndex n)) = 0) : normalizedMatrix T g = g := by
  rw [normalizedMatrix, h, sectionMatrix_zero, Matrix.adjugate_one, one_mul]

theorem normalizedMatrix_sectionMatrix_mul {R : Type u} [CommRing R] [Algebra κ R] (t : R) {k : Matrix (Fin m) (Fin m) R}
    (hk : k ∈ T.points R) (hk0 : aeval (entries k) (T.ξ (firstIndex n)) = 0) :
    aeval (entries (sectionMatrix T t * k)) (T.ξ (firstIndex n)) = t ∧ normalizedMatrix T (sectionMatrix T t * k) = k := by
  have hx : aeval (entries (sectionMatrix T t * k)) (T.ξ (firstIndex n)) = t := by
    rw [coord_firstIndex_mul T (sectionMatrix_mem_points T t) hk, hk0, coord_firstIndex_sectionMatrix, add_zero]
  refine ⟨hx, ?_⟩
  rw [normalizedMatrix, hx, ← mul_assoc, (adjugate_sectionMatrix_mem_points_and_inverse T t).2.1, one_mul]

noncomputable def genericSectionMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  sectionMatrix T (T.ξ (firstIndex n))

noncomputable def genericNormalizedMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  (genericSectionMatrix T).adjugate * genericMatrix

theorem genericNormalizedMatrix_map_aeval {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericNormalizedMatrix T).map (aeval (entries g)) = normalizedMatrix T g := by
  have ha : ((genericSectionMatrix T).adjugate).map (aeval (entries g)) = (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))).adjugate := by
    have := RingHom.map_adjugate (aeval (entries g)).toRingHom (genericSectionMatrix T)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this, genericSectionMatrix, sectionMatrix_map]
  rw [genericNormalizedMatrix, Matrix.map_mul, ha, genericMatrix_map_aeval, normalizedMatrix]

theorem aeval_entries_aeval_genericNormalizedMatrix {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : aeval (entries g) (aeval (entries (genericNormalizedMatrix T)) P) = aeval (entries (normalizedMatrix T g)) P := by
  rw [← aeval_entries_map, genericNormalizedMatrix_map_aeval]

noncomputable def charOnSection (c : MvPolynomial (Fin m × Fin m) κ) : Polynomial κ :=
  aeval (entries (sectionMatrix T (Polynomial.X : Polynomial κ))) c

theorem aeval_entries_sectionMatrix_eq_charOnSection (c : MvPolynomial (Fin m × Fin m) κ) {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval (entries (sectionMatrix T t)) c = Polynomial.aeval t (charOnSection T c) := by
  rw [charOnSection, ← aeval_entries_map, sectionMatrix_map, Polynomial.aeval_X]

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end SectionMatrix
