module

public import Desingularization.LogResolution.AdditivePolynomials.UnitBallResidue

@[expose] public section

section ResiduePBasis

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  {j : ℕ}

lemma norm_prod_pow_le_one {u : Fin j → F} (hu : ∀ m, ‖u m‖ ≤ 1) (I : Fin j → Fin p) :
    ‖∏ m, u m ^ (I m : ℕ)‖ ≤ 1 :=
  norm_prod_le_one _ _ fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu m)

lemma residue_sum_prod_mul_pow {u : Fin j → F} (hu : ∀ m, ‖u m‖ ≤ 1) (a : (Fin j → Fin p) → F) (ha : ∀ I, ‖a I‖ ≤ 1) :
    residue (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) = ∑ I, (∏ m, residue (u m) ^ (I m : ℕ)) * residue (a I) ^ p := by
  have hap : ∀ I, ‖a I ^ p‖ ≤ 1 := fun I => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha I)
  rw [residue_sum _ _ fun I _ => by
    rw [norm_mul]; exact mul_le_one₀ (norm_prod_pow_le_one hu I) (norm_nonneg _) (hap I)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residue_mul (norm_prod_pow_le_one hu I) (hap I), residue_pow (ha I),
    residue_prod _ _ fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu m)]
  congr 1
  exact Finset.prod_congr rfl fun m _ => residue_pow (hu m) _

lemma isPBasis_residue {u : Fin j → F} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : WoundFrames.IsPBasis p (fun i => residue (u i)) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  haveI : NeZero p := ⟨hp0⟩
  have hu : ∀ m, ‖u m‖ ≤ 1 := fun m => (h.2 (fun _ => 0) (fun _ => 0)).2 m
  have hle : ∀ (a : (Fin j → Fin p) → F) J, ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p‖ ≤ 1 → ‖a J‖ ≤ 1 :=
    fun a J hz => (pow_le_one_iff_of_nonneg (norm_nonneg _) hp0).1 ((h.2 a J).1.trans hz)
  intro y
  obtain ⟨z, hz, rfl⟩ := exists_residue_eq y
  obtain ⟨a, ha⟩ := h.1 z
  have hab : ∀ J, ‖a J‖ ≤ 1 := fun J => hle a J (ha ▸ hz)
  refine ⟨fun I => residue (a I), by rw [ha, residue_sum_prod_mul_pow hu a hab], ?_⟩
  intro b hb
  choose b' hb'1 hb'2 using fun I => exists_residue_eq (b I)
  funext J
  have hsub : ∀ I, ‖a I - b' I‖ ≤ 1 := fun I => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hab I) (by rw [norm_neg]; exact hb'1 I))
  set w := ∑ I, (∏ m, u m ^ (I m : ℕ)) * (a I - b' I) ^ p with hw
  have hw' : w = z - ∑ I, (∏ m, u m ^ (I m : ℕ)) * b' I ^ p := by
    rw [hw, ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sub_pow_char, mul_sub]
  have hb'z : ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * b' I ^ p‖ ≤ 1 :=
    norm_sum_le_one _ _ fun I _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (norm_prod_pow_le_one hu I) (by positivity) (pow_le_one₀ (norm_nonneg _) (hb'1 I))
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw', sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz (by rw [norm_neg]; exact hb'z))
  have hw0 : residue w = 0 := by
    rw [hw', residue_sub hz hb'z, residue_sum_prod_mul_pow hu b' hb'1, hb]
    simp only [hb'2, sub_self]
  have hlt : ‖w‖ < 1 := (residue_eq_zero_iff hw1).1 hw0
  have hJ : ‖a J - b' J‖ < 1 := by
    have h1 : ‖a J - b' J‖ ^ p < 1 := lt_of_le_of_lt (h.2 (fun I => a I - b' I) J).1 hlt
    by_contra hc
    push_neg at hc
    exact absurd h1 (not_lt.2 (one_le_pow₀ hc))
  rw [← hb'2 J]
  exact (residue_congr (hab J) (hb'1 J) hJ).symm

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end ResiduePBasis

section DerivationSystem

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

section
variable {R : Type u} [CommRing R] {j : ℕ}

def coordMonomial (t : Fin j → R) (I : Fin j → ℕ) : R := ∏ m, t m ^ I m

structure IsDerivationSystem (𝔞 : AddSubgroup R) (t : Fin j → R) (D : Fin j → R →+ R) (p : ℕ) : Prop where
  leib : ∀ i a b, D i (a * b) = a * D i b + b * D i a
  dt : ∀ i l, D i (t l) = if i = l then 1 else 0
  da : ∀ i x, x ∈ 𝔞 → D i x ∈ 𝔞
  ta : ∀ l x, x ∈ 𝔞 → t l * x ∈ 𝔞
  nn : ∀ n : ℕ, 0 < n → n < p → ∀ x, (n : R) * x ∈ 𝔞 → x ∈ 𝔞

variable {𝔞 : AddSubgroup R} {t : Fin j → R} {D : Fin j → R →+ R} {p : ℕ}

lemma IsDerivationSystem.map_one (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) : D i 1 = 0 := by
  have := h.leib i 1 1
  simp only [one_mul, mul_one] at this
  have h2 : D i 1 + D i 1 = D i 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

lemma IsDerivationSystem.map_natCast (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) (n : ℕ) : D i (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, h.map_one, add_zero]

lemma IsDerivationSystem.map_pow_succ (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) (x : R) (n : ℕ) :
    D i (x ^ (n + 1)) = ((n + 1 : ℕ) : R) * x ^ n * D i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h.leib, ih]
    push_cast; ring

lemma IsDerivationSystem.apply_prod_eq_zero (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ m ∈ s, D i (f m) = 0) : D i (∏ m ∈ s, f m) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.leib, hf a (Finset.mem_insert_self a s),
      ih fun m hm => hf m (Finset.mem_insert_of_mem hm)]
    ring

lemma IsDerivationSystem.apply_pow_coord_eq_zero_of_ne (h : IsDerivationSystem 𝔞 t D p) {i l : Fin j} (hil : i ≠ l) (k : ℕ) : D i (t l ^ k) = 0 := by
  cases k with
  | zero => simp [h.map_one]
  | succ k => rw [h.map_pow_succ, h.dt, if_neg hil, mul_zero]

lemma IsDerivationSystem.map_coordMonomial (h : IsDerivationSystem 𝔞 t D p) (i : Fin j) (I : Fin j → ℕ) :
    D i (coordMonomial t I) = (I i : R) * coordMonomial t (Function.update I i (I i - 1)) := by
  classical
  unfold coordMonomial
  rw [← Finset.mul_prod_erase Finset.univ (fun m => t m ^ I m) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun m => t m ^ (Function.update I i (I i - 1)) m)
      (Finset.mem_univ i)]
  have hQ : ∏ m ∈ Finset.univ.erase i, t m ^ (Function.update I i (I i - 1)) m =
      ∏ m ∈ Finset.univ.erase i, t m ^ I m :=
    Finset.prod_congr rfl fun m hm => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hD : D i (∏ m ∈ Finset.univ.erase i, t m ^ I m) = 0 :=
    h.apply_prod_eq_zero i _ _ fun m hm => h.apply_pow_coord_eq_zero_of_ne (Ne.symm (Finset.ne_of_mem_erase hm)) _
  rw [hQ, h.leib, hD, Function.update_self]
  rcases Nat.eq_zero_or_pos (I i) with h0 | hpos
  · rw [h0]; simp [h.map_one]
  · obtain ⟨k, hk⟩ : ∃ k, I i = k + 1 := ⟨I i - 1, by omega⟩
    rw [hk, h.map_pow_succ, h.dt, if_pos rfl, Nat.add_sub_cancel]
    ring

lemma IsDerivationSystem.pow_coord_mul_mem (h : IsDerivationSystem 𝔞 t D p) (l : Fin j) (k : ℕ) {x : R} (hx : x ∈ 𝔞) : t l ^ k * x ∈ 𝔞 := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, mul_comm (t l ^ k), mul_assoc]; exact h.ta l _ ih

lemma IsDerivationSystem.coordMonomial_mul_mem (h : IsDerivationSystem 𝔞 t D p) (I : Fin j → ℕ) {x : R} (hx : x ∈ 𝔞) : coordMonomial t I * x ∈ 𝔞 := by
  classical
  unfold coordMonomial
  have : ∀ s : Finset (Fin j), (∏ m ∈ s, t m ^ I m) * x ∈ 𝔞 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert a s ha ih => rw [Finset.prod_insert ha, mul_assoc]; exact h.pow_coord_mul_mem a _ ih
  exact this _

lemma coordMonomial_zero (t : Fin j → R) : coordMonomial t 0 = 1 := by simp [coordMonomial]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end DerivationSystem

section CoordinateMonomialMembership

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

section
variable {R : Type u} [CommRing R] {j : ℕ} {𝔞 : AddSubgroup R} {t : Fin j → R} {D : Fin j → R →+ R}
  {p : ℕ} {ι : Type*}

lemma forall_mem_of_sum_mem_of_nonconstant_mem (h : IsDerivationSystem 𝔞 t D p) (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R)
    (hinj : Set.InjOn e S) (hkey : ∀ I ∈ S, (∃ i, e I i ≠ 0) → g I ∈ 𝔞)
    (hsum : ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞) : ∀ I ∈ S, g I ∈ 𝔞 := by
  classical
  intro I hI
  by_cases hz : ∃ i, e I i ≠ 0
  · exact hkey I hI hz
  have he0 : e I = 0 := funext fun i => by by_contra hc; exact hz ⟨i, hc⟩
  rw [← Finset.add_sum_erase S _ hI] at hsum
  have hrest : ∑ J ∈ S.erase I, coordMonomial t (e J) * g J ∈ 𝔞 := AddSubgroup.sum_mem _ fun J hJ => by
    have hJS := Finset.mem_of_mem_erase hJ
    have hne : e J ≠ e I := fun heq => Finset.ne_of_mem_erase hJ (hinj hJS hI heq)
    have : ∃ i, e J i ≠ 0 := by
      by_contra hc
      exact hne (by rw [he0]; exact funext fun i => by by_contra hc'; exact hc ⟨i, hc'⟩)
    exact h.coordMonomial_mul_mem _ (hkey J hJS this)
  have := 𝔞.sub_mem hsum hrest
  rwa [add_sub_cancel_right, he0, coordMonomial_zero, one_mul] at this

lemma nonconstant_mem_of_sum_coordMonomial_mul_mem_succ (h : IsDerivationSystem 𝔞 t D p) (m : ℕ)
    (IH : ∀ (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R), Set.InjOn e S → (∀ I ∈ S, ∀ l, e I l < p) →
      (∀ I ∈ S, ∑ l, e I l ≤ m) → (∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞) →
      ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞 → ∀ I ∈ S, g I ∈ 𝔞)
    (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R) (hinj : Set.InjOn e S) (hp : ∀ I ∈ S, ∀ l, e I l < p)
    (hdeg : ∀ I ∈ S, ∑ l, e I l ≤ m + 1) (hg : ∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞)
    (hsum : ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞) : ∀ I ∈ S, (∃ i, e I i ≠ 0) → g I ∈ 𝔞 := by
  classical
  rintro I₀ hI₀ ⟨i, hi⟩
  set S' := S.filter (fun I => e I i ≠ 0) with hS'
  set e' : ι → Fin j → ℕ := fun I => Function.update (e I) i (e I i - 1) with he'
  set g' : ι → R := fun I => ((e I i : ℕ) : R) * g I with hg'
  have hD : D i (∑ I ∈ S, coordMonomial t (e I) * g I) =
      ∑ I ∈ S, coordMonomial t (e I) * D i (g I) + ∑ I ∈ S', coordMonomial t (e' I) * g' I := by
    rw [map_sum, hS', Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [h.leib, h.map_coordMonomial]
    split_ifs with hne
    · simp only [hg', he']; ring
    · have hne' : e I i = 0 := by by_contra hc; exact hne hc
      rw [hne']; simp
  have h1 : ∑ I ∈ S, coordMonomial t (e I) * D i (g I) ∈ 𝔞 :=
    AddSubgroup.sum_mem _ fun I hI => h.coordMonomial_mul_mem _ (hg i I hI)
  have h2 : ∑ I ∈ S', coordMonomial t (e' I) * g' I ∈ 𝔞 := by
    have := 𝔞.sub_mem (h.da i _ hsum) h1
    rwa [hD, add_sub_cancel_left] at this
  have hI₀' : I₀ ∈ S' := Finset.mem_filter.2 ⟨hI₀, hi⟩
  have key := IH S' e' g' ?_ ?_ ?_ ?_ h2 I₀ hI₀'
  · exact h.nn (e I₀ i) (Nat.pos_of_ne_zero hi) (hp I₀ hI₀ i) _ key
  · intro I hI J hJ heq
    have hI' := Finset.mem_filter.1 hI
    have hJ' := Finset.mem_filter.1 hJ
    apply hinj hI'.1 hJ'.1
    funext l
    have := congrFun heq l
    by_cases hl : l = i
    · subst hl
      simp only [he', Function.update_self] at this
      have := hI'.2; have := hJ'.2; omega
    · simpa only [he', Function.update_of_ne hl] using this
  · intro I hI l
    have := hp I (Finset.mem_filter.1 hI).1 l
    simp only [he']
    by_cases hl : l = i
    · subst hl; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hl]; exact this
  · intro I hI
    have hIS := Finset.mem_filter.1 hI
    have hs := hdeg I hIS.1
    simp only [he']
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    have : Finset.univ \ {i} = Finset.univ.erase i := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [this]
    have := hIS.2
    omega
  · intro l I hI
    simp only [hg']
    rw [h.leib, h.map_natCast, mul_zero, add_zero, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (hg l I (Finset.mem_filter.1 hI).1) _

theorem forall_mem_of_sum_coordMonomial_mul_mem (h : IsDerivationSystem 𝔞 t D p) (m : ℕ) : ∀ (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R),
    Set.InjOn e S → (∀ I ∈ S, ∀ l, e I l < p) → (∀ I ∈ S, ∑ l, e I l ≤ m) →
    (∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞) → ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞 → ∀ I ∈ S, g I ∈ 𝔞 := by
  induction m with
  | zero =>
    intro S e g hinj _ hdeg _ hsum
    refine forall_mem_of_sum_mem_of_nonconstant_mem h S e g hinj (fun I hI ⟨i, hi⟩ => absurd ?_ hi) hsum
    have := hdeg I hI
    have := Finset.single_le_sum (f := e I) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ m ih =>
    intro S e g hinj hp hdeg hg hsum
    exact forall_mem_of_sum_mem_of_nonconstant_mem h S e g hinj (nonconstant_mem_of_sum_coordMonomial_mul_mem_succ h m ih S e g hinj hp hdeg hg hsum) hsum

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end CoordinateMonomialMembership

section PBasisCombination

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {j : ℕ}

abbrev pthPowerSubfield (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Subfield F :=
  (frobenius F p).fieldRange

lemma mem_pthPowerSubfield {y : F} : y ∈ pthPowerSubfield F p ↔ ∃ a : F, a ^ p = y := by
  simp [RingHom.mem_fieldRange, frobenius_def]

def reducedMonomial (x : Fin j → F) (I : Fin j → Fin p) : F := ∏ m, x m ^ (I m : ℕ)

noncomputable def pBasisCombination (x : Fin j → F) : ((Fin j → Fin p) → pthPowerSubfield F p) →ₗ[pthPowerSubfield F p] F where
  toFun z := ∑ I, (z I : F) * reducedMonomial x I
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]; ring

lemma pBasisCombination_apply (x : Fin j → F) (z : (Fin j → Fin p) → pthPowerSubfield F p) :
    pBasisCombination x z = ∑ I, (z I : F) * reducedMonomial x I := rfl

lemma pBasisCombination_injective (x : Fin j → F)
    (hind : ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial x I * c I ^ p = 0 → c = 0) :
    Function.Injective (pBasisCombination (p := p) x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  choose a ha using fun I => mem_pthPowerSubfield.1 (z I).2
  have h0 : a = 0 := hind a (by
    rw [pBasisCombination_apply] at hz
    rw [← hz]; exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm])
  funext I
  apply Subtype.ext
  rw [← ha I, h0]
  simp [hp.out.ne_zero]

lemma pBasisCombination_surjective (x : Fin j → F) (hx : WoundFrames.IsPBasis p x) : Function.Surjective (pBasisCombination (p := p) x) := by
  intro y
  obtain ⟨a, ha, -⟩ := hx y
  refine ⟨fun I => ⟨a I ^ p, mem_pthPowerSubfield.2 ⟨a I, rfl⟩⟩, ?_⟩
  rw [pBasisCombination_apply, ha]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]; rfl

lemma eq_zero_of_sum_reducedMonomial_mul_pow_eq_zero (x : Fin j → F) (hx : WoundFrames.IsPBasis p x) :
    ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial x I * c I ^ p = 0 → c = 0 := by
  intro c hc
  obtain ⟨a, -, hu⟩ := hx 0
  have h1 := hu c (by rw [← hc]; rfl)
  have h2 := hu 0 (by simp [hp.out.ne_zero])
  rw [h1, h2]

theorem isPBasis_of_reducedMonomial_independent (x s : Fin j → F) (hx : WoundFrames.IsPBasis p x)
    (hs : ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial s I * c I ^ p = 0 → c = 0) : WoundFrames.IsPBasis p s := by
  let ex := LinearEquiv.ofBijective (pBasisCombination (p := p) x) ⟨pBasisCombination_injective x (eq_zero_of_sum_reducedMonomial_mul_pow_eq_zero x hx), pBasisCombination_surjective x hx⟩
  let f := ex.symm.toLinearMap ∘ₗ pBasisCombination (p := p) s
  have hf : Function.Injective f := ex.symm.injective.comp (pBasisCombination_injective s hs)
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hf
  intro y
  obtain ⟨z, hz⟩ := hfs (ex.symm y)
  have hz' : pBasisCombination (p := p) s z = y := by
    have := congrArg ex hz
    simpa [f] using this
  choose a ha using fun I => mem_pthPowerSubfield.1 (z I).2
  refine ⟨a, ?_, ?_⟩
  · rw [← hz', pBasisCombination_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]; rfl
  · intro b hb
    have hab : ∑ I, reducedMonomial s I * (b I - a I) ^ p = 0 := by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ I, reducedMonomial s I * b I ^ p = y := by rw [hb]; rfl
      have e2 : ∑ I, reducedMonomial s I * a I ^ p = y := by
        rw [← hz', pBasisCombination_apply]
        exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]
      rw [e1, e2, sub_self]
    have := hs _ hab
    funext I
    exact sub_eq_zero.1 (congrFun this I)

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end PBasisCombination
