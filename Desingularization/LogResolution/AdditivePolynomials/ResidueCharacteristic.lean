module

public import Desingularization.LogResolution.AdditivePolynomials.UnitBallResidue
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

section PBasisCombination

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

end PBasisCombination

section IntegralCoefficients

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I).trans h

lemma hasIntegralCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma hasIntegralCoeffs_mul_of_hasIntegralCoeffs {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) :=
  hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)).trans
      (mul_le_one₀ (supNorm_le_one_of_hasIntegralCoeffs hf) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (supNorm_le_one_of_hasIntegralCoeffs hg)))

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c) (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]; exact hc)

def integralSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasIntegralCoeffs f}
  one_mem' := hasIntegralCoeffs_C (by simp)
  zero_mem' := fun I => by simp
  add_mem' := hasIntegralCoeffs_add
  neg_mem' := hasIntegralCoeffs_neg
  mul_mem' := hasIntegralCoeffs_mul_of_hasIntegralCoeffs

def normLtOneAddSubgroup (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : AddSubgroup (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasBoundedCoeffs f ∧ Desingularization.NonarchimedeanAnalysis.supNorm f < 1}
  zero_mem' := ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_lt_one⟩
  add_mem' := fun ha hb => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ha.1 hb.1, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le ha.1 hb.1).trans_lt (max_lt ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg ha.1, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]; exact ha.2⟩

lemma hasIntegralCoeffs_inv {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (h1 : ‖constantCoeff f‖ = 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f⁻¹ := by
  classical
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv, h1, inv_one]
    · rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
      refine norm_sum_le_one _ _ fun x hx => ?_
      split_ifs with hlt
      · rw [norm_mul]
        exact mul_le_one₀ (hf _) (norm_nonneg _) (ih _ hlt)
      · simp

lemma norm_natCast_eq_one {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    ‖(n : P)‖ = 1 := by
  have hz : ((n : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    intro hd
    exact absurd (Nat.le_of_dvd h0 hd) (not_le.2 hlt)
  set m := ((n : ZMod p)⁻¹).val
  have hzm : ((n * m : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz]
  have e : ((n * m : ℕ) : P) = 1 := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) P), hzm, map_one]
  have h2 : ‖(n : P)‖ * ‖(m : P)‖ = 1 := by rw [← norm_mul, ← Nat.cast_mul, e, norm_one]
  have hn1 := IsUltrametricDist.norm_natCast_le_one P n
  have hm1 := IsUltrametricDist.norm_natCast_le_one P m
  nlinarith [norm_nonneg (n : P), norm_nonneg (m : P)]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end IntegralCoefficients

section JacobianDualDerivation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def jacobian (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Matrix.of fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l)

noncomputable def jacobianInv (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (jacobian t).det⁻¹ • (jacobian t).adjugate

lemma jacobian_mul_jacobianInv {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : constantCoeff (jacobian t).det ≠ 0) : jacobian t * jacobianInv t = 1 := by
  rw [jacobianInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, MvPowerSeries.inv_mul_cancel _ h, one_smul]

lemma hasIntegralCoeffs_det_jacobian_and_adjugate {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (jacobian t).det ∧ ∀ k l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((jacobian t).adjugate k l) := by
  let B : Matrix (Fin j) (Fin j) (integralSubring j P) := Matrix.of fun l k => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (ht l) k⟩
  have hB : (integralSubring j P).subtype.mapMatrix B = jacobian t := by ext l k; rfl
  refine ⟨?_, fun k l => ?_⟩
  · rw [← hB, ← RingHom.map_det]; exact (B.det).2
  · rw [← hB, ← RingHom.map_adjugate]; exact (B.adjugate k l).2

lemma hasIntegralCoeffs_jacobianInv {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l)) (h1 : ‖constantCoeff (jacobian t).det‖ = 1)
    (k l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (jacobianInv t k l) := by
  rw [jacobianInv, Matrix.smul_apply, smul_eq_mul]
  exact hasIntegralCoeffs_mul_of_hasIntegralCoeffs (hasIntegralCoeffs_inv (hasIntegralCoeffs_det_jacobian_and_adjugate ht).1 h1) ((hasIntegralCoeffs_det_jacobian_and_adjugate ht).2 k l)

noncomputable def dualDerivation (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun f := ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
  map_add' f g := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, mul_add, Finset.sum_add_distrib]

lemma supNorm_formalPartialDeriv_le {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) (k : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm x :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_formalPartialDeriv_le k x K).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx _)

theorem isDerivationSystem_dualDerivation {p : ℕ} [Fact p.Prime] [CharP P p] {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l))
    (h1 : ‖constantCoeff (jacobian t).det‖ = 1) : IsDerivationSystem (normLtOneAddSubgroup j P) t (dualDerivation t) p where
  leib i a b := by
    simp only [dualDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  dt i l := by
    have h0 : constantCoeff (jacobian t).det ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have := congrFun (congrFun (jacobian_mul_jacobianInv h0) l) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [jacobian, Matrix.of_apply] at this
    show ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l) = _
    rw [show (∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l)) = ∑ k, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l) * jacobianInv t k i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil, Ne.symm hil]
  da i x hx := by
    show ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x ∈ normLtOneAddSubgroup j P
    refine AddSubgroup.sum_mem (normLtOneAddSubgroup j P) fun k _ => ?_
    have hN := hasIntegralCoeffs_jacobianInv ht h1 k i
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hN) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hx.1 k), ?_⟩
    calc Desingularization.NonarchimedeanAnalysis.supNorm (jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (jacobianInv t k i) * Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) :=
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hN) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hx.1 k)
      _ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm x := mul_le_mul (supNorm_le_one_of_hasIntegralCoeffs hN) (supNorm_formalPartialDeriv_le hx.1 k) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul]; exact hx.2
  ta l x hx := by
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs (ht l)) hx.1, ?_⟩
    calc Desingularization.NonarchimedeanAnalysis.supNorm (t l * x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (t l) * Desingularization.NonarchimedeanAnalysis.supNorm x := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs (ht l)) hx.1
      _ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm x := mul_le_mul_of_nonneg_right (supNorm_le_one_of_hasIntegralCoeffs (ht l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx.2
  nn n h0 hlt x hx := by
    have hn1 : ‖(n : P)‖ = 1 := norm_natCast_eq_one h0 hlt
    have hn0 : (n : P) ≠ 0 := by intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
    have hc : (n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (n : P) := (map_natCast C n).symm
    have hbx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
      have e : x = C (n : P)⁻¹ * ((n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * x) := by
        rw [hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]
      rw [e]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) hx.1
    refine ⟨hbx, ?_⟩
    have := hx.2
    rwa [hc, ← smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hbx, hn1, one_mul] at this

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end JacobianDualDerivation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma polydiscSeries_natCast_char_eq_zero : ((p : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← map_natCast (C (σ := Fin j) (R := P)), CharP.cast_eq_zero, map_zero]

lemma field_natCast_char_eq_zero : ((p : ℕ) : G.E) = 0 := by
  have h0 : ((p : ℕ) : G.O) = 0 := Subtype.ext (by simp [polydiscSeries_natCast_char_eq_zero])
  rw [← map_natCast G.ψ, h0, map_zero]

instance instCharPCompletedField : CharP G.E p := (CharP.charP_iff_prime_eq_zero hp.out).2 (field_natCast_char_eq_zero G)

lemma normResidueField_natCast_char_eq_zero : ((p : ℕ) : Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) = 0 := by
  have h : ((p : ℕ) : (NormedField.valuation (K := G.E)).valuationSubring) = 0 :=
    Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue _), h, map_zero]

instance instCharPResidueField : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (normResidueField_natCast_char_eq_zero G)

lemma norm_embedding_le_one_of_hasIntegralCoeffs {f : G.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]
  exact supNorm_le_one_of_hasIntegralCoeffs hf

lemma norm_embedding_algebraMap (c : P) : ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

lemma exists_residue_eq_mul_inv (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (y : Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) :
    ∃ a b : G.O, ‖G.ψ a‖ ≤ 1 ∧ ‖G.ψ b‖ = 1 ∧ y = residue (G.ψ a) * (residue (G.ψ b))⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := exists_residue_eq y
  obtain ⟨a, b, hab⟩ := G.dense z 1 one_pos
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    rw [hb, div_zero, sub_zero] at hab
    rw [(residue_eq_zero_iff hz).2 hab, map_zero, residue_zero, zero_mul]
  obtain ⟨c, hc⟩ := hbig ‖G.ψ b‖ (norm_nonneg _)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact hb (norm_eq_zero.1 hc.symm)
  set a' := algebraMap P G.O c⁻¹ * a
  set b' := algebraMap P G.O c⁻¹ * b
  have hq : G.ψ a' / G.ψ b' = G.ψ a / G.ψ b := by
    have hci : G.ψ (algebraMap P G.O c⁻¹) ≠ 0 := by
      intro h
      have h2 := norm_embedding_algebraMap G c⁻¹
      rw [h, norm_zero, norm_inv] at h2
      exact inv_ne_zero (norm_ne_zero_iff.2 hc0) h2.symm
    simp only [a', b', map_mul]
    exact mul_div_mul_left _ _ hci
  have hb' : ‖G.ψ b'‖ = 1 := by
    simp only [b', map_mul, norm_mul, norm_embedding_algebraMap, norm_inv, hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)
  have hq1 : ‖G.ψ a' / G.ψ b'‖ ≤ 1 := by
    have e : G.ψ a' / G.ψ b' = z - (z - G.ψ a / G.ψ b) := by rw [hq]; ring
    rw [e, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hz (by rw [norm_neg]; exact hab.le))
  have ha' : ‖G.ψ a'‖ ≤ 1 := by rwa [norm_div, hb', div_one] at hq1
  refine ⟨a', b', ha', hb', ?_⟩
  rw [residue_congr hz hq1 (by rw [hq]; exact hab), div_eq_mul_inv,
    residue_mul ha' (by rw [norm_inv, hb', inv_one]), residue_inv hb']

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
