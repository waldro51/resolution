module

public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

section PBasisExpansion

open IntermediateField
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PBasisExpansion

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]
  {l : ℕ} (tb : Fin l → L)

noncomputable def basisMonomial (I : Fin l → Fin p) : L := ∏ i, tb i ^ (I i : ℕ)

def HasPBasisExpansion (B : IntermediateField k L) (x : L) : Prop :=
  ∃ β : (Fin l → Fin p) → L, (∀ I, β I ∈ B) ∧ x = ∑ I, basisMonomial tb I * β I ^ p

variable {tb} (B : IntermediateField k L)

theorem hasPBasisExpansion_zero : HasPBasisExpansion (p := p) tb B 0 :=
  ⟨fun _ => 0, fun _ => zero_mem B, by simp [zero_pow hp.out.ne_zero]⟩

theorem hasPBasisExpansion_add {x y : L} (hx : HasPBasisExpansion (p := p) tb B x) (hy : HasPBasisExpansion (p := p) tb B y) :
    HasPBasisExpansion (p := p) tb B (x + y) := by
  obtain ⟨β, hβ, rfl⟩ := hx
  obtain ⟨γ, hγ, rfl⟩ := hy
  refine ⟨β + γ, fun I => add_mem (hβ I) (hγ I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char, mul_add]

theorem hasPBasisExpansion_mul_pow {x c : L} (hx : HasPBasisExpansion (p := p) tb B x) (hc : c ∈ B) :
    HasPBasisExpansion (p := p) tb B (x * c ^ p) := by
  obtain ⟨β, hβ, rfl⟩ := hx
  refine ⟨fun I => β I * c, fun I => mul_mem (hβ I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow, mul_assoc]

def zeroExponent : Fin l → Fin p := fun _ => ⟨0, hp.out.pos⟩

theorem basisMonomial_zeroExponent : basisMonomial (p := p) tb zeroExponent = 1 := by simp [basisMonomial, zeroExponent]

theorem hasPBasisExpansion_one : HasPBasisExpansion (p := p) tb B 1 := by
  refine ⟨fun I => if I = zeroExponent then 1 else 0, fun I => by dsimp only; split_ifs <;> simp, ?_⟩
  have : ∀ I : Fin l → Fin p, basisMonomial tb I * (if I = zeroExponent then (1 : L) else 0) ^ p =
      if I = zeroExponent then basisMonomial tb I else 0 := fun I => by
    split_ifs <;> simp [zero_pow hp.out.ne_zero]
  simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, basisMonomial_zeroExponent]

def unitExponent (i : Fin l) : Fin l → Fin p := fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

theorem basisMonomial_unitExponent (i : Fin l) : basisMonomial (p := p) tb (unitExponent i) = tb i := by
  rw [basisMonomial, Finset.prod_eq_single i]
  · simp [unitExponent]
  · intro j _ hj; simp [unitExponent, hj]
  · simp

theorem hasPBasisExpansion_generator (htb : ∀ i, tb i ∈ B) (i : Fin l) : HasPBasisExpansion (p := p) tb B (tb i) := by
  refine ⟨fun I => if I = unitExponent i then 1 else 0, fun I => by dsimp only; split_ifs <;> simp, ?_⟩
  have : ∀ I : Fin l → Fin p, basisMonomial tb I * (if I = unitExponent i then (1 : L) else 0) ^ p =
      if I = unitExponent i then basisMonomial tb I else 0 := fun I => by
    split_ifs <;> simp [zero_pow hp.out.ne_zero]
  simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, basisMonomial_unitExponent]

def digitSum (I J : Fin l → Fin p) : Fin l → Fin p := fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩

theorem basisMonomial_mul (I J : Fin l → Fin p) :
    basisMonomial tb I * basisMonomial tb J = basisMonomial tb (digitSum I J) * (∏ i, tb i ^ (((I i : ℕ) + J i) / p)) ^ p := by
  simp only [basisMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only [digitSum]
  exact (Nat.mod_add_div' _ p).symm

theorem hasPBasisExpansion_mul (htb : ∀ i, tb i ∈ B) {x y : L} (hx : HasPBasisExpansion (p := p) tb B x)
    (hy : HasPBasisExpansion (p := p) tb B y) : HasPBasisExpansion (p := p) tb B (x * y) := by
  classical
  obtain ⟨β, hβ, rfl⟩ := hx
  obtain ⟨γ, hγ, rfl⟩ := hy
  let w : (Fin l → Fin p) × (Fin l → Fin p) → L := fun IJ =>
    β IJ.1 * γ IJ.2 * ∏ i, tb i ^ (((IJ.1 i : ℕ) + IJ.2 i) / p)
  have hw : ∀ IJ, w IJ ∈ B := fun IJ =>
    mul_mem (mul_mem (hβ _) (hγ _)) (prod_mem fun i _ => pow_mem (htb i) _)
  refine ⟨fun K => ∑ IJ ∈ Finset.univ.filter (fun IJ => digitSum IJ.1 IJ.2 = K), w IJ,
    fun K => sum_mem fun IJ _ => hw IJ, ?_⟩
  have h1 : (∑ I, basisMonomial tb I * β I ^ p) * (∑ J, basisMonomial tb J * γ J ^ p) =
      ∑ IJ : (Fin l → Fin p) × (Fin l → Fin p), basisMonomial tb (digitSum IJ.1 IJ.2) * w IJ ^ p := by
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    have := basisMonomial_mul (tb := tb) I J
    simp only [w, mul_pow]
    calc basisMonomial tb I * β I ^ p * (basisMonomial tb J * γ J ^ p) = (basisMonomial tb I * basisMonomial tb J) * (β I ^ p * γ J ^ p) := by ring
      _ = _ := by rw [this]; ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ (fun IJ => digitSum IJ.1 IJ.2)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun IJ hMemFilter => ?_
  rw [(Finset.mem_filter.1 hMemFilter).2]

theorem hasPBasisExpansion_pow (htb : ∀ i, tb i ∈ B) {x : L} (hx : HasPBasisExpansion (p := p) tb B x) (n : ℕ) :
    HasPBasisExpansion (p := p) tb B (x ^ n) := by
  induction n with
  | zero => simpa using hasPBasisExpansion_one B
  | succ n ih => rw [pow_succ]; exact hasPBasisExpansion_mul B htb ih hx

theorem hasPBasisExpansion_inv (htb : ∀ i, tb i ∈ B) {x : L} (hxB : x ∈ B) (hx : HasPBasisExpansion (p := p) tb B x) :
    HasPBasisExpansion (p := p) tb B x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using hasPBasisExpansion_zero (p := p) (tb := tb) B
  have e : x⁻¹ = x ^ (p - 1) * (x⁻¹) ^ p := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
    rw [hq, Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  rw [e]
  exact hasPBasisExpansion_mul_pow B (hasPBasisExpansion_pow B htb hx _) (inv_mem hxB)

theorem hasPBasisExpansion_of_mem_adjoin [PerfectField k] {x : L} (hx : x ∈ adjoin k (Set.range tb)) :
    HasPBasisExpansion (p := p) tb (adjoin k (Set.range tb)) x := by
  set B := adjoin k (Set.range tb)
  have htb : ∀ i, tb i ∈ B := fun i => subset_adjoin k _ ⟨i, rfl⟩
  haveI : CharP k p := (algebraMap k L).charP (algebraMap k L).injective p
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hasPBasisExpansion_generator B htb i
  | algebraMap c =>
    obtain ⟨c', rfl⟩ := surjective_frobenius k p c
    have := hasPBasisExpansion_mul_pow B (hasPBasisExpansion_one (p := p) (tb := tb) B) (IntermediateField.algebraMap_mem B c')
    simpa [frobenius_def] using this
  | add x y _ _ hx hy => exact hasPBasisExpansion_add B hx hy
  | inv x hxm hx => exact hasPBasisExpansion_inv B htb hxm hx
  | mul x y _ _ hx hy => exact hasPBasisExpansion_mul B htb hx hy
end

section
variable {L : Type u} [Field L] {p : ℕ} [hp : Fact p.Prime] {l m : ℕ} {tb : Fin l → L} {y : Fin m → L}

theorem coeff_eq_zero_of_sum_basisMonomial_mul_pow_eq_zero (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) (c : (Fin l → Fin p) → L)
    (hc : ∑ I, basisMonomial tb I * c I ^ p = 0) (I : Fin l → Fin p) : c I = 0 := by
  classical
  let J0 : Fin m → Fin p := fun _ => ⟨0, hp.out.pos⟩
  let e := (Equiv.sumArrowEquivProdArrow (Fin l) (Fin m) (Fin p)).symm
  let a : (Fin l ⊕ Fin m → Fin p) → L := fun I' =>
    if (fun j => I' (Sum.inr j)) = J0 then c (fun i => I' (Sum.inl i)) else 0
  have hmon : ∀ (I : Fin l → Fin p) (J : Fin m → Fin p),
      (∏ s, Sum.elim tb y s ^ (e (I, J) s : ℕ)) = basisMonomial tb I * ∏ j, y j ^ (J j : ℕ) := by
    intro I J
    rw [Fintype.prod_sum_type]
    simp [e, basisMonomial, Equiv.sumArrowEquivProdArrow]
  have hrep : (0 : L) = ∑ I', (∏ s, Sum.elim tb y s ^ (I' s : ℕ)) * a I' ^ p := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [← hc]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single J0]
    · rw [hmon]
      have ha : a (e (I, J0)) = c I := by
        simp [a, e, Equiv.sumArrowEquivProdArrow]
      rw [ha]
      simp [J0]
    · intro J _ hJ
      have ha : a (e (I, J)) = 0 := by
        simp [a, e, Equiv.sumArrowEquivProdArrow, hJ]
      rw [ha, zero_pow hp.out.ne_zero, mul_zero]
    · simp
  have hrep0 : (0 : L) = ∑ I' : (Fin l ⊕ Fin m → Fin p), (∏ s, Sum.elim tb y s ^ (I' s : ℕ)) *
      (0 : (Fin l ⊕ Fin m → Fin p) → L) I' ^ p := by
    simp [zero_pow hp.out.ne_zero]
  obtain ⟨a0, -, hu⟩ := h 0
  have h1 := hu a hrep
  have h2 := hu _ hrep0
  have h3 : a (e (I, J0)) = 0 := by rw [h1, ← h2]; rfl
  simpa [a, e, Equiv.sumArrowEquivProdArrow] using h3
end

end Desingularization.LogResolution.ArtinSchreierFlows.PBasisExpansion

end PBasisExpansion

open Polynomial IntermediateField
open scoped Pointwise

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {k N : Type u} [Field k] [Field N] [Algebra k N] (p : ℕ)

def pthPowers : Set N := Set.range fun x : N => x ^ p

lemma pthPowers_mul_subset : pthPowers (N := N) p * pthPowers p ⊆ pthPowers p := by
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, mul_pow a b p⟩

variable (B : IntermediateField k N)

lemma mul_mem_span_pthPowers {x y : N} (hx : x ∈ Submodule.span B (pthPowers (N := N) p))
    (hy : y ∈ Submodule.span B (pthPowers (N := N) p)) : x * y ∈ Submodule.span B (pthPowers (N := N) p) := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  exact Submodule.span_mono (pthPowers_mul_subset p) this

lemma one_mem_span_pthPowers : (1 : N) ∈ Submodule.span B (pthPowers (N := N) p) :=
  Submodule.subset_span ⟨1, one_pow p⟩

lemma pow_mem_span_pthPowers {x : N} (hx : x ∈ Submodule.span B (pthPowers (N := N) p)) (n : ℕ) :
    x ^ n ∈ Submodule.span B (pthPowers (N := N) p) := by
  induction n with
  | zero => simpa using one_mem_span_pthPowers p B
  | succ n ih => rw [pow_succ]; exact mul_mem_span_pthPowers p B ih hx

noncomputable def baseMulPthPowersSubalgebra : Subalgebra k N :=
  Submodule.toSubalgebra ((Submodule.span B (pthPowers (N := N) p)).restrictScalars k)
    (one_mem_span_pthPowers p B) (fun _ _ hx hy => mul_mem_span_pthPowers p B hx hy)

variable [Fact p.Prime] [CharP N p]

noncomputable def baseMulPthPowers : IntermediateField k N :=
  (baseMulPthPowersSubalgebra p B).toIntermediateField fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simp only [inv_zero]; exact zero_mem _
    have hp := (Fact.out : p.Prime)
    have key : ∀ q : ℕ, x⁻¹ = x ^ q * (x⁻¹) ^ (q + 1) := fun q => by
      rw [inv_pow, pow_succ]; field_simp
    have e : x⁻¹ = x ^ (p - 1) * (x⁻¹) ^ p := by
      have := key (p - 1); rwa [Nat.sub_add_cancel hp.one_lt.le] at this
    rw [e]
    exact mul_mem_span_pthPowers p B (pow_mem_span_pthPowers p B hx _) (Submodule.subset_span ⟨x⁻¹, rfl⟩)

lemma mem_baseMulPthPowers_iff {x : N} : x ∈ baseMulPthPowers p B ↔ x ∈ Submodule.span B (pthPowers (N := N) p) := Iff.rfl

lemma le_baseMulPthPowers : B ≤ baseMulPthPowers p B := fun b hb => by
  rw [mem_baseMulPthPowers_iff]
  have : (⟨b, hb⟩ : B) • (1 : N) ∈ Submodule.span B (pthPowers (N := N) p) :=
    Submodule.smul_mem _ _ (one_mem_span_pthPowers p B)
  rwa [Algebra.smul_def, mul_one] at this

lemma pow_mem_baseMulPthPowers (x : N) : x ^ p ∈ baseMulPthPowers p B := Submodule.subset_span ⟨x, rfl⟩

lemma exists_sum_of_mem_baseMulPthPowers {f : N} (hf : f ∈ baseMulPthPowers p B) :
    ∃ (r : ℕ) (b : Fin r → B) (x : Fin r → N), f = ∑ i, (b i : N) * x i ^ p := by
  rw [mem_baseMulPthPowers_iff, Submodule.mem_span_set'] at hf
  obtain ⟨r, b, g, hg⟩ := hf
  have hx : ∀ i, ∃ x : N, x ^ p = (g i : N) := fun i => (g i).2
  choose x hx using hx
  refine ⟨r, b, x, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, Algebra.smul_def]; rfl

end

section
variable {k N : Type u} [Field k] [Field N] [Algebra k N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma minpoly_eq_X_pow_sub_of_forall_pow_mem (G : IntermediateField k N) (hG : ∀ x : N, x ^ p ∈ G) {w : N} (hw : w ∉ G) :
    IsIntegral G w ∧ minpoly G w = X ^ p - C ⟨w ^ p, hG w⟩ ∧ Module.finrank G G⟮w⟯ = p := by
  have hirr : Irreducible (X ^ p - C (⟨w ^ p, hG w⟩ : G)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hw
    have hb' : (b : N) ^ p = w ^ p := by simpa using congrArg Subtype.val hb
    have h1 : ((b : N) - w) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
    have := (pow_eq_zero_iff hp.out.ne_zero).1 h1
    rw [sub_eq_zero] at this; rw [← this]; exact b.2
  have hroot : aeval w (X ^ p - C (⟨w ^ p, hG w⟩ : G)) = 0 := by simp
  have hmon : (X ^ p - C (⟨w ^ p, hG w⟩ : G)).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hint : IsIntegral G w := ⟨_, hmon, by rwa [aeval_def] at hroot⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  refine ⟨hint, hmin.symm, ?_⟩
  rw [adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]

theorem exists_derivation_eq_zero_apply_eq_one (G₀ : IntermediateField k N) (hG₀ : ∀ x : N, x ^ p ∈ G₀) {f : N} (hf : f ∉ G₀) :
    ∃ D : Derivation k N N, (∀ g ∈ G₀, D g = 0) ∧ D f = 1 := by
  obtain ⟨G, hG0G, hGmax⟩ := zorn_le_nonempty₀ {G : IntermediateField k N | f ∉ G} (by
    intro c hc hchain y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    intro hmem
    rw [sSup_eq_iSup', ← SetLike.mem_coe, coe_iSup_of_directed (hchain.directedOn.directed_val),
      Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact hc i.2 hi) G₀ hf
  have hfG : f ∉ G := hGmax.prop
  have hGp : ∀ x : N, x ^ p ∈ G := fun x => hG0G (hG₀ x)
  have h1 : ∀ w : N, w ∉ G → f ∈ G⟮w⟯ := by
    intro w hw
    by_contra h
    have hle : G ≤ (G⟮w⟯).restrictScalars k := fun g hg => (G⟮w⟯).algebraMap_mem ⟨g, hg⟩
    have := hGmax.2 (show f ∉ (G⟮w⟯).restrictScalars k from h) hle
    exact hw (this (mem_adjoin_simple_self G w))
  have hall : ∀ w : N, w ∈ G⟮f⟯ := by
    intro w
    by_cases hw : w ∈ G
    · exact (G⟮f⟯).algebraMap_mem ⟨w, hw⟩
    obtain ⟨hwi, -, hwr⟩ := minpoly_eq_X_pow_sub_of_forall_pow_mem G hGp hw
    obtain ⟨-, -, hfr⟩ := minpoly_eq_X_pow_sub_of_forall_pow_mem G hGp hfG
    have hle : G⟮f⟯ ≤ G⟮w⟯ := adjoin_simple_le_iff.2 (h1 w hw)
    have : FiniteDimensional G G⟮w⟯ := adjoin.finiteDimensional hwi
    have heq := eq_of_le_of_finrank_eq hle (by rw [hfr, hwr])
    rw [heq]; exact mem_adjoin_simple_self G w
  obtain ⟨hfi, hmin, -⟩ := minpoly_eq_X_pow_sub_of_forall_pow_mem G hGp hfG
  have hsurj : Function.Surjective (aeval (R := G) f) := by
    intro w
    have := hall w
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hfi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  have hd : ∀ q : G[X], aeval f q = 0 → aeval f (derivative' q) = 0 := by
    intro q hq
    obtain ⟨h, rfl⟩ := minpoly.dvd G f hq
    have hm : aeval f (minpoly G f) = 0 := minpoly.aeval G f
    have hp0 : (p : N) = 0 := CharP.cast_eq_zero N p
    simp only [derivative'_apply, derivative_mul, map_add, map_mul, hm, zero_mul, add_zero]
    rw [hmin]
    simp [derivative_X_pow]
  let D₀ : Derivation G N N := Derivation.liftOfSurjective hsurj hd
  refine ⟨D₀.restrictScalars k, fun g hg => ?_, ?_⟩
  · rw [Derivation.coe_restrictScalars]
    have : g = algebraMap G N ⟨g, hG0G hg⟩ := rfl
    rw [this, D₀.map_algebraMap]
  · rw [Derivation.coe_restrictScalars]
    have : f = aeval (R := G) f X := by simp
    rw [this, Derivation.liftOfSurjective_apply]
    simp

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

structure IsFrobeniusSemilinear {B : Type u} [Field B] (p : ℕ) (μ : B → B) : Prop where
  add : ∀ a b, μ (a + b) = μ a + μ b
  smul : ∀ β b, μ (β ^ p * b) = β * μ b

lemma IsFrobeniusSemilinear.map_zero {B : Type u} [Field B] {μ : B → B} (h : IsFrobeniusSemilinear p μ) : μ 0 = 0 := by
  have := h.add 0 0; simp at this; exact this

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

theorem sum_map_mul_eq_zero_of_isRelativePBasis [PerfectField k] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
    (hy : Desingularization.LogResolution.FiberSystems.IsRelativePBasis B y)
    {μ : B → B} (hμ : IsFrobeniusSemilinear p μ) {r : ℕ} (b : Fin r → B) (x : Fin r → L)
    (h : ∑ i, (b i : L) * x i ^ p = 0) : ∑ i, (μ (b i) : L) * x i = 0 := by
  classical
  obtain ⟨l, tb, hBt, hpb⟩ := hy
  have hexp : ∀ i, PBasisExpansion.HasPBasisExpansion (p := p) tb B (b i : L) := fun i => by
    have := PBasisExpansion.hasPBasisExpansion_of_mem_adjoin (p := p) (tb := tb) (x := (b i : L)) (by rw [← hBt]; exact (b i).2)
    rwa [← hBt] at this
  choose β hβ hbβ using hexp
  have h1 : ∑ I, PBasisExpansion.basisMonomial tb I * (∑ i, β i I * x i) ^ p = 0 := by
    rw [← h]
    simp_rw [sum_pow_char, mul_pow, Finset.mul_sum, hbβ, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => by ring
  haveI : ExpChar L p := ExpChar.prime hp.out
  have hpb' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y) := by
    have := (Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_iff_isPBasis_ringExpChar _).1 hpb
    rwa [ringExpChar.eq L p] at this
  have h2 : ∀ I, ∑ i, β i I * x i = 0 := PBasisExpansion.coeff_eq_zero_of_sum_basisMonomial_mul_pow_eq_zero hpb' _ h1
  have hmonB : ∀ I : Fin l → Fin p, PBasisExpansion.basisMonomial tb I ∈ B := fun I => by
    rw [hBt, PBasisExpansion.basisMonomial]
    exact prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin k (Set.range tb) ⟨i, rfl⟩) _
  have muSum : ∀ (s : Finset (Fin l → Fin p)) (c d : (Fin l → Fin p) → B),
      μ (∑ I ∈ s, c I ^ p * d I) = ∑ I ∈ s, c I * μ (d I) := by
    intro s c d
    induction s using Finset.induction_on with
    | empty => simp [hμ.map_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hμ.add, hμ.smul, ih]
  have hμb : ∀ i, (μ (b i) : L) = ∑ I, β i I * (μ (⟨PBasisExpansion.basisMonomial tb I, hmonB I⟩ : B) : L) := by
    intro i
    have hb : b i = ∑ I, (⟨β i I, hβ i I⟩ : B) ^ p * (⟨PBasisExpansion.basisMonomial tb I, hmonB I⟩ : B) := by
      apply Subtype.ext
      rw [hbβ i]
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow]
      exact Finset.sum_congr rfl fun I _ => mul_comm _ _
    rw [hb, muSum]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul]
  calc ∑ i, (μ (b i) : L) * x i
      = ∑ I, (μ (⟨PBasisExpansion.basisMonomial tb I, hmonB I⟩ : B) : L) * ∑ i, β i I * x i := by
        simp_rw [hμb, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by simp [h2]
end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_isFrobeniusSemilinear_map_one (B : Type u) [Field B] [CharP B p] : ∃ μ : B → B, IsFrobeniusSemilinear p μ ∧ μ 1 = 1 := by
  let F₀ : Subfield B := (frobenius B p).fieldRange
  have : ∃ φ : Module.Dual F₀ B, φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F₀ (1 : B)).1 h)
  obtain ⟨φ, hφ⟩ := this
  let ψ : B → F₀ := fun b => (φ 1)⁻¹ * φ b
  have hψ : ∀ b, ∃ β : B, β ^ p = (ψ b : B) := fun b => by
    obtain ⟨β, hβ⟩ := (RingHom.mem_fieldRange).1 (ψ b).2
    exact ⟨β, hβ⟩
  choose μ hμ using hψ
  have inj : ∀ a b : B, a ^ p = b ^ p → a = b := fun a b h => frobenius_inj B p h
  refine ⟨μ, ⟨fun a b => inj _ _ ?_, fun β b => inj _ _ ?_⟩, inj _ _ ?_⟩
  · rw [add_pow_char, hμ, hμ, hμ]; simp [ψ, map_add, mul_add]
  · rw [mul_pow, hμ, hμ]
    have e : β ^ p * b = (⟨β ^ p, β, rfl⟩ : F₀) • b := rfl
    simp only [ψ, e, map_smul, smul_eq_mul, Subfield.coe_mul]
    ring
  · rw [hμ, one_pow]; simp [ψ, inv_mul_cancel₀ hφ]
end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

theorem mem_of_pow_eq_sum_mul_pow [PerfectField k] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L} (hy : Desingularization.LogResolution.FiberSystems.IsRelativePBasis B y)
    (S : IntermediateField k L) (hBS : B ≤ S) {z : L} {r : ℕ} (b : Fin r → B) (x : Fin r → L)
    (hx : ∀ i, x i ∈ S) (hz : z ^ p = ∑ i, (b i : L) * x i ^ p) : z ∈ S := by
  haveI : CharP B p := (algebraMap B L).charP (algebraMap B L).injective p
  obtain ⟨μ, hμ, hμ1⟩ := exists_isFrobeniusSemilinear_map_one (p := p) B
  have h := sum_map_mul_eq_zero_of_isRelativePBasis hy hμ (Fin.cons 1 fun i => -b i) (Fin.cons z x) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_succ, Fin.cons_zero, OneMemClass.coe_one, one_mul, NegMemClass.coe_neg,
      neg_mul, Finset.sum_neg_distrib, hz, sub_self, ← sub_eq_add_neg])
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, hμ1, OneMemClass.coe_one, one_mul] at h
  have : z = -∑ i, (μ (-b i) : L) * x i := eq_neg_of_add_eq_zero_left h
  rw [this]
  exact neg_mem (sum_mem fun i _ => mul_mem (hBS (μ (-b i)).2) (hx i))
end
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData
