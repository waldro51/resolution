module

public import Desingularization.OrthogonalPBasis.OrthogonalPowExpansion
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section

section ComponentsSubfield

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

def HasComponentsIn (p : ℕ) (L : Set E) (z : σ → E) (x : E) : Prop :=
  ∃ a : (σ → Fin p) → E, (∀ I, a I ∈ L) ∧ x = ∑ I, basisMonomial z I * a I ^ p

variable (L : Subfield E) {z : σ → E}

lemma hasComponentsIn_sum {ι : Type*} (s : Finset ι) (k : ι → σ → Fin p) (c : ι → E) (hc : ∀ i ∈ s, c i ∈ L) :
    HasComponentsIn p L z (∑ i ∈ s, basisMonomial z (k i) * c i ^ p) := by
  have e := sum_basisMonomial_mul_pow_eq_sum_filter (p := p) (N := 1) z s k c
  simp only [pow_one] at e
  exact ⟨_, fun K => L.sum_mem fun i hi => hc i (Finset.mem_filter.mp hi).1, e⟩

lemma basisMonomial_mem (hz : ∀ m, z m ∈ L) {B : ℕ} (K : σ → Fin B) : basisMonomial z K ∈ L :=
  L.prod_mem fun m _ => L.pow_mem (hz m) _

lemma hasComponentsIn_basisMonomial_mul_pow (K : σ → Fin p) {c : E} (hc : c ∈ L) : HasComponentsIn p L z (basisMonomial z K * c ^ p) := by
  simpa using hasComponentsIn_sum L (Finset.univ : Finset Unit) (fun _ => K) (fun _ => c) (fun _ _ => hc)

lemma hasComponentsIn_zero : HasComponentsIn p L z 0 := by
  simpa using hasComponentsIn_sum L (∅ : Finset Unit) (fun _ => fun _ => ⟨0, hp.out.pos⟩) (fun _ => 0)
    (fun _ h => absurd h (Finset.notMem_empty _))

lemma hasComponentsIn_one : HasComponentsIn p L z 1 := by
  have h1 : basisMonomial z (fun _ : σ => (⟨0, hp.out.pos⟩ : Fin p)) = 1 := by unfold basisMonomial; simp
  have := hasComponentsIn_basisMonomial_mul_pow L (z := z) (fun _ => ⟨0, hp.out.pos⟩) L.one_mem
  rwa [one_pow, mul_one, h1] at this

lemma hasComponentsIn_add {x y : E} (hx : HasComponentsIn p L z x) (hy : HasComponentsIn p L z y) : HasComponentsIn p L z (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have e := sum_basisMonomial_mul_add_pow (p := p) (k := 1) z a b
  simp only [pow_one] at e
  exact ⟨_, fun I => L.add_mem (ha I) (hb I), e.symm⟩

lemma hasComponentsIn_mul_pow {x c : E} (hx : HasComponentsIn p L z x) (hc : c ∈ L) : HasComponentsIn p L z (x * c ^ p) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => L.mul_mem (ha I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma hasComponentsIn_neg {x : E} (hx : HasComponentsIn p L z x) : HasComponentsIn p L z (-x) := by
  have := hasComponentsIn_mul_pow L hx (L.neg_mem L.one_mem)
  rwa [neg_one_pow_char, mul_neg_one] at this

lemma basisMonomial_mul (I J : σ → Fin p) : basisMonomial z I * basisMonomial z J =
    basisMonomial z (fun m => (⟨(I m + J m) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
      basisMonomial z (fun m => (⟨(I m + J m) / p, Nat.div_lt_of_lt_mul (by
        have := (I m).2; have := (J m).2; have := hp.out.two_le; nlinarith)⟩ : Fin p)) ^ p := by
  unfold basisMonomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only
  rw [mul_comm, Nat.mod_add_div]

lemma hasComponentsIn_mul (hz : ∀ m, z m ∈ L) {x y : E} (hx : HasComponentsIn p L z x) (hy : HasComponentsIn p L z y) :
    HasComponentsIn p L z (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e : ∀ x ∈ (Finset.univ ×ˢ Finset.univ : Finset ((σ → Fin p) × (σ → Fin p))),
      basisMonomial z x.1 * a x.1 ^ p * (basisMonomial z x.2 * b x.2 ^ p) =
      basisMonomial z (fun m => (⟨(x.1 m + x.2 m) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
        (basisMonomial z (fun m => (⟨(x.1 m + x.2 m) / p, Nat.div_lt_of_lt_mul (by
          have := (x.1 m).2; have := (x.2 m).2; have := hp.out.two_le; nlinarith)⟩ : Fin p)) *
          a x.1 * b x.2) ^ p := by
    intro x _x
    have := basisMonomial_mul (z := z) x.1 x.2
    rw [mul_pow, mul_pow]
    calc basisMonomial z x.1 * a x.1 ^ p * (basisMonomial z x.2 * b x.2 ^ p)
        = (basisMonomial z x.1 * basisMonomial z x.2) * a x.1 ^ p * b x.2 ^ p := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl e]
  exact hasComponentsIn_sum L _ _ _ fun x _ => L.mul_mem (L.mul_mem (basisMonomial_mem L hz _) (ha _)) (hb _)

lemma hasComponentsIn_pow (hz : ∀ m, z m ∈ L) {x : E} (hx : HasComponentsIn p L z x) (n : ℕ) : HasComponentsIn p L z (x ^ n) := by
  induction n with
  | zero => simpa using hasComponentsIn_one L (z := z)
  | succ n ih => rw [pow_succ]; exact hasComponentsIn_mul L hz ih hx

lemma hasComponentsIn_inv (hz : ∀ m, z m ∈ L) {x : E} (hxL : x ∈ L) (hx : HasComponentsIn p L z x) : HasComponentsIn p L z x⁻¹ := by
  by_cases h0 : x = 0
  · subst h0; simpa using hasComponentsIn_zero L (z := z)
  · have e : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
      rw [hk, Nat.succ_sub_one, inv_pow, pow_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact hasComponentsIn_mul_pow L (hasComponentsIn_pow L hz hx _) (L.inv_mem hxL)

def componentsSubfield (hz : ∀ m, z m ∈ L) : Subfield E where
  carrier := {x | x ∈ L ∧ HasComponentsIn p L z x}
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, hasComponentsIn_mul L hz ha.2 hb.2⟩
  one_mem' := ⟨L.one_mem, hasComponentsIn_one L⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, hasComponentsIn_add L ha.2 hb.2⟩
  zero_mem' := ⟨L.zero_mem, hasComponentsIn_zero L⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, hasComponentsIn_neg L ha.2⟩
  inv_mem' _ ha := ⟨L.inv_mem ha.1, hasComponentsIn_inv L hz ha.1 ha.2⟩

end

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime]

lemma isOrthonormalPBasis_of_subfield (L : Subfield E) (z : σ → L) (h : IsOrthonormalPBasis p (fun s => (z s : E)))
    (hc : ∀ x ∈ L, HasComponentsIn p (L : Set E) (fun s => (z s : E)) x) : IsOrthonormalPBasis p z := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => (h.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m⟩⟩
  · obtain ⟨a, ha, hx⟩ := hc x x.2
    refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext ?_⟩
    rw [hx]; push_cast; rfl
  · have := (h.2 (fun I => (a I : E)) J).1
    change ‖(a J : E)‖ ^ p ≤ ‖((∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p : L) : E)‖
    push_cast; exact this

variable [CharP E p] [IsUltrametricDist E]

lemma hasComponentsIn_closure {z : σ → E} (h : IsOrthonormalPBasis p z) {L : Set E} (hL : ∀ y ∈ L, HasComponentsIn p L z y) {x : E}
    (hx : x ∈ closure L) : HasComponentsIn p (closure L) z x := by
  obtain ⟨a, ha⟩ := h.1 x
  refine ⟨a, fun I => Metric.mem_closure_iff.mpr fun ε hε => ?_, ha⟩
  obtain ⟨y, hyL, hxy⟩ := Metric.mem_closure_iff.mp hx (ε ^ p) (pow_pos hε _)
  obtain ⟨c, hcL, hy⟩ := hL y hyL
  refine ⟨c I, hcL I, ?_⟩
  have e := sum_basisMonomial_mul_sub_pow (p := p) (k := 1) z a c
  simp only [pow_one, basisMonomial] at e hy
  have h2 := (h.2 (fun I => a I - c I) I).1
  rw [e, ← ha, ← hy] at h2
  rw [dist_eq_norm]; rw [dist_eq_norm] at hxy
  exact lt_of_pow_lt_pow_left₀ p hε.le (lt_of_le_of_lt h2 hxy)

end

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

end ComponentsSubfield

section SeparableOrthonormalPBasis

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

variable {p : ℕ} [hp : Fact p.Prime]

lemma hasComponentsIn_pow_char_of_mem {E : Type u} [NormedField E] [CharP E p] {σ : Type} [Fintype σ] [DecidableEq σ]
    (L : Subfield E) {z : σ → E} {c : E} (hc : c ∈ L) : HasComponentsIn p L z (c ^ p) := by
  have h1 := hasComponentsIn_mul_pow L (hasComponentsIn_one L (z := z)) hc
  rwa [one_mul] at h1

lemma hasComponentsIn_of_le {N : Type u} [NormedField N] [CharP N p] {σ : Type} [Fintype σ] [DecidableEq σ]
    (K L : Subfield N) (hKL : K ≤ L) (z : σ → K) (hK : IsOrthonormalPBasis p z) (c : K) :
    HasComponentsIn p L (fun s => (z s : N)) (c : N) := by
  obtain ⟨a, ha⟩ := hK.1 c
  refine ⟨fun I => (a I : N), fun I => hKL (a I).2, ?_⟩
  rw [ha]; push_cast; rfl

theorem isOrthonormalPBasis_of_isSeparable (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K K1 : Subfield N)
    (n : ℕ) (z : Fin n → K) (h : K ≤ K1) (hK : IsOrthonormalPBasis p z) (hN : IsOrthonormalPBasis p (fun s => (z s : N)))
    (hsep : ∀ x ∈ K1, IsSeparable K x) : IsOrthonormalPBasis p fun s => (⟨z s, h (z s).2⟩ : K1) := by
  have hz : ∀ m, (fun s => (z s : N)) m ∈ K1 := fun m => h (z m).2
  let T : Subalgebra K N :=
    { carrier := {y | HasComponentsIn p (K1 : Set N) (fun s => (z s : N)) y}
      mul_mem' := fun ha hb => hasComponentsIn_mul K1 hz ha hb
      one_mem' := hasComponentsIn_one K1
      add_mem' := fun ha hb => hasComponentsIn_add K1 ha hb
      zero_mem' := hasComponentsIn_zero K1
      algebraMap_mem' := fun c => hasComponentsIn_of_le K K1 h z hK c }
  refine isOrthonormalPBasis_of_subfield K1 _ hN fun x hx => ?_
  have hs := hsep x hx
  have : CharP K p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff N p x, ← map_natCast (algebraMap K N) x]
    exact (map_eq_zero_iff _ (algebraMap K N).injective).symm⟩
  have : ExpChar K p := ExpChar.prime hp.out
  have e1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K N hs p
  have hmem : x ∈ IntermediateField.adjoin K {x ^ p} :=
    e1 ▸ IntermediateField.mem_adjoin_simple_self K x
  have alg : IsAlgebraic K (x ^ p) := (hs.isIntegral.pow p).isAlgebraic
  have e2 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alg
  have hmem2 : x ∈ Algebra.adjoin K {x ^ p} := by rw [← e2]; exact hmem
  have hle : Algebra.adjoin K {x ^ p} ≤ T := Algebra.adjoin_le (by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hasComponentsIn_pow_char_of_mem K1 hx)
  exact hle hmem2

theorem isOrthonormalPBasis_sumElim_closure (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K'' Kc : Subfield N)
    (j e : ℕ) (u : Fin j → K'') (s : Fin e → N) (z : Fin j ⊕ Fin e → Kc) (hu : IsOrthonormalPBasis p u)
    (hus : IsOrthonormalPBasis p (Sum.elim (fun a => (u a : N)) s))
    (hKc : (Kc : Set N) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield N) : Set N))
    (hz : ∀ i, (z i : N) = Sum.elim (fun a => (u a : N)) s i) : IsOrthonormalPBasis p z := by
  set w : Fin j ⊕ Fin e → N := Sum.elim (fun a => (u a : N)) s with hw
  set L : Subfield N := K'' ⊔ Subfield.closure (Set.range s) with hLdef
  have hwL : ∀ m, w m ∈ L := by
    rintro (a | t)
    · exact le_sup_left (a := K'') (u a).2
    · exact le_sup_right (a := K'') (Subfield.subset_closure ⟨t, rfl⟩)
  have hL : L ≤ componentsSubfield (p := p) L hwL := by
    refine sup_le (fun y hy => ⟨le_sup_left (a := K'') hy, ?_⟩) ?_
    · obtain ⟨a, ha⟩ := hu.1 ⟨y, hy⟩
      have e1 : y = ∑ I, basisMonomial w (Sum.elim I (fun _ => (⟨0, hp.out.pos⟩ : Fin p))) * (a I : N) ^ p := by
        have h2 := congrArg (fun t : K'' => (t : N)) ha
        simp only at h2
        rw [h2]; push_cast
        refine Finset.sum_congr rfl fun I _ => ?_
        unfold basisMonomial
        rw [Fintype.prod_sum_type]; simp [hw]
      rw [e1]
      exact hasComponentsIn_sum L _ _ _ fun I _ => le_sup_left (a := K'') (a I).2
    · rw [Subfield.closure_le]
      rintro _ ⟨t, rfl⟩
      refine ⟨le_sup_right (a := K'') (Subfield.subset_closure ⟨t, rfl⟩), ?_⟩
      let Kt : Fin j ⊕ Fin e → Fin p := fun i =>
        if i = Sum.inr t then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
      have e1 : basisMonomial w Kt = s t := by
        unfold basisMonomial
        rw [Fintype.prod_eq_single (Sum.inr t) (fun i hi => by simp [Kt, hi])]
        simp [Kt, hw]
      have h3 := hasComponentsIn_basisMonomial_mul_pow L (z := w) Kt L.one_mem
      rwa [one_pow, mul_one, e1] at h3
  have hfun : (fun i => (z i : N)) = w := funext hz
  refine isOrthonormalPBasis_of_subfield Kc z (by rw [hfun]; exact hus) fun x hx => ?_
  rw [hfun, hKc]
  rw [← SetLike.mem_coe, hKc] at hx
  exact hasComponentsIn_closure hus (fun y hy => (hL hy).2) hx

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

end SeparableOrthonormalPBasis

section CoeffNormBound

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_coeff_le_norm_eval (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K'' : Subfield N)
    (j e : ℕ) (u : Fin j → K'') (s : Fin e → N) (hu : IsOrthonormalPBasis p u)
    (hus : IsOrthonormalPBasis p (Sum.elim (fun a => (u a : N)) s)) (G : MvPolynomial (Fin e) N)
    (hG : ∀ I, G.coeff I ∈ K'') : ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖ := by
  set w : Fin j ⊕ Fin e → N := Sum.elim (fun a => (u a : N)) s with hw
  set D := ∑ t, G.degreeOf t with hD
  have hlt : ∀ I ∈ G.support, ∀ t, I t < p ^ D := fun I hI t =>
    lt_of_le_of_lt ((MvPolynomial.le_degreeOf_of_mem_support t hI).trans
      (Finset.single_le_sum (f := fun t => G.degreeOf t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t))) (Nat.lt_pow_self hp.out.one_lt)
  have hpD : 0 < p ^ D := pow_pos hp.out.pos _
  choose a ha using fun I => (hasOrthogonalPowExpansion_pow hu D).1 ⟨G.coeff I, hG I⟩
  have hc : ∀ I, G.coeff I = ∑ J, basisMonomial (fun m => (u m : N)) J * (a I J : N) ^ (p ^ D) := by
    intro I
    have := congrArg (fun t : K'' => (t : N)) (ha I)
    simp only at this
    rw [this]; unfold basisMonomial; push_cast; rfl
  let k : (Fin e →₀ ℕ) × (Fin j → Fin (p ^ D)) → Fin j ⊕ Fin e → Fin (p ^ D) := fun x =>
    Sum.elim x.2 (fun t => ⟨min (x.1 t) (p ^ D - 1), by omega⟩)
  have hmon : ∀ I ∈ G.support, ∀ J, basisMonomial w (k (I, J)) = basisMonomial (fun m => (u m : N)) J * ∏ t, s t ^ I t := by
    intro I hI J
    unfold basisMonomial
    rw [Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have := hlt I hI t
    simp only [k, Sum.elim_inr, hw]
    rw [min_eq_left (by omega)]
  have hev : MvPolynomial.eval s G = ∑ x ∈ G.support ×ˢ (Finset.univ : Finset (Fin j → Fin (p ^ D))),
      basisMonomial w (k x) * (a x.1 x.2 : N) ^ (p ^ D) := by
    rw [MvPolynomial.eval_eq', Finset.sum_product]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hc I, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hmon I hI J]; ring
  rw [sum_basisMonomial_mul_pow_eq_sum_filter (N := D)] at hev
  intro I0
  by_cases hI0 : I0 ∈ G.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hI0, norm_zero]; exact norm_nonneg _
  have hbound : ∀ J0, ‖(a I0 J0 : N)‖ ^ (p ^ D) ≤ ‖MvPolynomial.eval s G‖ := by
    intro J0
    have h2 := (hasOrthogonalPowExpansion_pow hus D).2 (fun K => ∑ i ∈ G.support ×ˢ (Finset.univ : Finset (Fin j → Fin (p ^ D)))
      with k i = K, (a i.1 i.2 : N)) (k (I0, J0))
    rw [← hev] at h2
    refine le_of_eq_of_le ?_ h2
    congr 2
    rw [Finset.sum_eq_single (I0, J0)]
    · rintro ⟨I, J⟩ hx hne
      exfalso; apply hne
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hI := (Finset.mem_product.mp hx1).1
      simp only [k] at hx2
      have hJ : J = J0 := by
        funext m; have := congrFun hx2 (Sum.inl m); simpa using this
      have hII : I = I0 := by
        ext t
        have := congrArg Fin.val (congrFun hx2 (Sum.inr t))
        simp only [Sum.elim_inr] at this
        have h1 := hlt I hI t; have h2 := hlt I0 hI0 t
        rw [min_eq_left (by omega), min_eq_left (by omega)] at this
        exact this
      rw [hII, hJ]
    · intro h; exfalso; apply h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI0, Finset.mem_univ _⟩, rfl⟩
  rw [hc I0]
  exact norm_sum_basisMonomial_mul_pow_le (z := fun m => (u m : N)) (fun m => norm_le_one_of_isOrthonormalPBasis hp.out.pos hu m)
    (fun J => (a I0 J : N)) (norm_nonneg _) hbound

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

end CoeffNormBound
