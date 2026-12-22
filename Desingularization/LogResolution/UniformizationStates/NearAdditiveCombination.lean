module

public import Desingularization.LogResolution.UniformizationStates.OrthonormalPowerBasis
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Desingularization.LogResolution.UniformizationStates.PolynomialLattice

@[expose] public section

section DistToSubfield

section PthPowerSpan

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

variable {M : Type u} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]
variable {σ : Type} [Fintype σ] [DecidableEq σ] (F0 : Subfield M) (w : σ → M)

def restrictedMonomial (I : σ → Fin p) : M := ∏ m, w m ^ (I m : ℕ)

def pthPowerSpan : Set M := {x | ∃ a : (σ → Fin p) → M, (∀ I, a I ∈ F0) ∧ x = ∑ I, restrictedMonomial w I * a I ^ p}

variable {F0 w}

lemma zero_mem_pthPowerSpan : (0 : M) ∈ pthPowerSpan (p := p) F0 w :=
  ⟨fun _ => 0, fun _ => F0.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

lemma add_mem_pthPowerSpan {x y : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) (hy : y ∈ pthPowerSpan (p := p) F0 w) :
    x + y ∈ pthPowerSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, fun I => F0.add_mem (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.add_apply, add_pow_char]; ring

lemma mul_pow_mem_pthPowerSpan {x c : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) (hc : c ∈ F0) :
    x * c ^ p ∈ pthPowerSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => F0.mul_mem (ha I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma restrictedMonomial_mul_pow_mem_pthPowerSpan (I : σ → Fin p) {c : M} (hc : c ∈ F0) : restrictedMonomial w I * c ^ p ∈ pthPowerSpan (p := p) F0 w := by
  refine ⟨fun J => if J = I then c else 0, fun J => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hc, F0.zero_mem]
  · rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; simp [hJ, zero_pow hp.out.ne_zero]
    · simp

lemma prod_pow_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) (n : σ → ℕ) : ∏ m, w m ^ n m ∈ pthPowerSpan (p := p) F0 w := by
  have hp0 : 0 < p := hp.out.pos
  have : ∏ m, w m ^ n m = restrictedMonomial w (fun m => ⟨n m % p, Nat.mod_lt _ hp0⟩) * (∏ m, w m ^ (n m / p)) ^ p := by
    rw [restrictedMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
  rw [this]
  exact restrictedMonomial_mul_pow_mem_pthPowerSpan _ (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)

lemma sum_mem_pthPowerSpan {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, f i ∈ pthPowerSpan (p := p) F0 w) :
    ∑ i ∈ s, f i ∈ pthPowerSpan (p := p) F0 w :=
  Finset.sum_induction _ _ (fun _ _ => add_mem_pthPowerSpan) zero_mem_pthPowerSpan h

lemma mul_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) {x y : M} (hx : x ∈ pthPowerSpan (p := p) F0 w)
    (hy : y ∈ pthPowerSpan (p := p) F0 w) : x * y ∈ pthPowerSpan (p := p) F0 w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem_pthPowerSpan _ _ fun I _ => sum_mem_pthPowerSpan _ _ fun J _ => ?_
  have : restrictedMonomial w I * a I ^ p * (restrictedMonomial w J * b J ^ p) =
      (∏ m, w m ^ ((I m : ℕ) + J m)) * (a I * b J) ^ p := by
    simp only [restrictedMonomial, pow_add, Finset.prod_mul_distrib, mul_pow]; ring
  rw [this]
  exact mul_pow_mem_pthPowerSpan (prod_pow_mem_pthPowerSpan hw _) (F0.mul_mem (ha I) (hb J))

lemma one_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) : (1 : M) ∈ pthPowerSpan (p := p) F0 w := by
  simpa using prod_pow_mem_pthPowerSpan (p := p) hw (fun _ => 0)

lemma pow_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) (n : ℕ) :
    x ^ n ∈ pthPowerSpan (p := p) F0 w := by
  induction n with
  | zero => simpa using one_mem_pthPowerSpan (p := p) hw
  | succ n ih => rw [pow_succ]; exact mul_mem_pthPowerSpan hw ih hx

lemma mem_of_mem_pthPowerSpan (hw : ∀ m, w m ∈ F0) {x : M} (hx : x ∈ pthPowerSpan (p := p) F0 w) : x ∈ F0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact F0.sum_mem fun I _ => F0.mul_mem (F0.prod_mem fun m _ => F0.pow_mem (hw m) _)
    (F0.pow_mem (ha I) _)

lemma neg_one_pow_char : (-1 : M) ^ p = -1 := by
  have h : ((1 : M) + -1) ^ p = 1 ^ p + (-1) ^ p := by rw [add_pow_char]
  rw [add_neg_cancel, zero_pow hp.out.ne_zero, one_pow] at h
  linear_combination -h

def pthPowerSpanSubfield (hw : ∀ m, w m ∈ F0) : Subfield M where
  carrier := pthPowerSpan (p := p) F0 w
  mul_mem' := mul_mem_pthPowerSpan hw
  one_mem' := one_mem_pthPowerSpan hw
  add_mem' := add_mem_pthPowerSpan
  zero_mem' := zero_mem_pthPowerSpan
  neg_mem' := by
    intro x hx
    have := mul_pow_mem_pthPowerSpan (p := p) hx (F0.neg_mem F0.one_mem)
    rwa [neg_one_pow_char, mul_neg_one] at this
  inv_mem' := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem_pthPowerSpan
    have hxF := mem_of_mem_pthPowerSpan hw hx
    have := mul_pow_mem_pthPowerSpan (p := p) (pow_mem_pthPowerSpan hw hx (p - 1)) (F0.inv_mem hxF)
    have e : x ^ (p - 1) * x⁻¹ ^ p = x⁻¹ := by
      rw [show x⁻¹ ^ p = x⁻¹ ^ (p - 1) * x⁻¹ by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le],
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
    rwa [e] at this

lemma apply_mem_pthPowerSpanSubfield (hw : ∀ m, w m ∈ F0) (m : σ) : w m ∈ pthPowerSpanSubfield (p := p) hw := by
  have := prod_pow_mem_pthPowerSpan (p := p) hw (Pi.single m 1)
  rwa [Fintype.prod_eq_single m (fun m' hm' => by simp [hm']), Pi.single_eq_same,
    pow_one] at this

lemma pow_mem_pthPowerSpanSubfield (hw : ∀ m, w m ∈ F0) {c : M} (hc : c ∈ F0) : c ^ p ∈ pthPowerSpanSubfield (p := p) hw := by
  have := mul_pow_mem_pthPowerSpan (p := p) (one_mem_pthPowerSpan hw) hc
  rwa [one_mul] at this

end Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

end PthPowerSpan

section SimpleRootClosure

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

variable {M : Type u} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]

lemma mem_closure_union_pow_of_simple_root (L : Subfield M) (g : M[X]) (hg : ∀ i, g.coeff i ∈ L) (θ : M)
    (h0 : g.eval θ = 0) (h1 : (derivative g).eval θ ≠ 0) :
    θ ∈ Subfield.closure ((L : Set M) ∪ {θ ^ p}) := by
  obtain ⟨gL, hgL⟩ : ∃ gL : L[X], gL.map L.subtype = g := by
    have : g ∈ Polynomial.lifts L.subtype :=
      (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨_, hg n⟩, rfl⟩
    exact Polynomial.mem_lifts g |>.1 this
  have hA : aeval θ gL = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; exact hgL ▸ h0
  have hD : aeval θ (derivative gL) ≠ 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← derivative_map]; exact hgL ▸ h1
  have hne : gL ≠ 0 := by
    rintro rfl; simp at hD
  have hint : IsIntegral L θ := (IsAlgebraic.isIntegral ⟨gL, hne, hA⟩)
  obtain ⟨h, hh⟩ := minpoly.dvd L θ hA
  have hsep : IsSeparable L θ := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro hz
    apply hD
    rw [hh, derivative_mul, hz]
    simp [minpoly.aeval]
  have : CharP L p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff M p x]
    exact ⟨fun h => by simpa using congrArg Subtype.val h, fun h => Subtype.ext (by simpa using h)⟩⟩
  have e := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable (F := L) (E := M)
    hsep p 1
  have hm : θ ∈ IntermediateField.adjoin L {θ ^ p ^ 1} :=
    e ▸ IntermediateField.mem_adjoin_simple_self L θ
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield, pow_one] at hm
  convert hm using 3
  ext x; simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩

end Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

end SimpleRootClosure

section PowOrthonormalBasis

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]

lemma mem_closure_of_sum_restrictedMonomial_mul_pow {σ : Type} [Fintype σ] [DecidableEq σ] (F0 : Subfield M) (w : σ → M)
    (horth : ∀ (a : (σ → Fin p) → M) J, ‖a J‖ ^ p ≤ ‖∑ I, restrictedMonomial w I * a I ^ p‖)
    (hF0 : ∀ y ∈ F0, y ∈ pthPowerSpan (p := p) F0 w)
    (x : M) (hx : x ∈ closure (F0 : Set M)) (a : (σ → Fin p) → M)
    (ha : x = ∑ I, restrictedMonomial w I * a I ^ p) (J : σ → Fin p) : a J ∈ closure (F0 : Set M) := by
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε ^ p) (by positivity)
  obtain ⟨b, hb, rfl⟩ := hF0 y hy
  refine ⟨b J, hb J, ?_⟩
  have h := horth (a - b) J
  have e : ∑ I, restrictedMonomial w I * (a - b) I ^ p = x - ∑ I, restrictedMonomial w I * b I ^ p := by
    rw [ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Pi.sub_apply, sub_pow_char]; ring
  rw [e, ← dist_eq_norm, Pi.sub_apply, ← dist_eq_norm] at h
  exact lt_of_pow_lt_pow_left₀ p hε.le (h.trans_lt hxy)

theorem isPowOrthonormalBasis_restrictedMonomial_of_simple_root (K' K1 : Subfield M) {j e : ℕ} (u : Fin j → K') (s : Fin e → M) (θ : M)
    (g : Polynomial M) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u a : M)) s))
    (hg : ∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s)) (h0 : g.eval θ = 0)
    (h1 : (Polynomial.derivative g).eval θ ≠ 0)
    (hK1 : (K1 : Set M) = closure ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M)) :
    IsPowOrthonormalBasis (p ^ 1) (restrictedMonomial (p := p) (Sum.elim (fun a => (u a : M)) s)) K1 := by
  set w : Fin j ⊕ Fin e → M := Sum.elim (fun a => (u a : M)) s with hwdef
  set F0 : Subfield M := K' ⊔ Subfield.closure (insert θ (Set.range s)) with hF0def
  have hwF0 : ∀ m, w m ∈ F0 := by
    rintro (a | b)
    · exact (le_sup_left : K' ≤ F0) (u a).2
    · exact (le_sup_right : _ ≤ F0) (Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  have hθF0 : θ ∈ F0 := (le_sup_right : _ ≤ F0) (Subfield.subset_closure (Set.mem_insert _ _))
  have hK'S : K' ≤ pthPowerSpanSubfield (p := p) hwF0 := by
    intro x hx
    obtain ⟨a, ha⟩ := hu.1 ⟨x, hx⟩
    have hx' : x = ∑ I, (∏ m, (u m : M) ^ (I m : ℕ)) * (a I : M) ^ p := by
      have := congrArg Subtype.val ha; push_cast at this; exact this
    rw [hx']
    exact Subfield.sum_mem _ fun I _ => Subfield.mul_mem _
      (Subfield.prod_mem _ fun m _ => Subfield.pow_mem _ (apply_mem_pthPowerSpanSubfield hwF0 (Sum.inl m)) _)
      (pow_mem_pthPowerSpanSubfield hwF0 ((le_sup_left : K' ≤ F0) (a I).2))
  have hsS : ∀ b, s b ∈ pthPowerSpanSubfield (p := p) hwF0 := fun b => apply_mem_pthPowerSpanSubfield hwF0 (Sum.inr b)
  have hL : K' ⊔ Subfield.closure (Set.range s) ≤ pthPowerSpanSubfield (p := p) hwF0 :=
    sup_le hK'S (Subfield.closure_le.2 (by rintro _ ⟨b, rfl⟩; exact hsS b))
  have hθS : θ ∈ pthPowerSpanSubfield (p := p) hwF0 := by
    have := mem_closure_union_pow_of_simple_root (p := p) _ g hg θ h0 h1
    exact (Subfield.closure_le.2 (Set.union_subset hL
      (Set.singleton_subset_iff.2 (pow_mem_pthPowerSpanSubfield hwF0 hθF0)))) this
  have hF0S : F0 ≤ pthPowerSpanSubfield (p := p) hwF0 :=
    sup_le hK'S (Subfield.closure_le.2 (Set.insert_subset hθS (Set.range_subset_iff.2 hsS)))
  have hwle : ∀ m, ‖w m‖ ≤ 1 := (hw.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2
  refine ⟨fun I => ?_, fun I => ?_, fun x => ?_, fun a J => ?_, fun x hx a ha J => ?_⟩
  · rw [restrictedMonomial, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => by positivity)
      fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hwle m)
  · show _ ∈ (K1 : Set M); rw [hK1]
    exact subset_closure (Subfield.prod_mem _ fun m _ => Subfield.pow_mem _ (hwF0 m) _)
  · obtain ⟨a, ha⟩ := hw.1 x; exact ⟨a, by rw [pow_one]; exact ha⟩
  · rw [pow_one]; exact (hw.2 a J).1
  · rw [pow_one] at ha
    have hx' : x ∈ closure (F0 : Set M) := hK1 ▸ hx
    show a J ∈ (K1 : Set M); rw [hK1]
    exact mem_closure_of_sum_restrictedMonomial_mul_pow F0 w (fun a J => (hw.2 a J).1) (fun y hy => hF0S hy) x hx' a ha J

end Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

end PowOrthonormalBasis

section DistToSubfield

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]

lemma distToSubfield_nonneg (a : M) (E : Subfield M) : 0 ≤ distToSubfield a E :=
  le_ciInf fun _ => norm_nonneg _

lemma norm_sum_lt_one_of_forall_lt_one {T : Type} [Fintype T] (f : T → M) (h : ∀ t, ‖f t‖ < 1) : ‖∑ t, f t‖ < 1 := by
  rcases (Finset.univ : Finset T).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]; exact one_pos
  · obtain ⟨t, -, ht⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
    exact ht.trans_lt (h t)

lemma distToSubfield_pow_le_of_isPowOrthonormalBasis {k : ℕ} {T : Type} [Fintype T] {γ : T → M} {K1 : Subfield M}
    (hγ : IsPowOrthonormalBasis (p ^ k) γ K1) (ξ : M) (a : T → M) (ha : ξ = ∑ t, γ t * a t ^ p ^ k) (t : T) :
    distToSubfield (a t) K1 ^ p ^ k ≤ distToSubfield ξ K1 := by
  refine le_ciInf fun c => ?_
  obtain ⟨b, hb⟩ := hγ.span c
  have hbK := hγ.comp c c.2 b hb
  have e : ξ - c = ∑ t, γ t * (a - b) t ^ p ^ k := by
    rw [ha, hb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.sub_apply, sub_pow_char_pow]; ring
  have h := hγ.orth (a - b) t
  rw [← e, Pi.sub_apply] at h
  exact (pow_le_pow_left₀ (distToSubfield_nonneg _ _) (DistanceToSubfield.distToSubfield_le _ _ _ (hbK t)) _).trans h

lemma distToSubfield_lt_one_of_forall_lt_one {k : ℕ} {T : Type} [Fintype T] {γ : T → M} {K1 : Subfield M}
    (hγ : IsPowOrthonormalBasis (p ^ k) γ K1) (ξ : M) (a : T → M) (ha : ξ = ∑ t, γ t * a t ^ p ^ k)
    (h : ∀ t, distToSubfield (a t) K1 < 1) : distToSubfield ξ K1 < 1 := by
  have hne : Nonempty K1 := ⟨0⟩
  choose c hc using fun t => exists_lt_of_ciInf_lt (h t)
  have hmem : (∑ t, γ t * (c t : M) ^ p ^ k) ∈ K1 :=
    K1.sum_mem fun t _ => K1.mul_mem (hγ.mem t) (K1.pow_mem (c t).2 _)
  refine (DistanceToSubfield.distToSubfield_le _ _ _ hmem).trans_lt ?_
  have e : ξ - ∑ t, γ t * (c t : M) ^ p ^ k = ∑ t, γ t * (a t - c t) ^ p ^ k := by
    rw [ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sub_pow_char_pow]; ring
  rw [e]
  refine norm_sum_lt_one_of_forall_lt_one _ fun t => ?_
  rw [norm_mul, norm_pow]
  calc ‖γ t‖ * ‖a t - c t‖ ^ p ^ k ≤ 1 * ‖a t - c t‖ ^ p ^ k :=
        mul_le_mul_of_nonneg_right (hγ.le1 t) (by positivity)
    _ < 1 := by
        rw [one_mul]
        exact pow_lt_one₀ (norm_nonneg _) (hc t) (pow_ne_zero _ hp.out.ne_zero)

noncomputable def shiftedRelationCoeff {T : Type} (γ : T → M) (k : ℕ) (f : ℕ → M) (t : T) (i : ℕ) : M :=
  if k ≤ i then f (i - k) * γ t ^ p ^ (i - k) else 0

lemma sum_shiftedRelationCoeff_mul_pow (k d : ℕ) {T : Type} [Fintype T] (γ : T → M) (a : T → M) (f : ℕ → M) :
    ∑ t, ∑ i ∈ Finset.range (k + d + 1), shiftedRelationCoeff (p := p) γ k f t i * a t ^ p ^ i =
      ∑ i ∈ Finset.range (d + 1), f i * (∑ t, γ t * a t ^ p ^ k) ^ p ^ i := by
  rw [Finset.sum_comm, add_assoc, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range k, ∑ t, shiftedRelationCoeff (p := p) γ k f t i * a t ^ p ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun t _ => ?_
    have : ¬ k ≤ i := by simpa using hi
    simp [shiftedRelationCoeff, this]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pow_prime_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [shiftedRelationCoeff, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  rw [mul_pow, ← pow_mul, ← pow_add]; ring

lemma sum_shiftedRelationCoeff_highest_mul_pow {k d : ℕ} {T : Type} [Fintype T] (γ : T → M) (a : T → M) (f : ℕ → M) :
    ∑ t, shiftedRelationCoeff (p := p) γ k f t (k + d) * a t ^ p ^ (k + d) =
      f d * (∑ t, γ t * a t ^ p ^ k) ^ p ^ d := by
  rw [sum_pow_prime_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [shiftedRelationCoeff, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  rw [mul_pow, ← pow_mul, ← pow_add]; ring

end Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

end DistToSubfield

end DistToSubfield

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

theorem distLtOneOfSimpleRootClosure_of_equalDegree {p : ℕ} [hp : Fact p.Prime] (h : DistLtOneOfSimpleRootClosureEqualDegree.{u} p) : DistLtOneOfSimpleRootClosure.{u} p := by
  intro M _ _ _ K' K1 hsph hroots j e u s θ g hu hG hw hmon hg h0 hder hK1 himm N c d α hα htop ξ
    hdd hrel
  have hder' : (Polynomial.derivative g).eval θ ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hder; exact zero_ne_one hder
  have hbase := isPowOrthonormalBasis_restrictedMonomial_of_simple_root (p := p) K' K1 u s θ g hu hw (fun i => (hg i).1) h0 hder' hK1
  set D := Finset.univ.sup d with hD
  have hdD : ∀ l, d l ≤ D := fun l => Finset.le_sup (Finset.mem_univ l)
  have hON : ∀ l, ∃ (T : Type) (_ : Fintype T) (γ : T → M), IsPowOrthonormalBasis (p ^ (D - d l)) γ K1 :=
    fun l => IsPowOrthonormalBasis.exists_pow hbase _
  choose T hT γ hγ using hON
  let := hT
  choose a ha using fun l => (hγ l).span (ξ l)
  let eqv := Fintype.equivFin (Σ l, T l)
  let α' : Fin (Fintype.card (Σ l, T l)) → ℕ → Fin c → M := fun n i b =>
    shiftedRelationCoeff (p := p) (γ (eqv.symm n).1) (D - d (eqv.symm n).1) (fun i => α (eqv.symm n).1 i b)
      (eqv.symm n).2 i
  let ξ' : Fin (Fintype.card (Σ l, T l)) → M := fun n => a (eqv.symm n).1 (eqv.symm n).2
  have hsum : ∀ F : (Σ l, T l) → M, ∑ n, F (eqv.symm n) = ∑ l, ∑ t, F ⟨l, t⟩ := fun F => by
    rw [Equiv.sum_comp eqv.symm F, Fintype.sum_sigma]
  have hsum' : ∀ (F : (Σ l, T l) → M) (G : Fin (Fintype.card (Σ l, T l)) → M),
      (∀ n, G n = F (eqv.symm n)) → ∑ n, G n = ∑ l, ∑ t, F ⟨l, t⟩ := fun F G hG => by
    rw [Finset.sum_congr rfl (fun n _ => hG n)]; exact hsum F
  have key := h M K' K1 hsph hroots j e u s θ g hu hG hw hmon hg h0 hder hK1 himm _ c D α' ?_ ?_ ξ'
    ?_ ?_
  · intro l
    refine distToSubfield_lt_one_of_forall_lt_one (hγ l) (ξ l) (a l) (ha l) fun t => ?_
    have := key (eqv ⟨l, t⟩)
    simp only [ξ'] at this; rw [Equiv.symm_apply_apply] at this; exact this
  · intro n i b
    simp only [α', shiftedRelationCoeff]
    split_ifs
    · refine ⟨K1.mul_mem (hα _ _ _).1 (K1.pow_mem ((hγ _).mem _) _), ?_⟩
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hα _ _ _).2 (by positivity) (pow_le_one₀ (norm_nonneg _) ((hγ _).le1 _))
    · exact ⟨K1.zero_mem, by simp⟩
  · intro y n0
    set X : Fin N → M := fun l => ∑ t, γ l t * y (eqv ⟨l, t⟩) ^ p ^ (D - d l) with hX
    obtain ⟨b, hb⟩ := htop X (eqv.symm n0).1
    refine ⟨b, ?_⟩
    have hS : ∑ n, α' n D b * y n ^ p ^ D = ∑ l, α l (d l) b * X l ^ p ^ d l := by
      let F : (Σ l, T l) → M := fun x => shiftedRelationCoeff (p := p) (γ x.1) (D - d x.1)
          (fun i => α x.1 i b) x.2 D * y (eqv x) ^ p ^ D
      have e : ∀ n, α' n D b * y n ^ p ^ D = F (eqv.symm n) := by
        intro n; simp [α', F]
      refine (hsum' F _ e).trans ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      have := sum_shiftedRelationCoeff_highest_mul_pow (p := p) (k := D - d l) (d := d l) (γ l) (fun t => y (eqv ⟨l, t⟩))
        (fun i => α l i b)
      rwa [Nat.sub_add_cancel (hdD l)] at this
    rw [hS]
    refine le_trans ?_ hb
    have ho := (hγ (eqv.symm n0).1).orth (fun t => y (eqv ⟨(eqv.symm n0).1, t⟩)) (eqv.symm n0).2
    have hy : y n0 = y (eqv ⟨(eqv.symm n0).1, (eqv.symm n0).2⟩) := by simp
    rw [hy]
    calc ‖y (eqv ⟨(eqv.symm n0).1, (eqv.symm n0).2⟩)‖ ^ p ^ D
        = (‖y (eqv ⟨(eqv.symm n0).1, (eqv.symm n0).2⟩)‖ ^ p ^ (D - d (eqv.symm n0).1)) ^
            p ^ d (eqv.symm n0).1 := by
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (hdD _)]
      _ ≤ ‖X (eqv.symm n0).1‖ ^ p ^ d (eqv.symm n0).1 :=
          pow_le_pow_left₀ (by positivity) ho _
  · intro n
    have := distToSubfield_pow_le_of_isPowOrthonormalBasis (hγ _) (ξ _) (a _) (ha _) (eqv.symm n).2
    exact (pow_le_one_iff_of_nonneg (distToSubfield_nonneg _ _) (pow_ne_zero _ hp.out.ne_zero)).1
      (this.trans (hdd _))
  · intro b
    have e : ∑ n, ∑ i ∈ Finset.range (D + 1), α' n i b * ξ' n ^ p ^ i =
        ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i := by
      let F : (Σ l, T l) → M := fun x => ∑ i ∈ Finset.range (D + 1), shiftedRelationCoeff (p := p) (γ x.1)
          (D - d x.1) (fun i => α x.1 i b) x.2 i * a x.1 x.2 ^ p ^ i
      have e1 : ∀ n, ∑ i ∈ Finset.range (D + 1), α' n i b * ξ' n ^ p ^ i = F (eqv.symm n) :=
        fun n => rfl
      refine (hsum' F _ e1).trans ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      have := sum_shiftedRelationCoeff_mul_pow (p := p) (D - d l) (d l) (γ l) (a l) (fun i => α l i b)
      rw [Nat.sub_add_cancel (hdD l), ← ha l] at this
      exact this
    rw [e]; exact hrel b

end Desingularization.LogResolution.AlgClosedValuedFields
