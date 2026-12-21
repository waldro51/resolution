module

public import Desingularization.LogResolution.UniformizationStates.UnitFractionField

@[expose] public section

section ApproxSpan

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (E : Subfield M) (θ : M)

theorem comp_mem_lifts_subtype (A : Subring M) {f h : M[X]} (hf : f ∈ lifts A.subtype) (hh : h ∈ lifts A.subtype) :
    f.comp h ∈ lifts A.subtype := by
  obtain ⟨f₀, hf₀⟩ := (mem_lifts _).1 hf
  obtain ⟨h₀, hh₀⟩ := (mem_lifts _).1 hh
  exact (mem_lifts _).2 ⟨f₀.comp h₀, by rw [map_comp, hf₀, hh₀]⟩

def adjoinRootSubfield {g : M[X]} (hg : g.Monic) (hgE : ∀ i, g.coeff i ∈ E) (hgθ : g.eval θ = 0) :
    Subfield M where
  carrier := {x | ∃ f ∈ lifts E.toSubring.subtype, x = f.eval θ}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨h, hh, rfl⟩; exact ⟨f + h, add_mem hf hh, by rw [eval_add]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨h, hh, rfl⟩; exact ⟨f * h, mul_mem hf hh, by rw [eval_mul]⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨-f, (mem_lifts_subtype_iff _).2 fun i => ?_, by rw [eval_neg]⟩
    rw [coeff_neg]; exact E.toSubring.neg_mem ((mem_lifts_subtype_iff _).1 hf i)
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases hx : f.eval θ = 0
    · exact ⟨0, zero_mem _, by rw [hx, inv_zero, eval_zero]⟩
    obtain ⟨n, c, hc, hrel⟩ := exists_monic_relation_eval_of_monic_root E.toSubring hg hgE hgθ ((mem_lifts_subtype_iff _).1 hf)
    obtain ⟨U, hU, hUx⟩ := exists_inv_eq_eval_of_monic_relation E hx ⟨n, c, hc, hrel⟩
    exact ⟨U.comp f, comp_mem_lifts_subtype _ ((mem_lifts_subtype_iff E.toSubring).2 hU) hf, by rw [eval_comp, hUx]⟩

def approxSpanSet (r : ℕ) : Set M :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧ ‖x - ∑ j, b j * θ ^ (j : ℕ)‖ < ε}

variable {E θ} {r : ℕ}

theorem zero_mem_approxSpanSet : (0 : M) ∈ approxSpanSet E θ r := fun ε hε =>
  ⟨0, fun _ => E.zero_mem, by simpa using hε⟩

theorem add_mem_approxSpanSet {x y : M} (hx : x ∈ approxSpanSet E θ r) (hy : y ∈ approxSpanSet E θ r) : x + y ∈ approxSpanSet E θ r := by
  intro ε hε
  obtain ⟨b, hb, h1⟩ := hx ε hε
  obtain ⟨b', hb', h2⟩ := hy ε hε
  refine ⟨b + b', fun i => E.add_mem (hb i) (hb' i), ?_⟩
  have e : x + y - ∑ j, (b + b') j * θ ^ (j : ℕ) =
      (x - ∑ j, b j * θ ^ (j : ℕ)) + (y - ∑ j, b' j * θ ^ (j : ℕ)) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact (norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem mul_mem_approxSpanSet_of_mem_subfield {a x : M} (ha : a ∈ E) (hx : x ∈ approxSpanSet E θ r) : a * x ∈ approxSpanSet E θ r := by
  intro ε hε
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact zero_mem_approxSpanSet ε hε
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  obtain ⟨b, hb, h1⟩ := hx (ε / ‖a‖) (div_pos hε hpos)
  refine ⟨fun j => a * b j, fun i => E.mul_mem ha (hb i), ?_⟩
  have e : a * x - ∑ j, a * b j * θ ^ (j : ℕ) = a * (x - ∑ j, b j * θ ^ (j : ℕ)) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [e, norm_mul]
  rwa [lt_div_iff₀ hpos, mul_comm] at h1

theorem sum_mem_approxSpanSet {ι : Type*} (t : Finset ι) (f : ι → M) (hf : ∀ i ∈ t, f i ∈ approxSpanSet E θ r) :
    ∑ i ∈ t, f i ∈ approxSpanSet E θ r :=
  Finset.sum_induction f (· ∈ approxSpanSet E θ r) (fun _ _ => add_mem_approxSpanSet) zero_mem_approxSpanSet hf

theorem mem_approxSpanSet_of_forall_dist_lt {x : M} (h : ∀ ε : ℝ, 0 < ε → ∃ y ∈ approxSpanSet E θ r, ‖x - y‖ < ε) :
    x ∈ approxSpanSet E θ r := by
  intro ε hε
  obtain ⟨y, hy, h1⟩ := h ε hε
  obtain ⟨b, hb, h2⟩ := hy ε hε
  refine ⟨b, hb, ?_⟩
  have e : x - ∑ j, b j * θ ^ (j : ℕ) = (x - y) + (y - ∑ j, b j * θ ^ (j : ℕ)) := by ring
  rw [e]; exact (norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem pow_mem_approxSpanSet_of_lt {i : ℕ} (hi : i < r) : θ ^ i ∈ approxSpanSet E θ r := by
  intro ε hε
  refine ⟨fun j => if (j : ℕ) = i then 1 else 0, fun j => by
    show (if (j : ℕ) = i then (1 : M) else 0) ∈ E
    split_ifs
    · exact E.one_mem
    · exact E.zero_mem, ?_⟩
  have : ∑ j : Fin r, (if (j : ℕ) = i then (1 : M) else 0) * θ ^ (j : ℕ) = θ ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j = i then (1 : M) else 0) * θ ^ j) r]
    simp [ite_mul, Finset.sum_ite_eq', Finset.mem_range.2 hi]
  rw [this, sub_self, norm_zero]; exact hε

variable (hθ : ‖θ‖ ≤ 1) (hr : 0 < r)
  (happ : ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧ ‖θ ^ r - ∑ j, b j * θ ^ (j : ℕ)‖ < ε)

include happ in
theorem pow_mem_approxSpanSet_of_le {i : ℕ} (hi : i ≤ r) : θ ^ i ∈ approxSpanSet E θ r := by
  rcases hi.lt_or_eq with h | rfl
  · exact pow_mem_approxSpanSet_of_lt h
  · exact happ

include hθ happ in
theorem base_mul_mem_approxSpanSet {x : M} (hx : x ∈ approxSpanSet E θ r) : θ * x ∈ approxSpanSet E θ r := by
  refine mem_approxSpanSet_of_forall_dist_lt fun ε hε => ?_
  obtain ⟨b, hb, h1⟩ := hx ε hε
  refine ⟨∑ j, b j * θ ^ ((j : ℕ) + 1), sum_mem_approxSpanSet _ _ fun j _ =>
    mul_mem_approxSpanSet_of_mem_subfield (hb j) (pow_mem_approxSpanSet_of_le happ (Nat.succ_le_of_lt j.2)), ?_⟩
  have e : θ * x - ∑ j, b j * θ ^ ((j : ℕ) + 1) = θ * (x - ∑ j, b j * θ ^ (j : ℕ)) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans_lt h1

include hθ hr happ in
theorem pow_mem_approxSpanSet (n : ℕ) : θ ^ n ∈ approxSpanSet E θ r := by
  induction n with
  | zero => exact pow_mem_approxSpanSet_of_lt hr
  | succ n ih => rw [pow_succ']; exact base_mul_mem_approxSpanSet hθ happ ih

include hθ hr happ in
theorem eval_mem_approxSpanSet {f : M[X]} (hf : ∀ i, f.coeff i ∈ E) : f.eval θ ∈ approxSpanSet E θ r := by
  rw [eval_eq_sum_range]
  exact sum_mem_approxSpanSet _ _ fun i _ => mul_mem_approxSpanSet_of_mem_subfield (hf i) (pow_mem_approxSpanSet hθ hr happ i)

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end ApproxSpan

section SimpleRootOrthonormalBasis

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

open Desingularization.LogResolution.AlgClosedValuedFields.ApproximateSpan in
theorem existsOrthonormalDenseBasisOfSimpleRoot : ExistsOrthonormalDenseBasisOfSimpleRoot.{u} := by
  intro M _ _ K' K1 e s θ g hG hs1 hg hgc hgθ hg' hK1
  set E := K' ⊔ Subfield.closure (Set.range s) with hE
  have hgI : CoeffsMemNormLE E 1 g := fun i => hgc i
  obtain ⟨hθ, r, hr, hon, happ⟩ := norm_le_one_and_exists_orthonormal_approx_basis E hg hgI hgθ hg'
  have hKE : K' ≤ E := le_sup_left
  have hsE : ∀ i, s i ∈ E := fun i => (le_sup_right : _ ≤ E) (Subfield.subset_closure ⟨i, rfl⟩)
  set T := adjoinRootSubfield E θ hg (fun i => (hgc i).1) hgθ with hT
  have hESubsetT : ∀ y ∈ E, y ∈ T := fun y hy => ⟨C y, (mem_lifts_subtype_iff _).2 fun i => by
    rw [coeff_C]; split_ifs
    · exact hy
    · exact E.zero_mem, by rw [eval_C]⟩
  have hgenT : K' ⊔ Subfield.closure (insert θ (Set.range s)) ≤ T := by
    refine sup_le (fun x hx => hESubsetT x (hKE hx)) ?_
    rw [Subfield.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨X, X_mem_lifts _, by rw [eval_X]⟩
    · exact hESubsetT _ (hsE i)
  have hK1D : ∀ x ∈ K1, x ∈ approxSpanSet E θ r := by
    intro x hx
    rw [← SetLike.mem_coe, hK1, Metric.mem_closure_iff] at hx
    refine mem_approxSpanSet_of_forall_dist_lt fun ε hε => ?_
    obtain ⟨y, hy, hd⟩ := hx ε hε
    obtain ⟨f, hf, rfl⟩ := hgenT hy
    exact ⟨_, eval_mem_approxSpanSet hθ hr happ ((mem_lifts_subtype_iff _).1 hf), by rwa [← dist_eq_norm]⟩
  have hθK1 : ∀ n : ℕ, θ ^ n ∈ K1 := by
    intro n
    rw [← SetLike.mem_coe, hK1]
    refine subset_closure (pow_mem ?_ n)
    exact (le_sup_right : _ ≤ K' ⊔ _) (Subfield.subset_closure (Set.mem_insert _ _))
  refine ⟨r, fun i => θ ^ (i : ℕ), fun i => ⟨hθK1 _, by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hθ⟩, ?_, ?_⟩
  · intro a i I
    calc ‖(((a i).coeff I : K') : M)‖ ≤ ‖MvPolynomial.aeval s (a i)‖ := norm_coeff_le_norm_aeval hG (a i) I
      _ ≤ ‖∑ i' : Fin r, MvPolynomial.aeval s (a i') * θ ^ (i' : ℕ)‖ :=
          hon (fun i' => MvPolynomial.aeval s (a i')) (fun i' => aeval_mem_of_le hKE hsE _) i
      _ = ‖∑ i' : Fin r, θ ^ (i' : ℕ) * MvPolynomial.aeval s (a i')‖ := by simp_rw [mul_comm]
  · intro x hx ε hε
    obtain ⟨b, hb, hxb⟩ := hK1D x hx ε hε
    obtain ⟨a, h, hh, hab⟩ := exists_common_denominator_norm_eq_one b (fun i => sup_closure_range_le_unitFractionField hG hs1 (hE ▸ hb i))
    refine ⟨a, h, hh, ?_⟩
    convert hxb using 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hab i]; ring

end Desingularization.LogResolution.AlgClosedValuedFields

end SimpleRootOrthonormalBasis
