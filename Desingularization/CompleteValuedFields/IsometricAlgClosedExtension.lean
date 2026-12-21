module

public import Desingularization.CompleteValuedFields.AmalgamationDefs
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

@[expose] public section

section AlgClosedClosure

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

theorem root_mem_closure_of_monic {M : Type*} [NormedField M] (C : Subfield M) [hC : IsAlgClosed C]
    (f : M[X]) (hf : f.Monic) (hcoef : ∀ i, f.coeff i ∈ closure (C : Set M)) (a : M)
    (ha : f.eval a = 0) : a ∈ closure (C : Set M) := by
  classical
  rw [Metric.mem_closure_iff]
  intro ε hε
  set n := f.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h
    have : f = 1 := eq_one_of_monic_natDegree_zero hf h
    rw [this, eval_one] at ha; exact one_ne_zero ha
  set Mx : ℝ := max 1 ‖a‖ with hMx
  have hM1 : 1 ≤ Mx := le_max_left _ _
  have hMn : 0 < (n : ℝ) * Mx ^ n :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)) (pow_pos (lt_of_lt_of_le one_pos hM1) n)
  set δ : ℝ := ε ^ n / ((n : ℝ) * Mx ^ n) with hδ
  have hδp : 0 < δ := div_pos (pow_pos hε n) hMn
  have hch : ∀ i, ∃ c ∈ C, dist (f.coeff i) c < δ := fun i =>
    Metric.mem_closure_iff.1 (hcoef i) δ hδp
  choose c hcC hc using hch
  set Q : C[X] := X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (⟨c i, hcC i⟩ : C) * X ^ i with hQ
  have hdeg : (∑ i ∈ Finset.range n, Polynomial.C (⟨c i, hcC i⟩ : C) * X ^ i).degree
      < (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_)
    exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hQm : Q.Monic := monic_X_pow_add hdeg
  have hQn : Q.natDegree = n := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQprod : (Q.roots.map fun τ => X - Polynomial.C τ).prod = Q := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rwa [hQm.leadingCoeff, map_one, one_mul] at this
  have hval : ‖aeval a Q‖₊ = (Q.roots.map fun τ : C => ‖a - (τ : M)‖₊).prod := by
    conv_lhs => rw [← hQprod]
    rw [map_multiset_prod, ← nnnormHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro τ _
    simp only [Function.comp, nnnormHom_apply, map_sub, aeval_X, aeval_C]; rfl
  have hfsum : f.eval a = ∑ i ∈ Finset.range n, f.coeff i * a ^ i + a ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← hn, hf.coeff_natDegree, one_mul]
  have hQa : aeval a Q = ∑ i ∈ Finset.range n, (c i - f.coeff i) * a ^ i := by
    have e : aeval a Q = a ^ n + ∑ i ∈ Finset.range n, c i * a ^ i := by simp [hQ]; rfl
    rw [e, Finset.sum_congr rfl (fun i _ => sub_mul (c i) _ (a ^ i)), Finset.sum_sub_distrib]
    rw [ha] at hfsum
    linear_combination -hfsum
  have hlt : ‖aeval a Q‖ < ε ^ n := by
    rw [hQa]
    refine (norm_sum_le _ _).trans_lt ?_
    have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn0
    refine (Finset.sum_lt_sum_of_nonempty hne (g := fun _ => δ * Mx ^ n) fun i hi => ?_).trans_le ?_
    · rw [norm_mul, norm_pow]
      have hai : ‖a‖ ^ i ≤ Mx ^ n :=
        (pow_le_pow_left₀ (norm_nonneg a) (le_max_right _ _) i).trans
          (pow_le_pow_right₀ hM1 (Finset.mem_range.1 hi).le)
      have hci : ‖c i - f.coeff i‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hc i
      calc ‖c i - f.coeff i‖ * ‖a‖ ^ i ≤ ‖c i - f.coeff i‖ * Mx ^ n := by gcongr
        _ < δ * Mx ^ n := mul_lt_mul_of_pos_right hci (pow_pos (lt_of_lt_of_le one_pos hM1) n)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
      field_simp
      rfl
  by_contra hno
  push Not at hno
  have hge : ∀ x ∈ Q.roots.map (fun τ : C => ‖a - (τ : M)‖₊), ε.toNNReal ≤ x := by
    intro x hx
    obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hx
    have := hno τ τ.2; rw [dist_eq_norm] at this
    rw [Real.toNNReal_le_iff_le_coe]; exact this
  have hp := Multiset.pow_card_le_prod hge
  rw [Multiset.card_map, hcard, hQn, ← hval] at hp
  have hp' : ε ^ n ≤ ‖aeval a Q‖ := by
    have := NNReal.coe_le_coe.2 hp
    rwa [NNReal.coe_pow, Real.coe_toNNReal _ hε.le, coe_nnnorm] at this
  exact absurd hlt (not_lt.2 hp')

theorem isAlgClosedClosure : IsAlgClosedClosure.{u} := by
  intro M _ _ _ C C' hC hC'
  refine IsAlgClosed.of_exists_root C' fun p hmon hirr => ?_
  set f := p.map C'.subtype with hfdef
  have hfm : f.Monic := hmon.map _
  have hdeg : f.degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
  have hcoef : ∀ i, f.coeff i ∈ closure (C : Set M) := fun i => by
    rw [← hC', coeff_map]; exact (p.coeff i).2
  have hmem : a ∈ closure (C : Set M) :=
    root_mem_closure_of_monic C f hfm hcoef a ha
  rw [← hC'] at hmem
  refine ⟨⟨a, hmem⟩, Subtype.val_injective ?_⟩
  have : f.eval a = C'.subtype (p.eval ⟨a, hmem⟩) := by
    rw [hfdef, eval_map, ← eval₂_at_apply]; rfl
  have h0 := ha.eq_zero
  rw [this] at h0
  simpa using h0

end Desingularization.NonarchimedeanAnalysis.Amalgamation

end AlgClosedClosure

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

theorem isUltrametricDist_completion (N : Type*) [NormedField N] [IsUltrametricDist N] :
    IsUltrametricDist (UniformSpace.Completion N) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

@[reducible] noncomputable def nontriviallyNormedFieldOfNormNeOne (N : Type*) [NormedField N] (h : ∃ x : N, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    NontriviallyNormedField N :=
  NontriviallyNormedField.ofNormNeOne h

theorem exists_isometric_algClosed_extension (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : ∃ (L : Type u) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : IsAlgClosed L) (f : K →+* L), ∀ x, ‖f x‖ = ‖x‖ := by
  letI := spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)
  refine ⟨AlgebraicClosure K, inferInstance, ?_, inferInstance, algebraMap _ _,
    fun x => spectralNorm_extends x⟩
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    isNonarchimedean_spectralNorm x y

theorem isAlgClosed_completion (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L]
    [IsAlgClosed L] : IsAlgClosed (UniformSpace.Completion L) := by
  classical
  set S := UniformSpace.Completion L
  haveI : IsUltrametricDist S := isUltrametricDist_completion L
  obtain ⟨x₀, hx₀⟩ := NontriviallyNormedField.non_trivial (α := L)
  letI : NontriviallyNormedField S := nontriviallyNormedFieldOfNormNeOne S ⟨(x₀ : S), by
    intro h; rw [← UniformSpace.Completion.norm_coe, h, norm_zero] at hx₀; linarith, by
    rw [UniformSpace.Completion.norm_coe]; exact hx₀.ne'⟩
  letI : NormedField (AlgebraicClosure S) := spectralNorm.normedField S (AlgebraicClosure S)
  haveI : IsUltrametricDist (AlgebraicClosure S) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
      isNonarchimedean_spectralNorm x y
  set ι : S →+* AlgebraicClosure S := algebraMap _ _ with hι
  have hιn : ∀ s, ‖ι s‖ = ‖s‖ := fun s => spectralNorm_extends s
  have hιd : ∀ s t, dist (ι s) (ι t) = dist s t := fun s t => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hιn]
  have hiso : Isometry ι := Isometry.of_dist_eq hιd
  set j : L →+* AlgebraicClosure S := ι.comp UniformSpace.Completion.coeRingHom with hj
  set C : Subfield (AlgebraicClosure S) := j.fieldRange
  haveI : IsAlgClosed C := IsAlgClosed.of_ringEquiv L C j.rangeRestrictFieldEquiv
  have hdense : ∀ s : S, ι s ∈ closure (C : Set (AlgebraicClosure S)) := by
    intro s
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, hl⟩ := (UniformSpace.Completion.denseRange_coe (α := L)).exists_dist_lt s hε
    exact ⟨j l, ⟨l, rfl⟩, by rw [hj, RingHom.comp_apply, hιd]; exact hl⟩
  have hclosed : IsClosed (Set.range ι) := hiso.antilipschitz.isClosed_range hiso.uniformContinuous
  have hsub : closure (C : Set (AlgebraicClosure S)) ⊆ Set.range ι := by
    refine closure_minimal ?_ hclosed
    rintro _ ⟨l, rfl⟩
    exact ⟨(l : S), rfl⟩
  refine IsAlgClosed.of_exists_root S fun f hmon hirr => ?_
  set f' := f.map ι with hf'
  have hdeg : f'.degree ≠ 0 := by rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f' hdeg
  have ha' := root_mem_closure_of_monic C f' (hmon.map ι) (fun i => by rw [coeff_map]; exact hdense _) a ha
  obtain ⟨s, rfl⟩ := hsub ha'
  refine ⟨s, ι.injective ?_⟩
  have h0 := ha.eq_zero
  rw [hf', eval_map, eval₂_at_apply] at h0
  rw [h0, map_zero]

theorem exists_isometric_complete_algClosed_of_trivial_norm (N : Type u) [NormedField N] (htriv : ∀ x : N, x ≠ 0 → ‖x‖ = 1) :
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (_ : IsAlgClosed S) (f : N →+* S), ∀ x, ‖f x‖ = ‖x‖ := by
  classical
  set K := AlgebraicClosure N
  set w : AbsoluteValue K ℝ := AbsoluteValue.trivial
  have hw : ∀ x : WithAbs w, ‖x‖ = if x = 0 then 0 else 1 := fun x => by
    rw [WithAbs.norm_eq_apply_ofAbs]
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx, AbsoluteValue.trivial_apply]; simpa using hx
  have hult : IsUltrametricDist (WithAbs w) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    rw [hw, hw, hw]
    split_ifs <;> simp_all
  have hcomp : CompleteSpace (WithAbs w) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.1 hu (1 / 2) (by norm_num)
    refine ⟨u n₀, tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_⟩
    have h := hn₀ n hn
    rw [dist_eq_norm, hw] at h
    split_ifs at h with h'
    · exact sub_eq_zero.1 h'
    · norm_num at h
  refine ⟨WithAbs w, inferInstance, hult, hcomp,
    IsAlgClosed.of_ringEquiv K (WithAbs w) (WithAbs.equiv w).symm,
    (WithAbs.equiv w).symm.toRingHom.comp (algebraMap N K), fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · rw [htriv x hx, hw, if_neg]
    simpa using hx

theorem existsIsometricCompleteAlgClosed : ExistsIsometricCompleteAlgClosed.{u} := by
  intro N _ _
  by_cases h : ∃ x : N, x ≠ 0 ∧ ‖x‖ ≠ 1
  · set K := UniformSpace.Completion N
    haveI : IsUltrametricDist K := isUltrametricDist_completion N
    obtain ⟨x, hx0, hx1⟩ := h
    letI : NontriviallyNormedField K := nontriviallyNormedFieldOfNormNeOne K ⟨(x : K), by
      intro h; rw [← norm_eq_zero, UniformSpace.Completion.norm_coe, norm_eq_zero] at h; exact hx0 h,
      by rw [UniformSpace.Completion.norm_coe]; exact hx1⟩
    obtain ⟨L, _, _, _, f, hf⟩ := exists_isometric_algClosed_extension K
    haveI : IsUltrametricDist (UniformSpace.Completion L) := isUltrametricDist_completion L
    haveI := isAlgClosed_completion L
    refine ⟨UniformSpace.Completion L, inferInstance, inferInstance, inferInstance, inferInstance,
      (UniformSpace.Completion.coeRingHom.comp f).comp UniformSpace.Completion.coeRingHom,
      fun y => ?_⟩
    simp only [RingHom.comp_apply]
    erw [UniformSpace.Completion.norm_coe, hf, UniformSpace.Completion.norm_coe]
  · push Not at h
    exact exists_isometric_complete_algClosed_of_trivial_norm N h

end Desingularization.NonarchimedeanAnalysis.Amalgamation
