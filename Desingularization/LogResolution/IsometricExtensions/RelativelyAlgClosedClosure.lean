module

public import Desingularization.LogResolution.IsometricExtensions.TranscendenceBasisCardinality

@[expose] public section

section IsometryExtension

open Cardinal

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

theorem isometryExtends : IsometryExtends.{u} := by
  intro P _ _ hP M σ hσ hcase
  obtain ⟨T, T', hT, hT', ⟨e⟩⟩ := exists_transcendenceBasis_equiv M σ hcase
  choose t ht1 ht2 using fun r : T => exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  choose t' ht1' ht2' using fun r : T' => exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  let τ : T → P := fun r => t' (e r)
  have hind₁ : AlgebraicIndependent (residueFieldOfImage M.subtype) (fun r => residue (t r)) := by
    have : (fun r : T => residue (t r)) = Subtype.val := funext ht2
    rw [this]; exact hT.1
  have hind₂ : AlgebraicIndependent (residueFieldOfImage σ) (fun r => residue (τ r)) := by
    have : (fun r : T => residue (τ r)) = (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∘ e :=
      funext fun r => ht2' (e r)
    rw [this]; exact hT'.1.comp e e.injective
  let Φ : MvPolynomial T M →+* P × P :=
    (MvPolynomial.eval₂Hom M.subtype t).prod (MvPolynomial.eval₂Hom σ τ)
  have hG₀ : IsIsometricGraph (⊤ : Subfield P) Φ.range := by
    rintro _ ⟨f, rfl⟩
    exact ⟨norm_eval₂_eq_of_algebraicIndependent_residue M.subtype σ (fun a => (hσ a).symm) t τ ht1 (fun r => ht1' (e r)) hind₁
      hind₂ f, trivial⟩
  obtain ⟨G, hle, hG⟩ := exists_ge_maximal ⊤ Φ.range hG₀
  have memΦ : ∀ f, Φ f ∈ G := fun f => hle ⟨f, rfl⟩
  have eΦ : ∀ f, Φ f = (MvPolynomial.eval₂ M.subtype t f, MvPolynomial.eval₂ σ τ f) :=
    fun f => rfl
  have h1 : Function.Surjective (fstHom G) := by
    haveI := hT.isAlgebraic
    refine surjective_fstHom_of_isMaximalValuedField hP hP hG (K₁ := Algebra.adjoin (residueFieldOfImage M.subtype)
      (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) Subtype.val_injective ?_
    letI : Field G := (isField_of_maximal hG).toField
    have hsub : (Algebra.adjoin (residueFieldOfImage M.subtype) (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))).toSubring ≤
        (residueFieldOfImage (fstHom G)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
      · refine ⟨⟨_, memΦ (MvPolynomial.C c)⟩, ?_, ?_⟩
        · simpa [fstHom, eΦ] using hc1
        · convert hc2 using 1 <;> first | rfl | simp [fstHom, eΦ]
      · refine ⟨⟨_, memΦ (MvPolynomial.X r)⟩, ?_, ?_⟩
        · simpa [fstHom, eΦ] using ht1 r
        · simpa [fstHom, eΦ] using ht2 r
    intro r
    exact hsub r.2
  have h2 : Function.Surjective (sndHom G) := by
    haveI := hT'.isAlgebraic
    have memS : ∀ f, (Φ f).swap ∈ swap G := fun f => mem_swap.2 (by simpa using memΦ f)
    have h2' : Function.Surjective (fstHom (swap G)) := by
      refine surjective_fstHom_of_isMaximalValuedField hP hP (maximal_swap hG) (K₁ := Algebra.adjoin (residueFieldOfImage σ)
        (Set.range (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) Subtype.val_injective ?_
      letI : Field (swap G) := (isField_of_maximal (maximal_swap hG)).toField
      have hsub : (Algebra.adjoin (residueFieldOfImage σ) (Set.range (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P))).toSubring ≤
          (residueFieldOfImage (fstHom (swap G))).toSubring := by
        rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
        rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
        · refine ⟨⟨_, memS (MvPolynomial.C c)⟩, ?_, ?_⟩
          · simpa [fstHom, eΦ] using hc1
          · convert hc2 using 1 <;> first | rfl | simp [fstHom, eΦ]
        · refine ⟨⟨_, memS (MvPolynomial.X (e.symm r))⟩, ?_, ?_⟩
          · simpa [fstHom, eΦ, τ] using ht1' r
          · simpa [fstHom, eΦ, τ] using ht2' r
      intro r
      exact hsub r.2
    intro b
    obtain ⟨⟨z, hz⟩, hzb⟩ := h2' b
    exact ⟨⟨z.swap, mem_swap.1 hz⟩, hzb⟩
  let e₁ := RingEquiv.ofBijective (fstHom G) ⟨fstHom_injective hG.prop, h1⟩
  let e₂ := RingEquiv.ofBijective (sndHom G) ⟨sndHom_injective hG.prop, h2⟩
  have key : ∀ z, (e₁.symm.trans e₂) (fstHom G z) = sndHom G z := fun z => by
    change e₂ (e₁.symm (e₁ z)) = _
    rw [e₁.symm_apply_apply]; rfl
  refine ⟨e₁.symm.trans e₂, fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := h1 x
    rw [key]; exact (norm_fstHom_eq_norm_sndHom hG.prop z).symm
  · have hm : ((x : P), σ x) ∈ G := by simpa [eΦ] using memΦ (MvPolynomial.C x)
    exact key ⟨_, hm⟩

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end IsometryExtension

section RelativelyAlgClosedClosure

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {S : Type*} [NormedField S] [IsUltrametricDist S]

lemma exists_norm_sub_lt_of_norm_eval₂_lt_pow {K : Type*} [Field K] (φ : K →+* S)
    (hroot : ∀ p : K[X], 0 < p.natDegree → ∃ c : K, p.IsRoot c) (x : S) {ε : ℝ} (hε : 0 < ε) :
    ∀ n, ∀ f : K[X], f.Monic → f.natDegree = n → ‖f.eval₂ φ x‖ < ε ^ n →
      ∃ c : K, ‖x - φ c‖ < ε := by
  intro n
  induction n with
  | zero =>
    intro f hf hn h
    have h1 : f = 1 := by
      have hc := hf.coeff_natDegree
      rw [hn] at hc
      rw [eq_C_of_natDegree_eq_zero hn, hc, C_1]
    rw [h1, eval₂_one, norm_one, pow_zero] at h
    exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro f hf hn h
    obtain ⟨c, hc⟩ := hroot f (by omega)
    set q := f /ₘ (X - C c)
    have e : (X - C c) * q = f := mul_divByMonic_eq_iff_isRoot.2 hc
    have hq : q.Monic := (monic_X_sub_C c).of_mul_monic_left (by rw [e]; exact hf)
    have hdeg := (monic_X_sub_C c).natDegree_mul' hq.ne_zero
    rw [e, natDegree_X_sub_C] at hdeg
    by_cases hc1 : ‖x - φ c‖ < ε
    · exact ⟨c, hc1⟩
    · push Not at hc1
      refine ih q hq (by omega) ?_
      rw [← e, eval₂_mul, norm_mul] at h
      simp only [eval₂_sub, eval₂_X, eval₂_C] at h
      rw [pow_succ] at h
      by_contra hh
      push Not at hh
      have := mul_le_mul hc1 hh (pow_nonneg hε.le n) (norm_nonneg _)
      rw [mul_comm] at this
      linarith

lemma isRelativelyAlgClosed_closure [IsAlgClosed S] (F B : Subfield S) (hF : ∀ p : F[X], 0 < p.natDegree → ∃ c, p.IsRoot c)
    (hB : (B : Set S) = closure (F : Set S)) : IsRelativelyAlgClosed B := by
  intro x q hq0 hqB hqx
  set q₁ := q * C q.leadingCoeff⁻¹
  have hq₁ : q₁.Monic := monic_mul_leadingCoeff_inv hq0
  have hq₁x : q₁.eval x = 0 := by rw [eval_mul, hqx, zero_mul]
  have hq₁B : ∀ i, q₁.coeff i ∈ B := fun i => by
    rw [coeff_mul_C]; exact Subfield.mul_mem _ (hqB i) (Subfield.inv_mem _ (hqB _))
  set n := q₁.natDegree
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h1 : q₁ = 1 := by
        have h' : q₁.natDegree = 0 := h
        have hc := hq₁.coeff_natDegree
        rw [h'] at hc
        rw [eq_C_of_natDegree_eq_zero h', hc, C_1]
      rw [h1, eval_one] at hq₁x
      exact one_ne_zero hq₁x
    · exact h
  have hxB : x ∈ closure (F : Set S) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set R := max 1 ‖x‖
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    set δ := ε ^ n / R ^ n
    have hδ : 0 < δ := div_pos (pow_pos hε n) (pow_pos hR n)
    have happ : ∀ i : Fin n, ∃ a ∈ (F : Set S), ‖q₁.coeff i - a‖ < δ := fun i => by
      have : q₁.coeff i ∈ closure (F : Set S) := by rw [← hB]; exact hq₁B i
      obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 this δ hδ
      exact ⟨a, ha, by rwa [dist_eq_norm] at hd⟩
    choose a ha had using happ
    let f : F[X] := X ^ n + ∑ i : Fin n, C (⟨a i, ha i⟩ : F) * X ^ (i : ℕ)
    have hdl : (∑ i : Fin n, C (⟨a i, ha i⟩ : F) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
      degree_sum_fin_lt _
    have hf : f.Monic := monic_X_pow_add hdl
    have hfn : f.natDegree = n := by
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    have hev : f.eval₂ F.subtype x = x ^ n + ∑ i : Fin n, a i * x ^ (i : ℕ) := by
      simp [f, eval₂_finsetSum]
    have hq₁e : q₁.eval x = x ^ n + ∑ i : Fin n, q₁.coeff i * x ^ (i : ℕ) := by
      conv_lhs => rw [hq₁.as_sum]
      rw [eval_add, eval_pow, eval_X, eval_finsetSum, ← Fin.sum_univ_eq_sum_range
        (fun i => eval x (C (q₁.coeff i) * X ^ i))]
      simp
      rfl
    have hsmall : ‖f.eval₂ F.subtype x‖ < ε ^ n := by
      have : f.eval₂ F.subtype x = ∑ i : Fin n, (a i - q₁.coeff i) * x ^ (i : ℕ) := by
        rw [hev, Finset.sum_congr rfl (fun i _ => sub_mul (a i) (q₁.coeff i) (x ^ (i : ℕ))),
          Finset.sum_sub_distrib]
        have := hq₁e
        rw [hq₁x] at this
        linear_combination (-1 : S) * this
      rw [this]
      refine Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_sum_lt _ _ (pow_pos hε n) fun i _ => ?_
      rw [norm_mul, norm_pow, norm_sub_rev]
      have hxi : ‖x‖ ^ (i : ℕ) ≤ R ^ n :=
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) i.2.le)
      calc ‖q₁.coeff i - a i‖ * ‖x‖ ^ (i : ℕ) ≤ ‖q₁.coeff i - a i‖ * R ^ n :=
            mul_le_mul_of_nonneg_left hxi (norm_nonneg _)
        _ < δ * R ^ n := mul_lt_mul_of_pos_right (had i) (pow_pos hR n)
        _ = ε ^ n := div_mul_cancel₀ _ (pow_pos hR n).ne'
    obtain ⟨c, hc⟩ := exists_norm_sub_lt_of_norm_eval₂_lt_pow F.subtype hF x hε n f hf hfn hsmall
    exact ⟨c, c.2, by rwa [dist_eq_norm]⟩
  rw [← hB] at hxB
  exact hxB

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end RelativelyAlgClosedClosure
