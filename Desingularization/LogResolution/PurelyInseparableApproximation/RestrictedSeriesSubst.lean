module

public import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
public import Desingularization.HahnEmbedding.LeadingTermGraph
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section CoeffVanishInBox

open MvPowerSeries

namespace Desingularization.LogResolution.DeckTransformations.RestrictTaylor

section
variable {σ R : Type*} [CommRing R]

def CoeffVanishInBox (e : ℕ) (d : MvPowerSeries σ R) : Prop :=
  ∀ I : σ →₀ ℕ, (∀ m, I m < e) → coeff I d = 0

lemma CoeffVanishInBox.sub {e : ℕ} {d d' : MvPowerSeries σ R} (h : CoeffVanishInBox e d) (h' : CoeffVanishInBox e d') :
    CoeffVanishInBox e (d - d') := fun I hI => by simp [h I hI, h' I hI]

lemma CoeffVanishInBox.mul_left {e : ℕ} {d : MvPowerSeries σ R} (a : MvPowerSeries σ R) (h : CoeffVanishInBox e d) :
    CoeffVanishInBox e (a * d) := by
  classical
  intro I hI
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx : x.1 + x.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have : ∀ m, x.2 m < e := fun m => lt_of_le_of_lt (by rw [← hx, Finsupp.add_apply]; omega) (hI m)
  rw [h x.2 this, mul_zero]

lemma coeffVanishInBox_sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, CoeffVanishInBox e (f i)) : CoeffVanishInBox e (∑ i ∈ s, f i) := by
  intro I hI
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi I hI

lemma CoeffVanishInBox.pow_char {p : ℕ} [Fact p.Prime] [CharP R p] {N : ℕ} {d : MvPowerSeries σ R}
    (h : CoeffVanishInBox (p ^ N) d) : CoeffVanishInBox (p ^ (N + 1)) (d ^ p) := by
  classical
  have : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro I hI
  rw [← map_frobenius_expand p hp, coeff_map]
  by_cases hdiv : ∀ i, p ∣ I i
  · let I' : σ →₀ ℕ := Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) I
    have hI' : I = p • I' := by
      ext i
      simp only [I', Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact (Nat.mul_div_cancel' (hdiv i)).symm
    rw [hI', coeff_expand_smul]
    have : ∀ m, I' m < p ^ N := by
      intro m
      simp only [I', Finsupp.mapRange_apply]
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp), ← pow_succ]
      exact hI m
    rw [h I' this, map_zero]
  · push Not at hdiv
    obtain ⟨i, hi⟩ := hdiv
    rw [coeff_expand_of_not_dvd p hp d hi, map_zero]

lemma eq_zero_of_forall_coeffVanishInBox {p : ℕ} (hp : 1 < p) {d : MvPowerSeries σ R}
    (h : ∀ N, CoeffVanishInBox (p ^ N) d) : d = 0 := by
  classical
  ext I
  rw [coeff_zero]
  apply h (∑ m ∈ I.support, I m) I
  intro m
  refine lt_of_le_of_lt ?_ (Nat.lt_pow_self hp)
  by_cases hm : m ∈ I.support
  · exact Finset.single_le_sum (f := fun m => I m) (fun _ _ => Nat.zero_le _) hm
  · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨s, hs'⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, map_prod, Finset.prod_eq_zero hs' (by
      rw [map_pow, ha, zero_pow (Finsupp.mem_support_iff.mp hs')]), smul_zero]

end

end Desingularization.LogResolution.DeckTransformations.RestrictTaylor

end CoeffVanishInBox

section TaylorBaseSeries

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.LogResolution.DeckTransformations.RestrictTaylor

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma constantCoeff_baseSeries (T : UltrametricSetting p η n n' j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasSubst_baseSeries (T : UltrametricSetting p η n n' j) : HasSubst T.st :=
  hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T)

lemma charP_subfield (S : Subfield P) [CharP P p] : CharP S p :=
  RingHom.charP S.subtype S.subtype_injective p

lemma charP_mvPowerSeries (σ : Type) [CharP P p] : CharP (MvPowerSeries σ P) p :=
  charP_of_injective_algebraMap (algebraMap P _).injective p

theorem exists_ringHom_taylor_eq_subst_baseSeries [Fact p.Prime] [CharP P p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (T : UltrametricSetting p η n n' j) :
    ∃ tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    (∀ x, constantCoeff (tay' x) = x) ∧ (∀ m, tay' (T.u m) = C (T.u m : P) + X m) ∧
    (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x) := by
  have : CharP T.K' p := charP_subfield T.K'
  have : CharP (MvPowerSeries (Fin n ⊕ Fin n') P) p := charP_mvPowerSeries _
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap T.K' (Fin j) T.u T.opb
  have hst := hasSubst_baseSeries T
  let tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (MvPowerSeries.map T.K'.subtype).comp T0
  let F : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylor.comp (Subfield.inclusion T.le₂)
  let G : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (substAlgHom hst).toRingHom.comp tay'
  have hF : ∀ x, F x = T.taylor ⟨x, T.le₂ x.2⟩ := fun x => rfl
  have hG : ∀ x, G x = subst T.st (tay' x) := fun x => by
    simp only [G, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, substAlgHom_apply]
  have htay' : ∀ m, tay' (T.u m) = C (T.u m : P) + X m := fun m => by
    simp only [tay', RingHom.comp_apply, hT0.gen m, map_add, map_C, map_X]
    rfl
  have hu : ∀ m, F (T.u m) = G (T.u m) := fun m => by
    rw [hF, hG, htay', subst_add hst, subst_C, subst_X hst, T.st_eq]
    simp
  have hc : ∀ x, constantCoeff (tay' x) = x := fun x => by
    simp only [tay', RingHom.comp_apply, constantCoeff_map, hT0.const x]
    rfl
  have claim : ∀ N (x : T.K'), CoeffVanishInBox (p ^ N) (F x - G x) := by
    intro N
    induction N with
    | zero =>
      intro x I hI
      have hI0 : I = 0 := by
        ext m
        have := hI m
        simp only [pow_zero] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hI0, coeff_zero_eq_constantCoeff_apply, map_sub, hF, hG, T.constantCoeff_taylor,
        constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_baseSeries T), hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := T.opb.1 x
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply coeffVanishInBox_sum
      intro I _
      have hprod : F (∏ m, T.u m ^ (I m : ℕ)) = G (∏ m, T.u m ^ (I m : ℕ)) := by
        simp only [map_prod, map_pow, hu]
      rw [map_mul, map_mul, hprod, ← mul_sub, map_pow, map_pow, ← sub_pow_char]
      exact (ih (a I)).pow_char.mul_left _
  refine ⟨tay', hc, htay', ?_, ?_⟩
  · intro x I
    simp only [tay', RingHom.comp_apply, coeff_map]
    exact hT0.le x I
  · intro x
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have := sub_eq_zero.mp (eq_zero_of_forall_coeffVanishInBox hp1 (fun N => claim N x))
    rw [← hF, this, hG]

end Desingularization.LogResolution.DeckTransformations.RestrictTaylor

end TaylorBaseSeries

section RestrictedSeriesSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.LogResolution.DeckTransformations.RestrictTaylor

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma coeffNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro x _
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (e : ℕ) : CoeffNormLeOne (f ^ e) := by
  induction e with
  | zero => simpa using coeffNormLeOne_one
  | succ e ih => rw [pow_succ]; exact coeffNormLeOne_mul ih hf

lemma coeffNormLeOne_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ P) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    CoeffNormLeOne (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLeOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffNormLeOne_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ P} {c : ℝ}
    (hf : ∀ I, ‖coeff I f‖ ≤ c) (J : τ →₀ ℕ) : ‖coeff J (subst a f)‖ ≤ c := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hc : 0 ≤ c := le_trans (norm_nonneg _) (hf 0)
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc
  intro d _
  rw [smul_eq_mul, norm_mul]
  have h1 : ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ 1 :=
    coeffNormLeOne_prod _ _ (fun s _ => coeffNormLeOne_pow (ha s) _) J
  calc ‖coeff d f‖ * ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ c * 1 :=
        mul_le_mul (hf d) h1 (norm_nonneg _) hc
    _ = c := mul_one c

lemma IsRestricted.add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := by
  intro ε hε
  refine ((hf ε hε).union (hg ε hε)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, map_add] at hI
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra h
  push Not at h
  have h2 := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  have h3 : max ‖coeff I f‖ ‖coeff I g‖ < ε := max_lt h.1 h.2
  linarith

lemma IsRestricted.neg {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := by
  intro ε hε
  simpa using hf ε hε

lemma isRestricted_C (c : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (C c : MvPowerSeries σ P) := by
  classical
  intro ε hε
  refine (Set.finite_singleton (0 : σ →₀ ℕ)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI; linarith

lemma IsRestricted.exists_pos_norm_coeff_le {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : ∃ A : ℝ, 0 < A ∧ ∀ I, ‖coeff I f‖ ≤ A := by
  obtain hfin := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, by positivity, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have hmem : I ∈ hfin.toFinset := by simpa using hI
    have h2 := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hmem
    linarith
  · have h2 : 0 ≤ ∑ I ∈ hfin.toFinset, ‖coeff I f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith

lemma IsRestricted.mul {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f * g) := by
  classical
  obtain ⟨A, hA, hfA⟩ := IsRestricted.exists_pos_norm_coeff_le hf
  obtain ⟨B, hB, hgB⟩ := IsRestricted.exists_pos_norm_coeff_le hg
  intro ε hε
  refine (((hf (ε / B) (by positivity)).prod (hg (ε / A) (by positivity))).image
    (fun x => x.1 + x.2)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  rw [coeff_mul] at hI
  have hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty :=
    ⟨(0, I), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add I)⟩
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff x.1 f * coeff x.2 g)
  have h1 : ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by rw [← norm_mul]; linarith
  refine ⟨x, ⟨?_, ?_⟩, (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)⟩
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hB]
    calc ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := h1
      _ ≤ ‖coeff x.1 f‖ * B := mul_le_mul_of_nonneg_left (hgB _) (norm_nonneg _)
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hA]
    calc ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := h1
      _ ≤ A * ‖coeff x.2 g‖ := mul_le_mul_of_nonneg_right (hfA _) (norm_nonneg _)
      _ = ‖coeff x.2 g‖ * A := mul_comm _ _

lemma isRestricted_of_uniform_approx {f : MvPowerSeries σ P}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Desingularization.NonarchimedeanAnalysis.IsRestricted g ∧ ∀ I, ‖coeff I f - coeff I g‖ < ε) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h ε hε
  refine (hg ε hε).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 := IsUltrametricDist.norm_add_le_max (coeff I f - coeff I g) (coeff I g)
  rw [sub_add_cancel] at h1
  by_contra hc
  push Not at hc
  have h2 := hfg I
  have h3 : max ‖coeff I f - coeff I g‖ ‖coeff I g‖ < ε := max_lt h2 hc
  linarith

end

end Desingularization.LogResolution.DeckTransformations.RestrictTaylor

end RestrictedSeriesSubst
