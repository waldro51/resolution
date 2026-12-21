module

public import Desingularization.CompleteValuedFields.WeightedCoeffBound
public import Desingularization.LogResolution.UniformizationStates.TangentModels
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

section CoeffNormLeOne

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {R : Type*} [CommRing R] {α γ : Type*}

lemma hasSubst_of_constantCoeff_eq_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma constantCoeff_subst_of_constantCoeff_eq_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries α R) : constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_eq_zero ha
  have h0 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha (by simp)
  have e : subst a (f - C (constantCoeff f)) = subst a f - C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C]
  rw [e, map_sub, constantCoeff_C, sub_eq_zero] at h0
  exact h0

lemma subst_sub_of_constantCoeff_eq_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f g : MvPowerSeries α R) : subst a (f - g) = subst a f - subst a g := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero ha), map_sub]

lemma subst_add_of_constantCoeff_eq_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f g : MvPowerSeries α R) : subst a (f + g) = subst a f + subst a g := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero ha), map_add]

lemma subst_mul_of_constantCoeff_eq_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f g : MvPowerSeries α R) : subst a (f * g) = subst a f * subst a g := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero ha), map_mul]

lemma subst_subst_of_constantCoeff_eq_zero [Finite α] [Finite γ] {δ : Type*} {a : α → MvPowerSeries γ R} {b : γ → MvPowerSeries δ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (f : MvPowerSeries α R) :
    subst b (subst a f) = subst (fun s => subst b (a s)) f :=
  subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero ha) (hasSubst_of_constantCoeff_eq_zero hb) f

lemma subst_zero_eq_C_constantCoeff [Finite α] (f : MvPowerSeries α R) :
    subst (0 : α → MvPowerSeries γ R) f = C (constantCoeff f) := by
  rw [MvPowerSeries.subst_zero_eq_C_constantCoeff]
  ext n; simp

end

section
variable {R : Type*} [Field R] {d : ℕ}

theorem eq_of_subst_eq_of_det_ne_zero (F : Fin d → MvPowerSeries (Fin d) R) (hF0 : ∀ m, constantCoeff (F m) = 0)
    (hdet : (Matrix.of fun m l => coeff (Finsupp.single l 1) (F m)).det ≠ 0)
    {σ : Type*} [Finite σ] {a a' : Fin d → MvPowerSeries σ R}
    (ha : ∀ l, constantCoeff (a l) = 0) (ha' : ∀ l, constantCoeff (a' l) = 0)
    (h : ∀ m, subst a (F m) = subst a' (F m)) : a = a' := by
  set A : Matrix (Fin d) (Fin d) R := Matrix.of fun m l => coeff (Finsupp.single l 1) (F m) with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  obtain ⟨G, hG0, hG1, hSubstInverse⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one F A A⁻¹ hF0 (fun m l => rfl)
    (Matrix.mul_nonsing_inv A hu)
  obtain ⟨G', hG'0, -, hG'G⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hu)
  have hFG' : ∀ m, F m = G' m := fun m => by
    have := congrArg (subst G') (hSubstInverse m)
    rw [subst_X (hasSubst_of_constantCoeff_eq_zero hG'0), subst_subst_of_constantCoeff_eq_zero hG0 hG'0] at this
    rw [← this]
    simp only [hG'G]
    show F m = subst X (F m)
    rw [subst_self]; rfl
  have hFG : ∀ m, subst F (G m) = X m := fun m => by
    rw [show F = G' from funext hFG']; exact hG'G m
  funext m
  have e1 : a m = subst (fun l => subst a (F l)) (G m) := by
    rw [← subst_subst_of_constantCoeff_eq_zero hF0 ha, hFG, subst_X (hasSubst_of_constantCoeff_eq_zero ha)]
  have e2 : a' m = subst (fun l => subst a' (F l)) (G m) := by
    rw [← subst_subst_of_constantCoeff_eq_zero hF0 ha', hFG, subst_X (hasSubst_of_constantCoeff_eq_zero ha')]
  rw [e1, e2]; simp only [h]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}

lemma coeffNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma coeffNormLeOne_X (i : σ) : CoeffNormLeOne (X i : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma coeffNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : ∀ n : ℕ, CoeffNormLeOne (f ^ n)
  | 0 => by simpa using coeffNormLeOne_one
  | n + 1 => by rw [pow_succ]; exact coeffNormLeOne_mul (coeffNormLeOne_pow hf n) hf

lemma coeffNormLeOne_prod {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ P) (hg : ∀ x ∈ s, CoeffNormLeOne (g x)) :
    CoeffNormLeOne (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLeOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffNormLeOne_mul (hg a (Finset.mem_insert_self _ _)) (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

lemma coeffNormLeOne_finsupp_prod_pow {α : Type} {a : α → MvPowerSeries σ P} (ha : ∀ i, CoeffNormLeOne (a i)) (d : α →₀ ℕ) :
    CoeffNormLeOne (d.prod fun s e => a s ^ e) :=
  coeffNormLeOne_prod _ _ fun x _ => coeffNormLeOne_pow (ha x) _

lemma norm_coeff_subst_le {α : Type} [Finite α] {a : α → MvPowerSeries σ P}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, CoeffNormLeOne (a i)) {f : MvPowerSeries α P} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : σ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C := by
  rw [coeff_subst (hasSubst_of_constantCoeff_eq_zero ha0)]
  refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_finsum_le_of_forall_norm_le _ hC fun d => ?_
  rw [smul_eq_mul, norm_mul]
  have h1 := coeffNormLeOne_finsupp_prod_pow ha d e
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s e => a s ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hf d) h1 (norm_nonneg _) hC
    _ = C := mul_one C

lemma coeffNormLeOne_subst {α : Type} [Finite α] {a : α → MvPowerSeries σ P}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, CoeffNormLeOne (a i)) {f : MvPowerSeries α P}
    (hf : CoeffNormLeOne f) : CoeffNormLeOne (subst a f) :=
  norm_coeff_subst_le ha0 ha zero_le_one hf

lemma coeffNormLeOne_map_iff {Q : Type u} [NormedField Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {f : MvPowerSeries σ P} : CoeffNormLeOne (map i f) ↔ CoeffNormLeOne f := by
  constructor <;> intro h I
  · have := h I; rwa [coeff_map, hi] at this
  · rw [coeff_map, hi]; exact h I

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

end CoeffNormLeOne

section PowerSeriesAtPoint

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {R : Type*} [CommRing R] {α β γ : Type*}

lemma finsum_eq_finsum_comp_of_support_subset_range {M : Type*} [AddCommMonoid M] {f : β → M} {g : α → β}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

lemma subst_eq_subst_comp_of_injective [Finite α] [Finite β] (g : α → β) (hg : Function.Injective g)
    {τ : β → MvPowerSeries γ R} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (F : MvPowerSeries β R) (G : MvPowerSeries α R)
    (hG : ∀ I, coeff I G = coeff (Finsupp.mapDomain g I) F)
    (hF : ∀ K, coeff K F ≠ 0 → ↑K.support ⊆ Set.range g) :
    subst τ F = subst (τ ∘ g) G := by
  classical
  have h1 : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  have h2 : HasSubst (τ ∘ g) := hasSubst_of_constantCoeff_zero fun i => hτ (g i)
  ext e
  rw [coeff_subst h1, coeff_subst h2]
  have key : ∀ I : α →₀ ℕ, coeff I G • coeff e (I.prod fun s k => (τ ∘ g) s ^ k) =
      coeff (Finsupp.mapDomain g I) F •
        coeff e ((Finsupp.mapDomain g I).prod fun s k => τ s ^ k) := by
    intro I
    rw [hG, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  simp_rw [key]
  refine finsum_eq_finsum_comp_of_support_subset_range
    (f := fun K => coeff K F • coeff e (K.prod fun s k => τ s ^ k)) (Finsupp.mapDomain_injective hg) ?_
  intro K hK
  have hK' : coeff K F ≠ 0 := fun h0 => hK (by simp [h0])
  exact ⟨_, Finsupp.mapDomain_comapDomain g hg K (hF K hK')⟩

end

section
variable {R : Type*} [CommRing R] {N : ℕ}

lemma vanishesBelowDegree_prod_pow {α : Type*} [DecidableEq α] {a : α → MvPowerSeries (Fin N) R}
    (ha : ∀ i, constantCoeff (a i) = 0) (d : α →₀ ℕ) (s : Finset α) :
    Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.VanishesBelowDegree (∑ i ∈ s, d i) (∏ i ∈ s, a i ^ d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.vanishesBelowDegree_degree_zero (R := R) (n := N) 1
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.vanishesBelowDegree_one_of_constantCoeff (ha x)).pow _).mul ih

lemma coeff_single_subst_of_constantCoeff_eq_zero {n : ℕ} {a : Fin n → MvPowerSeries (Fin N) R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries (Fin n) R) (b : Fin N) :
    coeff (Finsupp.single b 1) (subst a f) =
      ∑ l, coeff (Finsupp.single l 1) f * coeff (Finsupp.single b 1) (a l) := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_eq_zero ha)]
  have hinj : Function.Injective fun l : Fin n => Finsupp.single l (1 : ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [finsum_eq_finsum_comp_of_support_subset_range hinj]
  · rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro d hd
    have hd' : coeff (Finsupp.single b 1) (d.prod fun s e => a s ^ e) ≠ 0 := by
      intro h0; apply hd; show _ • _ = 0; rw [h0, smul_zero]
    have hord := vanishesBelowDegree_prod_pow ha d Finset.univ
    rw [← Finsupp.degree_eq_sum, ← Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at hord
    by_cases h0 : d = 0
    · subst h0
      exfalso; apply hd'
      simp [coeff_one, Finsupp.single_ne_zero.2 one_ne_zero]
    have h1 : d.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff d).1 h)
    by_cases h2 : d.degree = 1
    · obtain ⟨l, rfl⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.eq_single_of_degree_eq_one d h2
      exact ⟨l, rfl⟩
    · exfalso; apply hd'
      exact hord _ (by rw [Finsupp.degree_single]; omega)

noncomputable def toMvPowerSeriesAt (z : Fin N) (g : PowerSeries R) : MvPowerSeries (Fin N) R :=
  subst (fun _ : Unit => (X z : MvPowerSeries (Fin N) R)) g

lemma constantCoeff_toMvPowerSeriesAt_eq_zero (z : Fin N) {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    constantCoeff (toMvPowerSeriesAt z g) = 0 := by
  unfold toMvPowerSeriesAt; rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun _ => constantCoeff_X z)]; exact hg

lemma coeff_single_toMvPowerSeriesAt (z b : Fin N) (g : PowerSeries R) :
    coeff (Finsupp.single b 1) (toMvPowerSeriesAt z g) = if b = z then PowerSeries.coeff 1 g else 0 := by
  classical
  have := PowerSeries.coeff_subst_single (R := R) z g (Finsupp.single b 1)
  unfold toMvPowerSeriesAt
  rw [show (subst (fun _ : Unit => (X z : MvPowerSeries (Fin N) R)) g) =
    PowerSeries.subst (X z : MvPowerSeries (Fin N) R) g from rfl, this]
  by_cases hb : b = z
  · subst hb; simp
  · rw [if_neg hb, if_neg]
    rw [Finsupp.single_apply, if_neg hb, Finsupp.single_zero]
    exact Finsupp.single_ne_zero.2 one_ne_zero

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def lineThroughOrigin {σ : Type} : Option σ → PowerSeries P := fun o => Option.elim o PowerSeries.X fun _ => 0

lemma constantCoeff_lineThroughOrigin {σ : Type} (o : Option σ) : constantCoeff (lineThroughOrigin (P := P) o) = 0 := by
  cases o
  · exact PowerSeries.constantCoeff_X
  · simp [lineThroughOrigin]

lemma coeffNormLeOne_lineThroughOrigin {σ : Type} (o : Option σ) : CoeffNormLeOne (lineThroughOrigin (P := P) o) := by
  cases o
  · exact coeffNormLeOne_X ()
  · intro I; simp [lineThroughOrigin]

lemma subst_lineThroughOrigin_of_isFlow {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ → MvPowerSeries σ P) (i : σ) (lam : P)
    (φ : σ → MvPowerSeries (Option σ) P) (hφ : IsFlow β i lam φ) :
    (∀ m, CoeffNormLeOne (subst lineThroughOrigin (φ m) : PowerSeries P) ∧
      PowerSeries.constantCoeff (subst lineThroughOrigin (φ m) : PowerSeries P) = 0) ∧
    ∀ m, (subst (fun l => (subst lineThroughOrigin (φ l) : PowerSeries P)) (β m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  obtain ⟨h1, -, h3⟩ := hφ
  refine ⟨fun m => ⟨coeffNormLeOne_subst constantCoeff_lineThroughOrigin coeffNormLeOne_lineThroughOrigin (h1 m).1, ?_⟩, fun m => ?_⟩
  · show constantCoeff (subst lineThroughOrigin (φ m)) = 0
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_lineThroughOrigin]; exact (h1 m).2
  rw [← subst_subst_of_constantCoeff_eq_zero (fun l => (h1 l).2) constantCoeff_lineThroughOrigin, h3 m, subst_add_of_constantCoeff_eq_zero constantCoeff_lineThroughOrigin, subst_subst_of_constantCoeff_eq_zero (fun l => constantCoeff_X _)
    constantCoeff_lineThroughOrigin]
  have e1 : (fun s => subst (lineThroughOrigin (P := P)) (X (some s) : MvPowerSeries (Option σ) P)) = 0 := by
    funext s; rw [subst_X (hasSubst_of_constantCoeff_eq_zero constantCoeff_lineThroughOrigin)]; rfl
  rw [e1, subst_zero_eq_C_constantCoeff]
  congr 1
  split_ifs
  · rw [subst_mul_of_constantCoeff_eq_zero constantCoeff_lineThroughOrigin, subst_C, subst_X (hasSubst_of_constantCoeff_eq_zero constantCoeff_lineThroughOrigin)]; rfl
  · rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero constantCoeff_lineThroughOrigin), map_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

end PowerSeriesAtPoint
