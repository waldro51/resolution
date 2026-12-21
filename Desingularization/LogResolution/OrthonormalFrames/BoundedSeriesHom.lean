import Desingularization.LogResolution.OrthonormalFrames.SeriesEvaluationSubring

section PointLift

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

section
variable {Q R : Type u} [Field Q] [IsAlgClosed Q] [CommRing R] [Nontrivial R] [Algebra Q R]

open Polynomial in
theorem exists_lift_point_of_span_image (φ : R →+* R) (hφ : ∀ a, φ (algebraMap Q R a) = algebraMap Q R a)
    (ev₀ : R →+* Q) (hev : ∀ a, ev₀ (algebraMap Q R a) = a) (Y : R) (ρ₀ : Q) (d : ℕ) (F : ℕ → R)
    (hrel : Y ^ d + ∑ i ∈ Finset.range d, φ (F i) * Y ^ i = 0)
    (hker : ∀ g : ℕ → R, ∑ i ∈ Finset.range d, φ (g i) * Y ^ i = 0 → ∀ i < d, g i = 0)
    (hroot : ρ₀ ^ d + ∑ i ∈ Finset.range d, ev₀ (F i) * ρ₀ ^ i = 0)
    {s : ℕ} (b : Fin s → R) (hspan : ∀ f : R, ∃ c : Fin s → R, f = ∑ i, φ (c i) * b i) :
    ∃ q : R →+* Q, (∀ a, q (algebraMap Q R a) = a) ∧ (∀ c, q (φ c) = ev₀ c) ∧ q Y = ρ₀ := by
  classical
  set p₀ : R[X] := ∑ i ∈ Finset.range d, C (F i) * X ^ i with hp₀
  have hdeg : p₀.degree < d := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi => ?_
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  set f₁ : R[X] := X ^ d + p₀ with hf₁
  have hmon : f₁.Monic := monic_X_pow_add hdeg
  have hdf : f₁.degree = d := by
    rw [hf₁, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  set Ψ : R[X] →+* R := eval₂RingHom φ Y with hΨ
  set Φ : R[X] →+* Q := eval₂RingHom ev₀ ρ₀ with hΦ
  have hΨf : Ψ f₁ = 0 := by
    simp only [hΨ, coe_eval₂RingHom, hf₁, hp₀, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul,
      eval₂_C]
    exact hrel
  have hΦf : Φ f₁ = 0 := by
    simp only [hΦ, coe_eval₂RingHom, hf₁, hp₀, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul,
      eval₂_C]
    exact hroot
  have hker' : ∀ g, Ψ g = 0 → Φ g = 0 := by
    intro g hg
    have hmod := modByMonic_add_div g f₁
    set r := g %ₘ f₁ with hr_def
    have hr : Ψ r = 0 := by
      have := congrArg Ψ hmod
      rwa [map_add, map_mul, hΨf, zero_mul, add_zero, hg] at this
    have hr0 : r = 0 := by
      by_contra hne
      have hrdeg : r.natDegree < d := by
        rw [natDegree_lt_iff_degree_lt hne, ← hdf]; exact degree_modByMonic_lt g hmon
      have hsum := as_sum_range' r d hrdeg
      have h2 : ∑ i ∈ Finset.range d, φ (r.coeff i) * Y ^ i = 0 := by
        rw [hsum] at hr
        simpa only [hΨ, coe_eval₂RingHom, eval₂_finsetSum, eval₂_monomial] using hr
      have h3 := hker (fun i => r.coeff i) h2
      apply hne
      rw [hsum]
      exact Finset.sum_eq_zero fun i hi => by rw [h3 i (Finset.mem_range.1 hi), monomial_zero_right]
    rw [← hmod, hr0, zero_add, map_mul, hΦf, zero_mul]
  set B := Ψ.range with hB
  let e := RingHom.quotientKerEquivRange Ψ
  let φB : B →+* Q := (Ideal.Quotient.lift (RingHom.ker Ψ) Φ (fun g hg => hker' g hg)).comp
    e.symm.toRingHom
  have hφB : ∀ g, φB (Ψ.rangeRestrict g) = Φ g := by
    intro g
    have : e.symm (Ψ.rangeRestrict g) = Ideal.Quotient.mk _ g := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [φB, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, this, Ideal.Quotient.lift_mk]
  have hmemB : ∀ c, φ c ∈ B := fun c => ⟨C c, by simp [hΨ]⟩
  have hφBφ : ∀ c, φB ⟨φ c, hmemB c⟩ = ev₀ c := by
    intro c
    have : (⟨φ c, hmemB c⟩ : B) = Ψ.rangeRestrict (C c) := Subtype.ext (by simp [hΨ])
    rw [this, hφB]; simp [hΦ]
  have hcB : ∀ a : Q, algebraMap Q R a ∈ B := fun a => by rw [← hφ]; exact hmemB _
  have hφBc : ∀ a : Q, φB ⟨algebraMap Q R a, hcB a⟩ = a := by
    intro a
    have : (⟨algebraMap Q R a, hcB a⟩ : B) = ⟨φ (algebraMap Q R a), hmemB _⟩ :=
      Subtype.ext (hφ a).symm
    rw [this, hφBφ, hev]
  let _ : Algebra B R := B.subtype.toAlgebra
  have halg : ∀ x : B, algebraMap B R x = x := fun _ => rfl
  have hfin : Module.Finite B R := by
    refine ⟨⟨Finset.univ.image b, eq_top_iff.2 fun f _ => ?_⟩⟩
    obtain ⟨c, rfl⟩ := hspan f
    refine Submodule.sum_mem _ fun i _ => ?_
    have : φ (c i) * b i = (⟨φ (c i), hmemB _⟩ : B) • b i := by rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have : Algebra.IsIntegral B R := Algebra.IsIntegral.of_finite B R
  have hsurj : Function.Surjective φB := fun a => ⟨_, hφBc a⟩
  have hmax : (RingHom.ker φB).IsMaximal := RingHom.ker_isMaximal_of_surjective φB hsurj
  have hbot : RingHom.ker (algebraMap B R) ≤ RingHom.ker φB := by
    intro x hx
    rw [RingHom.mem_ker, halg] at hx
    have : x = 0 := Subtype.ext hx
    rw [RingHom.mem_ker, this, map_zero]
  obtain ⟨P, hPmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker φB) hbot
  let _ := Ideal.Quotient.field P
  set π := Ideal.Quotient.mk P with hπ
  set g : Q →+* R ⧸ P := π.comp (algebraMap Q R) with hg
  have hbπ : ∀ x : B, π (x : R) = g (φB x) := by
    intro x
    have hx : x - ⟨algebraMap Q R (φB x), hcB _⟩ ∈ RingHom.ker φB := by
      rw [RingHom.mem_ker, map_sub, hφBc, sub_self]
    rw [← hP, Ideal.mem_comap, map_sub, halg, halg] at hx
    exact Ideal.Quotient.eq.2 hx
  have hint : g.IsIntegral := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := B) f
    refine ⟨p.map φB, hpm.map φB, ?_⟩
    rw [eval₂_map]
    have : g.comp φB = π.comp (algebraMap B R) := RingHom.ext fun x => (hbπ x).symm
    rw [this, ← hom_eval₂]
    have hp' : eval₂ (algebraMap B R) f p = 0 := hp
    rw [hp', map_zero]
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral g hint
  let eg := RingEquiv.ofBijective g hbij
  have heg : ∀ a, eg.symm (g a) = a := fun a => eg.symm_apply_apply a
  refine ⟨eg.symm.toRingHom.comp π, fun a => heg a, fun c => ?_, ?_⟩
  · have := hbπ ⟨φ c, hmemB c⟩
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [this, heg, hφBφ]
  · have hY : Y ∈ B := ⟨X, by simp [hΨ]⟩
    have := hbπ ⟨Y, hY⟩
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [this, heg]
    have : (⟨Y, hY⟩ : B) = Ψ.rangeRestrict X := Subtype.ext (by simp [hΨ])
    rw [this, hφB]; simp [hΦ]

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end PointLift

section TateAlgebraUnitBall

open Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_le_one_of_eval_eq_zero (p : Polynomial Q) (hp : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Q}
    (hx : p.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  set n := p.natDegree with hn
  have hsum := Polynomial.eval_eq_sum_range (p := p) x
  rw [Finset.sum_range_succ, ← hn, hp.coeff_natDegree, one_mul, hx] at hsum
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum.symm
  have h1 : (1 : ℝ) ≤ ‖x‖ := h.le
  have hlt : ‖∑ i ∈ Finset.range n, p.coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Finset.sum_range_zero, norm_zero, pow_zero]; exact one_pos
    · refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (C := ‖x‖ ^ (n - 1)) (by positivity) fun i hi => ?_) ?_
      · rw [norm_mul, norm_pow]
        calc ‖p.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
              mul_le_mul (hc i) (pow_le_pow_right₀ h1
                (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))) (by positivity) zero_le_one
          _ = ‖x‖ ^ (n - 1) := one_mul _
      · exact pow_lt_pow_right₀ h (Nat.sub_lt hpos one_pos)
  have := congrArg norm hxn
  rw [norm_neg, norm_pow] at this
  linarith

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m : ℕ}

abbrev TateAlgebra (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] :=
  ↥(FiberSystems.TranslationComposition.tateAlgebra (Fin m) Q)

lemma coe_algebraMap (a : Q) : ((algebraMap Q (TateAlgebra m Q) a : TateAlgebra m Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = MvPowerSeries.C a := by
  show algebraMap Q (MvPowerSeries (Fin m) Q) a = _
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def compHom (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l)) :
    TateAlgebra m Q →+* TateAlgebra m Q where
  toFun c := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c, FiberSystems.TranslationComposition.isRestricted_comp hτ hτR c.2⟩
  map_one' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one τ)
  map_mul' a b := Subtype.ext (FiberSystems.TranslationComposition.comp_mul hτ a.2 b.2)
  map_zero' := Subtype.ext (FiberSystems.TranslationComposition.comp_zero τ)
  map_add' a b := Subtype.ext (FiberSystems.TranslationComposition.comp_add hτ a.2 b.2)

variable {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} {hτ : ∀ l, CoeffNormLeOne (τ l)} {hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l)}

lemma coe_compHom (c : TateAlgebra m Q) : (compHom τ hτ hτR c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c := rfl

lemma compHom_algebraMap (a : Q) : compHom τ hτ hτR (algebraMap Q (TateAlgebra m Q) a) = algebraMap Q (TateAlgebra m Q) a :=
  Subtype.ext (by rw [coe_compHom, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C])

def unitBall (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Subring (TateAlgebra m Q) where
  carrier := {c | supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1}
  one_mem' := by show Desingularization.NonarchimedeanAnalysis.supNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
  mul_mem' {a b} ha hb := by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ 1
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs a.2) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs b.2)).trans
      (mul_le_one₀ ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hb)
  zero_mem' := by show Desingularization.NonarchimedeanAnalysis.supNorm (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_le_one
  add_mem' {a b} ha hb := by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) + (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ 1
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs a.2) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs b.2)).trans
      (max_le ha hb)
  neg_mem' {a} ha := by show Desingularization.NonarchimedeanAnalysis.supNorm (-(a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]; exact ha

open Polynomial in
theorem exists_monic_aeval_eq_zero_of_mul_mem_span {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] {s : ℕ} (b : Fin s → A)
    (f : A) (h1 : (1 : A) ∈ Submodule.span B (Set.range b))
    (hf : ∀ i, f * b i ∈ Submodule.span B (Set.range b)) : ∃ p : B[X], p.Monic ∧ aeval f p = 0 := by
  set Mo := Submodule.span B (Set.range b) with hMo
  have hfm : ∀ x ∈ Mo, f * x ∈ Mo := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
    | zero => rw [mul_zero]; exact Mo.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact Mo.add_mem hx hy
    | smul a x _ hx =>
      have : f * a • x = a • (f * x) := by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
      rw [this]; exact Mo.smul_mem a hx
  let Lf : Mo →ₗ[B] Mo :=
    { toFun := fun x => ⟨f * x, hfm x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp [mul_add])
      map_smul' := fun a x => Subtype.ext (by
        simp only [SetLike.val_smul, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]) }
  have hLf : ∀ x : Mo, ((Lf x : Mo) : A) = f * x := fun _ => rfl
  have : Module.Finite B Mo := Module.Finite.span_of_finite B (Set.finite_range b)
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero B Lf
  have key : ∀ (p : B[X]) (x : Mo), ((aeval Lf p x : Mo) : A) = aeval f p * x := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => intro x; simp [Algebra.smul_def]
    | add p₁ p₂ h₁ h₂ => intro x; rw [map_add, map_add, LinearMap.add_apply, Submodule.coe_add,
        h₁, h₂, add_mul]
    | monomial n a ih =>
      intro x
      have e1 : aeval Lf (C a * X ^ (n + 1)) = aeval Lf (C a * X ^ n) * Lf := by
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      have e2 : aeval f (C a * X ^ (n + 1)) = aeval f (C a * X ^ n) * f := by
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      rw [e1, Module.End.mul_apply, ih, hLf, e2, mul_assoc]
  refine ⟨p, hpm, ?_⟩
  have := key p ⟨1, h1⟩
  rw [hp, LinearMap.zero_apply, mul_one] at this
  exact this.symm

open Polynomial in
theorem norm_apply_le_one_of_supNorm_le_one {s : ℕ} (b : Fin s → TateAlgebra m Q) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (b i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1)
    (hspan : ∀ f : TateAlgebra m Q, ∃ c : Fin s → TateAlgebra m Q, (∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ∧
      f = ∑ i, compHom τ hτ hτR (c i) * b i)
    (q : TateAlgebra m Q →+* Q) (hqc : ∀ c ∈ unitBall m Q, ‖q (compHom τ hτ hτR c)‖ ≤ 1)
    (f : TateAlgebra m Q) (hf : Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1) : ‖q f‖ ≤ 1 := by
  classical
  set Bo : Subring (TateAlgebra m Q) := (unitBall m Q).map (compHom τ hτ hτR) with hBo
  let _ : Algebra Bo (TateAlgebra m Q) := Bo.subtype.toAlgebra
  have halg : ∀ x : Bo, algebraMap Bo (TateAlgebra m Q) x = x := fun _ => rfl
  have hmemBo : ∀ c ∈ unitBall m Q, compHom τ hτ hτR c ∈ Bo := fun c hc => ⟨c, hc, rfl⟩
  have hspanMo : ∀ g : TateAlgebra m Q, Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1 → g ∈ Submodule.span Bo (Set.range b) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := hspan g
    refine Submodule.sum_mem _ fun i _ => ?_
    have : compHom τ hτ hτR (c i) * b i = (⟨_, hmemBo (c i) ((hc i).trans hg)⟩ : Bo) • b i := by
      rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨p, hpm, hz⟩ := exists_monic_aeval_eq_zero_of_mul_mem_span b f (hspanMo 1 (by show Desingularization.NonarchimedeanAnalysis.supNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]))
    fun i => hspanMo _ ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs f.2)
        (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (b i).2)).trans (mul_le_one₀ hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (hb i)))
  have hq0 : (p.map (q.comp (algebraMap Bo (TateAlgebra m Q)))).eval (q f) = 0 := by
    rw [eval_map, ← hom_eval₂, ← aeval_def, hz, map_zero]
  refine norm_le_one_of_eval_eq_zero _ (hpm.map _) (fun i => ?_) hq0
  rw [coeff_map]
  obtain ⟨c, hc, hce⟩ := (p.coeff i).2
  rw [RingHom.comp_apply, halg, ← hce]
  exact hqc c hc

lemma norm_sub_le_max (x y : Q) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_le_supNorm_of_norm_le_one_on_unitBall (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (q : TateAlgebra m Q →+* Q)
    (hqa : ∀ a, q (algebraMap Q (TateAlgebra m Q) a) = a)
    (h1 : ∀ f : TateAlgebra m Q, Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1 → ‖q f‖ ≤ 1)
    (f : TateAlgebra m Q) : ‖q f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := by
  by_cases hf0 : f = 0
  · rw [hf0, map_zero, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hbd := FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs f.2
  have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hbd (fun h => hf0 (Subtype.ext h))
  obtain ⟨a, ha⟩ := honto _ hpos.le
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; linarith
  set g : TateAlgebra m Q := algebraMap Q (TateAlgebra m Q) a⁻¹ * f with hg_def
  have hg : Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1 := by
    have : (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = a⁻¹ • (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := by
      show ((algebraMap Q (TateAlgebra m Q) a⁻¹ : TateAlgebra m Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * f = _
      rw [coe_algebraMap, MvPowerSeries.smul_eq_C_mul]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hbd, norm_inv, ha, inv_mul_cancel₀ hpos.ne']
  have hfg : f = algebraMap Q (TateAlgebra m Q) a * g := by
    rw [hg_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
  calc ‖q f‖ = ‖q (algebraMap Q (TateAlgebra m Q) a * g)‖ := by rw [← hfg]
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * ‖q g‖ := by rw [map_mul, hqa, norm_mul, ha]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := mul_le_of_le_one_right hpos.le (h1 g hg)

theorem eq_evalTsum_of_norm_le_supNorm (q : TateAlgebra m Q →+* Q) (hqa : ∀ a, q (algebraMap Q (TateAlgebra m Q) a) = a)
    (hq : ∀ f : TateAlgebra m Q, ‖q f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) (f : TateAlgebra m Q) :
    q f = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => q ⟨MvPowerSeries.X l, FiberSystems.TranslationComposition.isRestricted_X l⟩) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := by
  set z : Fin m → Q := fun l => q ⟨MvPowerSeries.X l, FiberSystems.TranslationComposition.isRestricted_X l⟩ with hz_def
  have hz : ∀ l, ‖z l‖ ≤ 1 := fun l => (hq _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l).le
  let ιP : MvPolynomial (Fin m) Q →+* TateAlgebra m Q :=
    (MvPolynomial.coeToMvPowerSeries.ringHom).codRestrict (FiberSystems.TranslationComposition.tateAlgebra (Fin m) Q)
      (fun p => FiberSystems.TranslationComposition.isRestricted_coe p)
  have hιP : ∀ p, ((ιP p : TateAlgebra m Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = (p : MvPowerSeries (Fin m) Q) := fun _ => rfl
  have hpoly : q.comp ιP = MvPolynomial.eval z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : ιP (MvPolynomial.C a) = algebraMap Q (TateAlgebra m Q) a :=
        Subtype.ext (by rw [hιP, coe_algebraMap, MvPolynomial.coe_C])
      simp only [RingHom.coe_comp, Function.comp_apply, this, hqa, MvPolynomial.eval_C]
    · intro l
      have : ιP (MvPolynomial.X l) = ⟨MvPowerSeries.X l, FiberSystems.TranslationComposition.isRestricted_X l⟩ :=
        Subtype.ext (by rw [hιP, MvPolynomial.coe_X])
      simp only [RingHom.coe_comp, Function.comp_apply, this, MvPolynomial.eval_X, hz_def]
  refine sub_eq_zero.1 (FiberSystems.TranslationComposition.eq_zero_of_forall_norm_le_mul (B := 1) (fun ε hε => ?_))
  obtain ⟨p, hp, -⟩ := FiberSystems.TranslationComposition.exists_mvPolynomial_norm_coeff_sub_lt f.2 hε
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (hp I).le
  have e1 : q f - Desingularization.NonarchimedeanAnalysis.evalTsum z f = q (f - ιP p) - Desingularization.NonarchimedeanAnalysis.evalTsum z ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) := by
    rw [map_sub, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hz f.2 (FiberSystems.TranslationComposition.isRestricted_coe p),
      FiberSystems.TranslationComposition.evalTsum_coe, ← RingHom.comp_apply q ιP, hpoly]
    ring
  rw [e1, mul_one]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · exact (hq _).trans hle
  · exact (FiberSystems.TranslationComposition.norm_evalTsum_le hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs f.2)
      (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_coe p)))).trans hle

theorem exists_evalTsum_eq_of_root [IsAlgClosed Q] (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r)
    (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {s : ℕ} (b : Fin s → TateAlgebra m Q) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (b i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1)
    (hspan : ∀ f : TateAlgebra m Q, ∃ c : Fin s → TateAlgebra m Q,
      (∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ∧ f = ∑ i, compHom τ hτ hτR (c i) * b i)
    (Y : TateAlgebra m Q) (d : ℕ) (F : ℕ → TateAlgebra m Q)
    (hrel : Y ^ d + ∑ i ∈ Finset.range d, compHom τ hτ hτR (F i) * Y ^ i = 0)
    (hker : ∀ g : ℕ → TateAlgebra m Q, ∑ i ∈ Finset.range d, compHom τ hτ hτR (g i) * Y ^ i = 0 →
      ∀ i < d, g i = 0)
    (ω₀ : Fin m → Q) (hω : ∀ l, ‖ω₀ l‖ ≤ 1) (ρ₀ : Q)
    (hroot : ρ₀ ^ d + ∑ i ∈ Finset.range d, Desingularization.NonarchimedeanAnalysis.evalTsum ω₀ (F i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * ρ₀ ^ i = 0) :
    ∃ z : Fin m → Q, (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum z (τ l) = ω₀ l) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum z (Y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = ρ₀ := by
  set ev₀ := FiberSystems.TranslationComposition.evalTateRingHom ω₀ hω with hev₀
  have hev : ∀ a, ev₀ (algebraMap Q (TateAlgebra m Q) a) = a := fun a => by
    rw [hev₀, FiberSystems.TranslationComposition.evalTateRingHom_apply, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  obtain ⟨q, hqa, hqc, hqY⟩ := exists_lift_point_of_span_image (compHom τ hτ hτR) compHom_algebraMap ev₀ hev Y ρ₀ d F hrel hker
    hroot b (fun f => (hspan f).imp fun c h => h.2)
  have hq1 := norm_apply_le_one_of_supNorm_le_one b hb hspan q (fun c hc => by
    rw [hqc, hev₀, FiberSystems.TranslationComposition.evalTateRingHom_apply]
    exact (FiberSystems.TranslationComposition.norm_evalTsum_le hω (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs c.2)).trans hc)
  have hq := norm_le_supNorm_of_norm_le_one_on_unitBall honto q hqa hq1
  refine ⟨fun l => q ⟨MvPowerSeries.X l, FiberSystems.TranslationComposition.isRestricted_X l⟩,
    fun l => (hq _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l).le, fun l => ?_, ?_⟩
  · have e : (⟨τ l, hτR l⟩ : TateAlgebra m Q) = compHom τ hτ hτR ⟨MvPowerSeries.X l, FiberSystems.TranslationComposition.isRestricted_X l⟩ :=
      Subtype.ext (by rw [coe_compHom]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X τ l).symm)
    have := eq_evalTsum_of_norm_le_supNorm q hqa hq ⟨τ l, hτR l⟩
    rw [← this, e, hqc, hev₀, FiberSystems.TranslationComposition.evalTateRingHom_apply]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ω₀ l
  · rw [← eq_evalTsum_of_norm_le_supNorm q hqa hq Y, hqY]

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end TateAlgebraUnitBall

section BoundedSeriesHom

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (f : E →+* F)
  (hf : ∀ x, ‖f x‖ = ‖x‖)
include hf

lemma supNorm_map (c : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm (map f c) = Desingularization.NonarchimedeanAnalysis.supNorm c := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp only [coeff_map, hf]

lemma hasBoundedCoeffs_map {c : MvPowerSeries σ E} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map f c) := by
  obtain ⟨C, hC⟩ := hc; exact ⟨C, fun I => by rw [coeff_map, hf]; exact hC I⟩

lemma isRestricted_map {c : MvPowerSeries σ E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : Desingularization.NonarchimedeanAnalysis.IsRestricted (map f c) := by
  intro ε hε; simpa only [coeff_map, hf] using hc ε hε

end

lemma map_coe_mvPolynomial {E F : Type u} [NormedField E] [NormedField F] {m : ℕ} (f : E →+* F)
    (p : MvPolynomial (Fin m) E) :
    map f (p : MvPowerSeries (Fin m) E) = ((MvPolynomial.map f p : MvPolynomial (Fin m) F) :
      MvPowerSeries (Fin m) F) := by
  ext I; simp [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))

noncomputable def boundedSeriesHom (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : H := ζ ⟨f, (hO f).2 hf⟩

noncomputable def constHom : Q →+* O :=
  (MvPowerSeries.C (σ := Fin m) (R := Q)).codRestrict O (fun a => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a))

noncomputable def carrierEmbedding : Q →+* H := ζ.comp (constHom hO)

include hζ in
lemma norm_carrierEmbedding (a : Q) : ‖carrierEmbedding hO ζ a‖ = ‖a‖ := by
  rw [carrierEmbedding, RingHom.comp_apply, hζ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

include hζ in
lemma norm_boundedSeriesHom (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖boundedSeriesHom hO ζ f hf‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := hζ _

lemma boundedSeriesHom_add {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedSeriesHom hO ζ (f + g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg) = boundedSeriesHom hO ζ f hf + boundedSeriesHom hO ζ g hg := by
  rw [boundedSeriesHom, boundedSeriesHom, boundedSeriesHom, ← map_add]; rfl

lemma boundedSeriesHom_sub {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedSeriesHom hO ζ (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = boundedSeriesHom hO ζ f hf - boundedSeriesHom hO ζ g hg := by
  rw [boundedSeriesHom, boundedSeriesHom, boundedSeriesHom, ← map_sub]; rfl

lemma boundedSeriesHom_mul {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedSeriesHom hO ζ (f * g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg) = boundedSeriesHom hO ζ f hf * boundedSeriesHom hO ζ g hg := by
  rw [boundedSeriesHom, boundedSeriesHom, boundedSeriesHom, ← map_mul]; rfl

lemma boundedSeriesHom_C (a : Q) : boundedSeriesHom hO ζ (MvPowerSeries.C a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a) = carrierEmbedding hO ζ a := rfl

lemma boundedSeriesHom_congr {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : f = g) :
    boundedSeriesHom hO ζ f hf = boundedSeriesHom hO ζ g (h ▸ hf) := by subst h; rfl

include hζ in
lemma eq_of_boundedSeriesHom_eq {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g)
    (h : boundedSeriesHom hO ζ f hf = boundedSeriesHom hO ζ g hg) : f = g := by
  have h0 : boundedSeriesHom hO ζ (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = 0 := by rw [boundedSeriesHom_sub hO ζ hf hg, h, sub_self]
  have := norm_boundedSeriesHom hO ζ hζ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) this.symm)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))

noncomputable def basisSeriesImage (l : Fin m) : H := boundedSeriesHom hO ζ (τ l) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (hτR l))

include hζ hτ in
lemma norm_basisSeriesImage_le_one (l : Fin m) : ‖basisSeriesImage hO ζ hτR l‖ ≤ 1 := by
  rw [basisSeriesImage, norm_boundedSeriesHom hO ζ hζ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hτ l)

lemma boundedSeriesHom_aeval (p : MvPolynomial (Fin m) Q) :
    boundedSeriesHom hO ζ (MvPolynomial.aeval τ p) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_aeval hτR p)) =
      MvPolynomial.eval₂ (carrierEmbedding hO ζ) (basisSeriesImage hO ζ hτR) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    simp only [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rfl
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, ← hp, ← hq, ← boundedSeriesHom_add]
    exact boundedSeriesHom_congr hO ζ _ (map_add _ _ _)
  | mul_X p l hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    have := boundedSeriesHom_mul hO ζ (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_aeval hτR p))
      (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (hτR l))
    rw [basisSeriesImage, ← this]
    exact boundedSeriesHom_congr hO ζ _ (by rw [map_mul, MvPolynomial.aeval_X])

include hζ hτ in
theorem boundedSeriesHom_comp {c : MvPowerSeries (Fin m) Q} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    boundedSeriesHom hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_comp hτ hτR hc)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) c) := by
  have hw := norm_basisSeriesImage_le_one hO ζ hζ hτ hτR
  have hι := norm_carrierEmbedding hO ζ hζ
  refine sub_eq_zero.1 (FiberSystems.TranslationComposition.eq_zero_of_forall_norm_le_mul (B := 1) fun ε hε => ?_)
  obtain ⟨p, hp, -⟩ := FiberSystems.TranslationComposition.exists_mvPolynomial_norm_coeff_sub_lt hc hε
  set pp : MvPowerSeries (Fin m) Q := (p : MvPowerSeries (Fin m) Q) with hpp
  have hpr : Desingularization.NonarchimedeanAnalysis.IsRestricted pp := FiberSystems.TranslationComposition.isRestricted_coe p
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (c - pp) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (hp I).le
  have hcp : Desingularization.NonarchimedeanAnalysis.IsRestricted (c - pp) := FiberSystems.TranslationComposition.isRestricted_sub hc hpr
  have b1 := FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_comp hτ hτR hcp)
  have b2 := FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_aeval hτR p)
  have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c - pp) + MvPolynomial.aeval τ p := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← FiberSystems.TranslationComposition.comp_add hτ hcp hpr, sub_add_cancel]
  have e2 : boundedSeriesHom hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_comp hτ hτR hc)) =
      boundedSeriesHom hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c - pp)) b1 + MvPolynomial.eval₂ (carrierEmbedding hO ζ) (basisSeriesImage hO ζ hτR) p := by
    rw [boundedSeriesHom_congr hO ζ _ e1, boundedSeriesHom_add hO ζ b1 b2, boundedSeriesHom_aeval]
  have e3 : Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) c) = Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) (c - pp)) +
      MvPolynomial.eval₂ (carrierEmbedding hO ζ) (basisSeriesImage hO ζ hτR) p := by
    rw [map_sub, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hw (isRestricted_map _ hι hc) (isRestricted_map _ hι hpr), hpp,
      map_coe_mvPolynomial, FiberSystems.TranslationComposition.evalTsum_coe, MvPolynomial.eval_map]
    ring
  rw [e2, e3, add_sub_add_right_eq_sub, mul_one]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_boundedSeriesHom hO ζ hζ]
    exact (FiberSystems.TranslationComposition.supNorm_comp_le hτ (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs hcp)).trans hle
  · refine (FiberSystems.TranslationComposition.norm_evalTsum_le hw (hasBoundedCoeffs_map _ hι (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs hcp))).trans ?_
    rw [supNorm_map _ hι]; exact hle

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end BoundedSeriesHom
