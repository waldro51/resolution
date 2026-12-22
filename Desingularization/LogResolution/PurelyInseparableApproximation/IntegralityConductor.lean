module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
public import Desingularization.NoetherNormalization.WeightedMonomialSpan
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

section NormContracting

universe u
namespace Desingularization.LogResolution.DeckTransformations.NormContracting

variable {E : Type u} [NormedField E] [IsUltrametricDist E] (K' : Subfield E)

def IsNormContracting (f : E →ₗ.[K'] K') : Prop := ∀ x : f.domain, ‖(f x : E)‖ ≤ ‖(x : E)‖

theorem exists_upperBound_isNormContracting (c : Set (E →ₗ.[K'] K')) (hcs : c ⊆ {f | IsNormContracting K' f}) (hch : IsChain (· ≤ ·) c)
    (y : E →ₗ.[K'] K') (hy : y ∈ c) : ∃ ub ∈ {f | IsNormContracting K' f}, ∀ z ∈ c, z ≤ ub := by
  have cne : c.Nonempty := ⟨y, hy⟩
  have hcd : DirectedOn (· ≤ ·) c := hch.directedOn
  refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
  rintro ⟨x, hx⟩
  have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
    directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
  rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
  have hle : f ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hfc
  have h2 := hcs hfc ⟨x, hfx⟩
  rw [hle.2 (x := ⟨x, hfx⟩) (y := ⟨x, hx⟩) rfl] at h2
  exact h2

theorem exists_norm_sub_le_of_sphericallyComplete (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (f : E →ₗ.[K'] K') (hf : IsNormContracting K' f) (x : E) :
    ∃ t : K', ∀ u : f.domain, ‖(t : E) - (f u : E)‖ ≤ ‖x - u‖ := by
  let S : Set (K' × ℝ) := Set.range fun u : f.domain => (f u, ‖x - u‖)
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  have hpair : ∀ a ∈ S, ∀ b ∈ S,
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
    have hd : ‖(f u : E) - (f u' : E)‖ ≤ max ‖x - u‖ ‖x - u'‖ := by
      have h1 : (f u : E) - (f u' : E) = (f (u - u') : E) := by
        show _ = ((f.toFun (u - u') : K') : E); rw [map_sub]; rfl
      rw [h1]
      refine (hf (u - u')).trans ?_
      have : ((u - u' : f.domain) : E) = (x - u') - (x - u) := by
        rw [Submodule.coe_sub]; ring
      rw [this, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg, max_comm]
    rcases le_total ‖x - u'‖ ‖x - u‖ with h | h
    · refine ⟨f u', ?_, Metric.mem_closedBall_self (norm_nonneg _)⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_comm, dist_eq_norm]
      exact hd.trans (max_le le_rfl h)
    · refine ⟨f u, Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      exact hd.trans (max_le h le_rfl)
  obtain ⟨t, ht⟩ := hK S hne hpair
  refine ⟨t, fun u => ?_⟩
  have := Set.mem_iInter₂.mp ht _ ⟨u, rfl⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at this
  exact this

theorem isNormContracting_supSpanSingleton (f : E →ₗ.[K'] K') (hf : IsNormContracting K' f) (x : E) (hx : x ∉ f.domain) (t : K')
    (ht : ∀ u : f.domain, ‖(t : E) - (f u : E)‖ ≤ ‖x - u‖) :
    IsNormContracting K' (f.supSpanSingleton x t hx) := by
  rintro ⟨z, hz⟩
  have hz' : z ∈ f.domain ⊔ K' ∙ x := by
    rw [← LinearPMap.domain_supSpanSingleton f x t hx]; exact hz
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [LinearPMap.supSpanSingleton_apply_mk f x t hx u hu c]
  show ‖(f ⟨u, hu⟩ : E) + (c : E) * (t : E)‖ ≤ ‖u + (c : E) * x‖
  by_cases hc : c = 0
  · subst hc; simpa using hf ⟨u, hu⟩
  have hC : (c : E) ≠ 0 := by simpa using hc
  have hm : -c⁻¹ • u ∈ f.domain := f.domain.smul_mem _ hu
  have h1 := ht ⟨-c⁻¹ • u, hm⟩
  have e1 : (f ⟨-c⁻¹ • u, hm⟩ : E) = -(c : E)⁻¹ * (f ⟨u, hu⟩ : E) := by
    have : (⟨-c⁻¹ • u, hm⟩ : f.domain) = (-c⁻¹) • ⟨u, hu⟩ := rfl
    rw [this, LinearPMap.map_smul]
    simp [smul_eq_mul]
  have e2 : ((⟨-c⁻¹ • u, hm⟩ : f.domain) : E) = -(c : E)⁻¹ * u := by
    show -c⁻¹ • u = _
    rw [Algebra.smul_def]; simp; left; rfl
  rw [e1, e2] at h1
  have e3 : (f ⟨u, hu⟩ : E) + (c : E) * (t : E)
      = (c : E) * ((t : E) - -(c : E)⁻¹ * (f ⟨u, hu⟩ : E)) := by
    field_simp; ring
  have e4 : u + (c : E) * x = (c : E) * (x - -(c : E)⁻¹ * u) := by field_simp; ring
  rw [e3, e4, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

end Desingularization.LogResolution.DeckTransformations.NormContracting

end NormContracting

section TranscendentalAdjoin

universe u
namespace Desingularization.LogResolution.DeckTransformations.NormContracting

open Polynomial IntermediateField

theorem mem_bot_of_isAlgebraic_of_mem_adjoin_transcendental {G A : Type u} [Field G] [Field A] [Algebra G A] {γ x : A}
    (hγ : Transcendental G γ) (hx : IsAlgebraic G x) (hmem : x ∈ G⟮γ⟯) :
    x ∈ (⊥ : IntermediateField G A) := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff _ _).mp hmem
  by_contra hne
  have hs : s ≠ 0 := by
    rintro rfl; apply hne; rw [hrs]; simp
  have hsγ : aeval γ s ≠ 0 := fun h => hγ ⟨s, hs, h⟩
  have hxC : x ∈ algebraicClosure G A := hx.isIntegral
  let R : (algebraicClosure G A)[X] :=
    r.map (algebraMap G _) - Polynomial.C (⟨x, hxC⟩ : algebraicClosure G A) * s.map (algebraMap G _)
  apply hγ.algebraicClosure
  refine ⟨R, ?_, ?_⟩
  · intro hR
    obtain ⟨i, hi⟩ : ∃ i, s.coeff i ≠ 0 := ⟨s.natDegree, by simpa using hs⟩
    have h0 := congrArg (fun q => ((q.coeff i : algebraicClosure G A) : A)) hR
    simp only [R, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at h0
    have h1 : algebraMap G A (r.coeff i) - x * algebraMap G A (s.coeff i) = 0 := h0
    apply hne
    rw [mem_bot]
    refine ⟨r.coeff i / s.coeff i, ?_⟩
    have hsi : algebraMap G A (s.coeff i) ≠ 0 := by simpa using hi
    rw [map_div₀]; field_simp; linear_combination h1
  · simp only [R, map_sub, map_mul, aeval_map_algebraMap, aeval_C]
    show aeval γ r - x * aeval γ s = 0
    rw [hrs]; field_simp; ring

variable (p : ℕ) [Fact p.Prime]

theorem exists_not_mem_adjoin_pow_pow {G A : Type u} [Field G] [Field A] [Algebra G A] [CharP G p] {x : A}
    (hx : ∃ n, x ^ p ^ n ∈ (algebraMap G A).range) (hxb : x ∉ (⊥ : IntermediateField G A))
    (γ : A) : ∃ M, x ∉ G⟮γ ^ p ^ M⟯ := by
  have : ExpChar G p := .prime (Fact.out)
  have hxp : x ∈ perfectClosure G A := (mem_perfectClosure_iff_pow_mem p).mpr hx
  by_cases hγ : IsAlgebraic G γ
  · have hint := hγ.isIntegral
    obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible (p := p)
      (minpoly.irreducible hint) (Fact.out : p.Prime).ne_zero
    have hroot : aeval (γ ^ p ^ n) g = 0 := by
      rw [← expand_aeval, hgf, minpoly.aeval]
    have hsep : IsSeparable G (γ ^ p ^ n) := hg.of_dvd (minpoly.dvd G _ hroot)
    refine ⟨n, fun hmem => hxb ?_⟩
    have hle : G⟮γ ^ p ^ n⟯ ≤ separableClosure G A :=
      adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hsep)
    rw [← separableClosure_inf_perfectClosure G A]
    exact ⟨hle hmem, hxp⟩
  · refine ⟨0, fun hmem => hxb ?_⟩
    rw [pow_zero, pow_one] at hmem
    obtain ⟨n, a, ha⟩ := hx
    have hxa : IsAlgebraic G x := by
      refine ⟨X ^ p ^ n - Polynomial.C a, X_pow_sub_C_ne_zero
        (pow_pos (Fact.out : p.Prime).pos n) a, ?_⟩
      simp [ha]
    exact mem_bot_of_isAlgebraic_of_mem_adjoin_transcendental hγ hxa hmem

variable {p}

theorem exists_not_mem_sup_adjoin_range_pow_pow {k₀ A : Type u} [Field k₀] [Field A] [Algebra k₀ A] [CharP A p] (x : A) :
    ∀ (m : ℕ) (F : IntermediateField k₀ A), (∃ e, x ^ p ^ e ∈ F) → x ∉ F → ∀ β : Fin m → A,
      ∃ M, x ∉ F ⊔ IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ M) := by
  intro m
  induction m with
  | zero => intro F _ hxF β; refine ⟨0, ?_⟩; simpa using hxF
  | succ m ih =>
    intro F he hxF β
    have : CharP F p := (RingHom.charP_iff_charP (algebraMap F A) p).mpr inferInstance
    obtain ⟨e, he⟩ := he
    obtain ⟨M₁, hM₁⟩ := exists_not_mem_adjoin_pow_pow p (G := F) (x := x) ⟨e, ⟨⟨_, he⟩, rfl⟩⟩
      (by rw [mem_bot]; rintro ⟨y, hy⟩; apply hxF; rw [← hy]; exact y.2) (β 0)
    have hG : x ∉ F ⊔ IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁} := by
      rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars]; exact hM₁
    obtain ⟨M₂, hM₂⟩ := ih _ ⟨e, (le_sup_left : F ≤ _) he⟩ hG (fun j : Fin m => β j.succ)
    have aux : ∀ z ∈ Set.range (fun i => β i ^ p ^ (M₁ + M₂)), z ∈ ((F ⊔ IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁}) ⊔
          IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂)) := by
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero =>
        have h : (β 0 ^ p ^ M₁) ^ p ^ M₂ = β 0 ^ p ^ (M₁ + M₂) := by rw [← pow_mul, ← pow_add]
        beta_reduce
        rw [← h]
        exact (le_sup_left : _ ≤ _ ⊔ IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂))
          ((le_sup_right : IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁} ≤ F ⊔ _)
            (pow_mem (subset_adjoin _ _ (Set.mem_singleton _)) _))
      | succ j =>
        have h : (β j.succ ^ p ^ M₂) ^ p ^ M₁ = β j.succ ^ p ^ (M₁ + M₂) := by
          rw [← pow_mul, ← pow_add, add_comm]
        beta_reduce
        rw [← h]
        exact (le_sup_right : IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂) ≤ _)
          (pow_mem (subset_adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂) ⟨j, rfl⟩) _)
    refine ⟨M₁ + M₂, fun hmem => hM₂ ?_⟩
    have hle : F ⊔ IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ (M₁ + M₂)) ≤
        (F ⊔ IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁}) ⊔
          IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂) := by
      refine sup_le (le_sup_left.trans le_sup_left) ?_
      rw [adjoin_le_iff]
      intro z hz
      exact aux z hz
    exact hle hmem

end Desingularization.LogResolution.DeckTransformations.NormContracting

end TranscendentalAdjoin

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormContracting

variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] (A₀ : Subalgebra κ A) {N : ℕ}

theorem isIntegral_smul (c : κ) {x : A} (h : IsIntegral A₀ x) : IsIntegral A₀ (c • x) := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply κ A₀ A]
  exact isIntegral_algebraMap.mul h

theorem isIntegral_of_mem {x : A} (hx : x ∈ A₀) : IsIntegral A₀ x :=
  isIntegral_algebraMap (R := A₀) (A := A) (x := ⟨x, hx⟩)

theorem isIntegral_map_algEquiv (g : A ≃ₐ[κ] A) (hg : ∀ x ∈ A₀, g x ∈ A₀) {x : A} (h : IsIntegral A₀ x) :
    IsIntegral A₀ (g x) := by
  let φ : A₀ →+* A₀ :=
    { toFun := fun y => ⟨g y, hg y y.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  exact IsIntegral.map_of_comp_eq φ g.toAlgHom.toRingHom (RingHom.ext fun y => rfl) h

theorem isIntegral_mul_of_mem_span {S : Set A} {y x : A} (hx : x ∈ Submodule.span κ S)
    (h : ∀ z ∈ S, IsIntegral A₀ (z * y)) : IsIntegral A₀ (x * y) := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simpa using (isIntegral_zero : IsIntegral A₀ (0 : A))
  | add z w _ _ hz hw => rw [add_mul]; exact hz.add hw
  | smul c z _ hz => rw [smul_mul_assoc]; exact isIntegral_smul A₀ c hz

def integralityConductor (a : Fin N → A) : Submodule κ A where
  carrier := {d | d ∈ A₀ ∧ ∀ s, IsIntegral A₀ (a s * d)}
  zero_mem' := ⟨A₀.zero_mem, fun s => by simpa using (isIntegral_zero : IsIntegral A₀ (0 : A))⟩
  add_mem' := fun hx hy => ⟨A₀.add_mem hx.1 hy.1, fun s => by
    rw [mul_add]; exact (hx.2 s).add (hy.2 s)⟩
  smul_mem' := fun c x hx => ⟨A₀.smul_mem hx.1 c, fun s => by
    rw [mul_smul_comm]; exact isIntegral_smul A₀ c (hx.2 s)⟩

theorem map_mem_integralityConductor (a : Fin N → A) (g : A ≃ₐ[κ] A) (hg : ∀ x ∈ A₀, g x ∈ A₀)
    (hgs : ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) {d : A}
    (hd : d ∈ integralityConductor A₀ a) : g d ∈ integralityConductor A₀ a := by
  refine ⟨hg d hd.1, fun s => ?_⟩
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have e : a s * g d = g (a s * d) - (g (a s) - a s) * g d := by rw [map_mul]; ring
    rw [e]
    refine (isIntegral_map_algEquiv A₀ g hg (hd.2 s)).sub (isIntegral_mul_of_mem_span A₀ (hgs s) ?_)
    rintro _ ⟨s', hs', rfl⟩
    exact ih s' hs'

end Desingularization.LogResolution.DeckTransformations.NormContracting

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.NormContracting Desingularization.FiniteGeneration.WeightedMonomialSpan

theorem finiteOfUnipotentAction : FiniteOfUnipotentAction.{u} := by
  intro κ A _ _ _ _ Γ N a A₀ hadj hgen hfix hA₀ halg
  classical
  have hst : ∀ g ∈ (Γ : Set (A ≃ₐ[κ] A)), ∀ x ∈ integralityConductor A₀ a, g x ∈ integralityConductor A₀ a :=
    fun g hg x hx => map_mem_integralityConductor A₀ a g (hA₀ g hg) (hgen g hg) hx
  have hne : ∃ d ∈ integralityConductor A₀ a, d ≠ 0 := by
    choose y hy0 hyi using fun s => (halg (a s)).exists_integral_multiple
    refine ⟨∏ s, (y s : A), ⟨A₀.prod_mem fun s _ => (y s).2, fun s => ?_⟩, ?_⟩
    · rw [← Finset.mul_prod_erase Finset.univ (fun t => (y t : A)) (Finset.mem_univ s), ← mul_assoc]
      have e : a s * (y s : A) = y s • a s := by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rw [e]
      exact (hyi s).mul (isIntegral_of_mem A₀ (A₀.prod_mem fun t _ => (y t).2))
    · exact Finset.prod_ne_zero_iff.mpr fun s _ => by simpa using hy0 s
  obtain ⟨d, hd, hd0, hfixd⟩ := Desingularization.FiniteGeneration.WeightedMonomialSpan.exists_ne_zero_forall_eq_of_invariant_submodule a Γ (fun g hg => hgen g hg) hadj _ hne hst
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (hfix _ hfixd)
  have hc : c ≠ 0 := by rintro rfl; simp at hd0
  have hint : ∀ s, IsIntegral A₀ (a s) := fun s => by
    have := (hd.2 s).mul (isIntegral_of_mem A₀ (A₀.algebraMap_mem c⁻¹))
    rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one] at this
  have hadj' : Algebra.adjoin A₀ (Set.range a) = ⊤ := by
    rw [eq_top_iff]; intro x hxt; clear hxt
    have hx : x ∈ Algebra.adjoin κ (Set.range a) := hadj ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply κ A₀ A]; exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have fg := fg_adjoin_of_finite (Set.finite_range a) (by rintro _ ⟨s, rfl⟩; exact hint s)
  rw [hadj', Algebra.top_toSubmodule] at fg
  exact ⟨fg⟩

theorem existsNormOneRetraction : ExistsNormOneRetraction.{u} := by
  intro E _ _ K' hK
  have h1 : (1 : E) ≠ 0 := one_ne_zero
  let p₀ : E →ₗ.[K'] K' := LinearPMap.mkSpanSingleton (K := K') (1 : E) (1 : K') h1
  have hp₀ : ∀ c : K', ∀ h, p₀ ⟨c • (1 : E), h⟩ = c := by
    intro c h; rw [LinearPMap.mkSpanSingleton'_apply]; simp
  have hc₀ : NormContracting.IsNormContracting K' p₀ := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [hp₀ c hz]
    show ‖(c : E)‖ ≤ ‖c • (1 : E)‖
    rw [Algebra.smul_def, mul_one]; exact le_rfl
  obtain ⟨q, hpq, hq⟩ := zorn_le_nonempty₀ {f : E →ₗ.[K'] K' | NormContracting.IsNormContracting K' f}
    (fun c hcs hch y hy => NormContracting.exists_upperBound_isNormContracting K' c hcs hch y hy) p₀ hc₀
  have htop : q.domain = ⊤ := by
    by_contra hne
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
    obtain ⟨t, ht⟩ := NormContracting.exists_norm_sub_le_of_sphericallyComplete K' hK q hq.1 x
    have hc := NormContracting.isNormContracting_supSpanSingleton K' q hq.1 x hx t ht
    have hle : q ≤ q.supSpanSingleton x t hx := LinearPMap.left_le_sup _ _ _
    exact hx ((hq.2 hc hle).1 (show x ∈ (q.supSpanSingleton x t hx).domain from
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  refine ⟨q.toFun.comp (LinearEquiv.ofTop _ htop).symm.toLinearMap, fun c => ?_, fun x => ?_⟩
  · show q ((LinearEquiv.ofTop _ htop).symm (c : E)) = c
    rw [LinearEquiv.ofTop_symm_apply]
    have hmem : c • (1 : E) ∈ p₀.domain := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    rw [← hpq.2 (x := ⟨c • (1 : E), hmem⟩) (y := ⟨(c : E), by rw [htop]; trivial⟩)
      (by show c • (1 : E) = (c : E); rw [Algebra.smul_def, mul_one]; rfl), hp₀]
  · exact hq.1 ((LinearEquiv.ofTop _ htop).symm x)

theorem radicialMemFrobeniusAdjoinIsConstant {p : ℕ} [Fact p.Prime] : RadicialMemFrobeniusAdjoinIsConstant.{u} p := by
  intro k₀ A _ _ _ _ _ x hx hall
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k₀ A).injective p
  by_contra hxb
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k₀ A
  let β : Fin s.card → A := fun i => (s.equivFin.symm i : A)
  obtain ⟨e, he⟩ := hx
  obtain ⟨M, hM⟩ := NormContracting.exists_not_mem_sup_adjoin_range_pow_pow x s.card ⊥ ⟨e, he⟩ hxb β
  apply hM
  have key : ∀ a : A, a ^ p ^ M ∈ (⊥ : IntermediateField k₀ A) ⊔
      IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ M) := by
    intro a
    have ha : a ∈ IntermediateField.adjoin k₀ (s : Set A) := hs ▸ IntermediateField.mem_top
    induction ha using IntermediateField.adjoin_induction with
    | mem y hy =>
      apply (le_sup_right : IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ M) ≤ _)
      apply IntermediateField.subset_adjoin
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [β]⟩
    | algebraMap c => rw [← map_pow]; exact IntermediateField.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [add_pow_char_pow]; exact add_mem hy hz
    | inv y _ hy => rw [inv_pow]; exact inv_mem hy
    | mul y z _ _ hy hz => rw [mul_pow]; exact mul_mem hy hz
  exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨a, rfl⟩; exact key a)) (hall M)

end Desingularization.LogResolution.DeckTransformations
