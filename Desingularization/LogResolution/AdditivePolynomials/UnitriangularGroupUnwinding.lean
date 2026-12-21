module

public import Desingularization.LogResolution.AdditivePolynomials.AdditiveParameterOfNilpotent
public import Desingularization.BoundedPowerSeries.ChooseModPrime
public import Desingularization.BoundedPowerSeries.AdditiveSubstitution

@[expose] public section

section FormalOneParameterGroupUnwinding

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis Desingularization.PolydiscAutomorphisms.AdditiveSubstitution

namespace ProductExponentialBasis

lemma exists_eq_pow_of_coeff_ne_zero_of_additive (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] (f : PowerSeries κ)
    (h : Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.substXAddAlgHom κ f = Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.substXZeroAlgHom κ f + Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.substXOneAlgHom κ f) : ∀ n, PowerSeries.coeff n f ≠ 0 → ∃ e, n = p ^ e := by
  intro n hn
  by_contra hne
  push_neg at hne
  obtain ⟨h0, h1⟩ := Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.coeff_eq_zero_of_substXAddAlgHom_eq_add f h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact hn h0
  · obtain ⟨i, hi0, hin, hndvd⟩ := Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.exists_not_dvd_choose_of_ne_pow p n hpos (fun e he => hne e he)
    have := h1 n i hi0 hin
    have hc : (n.choose i : κ) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff κ p]
    exact hn ((mul_eq_zero.mp this).resolve_left hc)

lemma map_aeval_one_eq_one_of_coeff_zero_eq_one {κ : Type u} [Field κ] {M m : ℕ}
    (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin M × Fin M) κ))
    (hs0 : (σ.map (aeval fun z => (1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) z.1 z.2)).map
      (PowerSeries.coeff 0) = 1) :
    σ.map (aeval fun z => (1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) z.1 z.2) = 1 := by
  classical
  have e1 : (fun z : Fin M × Fin M => (1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) z.1 z.2) =
      ⇑(algebraMap κ (PowerSeries κ)) ∘ (fun z => (1 : Matrix (Fin M) (Fin M) κ) z.1 z.2) := by
    funext z; by_cases h : z.1 = z.2 <;> simp [Matrix.one_apply, h]
  rw [e1] at hs0 ⊢
  ext a l
  have := congrFun (congrFun hs0 a) l
  simp only [Matrix.map_apply, aeval_algebraMap_apply] at this ⊢
  rw [show (PowerSeries.coeff 0) ((algebraMap κ (PowerSeries κ)) _) = _ from PowerSeries.coeff_zero_C _] at this
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end ProductExponentialBasis

theorem notWoundOfFormalOneParameterGroup_of_invariantUnwindingFormalCurve (p : ℕ) [Fact p.Prime] (hU : InvariantUnwindingFormalCurve.{u} p) : NotWoundOfFormalOneParameterGroup.{u} p := by
  intro κ _ _ M ψ hψUT hψ0 hit
  classical
  by_cases hψ1 : ψ = 1
  · refine ⟨0, fun N _ m σ J _ _ hs0 hsne _ => ?_⟩
    subst hψ1
    exact absurd (map_aeval_one_eq_one_of_coeff_zero_eq_one σ hs0) hsne
  have hM : M ≠ 0 := by
    rintro rfl; exact hψ1 (Matrix.ext fun a => a.elim0)
  have : NeZero M := ⟨hM⟩
  let ψc : ℕ → Matrix (Fin M) (Fin M) κ := fun n => ψ.map (PowerSeries.coeff n)
  have hitc : ∀ i j : ℕ, ψc i * ψc j = ((i + j).choose i : κ) • ψc (i + j) := hit
  let S : Set (Matrix (Fin M) (Fin M) κ) := Set.range fun n : ℕ => ψc (n + 1)
  have hlev : ∀ n, 1 ≤ n → HasLevel 1 (ψc n) := by
    intro n hn a l hal
    simp only [ψc, Matrix.map_apply]
    rcases Nat.lt_or_ge (a : ℕ) l with h | h
    · rw [hψUT.2 a l h, map_zero]
    · have : a = l := Fin.ext (by omega)
      subst this; rw [hψUT.1 a, PowerSeries.coeff_one, if_neg (by omega)]
  have hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.mul_comm_of_mul_eq_choose_smul ψc hitc _ _
  have hS : ∀ x ∈ S, HasLevel 1 x ∧ x ^ p = 0 := by
    rintro _ ⟨i, rfl⟩; exact ⟨hlev _ (by omega), Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.pow_char_eq_zero_of_mul_eq_choose_smul p ψc hitc _ (by omega)⟩
  obtain ⟨N, Pent, hP⟩ := exists_additive_param_of_commute_of_pow_eq_zero S hSc hS
  let W : Submodule κ (Matrix (Fin M) (Fin M) κ) := Subalgebra.toSubmodule (Algebra.adjoin κ S) ⊓ matrixLevel 1
  let bas := Module.finBasis κ W
  have hmemW : ∀ n, n ≠ 0 → ψc n ∈ W := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨Algebra.subset_adjoin ⟨k, rfl⟩, hlev _ (by omega)⟩
  let β : Fin (Module.finrank κ W) → PowerSeries κ := fun j => PowerSeries.mk fun n =>
    if h : n = 0 then 0 else bas.repr ⟨ψc n, hmemW n h⟩ j
  have hψdec : ψ = 1 + ∑ j, β j • (bas j : Matrix (Fin M) (Fin M) κ).map (algebraMap κ (PowerSeries κ)) := by
    ext a l n
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_add, map_sum,
      smul_eq_mul]
    simp_rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_mul_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := congrFun (congrFun hψ0 a) l
      simp only [Matrix.map_apply] at this
      rw [this]
      simp only [β, PowerSeries.coeff_mk]
      by_cases h : a = l <;> simp [Matrix.one_apply, h]
    · have hn0 : n ≠ 0 := by omega
      have e1 : PowerSeries.coeff n ((1 : Matrix (Fin M) (Fin M) (PowerSeries κ)) a l) = 0 := by
        by_cases h : a = l <;> simp [Matrix.one_apply, h, PowerSeries.coeff_one, hn0]
      rw [e1, zero_add]
      simp only [β, PowerSeries.coeff_mk, dif_neg hn0]
      have h := congrArg (fun x : W => (x : Matrix (Fin M) (Fin M) κ) a l) (bas.sum_repr ⟨ψc n, hmemW n hn0⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h]; rfl
  obtain ⟨hom1, inj1, surj1⟩ := hP (PowerSeries κ)
  obtain ⟨t, ht⟩ := surj1 _ β (fun j => (bas j : Matrix (Fin M) (Fin M) κ))
    (fun j => ⟨(bas j).2.1, (bas j).2.2⟩)
  rw [← hψdec] at ht
  obtain ⟨hom2, inj2, -⟩ := hP (MvPowerSeries (Fin 2) κ)
  have hmapρ : ∀ ρ : PowerSeries κ →ₐ[κ] MvPowerSeries (Fin 2) κ,
      Pent.map (aeval fun i => ρ (t i)) = ψ.map ρ := by
    intro ρ; rw [← ht]
    refine Matrix.ext fun a l => ?_
    simp only [Matrix.map_apply]
    exact (DFunLike.congr_fun (comp_aeval t ρ) (Pent a l)).symm
  have hadd : (fun i => Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.substXAddAlgHom κ (t i)) = (fun i => Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.substXZeroAlgHom κ (t i)) + (fun i => Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.substXOneAlgHom κ (t i)) := by
    apply inj2
    rw [hom2, hmapρ, hmapρ, hmapρ, Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.map_substXAddAlgHom_eq_mul ψ hit]
  have hsupp : ∀ i n, PowerSeries.coeff n (t i) ≠ 0 → ∃ e, n = p ^ e := fun i =>
    exists_eq_pow_of_coeff_ne_zero_of_additive p (t i) (congrFun hadd i)
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hψ1
    have h00 := hom1 0 0
    rw [add_zero, ht] at h00
    exact eq_one_of_isLowerUnitriangular_of_eq_mul_self ψ hψUT h00
  obtain ⟨M₀, hM₀⟩ := hU κ N t hsupp ht0
  refine ⟨M₀, fun Nn hNn m σ J _ hStab hs0 hsne hdiv => ?_⟩
  obtain ⟨m', χ, -, -, hfac⟩ := hM₀ Nn hNn
  let fP : Fin m → Fin m → MvPolynomial (Fin N) κ := fun a l =>
    bind₁ (fun z : Fin M × Fin M => Pent z.1 z.2) (σ a l)
  have hfP : ∀ a l, aeval t (fP a l) = aeval (fun z : Fin M × Fin M => ψ z.1 z.2) (σ a l) := by
    intro a l
    have e : (fun i : Fin M × Fin M => aeval t (Pent i.1 i.2)) = fun z => ψ z.1 z.2 :=
      funext fun z => by rw [← ht]; rfl
    simp only [fP]; rw [aeval_bind₁, e]
  choose f' hf' using fun a l => (hfac (fP a l) (by
    intro n hn; rw [hfP] at hn; exact hdiv a l n hn)).exists
  let Ψ : MvPolynomial (Fin m') κ →ₐ[κ] PowerSeries κ := aeval fun l => additivePolyEval p (χ l) t
  have hΨinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    have hdiv0 : ∀ n, PowerSeries.coeff n (aeval t (0 : MvPolynomial (Fin N) κ)) ≠ 0 → p ^ Nn ∣ n := by
      intro n hn; simp at hn
    exact (hfac 0 hdiv0).unique (by rw [map_zero]; exact hQ.symm) (by rw [map_zero, map_zero])
  let f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m') κ) := Matrix.of f'
  have hsf : σ.map (aeval fun z : Fin M × Fin M => ψ z.1 z.2) = f.map Ψ := by
    ext a l
    simp only [Matrix.map_apply, f, Matrix.of_apply]
    rw [← hfP, hf' a l]
  have hst : MemUnitriangularStabilizer C J f := by
    refine memUnitriangularStabilizer_C_of_injective J Ψ hΨinj f ?_
    rw [← hsf]; exact hStab
  have hconst : ∀ i, PowerSeries.constantCoeff (t i) = 0 := fun i => by
    by_contra h
    obtain ⟨e, he⟩ := hsupp i 0 (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    exact absurd he (pow_pos (Fact.out : p.Prime).pos e).ne
  have hcc : (PowerSeries.constantCoeff).comp (Ψ : MvPolynomial (Fin m') κ →+* PowerSeries κ) = eval 0 := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun l => ?_)
    · simp [Ψ]
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, Ψ, aeval_X, eval_X, Pi.zero_apply]
      unfold additivePolyEval
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.sum_def, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [map_mul, map_pow, hconst i, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero), mul_zero]
  have h0 : f.map (eval 0) = 1 := by
    rw [hsf] at hs0
    ext a l
    have := congrFun (congrFun hs0 a) l
    simp only [Matrix.map_apply] at this ⊢
    have hc := DFunLike.congr_fun hcc (f a l)
    rw [RingHom.comp_apply] at hc
    rw [← hc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact this
  have hne : f ≠ 1 := by
    intro h; apply hsne
    rw [hsf, h]
    ext a l
    by_cases ha : a = l <;> simp [Matrix.one_apply, ha]
  exact not_isWound_of_memUnitriangularStabilizer J f hst h0 hne

end Desingularization.LogResolution.AnalyticFrames

end FormalOneParameterGroupUnwinding

section UnitriangularGroupUnwinding

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis Desingularization.PolydiscAutomorphisms.AdditiveSubstitution

theorem notWoundOfUnitriangularGroup_of_invariantAddSubgroup (p : ℕ) [Fact p.Prime] (hU : InvariantUnwindingAddSubgroup.{u} p) : NotWoundOfUnitriangularGroup.{u} p := by
  intro κ _ _ M Γ hΓ hinf
  classical
  have hM : M ≠ 0 := by
    rintro rfl; exact hinf (Set.toFinite _)
  have : NeZero M := ⟨hM⟩
  have : Infinite κ := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hinf (Set.toFinite _)
  obtain ⟨E₀, hE₀Γ, hE₀inf, hE₀c, hE₀p⟩ := exists_infinite_elementary_abelian_subset_generalLinearGroup Γ hΓ p hinf
  obtain ⟨N, E, P, hEadd, hE0, hEinj, hEsurj, hEP⟩ := exists_injective_polynomial_hom_of_commute_unitriangular (p := p)
    ((fun g : GL (Fin M) κ => (g : Matrix (Fin M) (Fin M) κ)) '' E₀)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← Units.val_mul, ← Units.val_mul, hE₀c x hx y hy])
    (by rintro _ ⟨x, hx, rfl⟩; exact hΓ x (hE₀Γ hx))
    (by rintro _ ⟨x, hx, rfl⟩; rw [← Units.val_pow_eq_pow_val, hE₀p x hx, Units.val_one])
  have hEneg : ∀ t (g : GL (Fin M) κ), (g : Matrix (Fin M) (Fin M) κ) = E t →
      ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) = E (-t) := by
    intro t g hg
    have h1 : E (-t) * E t = 1 := by rw [← hEadd, neg_add_cancel, hE0]
    calc ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)
        = (E (-t) * E t) * ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) := by rw [h1, one_mul]
      _ = E (-t) * ((g : Matrix (Fin M) (Fin M) κ) * ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)) := by
          rw [hg, mul_assoc]
      _ = E (-t) := by rw [Units.mul_inv, mul_one]
  let H : AddSubgroup (Fin N → κ) :=
    { carrier := {t | ∃ g ∈ Γ, (g : Matrix (Fin M) (Fin M) κ) = E t}
      add_mem' := by
        rintro t t' ⟨g, hg, hgt⟩ ⟨g', hg', hgt'⟩
        exact ⟨g * g', Γ.mul_mem hg hg', by rw [Units.val_mul, hgt, hgt', hEadd]⟩
      zero_mem' := ⟨1, Γ.one_mem, by rw [hE0]; rfl⟩
      neg_mem' := by
        rintro t ⟨g, hg, hgt⟩
        exact ⟨g⁻¹, Γ.inv_mem hg, hEneg t g hgt⟩ }
  let gl : (Fin N → κ) → GL (Fin M) κ := fun t =>
    if h : ∃ g ∈ Γ, (g : Matrix (Fin M) (Fin M) κ) = E t then h.choose else 1
  have hgl : ∀ t ∈ H, gl t ∈ Γ ∧ (gl t : Matrix (Fin M) (Fin M) κ) = E t := by
    intro t ht
    have : gl t = (show ∃ g ∈ Γ, (g : Matrix (Fin M) (Fin M) κ) = E t from ht).choose := dif_pos ht
    rw [this]; exact ht.choose_spec
  have hgl_add : ∀ t ∈ H, ∀ t' ∈ H, gl (t + t') = gl t * gl t' := fun t ht t' ht' =>
    Units.ext (by rw [(hgl _ (H.add_mem ht ht')).2, Units.val_mul, (hgl t ht).2, (hgl t' ht').2, hEadd])
  have hgl0 : gl 0 = 1 := Units.ext (by rw [(hgl 0 H.zero_mem).2, hE0]; rfl)
  have hgl_inj : Set.InjOn gl (H : Set (Fin N → κ)) := fun t ht t' ht' h =>
    hEinj (by rw [← (hgl t ht).2, ← (hgl t' ht').2, h])
  have hHinf : (H : Set (Fin N → κ)).Infinite := by
    let φ : GL (Fin M) κ → (Fin N → κ) := fun g =>
      if h : ∃ t, E t = (g : Matrix (Fin M) (Fin M) κ) then h.choose else 0
    have hφ : ∀ g ∈ E₀, E (φ g) = (g : Matrix (Fin M) (Fin M) κ) := by
      intro g hg
      have h := hEsurj _ ⟨g, hg, rfl⟩
      have : φ g = h.choose := dif_pos h
      rw [this]; exact h.choose_spec
    refine Set.infinite_of_injOn_mapsTo (f := φ) (fun g hg g' hg' h => Units.ext ?_) ?_ hE₀inf
    · rw [← hφ g hg, ← hφ g' hg', h]
    · intro g hg; exact ⟨g, hE₀Γ hg, (hφ g hg).symm⟩
  obtain ⟨H₀, hH₀H, hH₀fin, hU'⟩ := hU κ N H hHinf
  refine ⟨(hH₀fin.image gl).toFinset, ?_, ?_⟩
  · intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    obtain ⟨t, ht, rfl⟩ := hg
    exact (hgl t (hH₀H ht)).1
  · intro m σ J s _ hStab hmul hG₀ hker
    have hs1 : s 1 = 1 := eq_one_of_isLowerUnitriangular_of_eq_mul_self _ (hStab 1 Γ.one_mem).1 (by
      have := hmul 1 Γ.one_mem 1 Γ.one_mem; rwa [one_mul] at this)
    have hsmul : ∀ t ∈ H, ∀ t' ∈ H, s (gl (t + t')) = s (gl t) * s (gl t') := fun t ht t' ht' => by
      rw [hgl_add t ht t' ht']; exact hmul _ (hgl t ht).1 _ (hgl t' ht').1
    let G₁ : AddSubgroup (Fin N → κ) :=
      { carrier := {t | t ∈ H ∧ s (gl t) = 1}
        add_mem' := by
          rintro t t' ⟨ht, hs⟩ ⟨ht', hs'⟩
          exact ⟨H.add_mem ht ht', by rw [hsmul t ht t' ht', hs, hs', one_mul]⟩
        zero_mem' := ⟨H.zero_mem, by rw [hgl0]; exact hs1⟩
        neg_mem' := by
          rintro t ⟨ht, hs⟩
          refine ⟨H.neg_mem ht, ?_⟩
          have := hsmul (-t) (H.neg_mem ht) t ht
          rw [neg_add_cancel, hgl0, hs1, hs, mul_one] at this
          exact this.symm }
    have hH₀G₁ : H₀ ≤ G₁ := fun t ht => ⟨hH₀H ht, hG₀ _ (by
      rw [Set.Finite.mem_toFinset]; exact ⟨t, ht, rfl⟩)⟩
    have hG₁H : G₁ ≤ H := fun t ht => ht.1
    have hG₁fin : (G₁ : Set (Fin N → κ)).Finite := by
      refine Set.Finite.of_finite_image (f := gl) (hker.subset ?_) (hgl_inj.mono fun t ht => ht.1)
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(hgl t ht.1).1, ht.2⟩
    obtain ⟨m', χ, -, -, hfac⟩ := hU' G₁ hH₀G₁ hG₁H hG₁fin
    let fP : Fin m → Fin m → MvPolynomial (Fin N) κ := fun a l =>
      bind₁ (fun z : Fin M × Fin M => P z.1 z.2) (σ a l)
    have hfP : ∀ t ∈ H, ∀ a l, eval t (fP a l) = s (gl t) a l := by
      intro t ht a l
      have h := aeval_bind₁ (R := κ) t (fun z : Fin M × Fin M => P z.1 z.2) (σ a l)
      show aeval t (bind₁ (fun z : Fin M × Fin M => P z.1 z.2) (σ a l)) =
        (σ.map (eval fun z => ((gl t : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) z.1 z.2)) a l
      have e : (fun i : Fin M × Fin M => aeval t (P i.1 i.2)) = fun z => E t z.1 z.2 :=
        funext fun z => by rw [hEP]; rfl
      rw [h, Matrix.map_apply, (hgl t ht).2, e]; rfl
    have hinv : ∀ a l, ∀ z ∈ H, ∀ e ∈ G₁, eval (z + e) (fP a l) = eval z (fP a l) := by
      intro a l z hz e he
      rw [hfP _ (H.add_mem hz (hG₁H he)), hfP z hz, hsmul z hz e (hG₁H he), he.2, mul_one]
    choose F' hF' using fun a l => (hfac (fP a l) (hinv a l)).exists
    let f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m') κ) := Matrix.of F'
    have hfz : ∀ z ∈ H, f.map (eval fun l => additivePolyEval p (χ l) z) = s (gl z) := by
      intro z hz; ext a l
      simp only [Matrix.map_apply, f, Matrix.of_apply]
      rw [← hF' a l z hz, hfP z hz]
    let D : Set (Fin m' → κ) := {y | ∃ z ∈ H, y = fun l => additivePolyEval p (χ l) z}
    have hD : ∀ Q : MvPolynomial (Fin m') κ, (∀ y ∈ D, eval y Q = 0) → Q = 0 := by
      intro Q hQ
      exact (hfac 0 (fun z _ e _ => by simp)).unique (fun z hz => by rw [map_zero, hQ _ ⟨z, hz, rfl⟩])
        (fun z hz => by simp)
    have hst : MemUnitriangularStabilizer C J f := memUnitriangularStabilizer_C_of_dense J D hD f (by
      rintro y ⟨z, hz, rfl⟩; rw [hfz z hz]; exact hStab _ (hgl z hz).1)
    have h0 : f.map (eval 0) = 1 := by
      have e : (fun l => additivePolyEval p (χ l) (0 : Fin N → κ)) = 0 := funext fun l => additivePolyEval_zero p (χ l)
      have := hfz 0 H.zero_mem
      rw [e, hgl0, hs1] at this
      exact this
    have hne : f ≠ 1 := by
      intro hf1
      apply hHinf
      refine hG₁fin.subset fun z hz => ⟨hz, ?_⟩
      rw [← hfz z hz, hf1]
      ext a l
      by_cases h : a = l <;> simp [Matrix.one_apply, h]
    exact not_isWound_of_memUnitriangularStabilizer_of_infinite J f hst h0 hne

theorem notWoundOfFormalOneParameterGroup_of_invariantUnwinding (p : ℕ) [Fact p.Prime] (hU : InvariantUnwindingFormalCurve.{u} p) : NotWoundOfFormalOneParameterGroup.{u} p :=
  notWoundOfFormalOneParameterGroup_of_invariantUnwindingFormalCurve p hU

end Desingularization.LogResolution.AnalyticFrames

end UnitriangularGroupUnwinding
