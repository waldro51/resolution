module

public import Desingularization.LogResolution.AdditivePolynomials.EntrywiseBaseChange
public import Desingularization.BoundedPowerSeries.ChooseModPrime
public import Desingularization.BoundedPowerSeries.AdditiveSubstitution
public import Mathlib.RingTheory.MvPolynomial.Tower

@[expose] public section

section AdditiveParameterOfNilpotent

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

open scoped IsMulCommutative in
theorem exists_additive_param_of_commute_of_pow_eq_zero [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ))
    (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hS : ∀ x ∈ S, HasLevel 1 x ∧ x ^ p = 0) :
    ∃ (N : ℕ) (Pent : Matrix (Fin M) (Fin M) (MvPolynomial (Fin N) κ)),
      ∀ (B : Type u) [CommRing B] [Algebra κ B],
        (∀ t t' : Fin N → B, Pent.map (aeval (t + t')) = Pent.map (aeval t) * Pent.map (aeval t')) ∧
        (∀ t t' : Fin N → B, Pent.map (aeval t) = Pent.map (aeval t') → t = t') ∧
        ∀ (n : ℕ) (β : Fin n → B) (w : Fin n → Matrix (Fin M) (Fin M) κ),
          (∀ j, w j ∈ Algebra.adjoin κ S ∧ HasLevel 1 (w j)) →
          ∃ t : Fin N → B, Pent.map (aeval t) = 1 + ∑ j, β j • (w j).map (algebraMap κ B) := by
  classical
  have hS' : ∀ x ∈ S, HasLevel 0 x ∧ ∃ c : κ, (∀ a, x a a = c) ∧ x ^ p = c ^ p • 1 := fun x hx =>
    ⟨(hS x hx).1.mono (by omega), 0, fun a => (hS x hx).1 a a (by omega),
      by rw [(hS x hx).2, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]⟩
  have hpz : ∀ x ∈ Algebra.adjoin κ S, HasLevel 1 x → x ^ p = 0 := by
    intro x hx h1
    obtain ⟨-, c, hc, hcp⟩ := hasLevel_zero_and_pow_eq_smul_one_of_mem_adjoin S hSc hS' hx
    have a0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
    have : c = 0 := by rw [← hc a0]; exact h1 a0 a0 (by omega)
    rw [hcp, this, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]
  choose d bA hbA hex hind using fun k => exists_hasLevel_basis_mod_next_level (Subalgebra.toSubmodule (Algebra.adjoin κ S)) k
  let Ix := Σ k : Fin M, Fin (d k)
  let σ := Fintype.equivFin Ix
  let expPoly : Ix → Matrix (Fin M) (Fin M) (MvPolynomial (Fin (Fintype.card Ix)) κ) := fun i =>
    ∑ n ∈ Finset.range p, (((n.factorial : κ))⁻¹ • (X (σ i) : MvPolynomial (Fin (Fintype.card Ix)) κ) ^ n) •
      ((bA i.1 i.2) ^ n).map (C : κ →+* MvPolynomial (Fin (Fintype.card Ix)) κ)
  let PentM := (Finset.univ.toList.map expPoly).prod
  refine ⟨Fintype.card Ix, PentM, ?_⟩
  intro B _ _
  let ιB : Matrix (Fin M) (Fin M) κ →ₐ[κ] Matrix (Fin M) (Fin M) B := (Algebra.ofId κ B).mapMatrix
  have hιB : ∀ y, ιB y = y.map (algebraMap κ B) := fun y => rfl
  have hcommB : ∀ x ∈ ιB '' S, ∀ y ∈ ιB '' S, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← map_mul, ← map_mul, hSc x hx y hy]
  have : IsMulCommutative (Algebra.adjoin B (ιB '' S)) :=
    Algebra.isMulCommutative_adjoin B (fun x hx y hy _ => hcommB x hx y hy)
  set RB := Algebra.adjoin B (ιB '' S) with hRB
  have hιA : ∀ a ∈ Algebra.adjoin κ S, ιB a ∈ RB := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply κ B]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  let gen : ℕ → Set RB := fun k => {y | ∃ a ∈ Algebra.adjoin κ S, HasLevel k a ∧ (y : Matrix (Fin M) (Fin M) B) = ιB a}
  let LB : ℕ → Submodule B RB := fun k => Submodule.span B (gen k)
  let bB : ∀ k : Fin M, Fin (d k) → RB := fun k j => ⟨ιB (bA k j), hιA _ (hbA k j).1⟩
  have hmulgen : ∀ i j (y y' : RB), y ∈ gen i → y' ∈ gen j → y * y' ∈ LB (i + j) := by
    rintro i j y y' ⟨a, ha, hai, hy⟩ ⟨a', ha', hai', hy'⟩
    refine Submodule.subset_span ⟨a * a', Subalgebra.mul_mem _ ha ha', hai.mul hai', ?_⟩
    rw [map_mul, ← hy, ← hy']; rfl
  have hmul : ∀ i j (x y : RB), x ∈ LB i → y ∈ LB j → x * y ∈ LB (i + j) := by
    intro i j x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy => exact hmulgen i j x y hx hy
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul r y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
    | smul r x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1
  have hgen1 : (1 : RB) ∈ gen 0 := ⟨1, Subalgebra.one_mem _, one_hasLevel_zero, by rw [map_one]; rfl⟩
  have htop' : ∀ y : RB, y ∈ LB 0 := by
    intro y
    obtain ⟨y, hy⟩ := y
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact Submodule.subset_span ⟨s, Algebra.subset_adjoin hs, (hS s hs).1.mono (by omega), rfl⟩
    | algebraMap r =>
      have : (⟨algebraMap B _ r, Subalgebra.algebraMap_mem _ r⟩ : RB) = r • (1 : RB) := by
        apply Subtype.ext; simp [Algebra.algebraMap_eq_smul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hgen1)
    | add x y hx hy h1 h2 =>
      exact Submodule.add_mem _ h1 h2
    | mul x y hx hy h1 h2 =>
      exact hmul 0 0 ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
  have htop : LB 0 = ⊤ := eq_top_iff.mpr fun y _ => htop' y
  have hdec : IsAdaptedFiltration (B := B) (R := RB) p LB M (fun k => Fin (d k)) bB := by
    refine ⟨htop, fun k => Submodule.span_mono ?_, hmul, ?_, ?_, ?_, ?_, ?_⟩
    · rintro y ⟨a, ha, hak, hy⟩; exact ⟨a, ha, hak.mono (by omega), hy⟩
    · refine Submodule.span_eq_bot.mpr ?_
      rintro y ⟨a, ha, haM, hy⟩
      apply Subtype.ext
      rw [hy, haM.eq_zero_of_le le_rfl, map_zero]; rfl
    · intro k j; exact Submodule.subset_span ⟨bA k j, (hbA k j).1, (hbA k j).2, rfl⟩
    · intro k j
      apply Subtype.ext
      show (ιB (bA k j)) ^ p = 0
      rw [← map_pow, hpz _ (hbA k j).1 ((hbA k j).2.mono (by omega)), map_zero]
    · intro k x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, hak, hya⟩ := hy
        obtain ⟨c₀, hc₀A, hc₀⟩ := hex k a ha hak
        refine ⟨fun j => algebraMap κ B (c₀ j), Submodule.subset_span ⟨a - ∑ j, c₀ j • bA k j, hc₀A, hc₀, ?_⟩⟩
        rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, hya, map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [SetLike.val_smul, map_smul, algebraMap_smul]
      | zero =>
        refine ⟨0, ?_⟩
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
        exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
        obtain ⟨c, hc⟩ := hy
        obtain ⟨c', hc'⟩ := hz
        refine ⟨c + c', ?_⟩
        have := Submodule.add_mem _ hc hc'
        convert this using 1
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      | smul r y _ hy =>
        obtain ⟨c, hc⟩ := hy
        refine ⟨r • c, ?_⟩
        have := Submodule.smul_mem _ r hc
        convert this using 1
        simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul]
    · intro k c hc
      obtain ⟨Pr, hPr1, hPr0⟩ := exists_linearMap_eq_single_and_eq_zero_on (matrixLevel ((k : ℕ) + 2)) (bA k) (fun c hc => hind k c hc)
      let bcH : Matrix (Fin M) (Fin M) B →+ (Fin (d k) → B) :=
        { toFun := baseChangeEntrywise Pr, map_zero' := by funext j; simp [baseChangeEntrywise], map_add' := baseChangeEntrywise_add Pr }
      have hkill : ∀ y ∈ LB ((k : ℕ) + 2), bcH (y : Matrix (Fin M) (Fin M) B) = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, _, hak, hya⟩ := hy
          show baseChangeEntrywise Pr _ = 0
          rw [hya, hιB, baseChangeEntrywise_map_algebraMap, hPr0 a hak]; funext j; simp
        | zero => exact bcH.map_zero
        | add y z _ _ hy hz => rw [AddMemClass.coe_add, map_add, hy, hz, add_zero]
        | smul r y _ hy => show baseChangeEntrywise Pr _ = 0; rw [SetLike.val_smul, baseChangeEntrywise_smul]; exact (congrArg _ hy).trans (smul_zero r)
      have h1 := hkill _ hc
      rw [AddSubmonoidClass.coe_finsetSum, map_sum] at h1
      funext j
      have h2 := congrFun h1 j
      rw [Finset.sum_apply] at h2
      rw [← h2, Finset.sum_eq_single j]
      · show c j = baseChangeEntrywise Pr _ j
        rw [SetLike.val_smul, baseChangeEntrywise_smul]
        show c j = c j • baseChangeEntrywise Pr (ιB (bA k j)) j
        rw [hιB, baseChangeEntrywise_map_algebraMap, hPr1]; simp
      · intro j' _ hj'
        show baseChangeEntrywise Pr _ j = 0
        rw [SetLike.val_smul, baseChangeEntrywise_smul]
        show c j' • baseChangeEntrywise Pr (ιB (bA k j')) j = 0
        rw [hιB, baseChangeEntrywise_map_algebraMap, hPr1]; simp [Pi.single_apply, Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
  have hPm : ∀ t : Fin (Fintype.card Ix) → B,
      PentM.map (aeval t) = ((prodExpFamily p κ bB (t ∘ σ) : RB) : Matrix (Fin M) (Fin M) B) := by
    intro t
    have e1 : ∀ i : Ix, (expPoly i).map (aeval t) =
        ∑ n ∈ Finset.range p, ((((n.factorial : κ))⁻¹ • t (σ i) ^ n) : B) • ιB ((bA i.1 i.2) ^ n) := by
      intro i; ext a l
      simp only [expPoly, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul,
        map_mul, map_smul, map_pow, aeval_X, aeval_C, hιB]
    have e2 : ∀ i : Ix, ((truncatedExp p (κ := κ) (algebraMap B RB (t (σ i)) * bB i.1 i.2) : RB) :
        Matrix (Fin M) (Fin M) B) =
        ∑ n ∈ Finset.range p, ((((n.factorial : κ))⁻¹ • t (σ i) ^ n) : B) • ιB ((bA i.1 i.2) ^ n) := by
      intro i
      unfold truncatedExp
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← algebraMap_smul B, SetLike.val_smul, SubmonoidClass.coe_pow, MulMemClass.coe_mul,
        Subalgebra.coe_algebraMap, (Algebra.commute_algebraMap_left _ _).mul_pow, ← map_pow,
        ← Algebra.smul_def, smul_smul, Algebra.smul_def (((n.factorial : κ))⁻¹) (t (σ i) ^ n), map_pow]
    have hl : PentM.map (aeval t) = (Finset.univ.toList.map ((fun A => A.map (aeval t)) ∘ expPoly)).prod := by
      rw [show PentM.map (aeval t) = (aeval t).mapMatrix PentM from rfl, map_list_prod, List.map_map]; rfl
    rw [hl, prodExpFamily, ← Finset.prod_map_toList (s := Finset.univ)
      (f := fun i : Ix => truncatedExp p (κ := κ) (algebraMap B RB ((t ∘ σ) i) * bB i.1 i.2)), ← Subalgebra.val_apply, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Subalgebra.val_apply]
    rw [e1, e2]
  refine ⟨fun t t' => ?_, fun t t' h => ?_, fun n β w hw => ?_⟩
  · rw [hPm, hPm, hPm, show (t + t') ∘ σ = t ∘ σ + t' ∘ σ from rfl, prodExpFamily_add hdec]; rfl
  · rw [hPm, hPm] at h
    have h1 := prodExpFamily_injective (κ := κ) hdec (Subtype.ext h)
    funext i
    have := congrFun h1 (σ.symm i)
    simpa using this
  · let x : RB := 1 + ∑ j, β j • (⟨ιB (w j), hιA _ (hw j).1⟩ : RB)
    have hx : x - 1 ∈ LB 1 := by
      simp only [x, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨w j, (hw j).1, (hw j).2, rfl⟩)
    obtain ⟨t', ht'⟩ := exists_prodExpFamily_eq_one_add (κ := κ) hdec _ hx
    refine ⟨t' ∘ σ.symm, ?_⟩
    rw [hPm]
    have : (t' ∘ σ.symm) ∘ σ = t' := by funext i; simp
    rw [this, ht', add_sub_cancel]
    simp only [x, AddMemClass.coe_add, OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hιB]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end AdditiveParameterOfNilpotent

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
