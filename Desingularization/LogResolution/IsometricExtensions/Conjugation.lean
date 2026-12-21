module

public import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismAdmissible

@[expose] public section

section SupNormCompEstimates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma supNorm_mul_sub_mul_le {x x' y y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x') (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y) {s : ℝ} (hs : 0 ≤ s)
    (hxb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x - x')) (hyb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (y - y')) (h1 : Desingularization.NonarchimedeanAnalysis.supNorm (x - x') ≤ s) (h2 : Desingularization.NonarchimedeanAnalysis.supNorm (y - y') ≤ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm (x * y - x' * y') ≤ s := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hxb (hasBoundedCoeffs_of_hasIntegralCoeffs hy)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hx') hyb)).trans
    (max_le ?_ ?_)
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hxb (hasBoundedCoeffs_of_hasIntegralCoeffs hy)).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hy, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (x - x'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg y])
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hx') hyb).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hx', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (y - y'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg x'])

lemma hasIntegralCoeffs_monomialSubst {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I) := by
  show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod]
  exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hA m) _

lemma hasIntegralCoeffs_pow {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (x ^ n) :=
  show x ^ n ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P from Subring.pow_mem _ hx _

lemma supNorm_pow_sub_pow_le {x x' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x) (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x') {s : ℝ} (hs : 0 ≤ s)
    (h : Desingularization.NonarchimedeanAnalysis.supNorm (x - x') ≤ s) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x ^ n - x' ^ n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (x ^ n - x' ^ n) ≤ s := by
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact hs⟩
  | succ n ih =>
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x - x') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs hx) (hasBoundedCoeffs_of_hasIntegralCoeffs hx')
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hx _)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hx' _)), ?_⟩
    rw [pow_succ, pow_succ]
    exact supNorm_mul_sub_mul_le (hasIntegralCoeffs_pow hx' n) hx hs ih.1 hb ih.2 h

lemma supNorm_monomialSubst_sub_le {A A' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A m)) (hA' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A' m))
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (A m - A' m) ≤ s) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A' I) ≤ s := by
  induction I using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hs]
  | single_add m n I _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add]
    have e1 : ∀ B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B (Finsupp.single m n) = B m ^ n := fun B => by
      simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [e1, e1]
    have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst hA I)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst hA' I))
    have hp := supNorm_pow_sub_pow_le (hA m) (hA' m) hs (h m) n
    exact supNorm_mul_sub_mul_le (hasIntegralCoeffs_pow (hA' m) n) (hasIntegralCoeffs_monomialSubst hA I) hs hp.1 hb hp.2 ih

variable [CompleteSpace P] {r : ℝ}

theorem supNorm_comp_sub_comp_le {A A' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A') (hr0 : 0 ≤ r)
    (hr1 : r < 1) {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (A m - A' m) ≤ s) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp A' f) ≤ s * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun J => ?_
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hr0 hr1 hf J).tsum_sub
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA' hr0 hr1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm s]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst (fun m => (hA m).1) I))
    (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst (fun m => (hA' m).1) I))
  rw [← map_sub]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J).trans
    (supNorm_monomialSubst_sub_le (fun m => (hA m).1) (fun m => (hA' m).1) hs h I)

lemma constantCoeff_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (A m)) f := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hr0 hr1 (a := 0) (fun m => by simpa using hr0) hf
  rw [evalTsum_zero] at h
  rw [h]
  congr 1; funext m; exact evalTsum_zero _

lemma comp_sub {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hr0 : 0 ≤ r) (hr1 : r < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp A g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hr0 hr1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end SupNormCompEstimates

section PolydiscAutomorphismNearIdentity

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {r : ℝ}

lemma monomialSubst_map (i : P →+* Q) (A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (A m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

theorem map_comp (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (A m)) (map i f) := by
  ext J
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hr0 hr1 hf J).hasSum).map i.toAddMonoidHom hc
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine (Eq.trans ?_ h.tsum_eq).symm
  congr 1; funext I
  simp [coeff_map, monomialSubst_map]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma constantCoeff_formalPartialDeriv (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp

lemma norm_det_eq_one_of_norm_sub_one_lt (M : Matrix (Fin j) (Fin j) P) (h1 : ∀ a b, ‖M a b‖ ≤ 1)
    (h2 : ∀ a b, ‖M a b - (1 : Matrix (Fin j) (Fin j) P) a b‖ < 1) : ‖M.det‖ = 1 := by
  classical
  let N : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := Matrix.of fun a b => ⟨M a b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (h1 a b)⟩
  have hN : ((N.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = M.det := by
    rw [show ((N.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype N.det from rfl, RingHom.map_det]; rfl
  have hres : N.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) = 1 := by
    ext a b
    simp only [Matrix.map_apply]
    have hsub : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
        (N a b - (1 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) a b) = 0 := by
      by_contra hne0
      have hne := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne0
      have : ((N a b - (1 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) =
          M a b - (1 : Matrix (Fin j) (Fin j) P) a b := by
        simp only [Matrix.one_apply]; split_ifs <;> simp [N]
      rw [this] at hne
      exact absurd hne (h2 a b).ne
    rw [map_sub, sub_eq_zero] at hsub
    rw [hsub, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hdet : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) N.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, Matrix.det_one]; exact one_ne_zero
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one, hN] at hdet
  exact hdet

theorem isPolydiscAutomorphism_of_supNorm_sub_X_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ1 : ρ < 1) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := by
  classical
  have hc : ∀ m I, ‖coeff I (δ m - X m)‖ ≤ ρ := fun m I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) I).trans (hd m)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m) := fun m I => by
    have e : coeff I (δ m) = coeff I (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + coeff I (δ m - X m) := by
      rw [map_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hc m I).trans hρ1.le))
    rw [coeff_X]; split_ifs <;> simp
  have hconst : ∀ m, ‖constantCoeff (δ m)‖ ≤ ρ := fun m => by
    have := hc m 0
    rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at this
  refine ⟨⟨fun m => ⟨hint m, (hconst m).trans_lt hρ1⟩, ?_⟩, fun m => ⟨hint m, hconst m⟩⟩
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  apply norm_det_eq_one_of_norm_sub_one_lt
  · intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_formalPartialDeriv]
    exact hint a _
  · intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_formalPartialDeriv]
    have h := hc a (Finsupp.single b 1)
    rw [map_sub, coeff_X] at h
    have e : (1 : Matrix (Fin j) (Fin j) P) a b =
        if (Finsupp.single b 1 : Fin j →₀ ℕ) = Finsupp.single a 1 then 1 else 0 := by
      rw [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg]
        intro h'
        exact hab (Finsupp.single_left_injective one_ne_zero h').symm
    rw [e]; exact lt_of_le_of_lt h hρ1

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end PolydiscAutomorphismNearIdentity

section Conjugation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def conjugate (τ σ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
  fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) (σ m)

theorem conjugate_comp_eq_and_supNorm_sub_X_le {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hDb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D m - X m)) (hDd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m)) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (conjugate τ σ D m - X m)) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (conjugate τ σ D m - X m) ≤ ρ) ∧
      ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp D F = F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F := by
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := isAdmissibleSubst_of_isPolydiscAutomorphism hτ hτ0 hρ0
  have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := isAdmissibleSubst_of_isPolydiscAutomorphism hσ hσ0 hρ0
  have hAD : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ D := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 hDb hDd).2
  have hAA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hAτ hAD hρ0 hρ1.le
  have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m) := fun m => by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAA hAσ hρ0 hρ1 (hasBoundedCoeffs_of_hasIntegralCoeffs (hτ.1 m).1)
    rw [hστ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X] at this
    exact this.symm
  have hdiff : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a) - τ a) ≤ ρ := fun a => by
    have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a) - τ a = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a - X a) := by
      rw [comp_sub hAτ hρ0 hρ1 (hAD.hasBoundedCoeffs a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    rw [e]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAτ hρ0 hρ1.le (hDb a)).trans (hDd a)
  have h3 : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (conjugate τ σ D m - X m) ≤ ρ := fun m => by
    have e : conjugate τ σ D m - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) (σ m) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) := by
      rw [hτσ m]; rfl
    rw [e]
    exact (supNorm_comp_sub_comp_le hAA hAτ hρ0 hρ1 hρ0 hdiff (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1)).trans
      (by nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hσ.1 m).1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (σ m)])
  have h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (conjugate τ σ D m - X m) := fun m =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAA hρ0 hρ1.le (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  refine ⟨h1, h2, h3, fun F hF hDF => ?_⟩
  have hAγ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (conjugate τ σ D) := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 h2 h3).2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAγ hAτ hρ0 hρ1 hF]
  have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m) := funext h1
  rw [this, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAτ hAD hρ0 hρ1 hF, hDF]

lemma eq_of_comp_eq_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {ρ : ℝ} (hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m) {F F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (hF' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F')
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F') : F = F' := by
  have e : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G → Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ G) = G := fun G hG => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAσ hAτ hρ0 hρ1 hG, funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [← e F hF, h, e F' hF']

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end Conjugation
