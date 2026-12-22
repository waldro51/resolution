module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
public import Desingularization.LogResolution.AdditivePolynomials.RootComponentDecomposition
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
public import Desingularization.LogResolution.AdditivePolynomials.ClosePair
public import Desingularization.LogResolution.OrthonormalFrames.SeriesRename
public import Desingularization.LogResolution.OrthonormalFrames.BaseToAllEvaluation
public import Desingularization.LogResolution.OrthonormalFrames.ArtinSchreierTowerFibers

@[expose] public section

section RingHomRigidity

open scoped Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [NormedField R]
  [CharP R p] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p]

lemma supNorm_rootComponent_pow_le {q : ℕ} (hq : q ≠ 0) {root : R → R} (hroot : ∀ x, root x ^ q = x)
    {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {q' : ℕ} (J : σ → Fin q') :
    Desingularization.NonarchimedeanAnalysis.supNorm (rootComponent q root f J) ^ q ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  set s : ℝ := Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((q : ℝ)⁻¹)
  have hs0 : 0 ≤ s := Real.rpow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) _
  have hsp : s ^ q = Desingularization.NonarchimedeanAnalysis.supNorm f := Real.rpow_inv_natCast_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) hq
  have hle : ∀ K, ‖coeff K (rootComponent q root f J)‖ ≤ s := by
    intro K
    have h1 : ‖coeff K (rootComponent q root f J)‖ ^ q ≤ s ^ q := by
      rw [hsp, ← norm_pow]
      have : coeff K (rootComponent q root f J) ^ q = coeff (exponentFinsupp J + q • K) f := by
        rw [coeff_apply]; exact hroot _
      rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs0 hq).1 h1
  calc Desingularization.NonarchimedeanAnalysis.supNorm (rootComponent q root f J) ^ q ≤ s ^ q := pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hs0 hle) q
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := hsp

theorem ringHom_eq_of_norm_sub_le_mul_supNorm (hroot : ∀ x : R, ∃ y, y ^ p = x) (O : Subalgebra R (MvPowerSeries σ R))
    (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (φ φ' : O →+* Q)
    (hφ : ∀ f : O, ‖φ f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R))
    (hX : ∀ m (hm : (X m : MvPowerSeries σ R) ∈ O), φ ⟨X m, hm⟩ = φ' ⟨X m, hm⟩) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hc : ∀ f : O, ‖φ f - φ' f‖ ≤ c * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R)) : φ = φ' := by
  choose root hroot' using hroot
  have hq1 : p ^ 1 ≠ 0 := pow_ne_zero 1 hp.out.ne_zero
  have hroot1 : ∀ x, root x ^ p ^ 1 = x := fun x => by rw [pow_one]; exact hroot' x
  have hXO : ∀ m, (X m : MvPowerSeries σ R) ∈ O := fun m => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  let Xo : σ → O := fun m => ⟨X m, hXO m⟩
  let Mo : (σ →₀ ℕ) → O := fun J => ⟨monomial J 1, (hO _).2 (hasBoundedCoeffs_monomial J)⟩
  have hMo : ∀ J, Mo J = ∏ i, Xo i ^ (J i) := fun J => Subtype.ext (by
    rw [SubmonoidClass.coe_finsetProd]
    simp only [Mo, Xo, SubmonoidClass.coe_pow]
    exact monomial_one_eq_prod_X_pow (R := R) J)
  have hMoeq : ∀ J, φ (Mo J) = φ' (Mo J) := fun J => by
    rw [hMo, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow]; simp only [Xo, hX]
  have hMo1 : ∀ J, ‖φ (Mo J)‖ ≤ 1 := fun J => (hφ _).trans (by
    show Desingularization.NonarchimedeanAnalysis.supNorm (monomial J (1 : R)) ≤ 1
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => by rw [coeff_monomial]; split_ifs <;> simp)
  have key : ∀ e : ℕ, ∀ f : O, ‖φ f - φ' f‖ ≤ c ^ (p ^ e) * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R) := by
    intro e
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      intro f
      have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ R) := (hO _).1 f.2
      let G : (σ → Fin (p ^ 1)) → O := fun J =>
        ⟨rootComponent (p ^ 1) root f J, (hO _).2 (hasBoundedCoeffs_rootComponent hq1 root hroot1 hfb J)⟩
      have hf : f = ∑ J, Mo (exponentFinsupp J) * G J ^ p ^ 1 := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Mo, G]
        exact eq_sum_monomial_mul_rootComponent_pow 1 root hroot1 (f : MvPowerSeries σ R))
      have hdiff : φ f - φ' f = ∑ J, φ (Mo (exponentFinsupp J)) * (φ (G J) - φ' (G J)) ^ p ^ 1 := by
        conv_lhs => rw [hf]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_mul, map_mul, hMoeq, map_pow, map_pow, sub_pow_char_pow, mul_sub]
      rw [hdiff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (pow_nonneg hc0 _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun J _ => ?_
      rw [norm_mul, norm_pow]
      have hG := ih (G J)
      have hGs : Desingularization.NonarchimedeanAnalysis.supNorm ((G J : O) : MvPowerSeries σ R) ^ p ^ 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R) :=
        supNorm_rootComponent_pow_le hq1 hroot1 hfb J
      calc ‖φ (Mo (exponentFinsupp J))‖ * ‖φ (G J) - φ' (G J)‖ ^ p ^ 1
          ≤ 1 * (c ^ p ^ e * Desingularization.NonarchimedeanAnalysis.supNorm ((G J : O) : MvPowerSeries σ R)) ^ p ^ 1 :=
            mul_le_mul (hMo1 _) (pow_le_pow_left₀ (norm_nonneg _) hG _) (by positivity) zero_le_one
        _ = c ^ p ^ (e + 1) * Desingularization.NonarchimedeanAnalysis.supNorm ((G J : O) : MvPowerSeries σ R) ^ p ^ 1 := by
            rw [one_mul, mul_pow, ← pow_mul, pow_succ p e, pow_one]
        _ ≤ c ^ p ^ (e + 1) * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R) :=
            mul_le_mul_of_nonneg_left hGs (pow_nonneg hc0 _)
  ext f
  have h0 : ‖φ f - φ' f‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hlt
    push Not at hlt
    have ht : Tendsto (fun e : ℕ => c ^ e * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R)) atTop
        (𝓝 (0 * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
    rw [zero_mul] at ht
    obtain ⟨e, he⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
    have hle : c ^ (p ^ e) ≤ c ^ e :=
      pow_le_pow_of_le_one hc0 hc1.le (Nat.lt_pow_self hp.out.one_lt).le
    have := key e f
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (f : MvPowerSeries σ R)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end RingHomRigidity

section TaylorPointComposition

section TaylorPoint

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def extendByZero {n j : ℕ} {Q : Type u} [Zero Q] (b : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then b ⟨m, h⟩ else 0

lemma extendByZero_castLE {n j : ℕ} (hj : j ≤ n) {Q : Type u} [Zero Q] (b : Fin j → Q) (m : Fin j) :
    extendByZero (n := n) b (Fin.castLE hj m) = b m := by
  simp [extendByZero, m.2]

lemma norm_extendByZero_le {n j : ℕ} {Q : Type u} [NormedField Q] {b : Fin j → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hb : ∀ m, ‖b m‖ ≤ ρ) (m : Fin n) : ‖extendByZero (n := n) b m‖ ≤ ρ := by
  unfold extendByZero
  split_ifs
  · exact hb _
  · simpa using hρ0

lemma norm_extendByZero_lt_one {n j : ℕ} {Q : Type u} [NormedField Q] {b : Fin j → Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (m : Fin n) :
    ‖extendByZero (n := n) b m‖ < 1 := by
  unfold extendByZero
  split_ifs
  · exact hb _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

noncomputable def baseToAllBounded (L : FieldTower S₀ hj w₀ E) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : L.O :=
  ⟨baseToAll hj g, (L.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.hasBoundedCoeffs_baseToAll hj hg)⟩

noncomputable def taylorExtension (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) : L.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q :=
  (MvPowerSeries.map (E'.i : E.Q →+* E'.Q)).comp (Y.tayj.comp (L.ξ.codRestrict L.KKj L.O_le))

lemma norm_coeff_taylorExtension_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (f : L.O) (I : Fin n →₀ ℕ) :
    ‖coeff I (taylorExtension Y E' f)‖ ≤ ‖L.ξ f‖ := by
  simp only [taylorExtension, RingHom.comp_apply, coeff_map]
  exact (E'.iso _).trans_le (Y.tayj_le _ I)

lemma constantCoeff_taylorExtension (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (f : L.O) :
    constantCoeff (taylorExtension Y E' f) = E'.i (L.ξ f) := by
  simp only [taylorExtension, RingHom.comp_apply, constantCoeff_map, Y.tayj_c]
  rfl

lemma hasBoundedCoeffs_taylorExtension (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (f : L.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorExtension Y E' f) := ⟨_, norm_coeff_taylorExtension_le Y E' f⟩

lemma taylorPoint_eq_evalTsum (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (b : Fin j → E'.Q) (f : L.O) :
    Y.taylorPoint E' b f = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero b) (taylorExtension Y E' f) := rfl

noncomputable def taylorPointHom (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (b : Fin j → E'.Q) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    L.O →+* E'.Q :=
  Desingularization.LogResolution.DeckTransformations.RestrictTaylor.evalRingHom (taylorExtension Y E') (hasBoundedCoeffs_taylorExtension Y E') (extendByZero b) (norm_extendByZero_lt_one hb)

lemma taylorPointHom_apply (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (b : Fin j → E'.Q) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b)
    (f : L.O) : taylorPointHom Y E' b hb f = Y.taylorPoint E' b f := rfl

lemma norm_taylorPoint_sub_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hb : ∀ m, ‖b m‖ ≤ ρ) (f : L.O) :
    ‖Y.taylorPoint E' b f - E'.i (L.ξ f)‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  rw [taylorPoint_eq_evalTsum, ← constantCoeff_taylorExtension, ← L.ξ_iso]
  exact Desingularization.LogResolution.DeckTransformations.RestrictTaylor.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le hρ0 hb) (norm_coeff_taylorExtension_le Y E' f)

lemma norm_taylorPoint_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (f : L.O) :
    ‖Y.taylorPoint E' b f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have h1 := norm_taylorPoint_sub_le Y E' hρ0 hρ1 hρ f
  have h2 : ‖E'.i (L.ξ f)‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by rw [E'.iso, L.ξ_iso]
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
  calc ‖Y.taylorPoint E' b f‖ = ‖(Y.taylorPoint E' b f - E'.i (L.ξ f)) + E'.i (L.ξ f)‖ := by rw [sub_add_cancel]
    _ ≤ max ‖Y.taylorPoint E' b f - E'.i (L.ξ f)‖ ‖E'.i (L.ξ f)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := max_le (h1.trans (by nlinarith)) h2.le

lemma taylorPoint_X (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (i : Fin n)
    (hX : (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O) :
    Y.taylorPoint E' b ⟨X i, hX⟩ = E'.i (L.ξ ⟨X i, hX⟩) + extendByZero b i := by
  have he : (⟨L.ξ ⟨X i, hX⟩, L.O_le _⟩ : L.KKj) = L.εj i :=
    Subtype.ext (L.εj_eq i ⟨X i, hX⟩ rfl).symm
  have hT : taylorExtension Y E' ⟨X i, hX⟩ = C (E'.i (L.ξ ⟨X i, hX⟩)) + X i := by
    simp only [taylorExtension, RingHom.comp_apply]
    rw [show L.ξ.codRestrict L.KKj L.O_le ⟨X i, hX⟩ = ⟨L.ξ ⟨X i, hX⟩, L.O_le _⟩ from rfl, he,
      Y.tayj_ε, map_add, map_C, map_X, ← L.εj_eq i ⟨X i, hX⟩ rfl]
    rfl
  rw [taylorPoint_eq_evalTsum, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one hb) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end TaylorPoint

section ShiftedPoint

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma norm_add_sub_le_of_le {F : Type*} [NormedField F] [IsUltrametricDist F] {x y z : F} {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y - z‖ ≤ c := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)) ?_)
  rwa [norm_neg]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

section
variable [IsUltrametricDist P]

lemma baseToAllBounded_sub (g h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    baseToAllBounded L (g - h) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hh) = baseToAllBounded L g hg - baseToAllBounded L h hh :=
  Subtype.ext (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.baseToAll_sub hj g h)

lemma supNorm_baseToAllBounded (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm ((baseToAllBounded L g hg : L.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = Desingularization.NonarchimedeanAnalysis.supNorm g :=
  Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.supNorm_baseToAll hj hg

end

noncomputable def shiftedPoint (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (a : Fin j → E'.Q) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) : Fin j → E'.Q :=
  fun m => Y.taylorPoint E' a (baseToAllBounded L (δ m) (hδ m)) - E'.i (L.ξ (baseToAllBounded L (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)))

variable [IsUltrametricDist P]

lemma norm_shiftedPoint_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m)) {d : ℝ}
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ d) (m : Fin j) :
    ‖shiftedPoint Y E' a δ (fun m => (hδ m).hasBoundedCoeffs) m‖ ≤ max ρ d := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := (hδ m).hasBoundedCoeffs
  have e1 : shiftedPoint Y E' a δ (fun m => (hδ m).hasBoundedCoeffs) m =
      (Y.taylorPoint E' a (baseToAllBounded L (δ m) hb) - E'.i (L.ξ (baseToAllBounded L (δ m) hb))) +
        E'.i (L.ξ (baseToAllBounded L (δ m - X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)))) := by
    rw [baseToAllBounded_sub _ _ hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), map_sub, map_sub]
    simp only [shiftedPoint]; ring
  rw [e1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (norm_taylorPoint_sub_le Y E' hρ0 hρ1 ha _).trans ?_
    rw [supNorm_baseToAllBounded]
    have : Desingularization.NonarchimedeanAnalysis.supNorm (δ m) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m)
    exact (mul_le_of_le_one_right hρ0 this).trans (le_max_left _ _)
  · rw [E'.iso, L.ξ_iso, supNorm_baseToAllBounded]
    exact (hd m).trans (le_max_right _ _)

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end ShiftedPoint

section TaylorPointComposition

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem taylorPoint_baseToAllBounded_comp [Fact p.Prime] [CharP P p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    [CompleteSpace E'.Q] [CharP E'.Q p] {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ}
    (hAdm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ d) (hδb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) (haδ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (shiftedPoint Y E' a δ hδb))
    (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg)) = Y.taylorPoint E' (shiftedPoint Y E' a δ hδb) (baseToAllBounded L g hg) := by
  obtain ⟨ρa, ha0, ha1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  obtain ⟨ρ2, h20, h21, hr2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le haδ
  set aδ := shiftedPoint Y E' a δ hδb with haδdef
  let UpH : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O := RingHom.codRestrict
    (((Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom hj : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P).comp
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) L.O
    (fun g => (L.O_eq _).2 (by
      show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom_apply]; exact Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.hasBoundedCoeffs_baseToAll hj g.2))
  have hUpH : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, UpH g = baseToAllBounded L g g.2 := fun g =>
    Subtype.ext (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom_apply hj _)
  let CmpH : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := RingHom.codRestrict
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hAdm hρ0 hρ1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (fun g => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le g.2)
  let φ1 := (taylorPointHom Y E' a ha).comp (UpH.comp CmpH)
  let φ2 := (taylorPointHom Y E' aδ haδ).comp UpH
  have hφ1 : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P,
      φ1 g = Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le g.2)) := fun g => by
    simp only [φ1, RingHom.comp_apply, taylorPointHom_apply, hUpH]; rfl
  have hφ2 : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, φ2 g = Y.taylorPoint E' aδ (baseToAllBounded L g g.2) := fun g => by
    simp only [φ2, RingHom.comp_apply, taylorPointHom_apply, hUpH]
  set c := max (max ρa d) ρ2
  have hc0 : 0 ≤ c := le_max_of_le_right h20
  have hc1 : c < 1 := max_lt (max_lt ha1 hd1) h21
  have heq : φ1 = φ2 := by
    refine Desingularization.LogResolution.DeckTransformations.TaylorPoints.ringHom_eq_of_norm_sub_le_mul_supNorm hroot (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (fun f => Iff.rfl) φ1 φ2 ?_ ?_ hc0 hc1 ?_
    · intro g
      rw [hφ1]
      refine (norm_taylorPoint_le Y E' ha _).trans ?_
      rw [supNorm_baseToAllBounded]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAdm hρ0 hρ1.le g.2
    · intro m hm
      rw [hφ1, hφ2]
      have hXO : (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)
      have hUX : (baseToAllBounded L (X m) hm : L.O) = ⟨X (Fin.castLE hj m), hXO⟩ :=
        Subtype.ext (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.baseToAll_X hj m)
      have hUd : (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (X m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hm) : L.O) = baseToAllBounded L (δ m) (hδb m) :=
        Subtype.ext (by simp only [baseToAllBounded]; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X])
      rw [hUd, hUX, taylorPoint_X Y E' haδ _ hXO, extendByZero_castLE]
      simp only [haδdef, shiftedPoint]
      rw [show (baseToAllBounded L (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) : L.O) = ⟨X (Fin.castLE hj m), hXO⟩ from hUX]
      ring
    · intro g
      rw [hφ1, hφ2]
      have hg2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := g.2
      have hcg := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg2
      have e : Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg) - Y.taylorPoint E' aδ (baseToAllBounded L g hg2) =
          (Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg) - E'.i (L.ξ (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg))) +
            E'.i (L.ξ (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hcg hg2))) -
            (Y.taylorPoint E' aδ (baseToAllBounded L g hg2) - E'.i (L.ξ (baseToAllBounded L g hg2))) := by
        rw [baseToAllBounded_sub _ _ hcg hg2, map_sub, map_sub]; ring
      rw [e]
      have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
      refine norm_add_sub_le_of_le ?_ ?_ ?_
      · refine (norm_taylorPoint_sub_le Y E' ha0 ha1 hra _).trans ?_
        rw [supNorm_baseToAllBounded]
        exact mul_le_mul (le_max_of_le_left (le_max_left _ _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAdm hρ0 hρ1.le hg2)
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hc0
      · rw [E'.iso, L.ξ_iso, supNorm_baseToAllBounded]
        refine (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.supNorm_comp_sub_le hρ0 hρ1 hd0 hAdm hd hg2).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hs
      · refine (norm_taylorPoint_sub_le Y E' h20 h21 hr2 _).trans ?_
        rw [supNorm_baseToAllBounded]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs
  have := RingHom.congr_fun heq ⟨g, hg⟩
  rw [hφ1, hφ2] at this
  exact this

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end TaylorPointComposition

end TaylorPointComposition

section DeckTransformation

section TowerEvaluation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem baseToAll_tower (Y : TaylorData L) (hw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i)) (hYw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i)) (i : Fin j) :
    baseToAll hj (Y.w i) = Y.tayj ⟨L.ξ (baseToAllBounded L (w₀ i) (hw i)), L.O_le _⟩ - C (L.ξ (baseToAllBounded L (w₀ i) (hw i))) := by
  set f := baseToAllBounded L (w₀ i) (hw i)
  set x : L.KKj := ⟨L.ξ f, L.O_le f⟩ with hxdef
  have hu : ((L.u i : L.K') : E.Q) = L.ξ f := L.u_eq i f rfl
  have hx : (x : E.Q) ∈ L.KK := by
    rw [show (x : E.Q) = L.ξ f from rfl, ← hu]
    exact L.le₂ (L.u i).2
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hC : MvPowerSeries.substAlgHom hcs (C (L.ξ f) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) = C (L.ξ f) := by
    have h := AlgHom.commutes (MvPowerSeries.substAlgHom (R := E.Q) hcs) (L.ξ f)
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C] at h
  have h1 : subst Y.c (baseToAll hj (Y.w i)) = subst Y.c (Y.tayj x - C (L.ξ f)) := by
    rw [← Y.w_eq i, Y.st_eq i,
      show (⟨((L.u i : L.K') : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨x, hx⟩ from Subtype.ext hu,
      Y.taylor_eq_subst_coordChange x hx, ← coe_substAlgHom hcs, map_sub, hC, hu]
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (Y.w i) - (Y.tayj x - C (L.ξ f))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.hasBoundedCoeffs_baseToAll hj (hYw i)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖x‖, Y.tayj_le x⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
  have h2 : subst Y.c (baseToAll hj (Y.w i) - (Y.tayj x - C (L.ξ f))) = 0 := by
    rw [← coe_substAlgHom hcs, map_sub, coe_substAlgHom, h1, sub_self]
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hR.1.1 m).2
  have hsL := Desingularization.LogResolution.DeckTransformations.RenameVariables.hasSubst_X_comp (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  set G := baseToAll hj (Y.w i) - (Y.tayj x - C (L.ξ f)) with hGdef
  have h3 : Desingularization.LogResolution.DeckTransformations.RenameVariables.rename (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' G) = 0 := by
    rw [← h2]
    unfold Desingularization.LogResolution.DeckTransformations.RenameVariables.rename
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1
    funext m
    rw [hc m]
  have h4 : subst c' G = 0 := by
    ext d
    rw [← Desingularization.LogResolution.DeckTransformations.RenameVariables.coeff_rename_mapDomain Sum.inl_injective, h3, map_zero, map_zero]
  have h5 : G = 0 := by
    ext I
    obtain ⟨I', hI'⟩ := hR.1.2 G hGb I
    rw [h4, map_zero, norm_zero] at hI'
    rw [map_zero]
    exact norm_le_zero_iff.1 hI'
  exact sub_eq_zero.1 h5

theorem evalTsum_map_tower (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (hw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i))
    (hYw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i)) {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Y.taylorPoint E' b (baseToAllBounded L (w₀ i) (hw i)) - E'.i (L.ξ (baseToAllBounded L (w₀ i) (hw i))) := by
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hb' : ∀ m, ‖extendByZero (n := n) b m‖ < 1 := norm_extendByZero_lt_one hb
  have hmb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.w i)) := by
    obtain ⟨C0, hC⟩ := hYw i
    exact ⟨C0, fun I => by rw [coeff_map]; exact (E'.iso _).trans_le (hC I)⟩
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero b) (baseToAll hj (map (E'.i : E.Q →+* E'.Q) (Y.w i))) := by
    rw [Desingularization.LogResolution.DeckTransformations.SeparatingRelations.evalTsum_baseToAll hj hb' hmb]
    congr 1
    funext m
    exact (extendByZero_castLE hj b m).symm
  have hT : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj ⟨L.ξ (baseToAllBounded L (w₀ i) (hw i)), L.O_le _⟩)) :=
    hasBoundedCoeffs_taylorExtension Y E' (baseToAllBounded L (w₀ i) (hw i))
  rw [e1, ← Desingularization.LogResolution.DeckTransformations.SeparatingRelations.map_baseToAll, baseToAll_tower Y hw hYw i, map_sub, map_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' hT (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rfl

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end TowerEvaluation

section DeckTransformation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma comp_tower_of_isDeckTransformation {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {S : TangentModelData p ι t j}
    {hj : j ≤ n} {w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hst : IsQuotientCoordinates S hj .inv w β) (hdeck : DeckTransformProperties S hj)
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hAdm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
  have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := (hst.quot.1 m).1.hasBoundedCoeffs
  have hcb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hwb
  refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hcb hwb) fun b hb => ?_)
  obtain ⟨ρb, hρb0, hρb1, hρb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hcb hwb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hAdm (le_max_left ρ ρb)) (le_max_of_le_left hρ0)
    (max_lt hρ1 hρb1) (fun l => (hρb l).trans (le_max_right _ _)) hwb]
  have hS := hdeck.same δ hδ b hb
  have hw := (hst.sep b _ hb hS.1.2.1).2 hS
  rw [← hw m, sub_self]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma shiftedPoint_injective (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) (hδ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m))
    (h : shiftedPoint Y E' a δ hδ = shiftedPoint Y E' a δ' hδ') : δ = δ' := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  funext m
  have e := congrFun h m
  simp only [shiftedPoint, sub_left_inj] at e
  have e2 : Y.taylorPoint E' a (baseToAllBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m))) = 0 := by
    rw [baseToAllBounded_sub _ _ (hδ m) (hδ' m), ← taylorPointHom_apply Y E' a ha, map_sub, taylorPointHom_apply, taylorPointHom_apply, e, sub_self]
  have h1 := norm_taylorPoint_sub_le Y E' hρ0 hρ1 hρ (baseToAllBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)))
  rw [e2, zero_sub, norm_neg, E'.iso, L.ξ_iso, supNorm_baseToAllBounded] at h1
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (δ m - δ' m)
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (δ m - δ' m) = 0 := by nlinarith
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)) h0)

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end DeckTransformation

end DeckTransformation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.TaylorPoints

theorem sameFiberPointsDifferByDeck_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : FiberSystems.TowerProperties.{u} p) : SameFiberPointsDifferByDeckTransformation k p := by
  classical
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hcard hH3 hst hκ hdeck E L Y E' a a' ha ha' heq
  subst hκ
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have : IsAlgClosed P := hP.ac
  have hroot : ∀ x : P, ∃ y, y ^ p = x := fun x => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  obtain ⟨r, hr⟩ := hst.tow
  have hPM : FiberSystems.IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hEM : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hwb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w i) := fun i => (hst.quot.1 i).1.hasBoundedCoeffs
  have hYr : FiberSystems.IsArtinSchreierTower p r Y.w := Y.tow r hr
  have hYq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q hEM r Y.w hYr).1
  have hYb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i) := fun i => (hYq.1 i).1.hasBoundedCoeffs
  obtain ⟨hfibY, hDY⟩ := Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.encard_fiber_eq_pow_of_isArtinSchreierTower hTL hEM E'.big.ac (E'.i : E.Q →+* E'.Q)
    (fun x => E'.iso x) hYr
  set F := {b | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w m)) =
    (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m))) m} with hFdef
  have hFc : F.encard = ((p ^ r : ℕ) : ℕ∞) := hfibY _ (hDY a ha)
  set D := {δ | IsDeckTransformation S hj δ} with hDdef
  obtain ⟨hfibP, -⟩ := Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.encard_fiber_eq_pow_of_isArtinSchreierTower hTL hPM hP.ac (RingHom.id P) (fun x => rfl) hr
  simp only [map_id, RingHom.id_apply] at hfibP
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hcls : {a' : Fin j → P | SameBlock S hj 0 a'} =
      {b | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (w m) = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (w m)) m} := by
    ext b
    constructor
    · intro h; exact ⟨h.1.2.1, fun m => ((hst.sep 0 b h0D h.1.2.1).2 h m).symm⟩
    · rintro ⟨hb, h⟩; exact (hst.sep 0 b h0D hb).1 fun m => (h m).symm
  have hclsc : {a' : Fin j → P | SameBlock S hj 0 a'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    rw [hcls]
    exact hfibP _ fun m => Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.norm_evalTsum_lt_one (hst.quot.1 m).1 (hst.quot.1 m).2 h0D
  have hDimg : (fun δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ m)) '' D =
      {a' | SameBlock S hj 0 a'} := by
    ext b; constructor
    · rintro ⟨δ, hδ, rfl⟩; exact hdeck.same δ hδ 0 h0D
    · intro hb
      obtain ⟨δ, ⟨hδ, hbδ⟩, -⟩ := hdeck.ex 0 b hb
      exact ⟨δ, hδ, hbδ.symm⟩
  have hDinj : Set.InjOn (fun δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ m)) D := by
    intro δ hδ δ' hδ' h
    have hs := hdeck.same δ hδ 0 h0D
    obtain ⟨δ0, -, huniq⟩ := hdeck.ex 0 _ hs
    rw [huniq δ ⟨hδ, rfl⟩, huniq δ' ⟨hδ', h⟩]
  have hDc : D.encard = ((p ^ r : ℕ) : ℕ∞) := by rw [← hDinj.encard_image, hDimg, hclsc]
  have hδb : ∀ δ, IsDeckTransformation S hj δ → ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := fun δ hδ m => (hδ.1.1 m).1.hasBoundedCoeffs
  let Θ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Fin j → E'.Q := fun δ =>
    if h : IsDeckTransformation S hj δ then shiftedPoint Y E' a δ (hδb δ h) else 0
  have hΘ : ∀ δ (hδ : IsDeckTransformation S hj δ), Θ δ = shiftedPoint Y E' a δ (hδb δ hδ) := fun δ hδ => dif_pos hδ
  obtain ⟨ρa, ha0, ha1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hkey : ∀ δ (hδ : IsDeckTransformation S hj δ), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (shiftedPoint Y E' a δ (hδb δ hδ)) ∧
      ∀ g (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g), ∃ hcg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g),
        Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg) = Y.taylorPoint E' (shiftedPoint Y E' a δ (hδb δ hδ)) (baseToAllBounded L g hg) := by
    intro δ hδ
    obtain ⟨ρ, hρ0, hρ1, hAdm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
    have hd1 := hdeck.disp δ hδ
    have hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ displacement δ := fun m =>
      le_ciSup (Set.finite_range fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)).bddAbove m
    have hd0 : 0 ≤ displacement δ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
    have hIn : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (shiftedPoint Y E' a δ (hδb δ hδ)) := fun m =>
      (norm_shiftedPoint_le Y E' ha0 ha1 hra (fun m => (hAdm m).1) hd m).trans_lt (max_lt ha1 hd1)
    exact ⟨hIn, fun g hg => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg,
      taylorPoint_baseToAllBounded_comp hroot Y E' ha hAdm hρ0 hρ1 hd0 hd1 hd (hδb δ hδ) hIn g hg⟩⟩
  have hsub : Θ '' D ⊆ F := by
    rintro b ⟨δ, hδ, rfl⟩
    obtain ⟨hIn, hx⟩ := hkey δ hδ
    rw [hΘ δ hδ]
    refine ⟨hIn, fun m => ?_⟩
    show _ = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m))
    rw [evalTsum_map_tower Y E' hwb hYb hIn m, evalTsum_map_tower Y E' hwb hYb ha m]
    obtain ⟨hcg, hxe⟩ := hx (w m) (hwb m)
    rw [← hxe]
    have : baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m)) hcg = baseToAllBounded L (w m) (hwb m) := Subtype.ext (by
      simp only [baseToAllBounded]; rw [comp_tower_of_isDeckTransformation hP hst hdeck hδ m])
    rw [this]
  have hinj : Set.InjOn Θ D := by
    intro δ hδ δ' hδ' h
    rw [hΘ δ hδ, hΘ δ' hδ'] at h
    exact shiftedPoint_injective Y E' ha _ _ h
  have himg : Θ '' D = F := by
    have hfin : (Θ '' D).Finite := Set.finite_of_encard_eq_coe (by rw [hinj.encard_image, hDc])
    exact hfin.eq_of_subset_of_encard_le hsub (by rw [hFc, hinj.encard_image, hDc])
  have ha'F : a' ∈ F := ⟨ha', fun m => (heq m).symm⟩
  rw [← himg] at ha'F
  obtain ⟨δ, hδ, hδa'⟩ := ha'F
  refine ⟨δ, hδ, fun g f f' hg hf hf' => ?_⟩
  obtain ⟨-, hx⟩ := hkey δ hδ
  obtain ⟨hcg, hxe⟩ := hx g hg
  have ef : f = baseToAllBounded L g hg := Subtype.ext hf
  have ef' : f' = baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg := Subtype.ext hf'
  rw [ef, ef', hxe, ← hδa', hΘ δ hδ]

end Desingularization.LogResolution.DeckTransformations
