module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
public import Desingularization.LogResolution.OrthonormalFrames.RingHomRigidity
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
public import Desingularization.LogResolution.AdditivePolynomials.ClosePair

@[expose] public section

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
