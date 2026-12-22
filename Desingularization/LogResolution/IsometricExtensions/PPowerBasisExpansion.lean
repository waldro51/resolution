module

public import Desingularization.LogResolution.IsometricExtensions.CoefficientsInSubring
public import Desingularization.LogResolution.IsometricExtensions.NewtonIteration
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
public import Desingularization.LogResolution.IsometricExtensions.OpenPolydiscFiber
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerMap
public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

section ContinuousRingHomExtension

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

theorem exists_continuous_ringHom_extension {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {j : ℕ}
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (F : IntermediateField K H) [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (φ₀ : K →+* MvPowerSeries (Fin j) H) (hφ₀ : ∀ y, constantCoeff (φ₀ y) = (y : H))
    (hc₀ : ∀ J, Continuous fun y => coeff J (φ₀ y)) :
    ∃ φ : F →+* MvPowerSeries (Fin j) H, (∀ y : K, φ (algebraMap K F y) = φ₀ y) ∧
      (∀ y : F, constantCoeff (φ y) = (y : H)) ∧ ∀ J, Continuous fun y : F => coeff J (φ y) := by
  let _ : Algebra K (MvPowerSeries (Fin j) H) := φ₀.toAlgebra
  have hal : algebraMap K (MvPowerSeries (Fin j) H) = φ₀ := rfl
  let pb : PowerBasis K F := Field.powerBasisOfFiniteOfSeparable K F
  set g := minpoly K pb.gen with hg
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable K pb.gen
  have hcc : (constantCoeff (σ := Fin j) (R := H)).comp φ₀ = K.subtype := by
    ext y; simp [hφ₀]
  have hgH : Polynomial.aeval (pb.gen : H) g = 0 := by
    have := Polynomial.aeval_algHom_apply (IntermediateField.val F) pb.gen g
    rw [minpoly.aeval, map_zero] at this; exact this
  have hgH' : Polynomial.aeval (pb.gen : H) (Polynomial.derivative g) ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero (minpoly.aeval K pb.gen)
    have := Polynomial.aeval_algHom_apply (IntermediateField.val F) pb.gen (Polynomial.derivative g)
    intro h0; apply h
    rw [show F.val pb.gen = (pb.gen : H) from rfl, h0] at this
    exact (map_eq_zero_iff _ (IntermediateField.val F).injective).mp this.symm
  obtain ⟨Y, hY0, hY⟩ := exists_eval_eq_zero_constantCoeff_eq (g.map φ₀) (pb.gen : H)
    (by rw [Polynomial.map_map, hcc, Polynomial.eval_map]; exact hgH)
    (by rw [Polynomial.derivative_map, Polynomial.map_map, hcc, Polynomial.eval_map]; exact hgH')
  have hYa : Polynomial.aeval Y (minpoly K pb.gen) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hal]; exact hY
  let φA := pb.lift Y hYa
  refine ⟨φA.toRingHom, fun y => φA.commutes y, ?_, ?_⟩
  · let ψ : F →ₐ[K] H :=
      { (constantCoeff (σ := Fin j) (R := H)).comp φA.toRingHom with
        commutes' := fun c => by
          show constantCoeff (φA (algebraMap K F c)) = _
          rw [φA.commutes, hal, hφ₀]; rfl }
    have hψ : ψ = F.val := pb.algHom_ext (by
      show constantCoeff (φA pb.gen) = _
      rw [pb.lift_gen]; exact hY0)
    intro y; exact DFunLike.congr_fun hψ y
  · intro J
    obtain ⟨c, hcK, hc0, hc1⟩ := hK1
    let _ : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne
      ⟨⟨c, hcK⟩, fun h => by simp [Subtype.ext_iff] at h; simp [h] at hc0, ne_of_lt hc1⟩
    have : CompleteSpace K := IsClosed.completeSpace_coe (hs := hK)
    have : ContinuousSMul K F := by
      constructor
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      show Continuous fun p : K × F => ((p.1 : H) * (p.2 : H))
      exact ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
    have hcont : ∀ i, Continuous fun y : F => pb.basis.repr y i := fun i =>
      LinearMap.continuous_of_finiteDimensional (pb.basis.coord i)
    have key : ∀ y : F, φA y = ∑ i, φ₀ (pb.basis.repr y i) * Y ^ (i : ℕ) := by
      intro y
      conv_lhs => rw [← pb.basis.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, φA.commutes, hal, pb.basis_eq_pow, map_pow, pb.lift_gen]
    show Continuous fun y : F => coeff J (φA y)
    simp_rw [key, map_sum, coeff_mul]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun p _ => ?_
    exact ((hc₀ p.1).comp (hcont i)).mul continuous_const

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end ContinuousRingHomExtension

section ArtinSchreierSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries
open Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ}

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {ι : E →+* H}

lemma evalTsum_map_artinSchreierSubst (p : ℕ) (a : Fin j) (π : E) {y : Fin j → H} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum y (map ι (artinSchreierSubst p a π m)) = artinSchreierMap p a (ι π) y m := by
  simp only [artinSchreierMap]
  rcases eq_or_ne m a with rfl | hm
  · rw [if_pos rfl, artinSchreierSubst_apply_self, map_sub (map ι), map_pow (map ι), map_mul (map ι), map_X, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X,
      map_pow ι]
  · rw [if_neg hm, artinSchreierSubst_apply_of_ne p π hm, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalTsum_map_subst_artinSchreierSubst (hι : IsIsometric ι) {p : ℕ} (hp : 1 ≤ p) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hw : IsIntegralNoConstant w) (a : Fin j)
    {π : E} (hπ : ‖π‖ ≤ 1) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (artinSchreierMap p a (ι π) fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (w m))) (map ι (v m)) := by
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (w m)) := inOpenUnitPolydisc_evalTsum (isIntegralNoConstant_map ι hι hw) he
  have hASv := isIntegralNoConstant_subst (isIntegralNoConstant_artinSchreierSubst hp a hπ) hv
  rw [evalTsum_map_subst ι hι hw (hASv m).1.hasBoundedCoeffs he, evalTsum_map_subst ι hι (isIntegralNoConstant_artinSchreierSubst hp a hπ) (hv m).1.hasBoundedCoeffs hy]
  congr 1
  funext m'
  exact evalTsum_map_artinSchreierSubst p a π hy m'

end

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

theorem mem_of_isAutFixingOrigin (ι : E →+* H) (hι : IsIsometric ι) (L : Subfield H) (hL : IsClosed (L : Set H))
    (hιL : ∀ a, ι a ∈ L) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsAutFixingOrigin v) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (hz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (v m)) ∈ L) : ∀ m, e m ∈ L := by
  have : CompleteSpace L := hL.completeSpace_coe
  let ιL : E →+* L := ι.codRestrict L hιL
  have hιL' : IsIsometric ιL := fun a => hι a
  have hvL : IsAutFixingOrigin fun m => map ιL (v m) := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAutFixingOrigin_map hιL' hv
  obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hvL
  have hs : IsIsometric L.subtype := fun x => rfl
  have hcomp : ∀ m, map L.subtype (map ιL (v m)) = map ι (v m) := by
    intro m; ext I; simp only [coeff_map]; rfl
  have key := evalMapped_evalMapped_of_subst_eq_X (ι := L.subtype) hs (isIntegralNoConstant_of_isAutFixingOrigin hvL) hv'A h1 he
  let z : Fin j → L := fun m => ⟨_, hz m⟩
  have hzD : ∀ m, ‖z m‖ < 1 := fun m => (inOpenUnitPolydisc_evalTsum (isIntegralNoConstant_map ι hι (isIntegralNoConstant_of_isAutFixingOrigin hv)) he) m
  have hev : evalMapped L.subtype (fun m => map ιL (v m)) e = fun m => L.subtype (z m) := by
    funext m'; simp only [evalMapped, hcomp]; rfl
  intro m
  have hm := congrFun key m
  rw [← hm, hev]
  have hE := Desingularization.LogResolution.FiberSystems.DeckSetTranslation.evalTsum_map L.subtype hs hzD (hv'A m).1.hasBoundedCoeffs
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => L.subtype (z m)) (map L.subtype (v' m)) ∈ L
  rw [hE]
  exact (Desingularization.NonarchimedeanAnalysis.evalTsum z (v' m)).2

end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end ArtinSchreierSubstitution

section ArtinSchreierTower

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

theorem isClosed_of_finiteDimensional {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (F : IntermediateField K H) [FiniteDimensional K F] : IsClosed (F : Set H) := by
  have : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨c, hcK, hc0, hc1⟩ := hK1
  letI : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨(⟨c, hcK⟩ : K)⁻¹, by
        rw [norm_inv]; exact (one_lt_inv₀ hc0).2 hc1⟩ }
  letI : NormedSpace K H :=
    { (inferInstance : Module K H) with
      norm_smul_le := fun a x => by rw [Algebra.smul_def, norm_mul]; rfl }
  have : FiniteDimensional K (Subalgebra.toSubmodule F.toSubalgebra) := ‹FiniteDimensional K F›
  exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule F.toSubalgebra)

open IntermediateField Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber in
theorem forall_separable_exists_isSeparable_mem_of_isArtinSchreierTower {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (K : Subfield H) (hK : IsClosed (K : Set H))
    (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1) (hιK : ∀ a, ι a ∈ K)
    {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsArtinSchreierTower p r W) :
    ∀ (L : IntermediateField K H), FiniteDimensional K L → Algebra.IsSeparable K L →
      ∀ e : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m)) ∈ L) →
      ∃ F : IntermediateField K H, FiniteDimensional K F ∧ Algebra.IsSeparable K F ∧
        IsClosed (F : Set H) ∧ ∀ m, e m ∈ F := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction hW with
  | base v hv =>
    intro L hLf hLs e he hz
    have hLc := isClosed_of_finiteDimensional K hK hK1 L
    exact ⟨L, hLf, hLs, hLc, mem_of_isAutFixingOrigin ι hι L.toSubfield hLc
      (fun a => L.algebraMap_mem ⟨ι a, hιK a⟩) hv he hz⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro L hLf hLs e he hz
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (p := p) (by omega) hw
    set y : Fin j → H := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (w m)) with hy
    have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum (isIntegralNoConstant_map ι hι hwA) he
    have hz' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (artinSchreierMap p a (ι π) y) (map ι (v m)) ∈ L.toSubfield := fun m => by
      have h := evalTsum_map_subst_artinSchreierSubst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he m
      rw [← h]; exact hz m
    have hLc := isClosed_of_finiteDimensional K hK hK1 L
    have hxL := mem_of_isAutFixingOrigin ι hι L.toSubfield hLc (fun a => L.algebraMap_mem ⟨ι a, hιK a⟩) hv
      (inOpenUnitPolydisc_artinSchreierMap hp2 (by rw [hι]; exact hπ1) hyD) hz'
    have : CharP L p := (algebraMap L H).charP (algebraMap L H).injective p
    have hπL : ι π ∈ L := L.algebraMap_mem ⟨ι π, hιK π⟩
    have hπL0 : (⟨ι π, hπL⟩ : L) ≠ 0 := by
      intro h0; apply hπ0
      have : ι π = 0 := congrArg Subtype.val h0
      rw [← norm_eq_zero, ← hι, this, norm_zero]
    set f := artinSchreierPoly p (⟨ι π, hπL⟩ : L) ⟨_, hxL a⟩ with hf
    have hfs : f.Separable := separable_artinSchreierPoly hπL0 _
    have hroot : Polynomial.aeval (y a) f = 0 := by
      simp [hf, artinSchreierPoly, artinSchreierMap]
    have hyL : IsSeparable L (y a) := by
      unfold IsSeparable
      exact hfs.of_dvd (minpoly.dvd _ _ hroot)
    have hyK : IsSeparable K (y a) := IsSeparable.of_algebra_isSeparable_of_isSeparable K hyL
    have h1 : FiniteDimensional K K⟮y a⟯ := adjoin.finiteDimensional hyK.isIntegral
    have h2 : Algebra.IsSeparable K K⟮y a⟯ := (isSeparable_adjoin_simple_iff_isSeparable K H).2 hyK
    refine ih (L ⊔ K⟮y a⟯) inferInstance inferInstance e he fun m => ?_
    show y m ∈ L ⊔ K⟮y a⟯
    rcases eq_or_ne m a with rfl | hm
    · exact le_sup_right (a := L) (mem_adjoin_simple_self K (y m))
    · have := hxL m
      simp only [artinSchreierMap, if_neg hm] at this
      exact le_sup_left (b := K⟮y a⟯) this

theorem exists_isSeparable_isClosed_mem_of_isArtinSchreierTower {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (K : Subfield H) (hK : IsClosed (K : Set H))
    (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1) (hιK : ∀ a, ι a ∈ K)
    (r : ℕ) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (hW : IsArtinSchreierTower p r W) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (hz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m)) ∈ K) :
    ∃ F : IntermediateField K H, FiniteDimensional K F ∧ Algebra.IsSeparable K F ∧
      IsClosed (F : Set H) ∧ ∀ m, e m ∈ F := by
  have hsep : Algebra.IsSeparable K (⊥ : IntermediateField K H) :=
    (le_separableClosure_iff K H ⊥).1 bot_le
  exact forall_separable_exists_isSeparable_mem_of_isArtinSchreierTower ι hι K hK hK1 hιK hW ⊥ inferInstance hsep e he fun m =>
    IntermediateField.mem_bot.2 ⟨⟨_, hz m⟩, rfl⟩

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end ArtinSchreierTower

section SeparableMonomialExpansion

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

theorem exists_sum_monomial_mul_pow_of_isSeparable {H : Type u} [Field H] {p : ℕ} [Fact p.Prime] [CharP H p] (K : Subfield H)
    (A : IntermediateField K H) [FiniteDimensional K A] [Algebra.IsSeparable K A] {j : ℕ}
    (u : Fin j → K)
    (hu : ∀ y : K, ∃ a : (Fin j → Fin p) → K, y = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) :
    ∀ z : A, ∃ c : (Fin j → Fin p) → A,
      z = ∑ I, (∏ m, (algebraMap K A (u m)) ^ (I m : ℕ)) * c I ^ p := by
  intro z
  have hK : CharP K p := (algebraMap K H).charP (algebraMap K H).injective p
  have hA : CharP A p := (algebraMap A H).charP (algebraMap A H).injective p
  have : ExpChar K p := ExpChar.prime (Fact.out)
  let b := Module.finBasis K A
  have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := K) (E := A) p 1
    b.span_eq
  have hz : z ∈ Submodule.span K (Set.range fun i => b i ^ p ^ 1) := by rw [hspan]; trivial
  obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz
  choose a ha using fun k => hu (h k)
  refine ⟨fun I => ∑ k, algebraMap K A (a k I) * b k, ?_⟩
  have hpow : ∀ I, (∑ k, algebraMap K A (a k I) * b k) ^ p
      = ∑ k, algebraMap K A (a k I ^ p) * b k ^ p := by
    intro I
    rw [sum_pow_char]
    simp [mul_pow, map_pow]
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm, ← hh]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, ha k, map_sum, Finset.sum_mul, pow_one]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [map_mul, map_prod, map_pow]
  ring

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end SeparableMonomialExpansion

section FiniteDimensionalCoeffBound

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_norm_linearForm_le_mul_norm {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (A : IntermediateField K H) [FiniteDimensional K A] (f : A →ₗ[K] K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : A, ‖((f z : K) : H)‖ ≤ C * ‖(z : H)‖ := by
  obtain ⟨c, hcK, hc0, hc1⟩ := hK1
  let _ : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne
    ⟨⟨c, hcK⟩, fun h => by simp [Subtype.ext_iff] at h; simp [h] at hc0, ne_of_lt hc1⟩
  have : CompleteSpace K := IsClosed.completeSpace_coe (hs := hK)
  have hsm : ∀ (a : K) (z : A), ‖a • z‖ ≤ ‖a‖ * ‖z‖ := by
    intro a z
    show ‖((a • z : A) : H)‖ ≤ ‖(a : H)‖ * ‖(z : H)‖
    rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]; rfl
  let _ : NormedSpace K A := { norm_smul_le := hsm }
  have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  let F : A →L[K] K := ⟨f, hcont⟩
  exact ⟨‖F‖, norm_nonneg _, fun z => F.le_opNorm z⟩

theorem norm_coeff_mul_pow_le_norm_of_finiteDimensional {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {j : ℕ}
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (A : IntermediateField K H) [FiniteDimensional K A]
    (φ : A →+* MvPowerSeries (Fin j) H) (μ : H) (ν : ℝ) (hμ : ‖μ‖ = ν) (hν : 0 < ν)
    (hφK : ∀ (y : K) (I : Fin j →₀ ℕ), ‖coeff I (φ (algebraMap K A y))‖ * ν ^ I.degree ≤ ‖(y : H)‖)
    (hbdd : ∀ z : A, ∃ C : ℝ, ∀ I : Fin j →₀ ℕ, ‖coeff I (φ z)‖ * ν ^ I.degree ≤ C) :
    ∀ (z : A) (I : Fin j →₀ ℕ), ‖coeff I (φ z)‖ * ν ^ I.degree ≤ ‖(z : H)‖ := by
  classical
  set ψ : A →+* MvPowerSeries (Fin j) H := (rescale (fun _ => μ)).comp φ with hψ
  have hcoeff : ∀ (z : A) (I : Fin j →₀ ℕ),
      ‖coeff I (ψ z)‖ = ‖coeff I (φ z)‖ * ν ^ I.degree := by
    intro z I
    simp only [hψ, RingHom.comp_apply, coeff_rescale, norm_mul]
    rw [mul_comm]; congr 1
    rw [Finsupp.prod, norm_prod]
    simp_rw [norm_pow, hμ]
    rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree]; rfl
  have hB : ∀ z, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (ψ z) := fun z => by
    obtain ⟨C, hC⟩ := hbdd z
    exact ⟨C, fun I => (hcoeff z I).le.trans (hC I)⟩
  have hKb : ∀ y : K, Desingularization.NonarchimedeanAnalysis.supNorm (ψ (algebraMap K A y)) ≤ ‖(y : H)‖ := fun y =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => by rw [hcoeff]; exact hφK y I
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : A, Desingularization.NonarchimedeanAnalysis.supNorm (ψ z) ≤ C * ‖(z : H)‖ := by
    let b := Module.finBasis K A
    have hcb := fun i => exists_norm_linearForm_le_mul_norm K hK hK1 A (b.coord i)
    choose D hD0 hD using hcb
    refine ⟨∑ i, D i * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)), Finset.sum_nonneg fun i _ =>
      mul_nonneg (hD0 i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _), fun z => ?_⟩
    have hz : ψ z = ∑ i, ψ (algebraMap K A (b.repr z i)) * ψ (b i) := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
    have hzn : 0 ≤ ‖(z : H)‖ := norm_nonneg _
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hD0 i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) hzn)
    intro I
    rw [hz, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB (algebraMap K A (b.repr z i))) (hB (b i))) I
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hB (algebraMap K A (b.repr z i))) (hB (b i))
    have h3 := hKb (b.repr z i)
    have h4 : ‖((b.repr z i : K) : H)‖ ≤ D i * ‖(z : H)‖ := by
      have := hD i z; rwa [Module.Basis.coord_apply] at this
    calc ‖coeff I (ψ (algebraMap K A (b.repr z i)) * ψ (b i))‖
        ≤ Desingularization.NonarchimedeanAnalysis.supNorm (ψ (algebraMap K A (b.repr z i))) * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)) := h1.trans h2
      _ ≤ (D i * ‖(z : H)‖) * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)) :=
          mul_le_mul_of_nonneg_right (h3.trans h4) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ = D i * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)) * ‖(z : H)‖ := by ring
  have hSupNormLe : ∀ z : A, Desingularization.NonarchimedeanAnalysis.supNorm (ψ z) ≤ ‖(z : H)‖ := by
    intro z
    have hpow : ∀ n : ℕ, Desingularization.NonarchimedeanAnalysis.supNorm (ψ z) ^ n ≤ C * ‖(z : H)‖ ^ n := by
      intro n
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hB z) n, ← map_pow]
      have := hC (z ^ n)
      rwa [IntermediateField.coe_pow, norm_pow] at this
    by_contra hlt'
    have hlt := not_le.mp hlt'
    set s := Desingularization.NonarchimedeanAnalysis.supNorm (ψ z)
    set t := ‖(z : H)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    rcases eq_or_lt_of_le ht0 with ht | ht
    · have := hpow 1
      rw [← ht] at this hlt
      simp at this
      linarith
    · have h1 : 1 < s / t := (one_lt_div ht).mpr hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
      have := hpow n
      rw [div_pow, lt_div_iff₀ (pow_pos ht n)] at hn
      linarith
  intro z I
  rw [← hcoeff]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB z) I).trans (hSupNormLe z)

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end FiniteDimensionalCoeffBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [Fact p.Prime] [CharP H p]

theorem isSeparable_and_exists_unique_pPow_basis_expansion (hPB : AlmostOrthonormalPBasisOfTaylorBound.{u} p) (hTay : ExistsUniqueTaylorMap.{u} p) (hN : UltrametricInverseFunction.{u}) {Om : Subfield H}
    (hroot : ∀ n : ℕ, 0 < n → ∀ c : Om, ∃ d : Om, d ^ n = c)
    {j : ℕ} {x : Fin j → H} {l : ℝ} (hg : IsGaussPoint Om l x) (hl0 : 0 < l) (hl1 : l < 1)
    {lam : H} (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) (F : IntermediateField H₀ H) [FiniteDimensional H₀ F]
    [Algebra.IsSeparable H₀ F] (heF : ∀ m, e m ∈ F)
    (U : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (hUO : ∀ m, CoeffsMem Om (U m)) (hUi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m))
    (hUx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (U m) = x m) (hlin : jacobianAtOrigin (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m)) ≠ 0)
    (a : Fin j → H) (haO : ∀ m, a m ∈ Om) (hfa : ∀ m, ‖a m + e m‖ ≤ 1)
    (H₁ : Subfield H) (hH₁ : H₁ = H₀ ⊔ Subfield.closure (Set.range e)) :
    (∀ m, IsSeparable H₀ (e m)) ∧ IsClosed (H₁ : Set H) ∧
    ∀ (ν : ℝ) (b : ℕ), 0 < ν → ν < l → ∀ y ∈ H₁, ∃! c : (Fin j → Fin (p ^ b)) → H₁,
      y = ∑ I, (∏ m, (a m + e m) ^ (I m : ℕ)) * (c I : H) ^ p ^ b ∧
        ∀ I, ‖c I‖ ^ p ^ b ≤ ν⁻¹ ^ (j * p ^ b) * ‖y‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hOmp : CharP Om p := RingHom.charP Om.subtype Subtype.val_injective p
  have hH₀p : CharP H₀ p := RingHom.charP H₀.subtype Subtype.val_injective p
  have hperf : ∀ c : Om, ∃ d : Om, d ^ p = c := hroot p hp.pos
  have hOmH₀ : ∀ c ∈ Om, c ∈ H₀ := fun c hc => by
    rw [← SetLike.mem_coe, hH₀]; exact subset_closure (le_sup_left (a := Om) hc)
  have hxH₀ : ∀ m, x m ∈ H₀ := fun m => by
    rw [← SetLike.mem_coe, hH₀]
    exact subset_closure (le_sup_right (a := Om) (Subfield.subset_closure ⟨m, rfl⟩))
  have hH₀c : IsClosed (H₀ : Set H) := by rw [hH₀]; exact isClosed_closure
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlaml; linarith
  have hK1 : ∃ c ∈ H₀, 0 < ‖c‖ ∧ ‖c‖ < 1 := ⟨lam, hOmH₀ _ hlamO, by rw [hlaml]; exact hl0, by
    rw [hlaml]; exact hl1⟩
  have hu : ∀ m, x m / lam ∈ H₀ := fun m => div_mem (hxH₀ m) (hOmH₀ _ hlamO)
  have hopb := isOrthonormalPBasis_div_of_isGaussPoint hg hl0 hperf hlamO hlaml H₀ hH₀ hu
  obtain ⟨T₀, hT₀, -⟩ := hTay (↥H₀) (Fin j) (fun m => ⟨x m / lam, hu m⟩) hopb
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  have hadm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst (P := H) hρ1.le hρ
  have hRi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m)) := fun m =>
    ArtinSchreierTower.hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m)))
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m))).trans
        (ArtinSchreierTower.HasIntegralCoeffs.supNorm_le_one (hUi m)))
  set Ξ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m) - C (x m) with hΞ
  have hΞ0 : ∀ m, constantCoeff (Ξ m) = 0 := fun m => by
    rw [hΞ, map_sub, constantCoeff_comp_translateSubst, hUx, constantCoeff_C, sub_self]
  have hΞi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Ξ m) := fun m I => by
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, hΞ0, norm_zero]; exact zero_le_one
    · rw [hΞ, map_sub, coeff_C, if_neg hI, sub_zero]; exact hRi m I
  set φ₀ := substInvScaledComp H₀ T₀ lam Ξ hΞ0 with hφ₀
  have hφ₀c : ∀ y, constantCoeff (φ₀ y) = (y : H) := fun y => by
    rw [hφ₀, constantCoeff_substInvScaledComp, hT₀.const]
  have hbound : ∀ ν : ℝ, 0 < ν → ν ≤ l → ∀ y J, ‖coeff J (φ₀ y)‖ * ν ^ J.degree ≤ ‖y‖ :=
    fun ν hν hνl y J => norm_coeff_substInvScaledComp_mul_pow_le H₀ T₀ lam Ξ hΞ0 hT₀.le hΞi hlaml hl0 hν hνl (hνl.trans hl1.le) y J
  have hcont : ∀ J, Continuous fun y => coeff J (φ₀ y) := by
    intro J
    let g : H₀ →+ H := (coeff J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H →ₗ[H] H).toAddMonoidHom.comp φ₀.toAddMonoidHom
    have hl2 : 0 < l / 2 := by linarith
    refine AddMonoidHomClass.continuous_of_bound g ((l / 2) ^ J.degree)⁻¹ fun y => ?_
    have := hbound (l / 2) hl2 (by linarith) y J
    rw [← le_div_iff₀ (pow_pos hl2 _), div_eq_mul_inv, mul_comm] at this
    exact this
  have hT₀Om : ∀ ω (hω : ω ∈ Om), T₀ ⟨ω, hOmH₀ ω hω⟩ = C ⟨ω, hOmH₀ ω hω⟩ := by
    intro ω hω
    have h := eq_C_constantCoeff_of_forall_exists_pow_eq (p := p) (T₀ ⟨ω, hOmH₀ ω hω⟩) (fun N => by
      obtain ⟨d, hd⟩ := hroot (p ^ N) (pow_pos hp.pos N) ⟨ω, hω⟩
      refine ⟨T₀ ⟨d, hOmH₀ _ d.2⟩, ?_⟩
      rw [← map_pow]; congr 1; ext
      have := congrArg (fun c : Om => (c : H)) hd
      simpa using this)
    rw [h, hT₀.const]
  have hs : HasSubst (fun m => C lam⁻¹ * Ξ m) := hasSubst_C_inv_mul lam Ξ hΞ0
  have hφ₀Om : ∀ ω (hω : ω ∈ Om), φ₀ ⟨ω, hOmH₀ ω hω⟩ = C ω := by
    intro ω hω
    rw [hφ₀, substInvScaledComp_apply, hT₀Om ω hω, map_C, subst_C]; rfl
  have hφ₀x : ∀ m, φ₀ ⟨x m, hxH₀ m⟩ = C (x m) + Ξ m := by
    intro m
    have hxm : (⟨x m, hxH₀ m⟩ : H₀) = ⟨lam, hOmH₀ _ hlamO⟩ * ⟨x m / lam, hu m⟩ :=
      Subtype.ext (by simp [mul_div_cancel₀ _ hlam0])
    rw [hφ₀, substInvScaledComp_apply, hxm, map_mul, hT₀Om lam hlamO, hT₀.gen m, map_mul, map_C, map_add, map_C,
      map_X, subst_mul hs, subst_C, subst_add hs, subst_C, subst_X hs]
    show C lam * (C (x m / lam) + C lam⁻¹ * Ξ m) = C (x m) + Ξ m
    rw [mul_add, ← map_mul, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hlam0,
      mul_inv_cancel₀ hlam0, map_one, one_mul]
  set A : IntermediateField H₀ H := IntermediateField.adjoin H₀ (Set.range e) with hA
  have hAF : A ≤ F := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 heF)
  have hesep : ∀ m, IsSeparable H₀ (e m) := fun m => by
    have h := Algebra.IsSeparable.isSeparable H₀ (⟨e m, heF m⟩ : F)
    unfold IsSeparable at h ⊢
    rwa [← minpoly.algebraMap_eq (algebraMap F H).injective] at h
  have hAsep : Algebra.IsSeparable H₀ A :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable H₀ H).2 (by
      rintro _ ⟨m, rfl⟩; exact hesep m)
  have hAfin : FiniteDimensional H₀ A :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨m, rfl⟩; exact (hesep m).isIntegral)
  have hAH₁ : A.toSubfield = H₁ := by
    rw [hH₁, hA, IntermediateField.adjoin_toSubfield, Subfield.closure_union]
    congr 1
    rw [show Set.range (algebraMap H₀ H) = (H₀ : Set H) from Subtype.range_coe, Subfield.closure_eq]
  have hH₁c : IsClosed (H₁ : Set H) := by
    rw [← hAH₁]; exact isClosed_of_finiteDimensional H₀ hH₀c hK1 A
  refine ⟨hesep, hH₁c, ?_⟩
  obtain ⟨φ, hφK, hφc, hφcont⟩ := exists_continuous_ringHom_extension H₀ hH₀c hK1 A φ₀ hφ₀c hcont
  have hAc : IsClosed (A : Set H) := isClosed_of_finiteDimensional H₀ hH₀c hK1 A
  have hOmA : ∀ c ∈ Om, c ∈ A := fun c hc => by
    have : algebraMap H₀ H ⟨c, hOmH₀ c hc⟩ ∈ A := A.algebraMap_mem _
    exact this
  let eA : Fin j → A := fun m => ⟨e m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩
  let xA : Fin j → A := fun m => algebraMap H₀ A ⟨x m, hxH₀ m⟩
  have hφx : ∀ m, φ (xA m) = C (x m) + Ξ m := fun m => by rw [hφK, hφ₀x]
  have hφOm : ∀ c (hc : c ∈ Om), φ ⟨c, hOmA c hc⟩ = C c := fun c hc => by
    have : (⟨c, hOmA c hc⟩ : A) = algebraMap H₀ A ⟨c, hOmH₀ c hc⟩ := rfl
    rw [this, hφK, hφ₀Om c hc]
  have hφU : ∀ m, C (x m) + Ξ m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => φ (eA i)) (U m) := by
    intro m
    let U' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j A := fun I => ⟨coeff I (U m), hOmA _ (hUO m I)⟩
    have hsH : HasSum (fun I : Fin j →₀ ℕ => coeff I (U m) * I.prod fun i k => e i ^ k) (x m) := by
      rw [← hUx m]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval he (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m))).hasSum
    have hsA : HasSum (fun I : Fin j →₀ ℕ => coeff I U' * I.prod fun i k => eA i ^ k) (xA m) := by
      rw [← (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : A → H)).hasSum_iff
        (g := A.val)]
      convert hsH using 1
      · funext I
        simp [U', eA, Finsupp.prod]
        exact Or.inl rfl
      · rfl
    have h := map_evalTsum_eq_comp φ hφcont eA U' (U m) (fun I => hφOm _ (hUO m I)) hsA.summable
    rw [show Desingularization.NonarchimedeanAnalysis.evalTsum eA U' = xA m from hsA.tsum_eq, hφx] at h
    exact h
  set Z : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun i => φ (eA i) - C (e i) with hZ
  have hZ0 : ∀ i, constantCoeff (Z i) = 0 := fun i => by
    rw [hZ, map_sub, hφc, constantCoeff_C, sub_self]
  have hZΞ : ∀ m, subst Z (Ξ m) = Ξ m := by
    intro m
    have h := hφU m
    have h2 : (fun i => φ (eA i)) = fun i => C (e i) + Z i := funext fun i => by rw [hZ]; ring
    rw [h2, comp_add_C_eq_comp_translateSubst he (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m)) hZ0] at h
    have h3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m) = C (x m) + Ξ m := by rw [hΞ]; ring
    rw [h3, comp_C_add hZ0, add_right_inj] at h
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hZ0]; exact h.symm
  have hlinΞ : jacobianAtOrigin Ξ ≠ 0 := by
    have : Ξ = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m) - C (x m) := rfl
    rw [this, jacobianAtOrigin_sub_C]; exact hlin
  obtain ⟨⟨s, hsN, -⟩, -⟩ := hN j H Ξ (fun m => ⟨hΞi m, hΞ0 m⟩) hlinΞ
  have hZX : ∀ i, Z i = X i := by
    intro i
    have hsZ := hasSubst_of_constantCoeff_zero hZ0
    have hsΞ := hasSubst_of_constantCoeff_zero hΞ0
    calc Z i = subst Z (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := (subst_X hsZ i).symm
      _ = subst Z (subst Ξ (s i)) := by rw [(hsN i).2.2]
      _ = subst (fun k => subst Z (Ξ k)) (s i) := subst_comp_subst_apply hsΞ hsZ _
      _ = subst Ξ (s i) := by simp_rw [hZΞ]
      _ = X i := (hsN i).2.2
  have hφe : ∀ i, φ (eA i) = C (e i) + X i := fun i => by
    rw [← hZX i, hZ]; ring
  have hmemA : ∀ c ∈ H₀, c ∈ A.toSubfield := fun c hc => A.algebraMap_mem ⟨c, hc⟩
  have heA : ∀ i, e i ∈ A.toSubfield := fun i => (eA i).2
  have hΞA : ∀ m, CoeffsMem A.toSubfield (Ξ m) := fun m =>
    coeffsMem_sub (coeffsMem_comp A.toSubfield hAc (coeffsMem_translateSubst heA) fun I => hmemA _ (hOmH₀ _ (hUO m I)))
      (coeffsMem_C (hmemA _ (hxH₀ m)))
  have hφ₀A : ∀ r : H₀, CoeffsMem A.toSubfield (φ₀ r) := fun r J => by
    rw [hφ₀, coeff_substInvScaledComp]
    refine sum_mem fun K _ => mul_mem (hmemA _ (coeff K (T₀ r)).2) ?_
    refine coeffsMem_monomialSubst (fun m => coeffsMem_mul (coeffsMem_C ?_) (hΞA m)) K J
    exact inv_mem (hmemA _ (hOmH₀ _ hlamO))
  have hadj : A.toSubalgebra = Algebra.adjoin H₀ (Set.range e) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by
      rintro _ ⟨m, rfl⟩; exact (hesep m).isIntegral.isAlgebraic)
  have hgood : ∀ ν' : ℝ, 0 < ν' → ν' ≤ l → ∀ z : A, CoeffsMem A.toSubfield (φ z) ∧ IsBoundedAtRadius ν' (φ z) := by
    intro ν' hν' hν'l z
    have hz : (z : H) ∈ Algebra.adjoin H₀ (Set.range e) := by rw [← hadj]; exact z.2
    have key : ∀ (w : H) (hw : w ∈ Algebra.adjoin H₀ (Set.range e)),
        CoeffsMem A.toSubfield (φ ⟨w, by rw [← hadj] at hw; exact hw⟩) ∧
          IsBoundedAtRadius ν' (φ ⟨w, by rw [← hadj] at hw; exact hw⟩) := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        have : (⟨e i, _⟩ : A) = eA i := rfl
        rw [this, hφe]
        exact ⟨coeffsMem_add (coeffsMem_C (heA i)) (coeffsMem_X _ i), (isBoundedAtRadius_C ν' _).add (isBoundedAtRadius_X hν'.le i) hν'.le⟩
      | algebraMap r =>
        have : (⟨algebraMap H₀ H r, _⟩ : A) = algebraMap H₀ A r := rfl
        rw [this, hφK]
        exact ⟨hφ₀A r, ⟨‖r‖, fun I => hbound ν' hν' hν'l r I⟩⟩
      | add w w' hw hw' ih ih' =>
        have : (⟨w + w', _⟩ : A) = ⟨w, by rw [← hadj] at hw; exact hw⟩ +
          ⟨w', by rw [← hadj] at hw'; exact hw'⟩ := rfl
        rw [this, map_add]
        exact ⟨coeffsMem_add ih.1 ih'.1, ih.2.add ih'.2 hν'.le⟩
      | mul w w' hw hw' ih ih' =>
        have : (⟨w * w', _⟩ : A) = ⟨w, by rw [← hadj] at hw; exact hw⟩ *
          ⟨w', by rw [← hadj] at hw'; exact hw'⟩ := rfl
        rw [this, map_mul]
        exact ⟨coeffsMem_mul ih.1 ih'.1, ih.2.mul ih'.2 hν'⟩
    exact key z hz
  subst hAH₁
  intro ν b hν hνl y hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hl0 ((div_lt_one hl0).2 hνl)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨d, hd⟩ := hroot n hn0 (⟨lam, hlamO⟩ ^ (n + 1))
  have hdn : ‖(d : H)‖ ^ n = l ^ (n + 1) := by
    have := congrArg (fun c : Om => ‖(c : H)‖) hd
    simpa [norm_pow, hlaml] using this
  set ν'' := ‖(d : H)‖ with hν''
  have hν''0 : 0 < ν'' := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_pow hn0.ne'] at hdn
    exact (pow_pos hl0 _).ne' hdn.symm
  have hν''l : ν'' < l := by
    have : ν'' ^ n < l ^ n := by
      rw [hdn, pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hl0 _) hl1
    exact lt_of_pow_lt_pow_left₀ n hl0.le this
  have hνν'' : ν ≤ ν'' := by
    have h1 : ν ^ n ≤ ν'' ^ n := by
      rw [hdn, pow_succ]
      have : ν ^ n = (ν / l) ^ n * l ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_pos hl0 _).ne']
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_left hn.le (pow_nonneg hl0.le _)
    exact le_of_pow_le_pow_left₀ hn0.ne' hν''0.le h1
  have hNormCoeffMulPowLe := norm_coeff_mul_pow_le_norm_of_finiteDimensional H₀ hH₀c hK1 A φ d ν'' rfl hν''0
    (fun r I => by rw [hφK]; exact hbound ν'' hν''0 hν''l.le r I)
    (fun z => (hgood ν'' hν''0 hν''l.le z).2)
  let ι' : A.toSubfield →+* A :=
    { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨ψ', hψ'⟩ := exists_ringHom_lift_of_coeffsMem A.toSubfield (φ.comp ι')
    (fun z => (hgood l hl0 le_rfl (ι' z)).1)
  have hcoe : ∀ z I, ((coeff I (ψ' z) : A.toSubfield) : H) = coeff I (φ (ι' z)) := fun z I => by
    have := congrArg (coeff I) (hψ' z); rw [coeff_map] at this; exact this
  have hAp : CharP A.toSubfield p := RingHom.charP A.toSubfield.subtype Subtype.val_injective p
  let f : Fin j → A.toSubfield := fun m => ⟨a m + e m, add_mem (hmemA _ (hOmH₀ _ (haO m))) (heA m)⟩
  let yv : Fin j → A.toSubfield := fun m => ⟨x m / lam, hmemA _ (hu m)⟩
  have hspan : ∀ w : A.toSubfield, ∃ c : (Fin j → Fin p) → A.toSubfield,
      w = ∑ I, evalMonomial yv I * c I ^ p := by
    intro w
    obtain ⟨c, hc⟩ := exists_sum_monomial_mul_pow_of_isSeparable H₀ A (fun m => (⟨x m / lam, hu m⟩ : H₀)) hopb.1 (ι' w)
    refine ⟨fun I => ⟨(c I : H), (c I).2⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hc
    simp only [evalMonomial, yv]
    push_cast at this ⊢
    exact this
  have hconst : ∀ w : A.toSubfield, constantCoeff (ψ' w) = w := fun w => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, hcoe, coeff_zero_eq_constantCoeff_apply, hφc]; rfl
  have hgen : ∀ m, ψ' (f m) = C (f m) + X m := by
    intro m
    apply map_subtype_injective A.toSubfield
    rw [hψ', RingHom.comp_apply]
    have : ι' (f m) = ⟨a m, hOmA _ (haO m)⟩ + eA m := rfl
    rw [this, map_add, hφOm _ (haO m), hφe, map_add, map_C, map_X]
    show _ = C (a m + e m) + X m
    rw [map_add]; ring
  have hbd : ∀ (w : A.toSubfield) (I : Fin j →₀ ℕ), ‖coeff I (ψ' w)‖ * ν ^ I.degree ≤ ‖w‖ := by
    intro w I
    have h1 : ‖coeff I (ψ' w)‖ = ‖coeff I (φ (ι' w))‖ := by
      rw [← hcoe]; rfl
    rw [h1]
    calc ‖coeff I (φ (ι' w))‖ * ν ^ I.degree ≤ ‖coeff I (φ (ι' w))‖ * ν'' ^ I.degree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν.le hνν'' _) (norm_nonneg _)
      _ ≤ ‖((ι' w : A) : H)‖ := hNormCoeffMulPowLe (ι' w) I
      _ = ‖w‖ := rfl
  have hres := hPB A.toSubfield j b f yv ψ' ν hν (hνl.trans hl1).le (fun m => hfa m) hspan hconst
    hgen hbd ⟨y, hy⟩
  refine (existsUnique_congr fun c => ?_).1 hres
  refine and_congr ?_ Iff.rfl
  rw [Subtype.ext_iff]
  push_cast
  rfl
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries
