import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
import Desingularization.CompleteValuedFields.SupNormEvalTsum

section MapEvaluation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] {σ : Type} [Finite σ] [LinearOrder σ]

lemma monomialEval_map (i : P →+* Q) (a : σ → P) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => i (a m)) I = i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma evalTsum_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {a : σ → P} (ha : ∀ m, ‖a m‖ < 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (a m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Eq.trans ?_ h.tsum_eq
  congr 1
  funext I
  simp [coeff_map, monomialEval_map]

end

lemma evalTsum_zero {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

lemma jacobianAtOrigin_eq_constantCoeff_jacobian {j : ℕ} {P : Type u} [NormedField P] (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma jacobianAtOrigin_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : jacobianAtOrigin (fun m => map i (f m)) = i (jacobianAtOrigin f) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1

section
variable {E Q : Type u} [NormedField E] [NormedField Q] [IsUltrametricDist Q]

lemma norm_apply_eq_of_norm_sub_le {φ ξ : E →+* Q} (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖φ x - ξ x‖ ≤ c * ‖x‖) (x : E) : ‖φ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hlt : ‖φ x - ξ x‖ < ‖ξ x‖ := by
    rw [hξ]
    exact (h x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hc)
  have : φ x = ξ x + (φ x - ξ x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hξ]

lemma apply_eq_of_norm_sub_le_of_forall_pow_eq {p : ℕ} [Fact p.Prime] [CharP Q p] {φ ξ : E →+* Q} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 1) (h : ∀ x, ‖φ x - ξ x‖ ≤ c * ‖x‖) {x : E} (hx : ∀ N : ℕ, ∃ y : E, y ^ p ^ N = x) :
    φ x = ξ x := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have hb : ∀ N : ℕ, ‖φ x - ξ x‖ ≤ ‖x‖ * c ^ N := by
    intro N
    obtain ⟨y, rfl⟩ := hx N
    rw [map_pow, map_pow, ← sub_pow_char_pow, norm_pow, norm_pow]
    calc ‖φ y - ξ y‖ ^ p ^ N ≤ (c * ‖y‖) ^ p ^ N := pow_le_pow_left₀ (norm_nonneg _) (h y) _
      _ = ‖y‖ ^ p ^ N * c ^ p ^ N := by ring
      _ ≤ ‖y‖ ^ p ^ N * c ^ N := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hc0 hc.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have ht : Filter.Tendsto (fun N : ℕ => ‖x‖ * c ^ N) Filter.atTop (nhds (‖x‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).const_mul _
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht hb

end

end Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

end MapEvaluation

section AgreeWithinDistance

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {p : ℕ}

lemma norm_embedding_algebraMap {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : P) :
    ‖G.ψ (algebraMap P G.O x)‖ = ‖x‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O x : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C x := by
    show algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) x = C x
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

lemma charP_field [CharP k p] {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) :
    CharP G.E p :=
  charP_of_injective_ringHom ((G.ψ.comp (algebraMap P G.O)).comp (algebraMap k P)).injective p

lemma hasBoundedCoeffs_map_taylor {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (G.taylor x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hξ]; exact G.norm_coeff_taylor_le _ _⟩

theorem exists_agreeWithinDistance_of_mem_fiber [Fact p.Prime] [CharP k p] (hUU : RingHomUniqueAndDisplaced.{u} p) {j : ℕ} {P : Type u}
    [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (β : Fin j → G.O) (hac : IsAlgClosed P) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] (ξ : G.E →+* Q) (hξ : IsIsometric ξ) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hcm : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m)))) = map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (a : Fin j → P) (ha : a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ∃ T : G.E →+* Q, (∀ m, T (G.ψ (G.u m)) = ξ (G.ψ (G.u m)) + Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i (a l)) (τ m)) ∧
      ∃ d : ℝ, d < 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ T := by
  have : CharP G.E p := charP_field (k := k) G
  have : CharP Q p := charP_of_injective_ringHom ξ.injective p
  have := hac
  set ia : Fin j → Q := fun l => i (a l) with hia_def
  have hia : ∀ l, ‖ia l‖ < 1 := fun l => by rw [hia_def, hi]; exact ha.1 l
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hia
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτ0, norm_zero]; exact hρ0⟩
  set a' : Fin j → Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum ia (τ m) with ha'_def
  have ha' : ∀ m, ‖a' m‖ ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA hρ0 hρ1.le hρ
  obtain ⟨φ, hφu, hφc, hφs⟩ := (hUU G.E (Fin j) _ G.opb Q ξ (fun x => (hξ x).le)).2 inferInstance
    G.taylor ⟨G.constantCoeff_taylor, G.taylor_coordinate, G.norm_coeff_taylor_le⟩ a' ρ hρ0 hρ1 ha'
  refine ⟨φ, hφu, ρ, hρ1, ⟨fun x => ⟨hξ x, norm_apply_eq_of_norm_sub_le hξ hρ1 hφc x⟩, fun c => ?_, fun m => ?_⟩, hφc⟩
  · refine (apply_eq_of_norm_sub_le_of_forall_pow_eq hρ0 hρ1 hφc fun N => ?_).symm
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos N)
    exact ⟨G.ψ (algebraMap P G.O z), by rw [← map_pow, ← map_pow, hz]⟩
  · have hB := hasBoundedCoeffs_map_taylor G ξ hξ (G.ψ (β m))
    have hβb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 (β m).2
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum ia (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) =
        Desingularization.NonarchimedeanAnalysis.evalTsum a' (map ξ (G.taylor (G.ψ (β m)))) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hρ0 hρ1 hρ hB
    have e0 : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) = ξ (G.ψ (β m)) := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hρ0 hρ1 (fun _ => by simp [hρ0]) hB]
      have : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (τ m)) = 0 := by
        funext m; rw [evalTsum_zero, hτ0]; rfl
      rw [this, evalTsum_zero, constantCoeff_map, G.constantCoeff_taylor]
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum ia (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
      rw [hia_def, evalTsum_map i hi ha.1 hβb, ha.2 m, evalTsum_zero, constantCoeff_map]
    have hsum := (hφs (G.ψ (β m))).tsum_eq
    calc ξ (G.ψ (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) := e0.symm
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by rw [hcm]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum ia (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := e2.symm
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum ia (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) := by rw [hcm]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map ξ (G.taylor (G.ψ (β m)))) := e1
      _ = φ (G.ψ (β m)) := by
        rw [← hsum, Desingularization.NonarchimedeanAnalysis.evalTsum]; congr 1

theorem exists_infinite_agreeWithinDistance_of_infinite_fiber [Fact p.Prime] [CharP k p] (hUU : RingHomUniqueAndDisplaced.{u} p) (hN : UltrametricInverseFunction.{u}) {j : ℕ}
    {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hinf : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Infinite) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : CompleteSpace Q)
      (ξ : G.E →+* Q) (S : Set (G.E →+* Q)), IsIsometric ξ ∧ S.Infinite ∧
      ∀ T ∈ S, ∃ d : ℝ, d < 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ T := by
  obtain ⟨Q, _, _, _, ξ, g, τ, hbig, hξ, hτ0, hg, hτ, hcm, -, -⟩ := hH.gen
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hH.big.sph
  set i : P →+* Q := (g : Q →+* Q).comp ((ξ.comp G.ψ).comp (algebraMap P G.O)) with hi_def
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    simp only [hi_def, RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom]
    rw [hg, hξ, norm_embedding_algebraMap]
  have hcm' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m)))) = map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => by
    rw [hcm m]; ext I; simp [coeff_map, hi_def]
  have key := fun (a : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =>
    exists_agreeWithinDistance_of_mem_fiber (k := k) hUU G β hH.big.ac ξ hξ i hi τ hτ hτ0 hcm' a a.2
  choose F hFu hFp using key
  have hlin : ‖jacobianAtOrigin τ‖ = 1 := by rw [jacobianAtOrigin_eq_constantCoeff_jacobian]; exact hτ.2
  obtain ⟨-, hinj⟩ := hN j Q τ (fun m => ⟨(hτ.1 m).1, hτ0 m⟩)
    (by intro h; rw [h, norm_zero] at hlin; exact zero_ne_one hlin)
  have hn : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), ‖fun l => i ((c : Fin j → P) l)‖ < ‖jacobianAtOrigin τ‖ :=
    fun c => by
      rw [hlin]; exact (pi_norm_lt_iff zero_lt_one).2 fun l => by rw [hi]; exact c.2.1 l
  have hFinj : Function.Injective F := by
    intro a b hab
    have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i ((a : Fin j → P) l)) (τ m) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i ((b : Fin j → P) l)) (τ m) := by
      intro m
      have := congrArg (fun T => T (G.ψ (G.u m))) hab
      simp only [hFu] at this
      exact add_left_cancel this
    have h2 := hinj _ _ (hn a) (hn b) h1
    apply Subtype.ext; funext l
    exact i.injective (congrFun h2 l)
  have : Infinite (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := hinf.to_subtype
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, Set.range F, hξ,
    Set.infinite_range_of_injective hFinj, ?_⟩
  rintro _ ⟨a, rfl⟩; exact hFp a

end Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

end AgreeWithinDistance

section FiniteAgreementSets

universe u
namespace Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

section
variable {E Q : Type u} [Field E] [Field Q]

lemma finite_setOf_eq_on_subfield (K : Subfield E) [FiniteDimensional K E] (T₀ : E →+* Q) :
    {T : E →+* Q | ∀ x ∈ K, T x = T₀ x}.Finite := by
  let _ : Algebra K Q := (T₀.comp K.subtype).toAlgebra
  have := minpoly.AlgHom.fintype K E Q
  refine (Set.finite_range (fun φ : E →ₐ[K] Q => (φ : E →+* Q))).subset ?_
  intro T hT
  exact ⟨{ T with commutes' := fun r => hT _ r.2 }, rfl⟩

lemma finite_setOf_apply_of_isIntegral (K : Subfield E) (a : E) (ha : IsIntegral K a) (ξ : E →+* Q) :
    {v | ∃ T : E →+* Q, (∀ x ∈ K, T x = ξ x) ∧ T a = v}.Finite := by
  classical
  have hf : (minpoly K a).map (ξ.comp K.subtype) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero ha)
  refine (((minpoly K a).map (ξ.comp K.subtype)).roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨T, hT, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot,
    Polynomial.eval_map]
  have h1 : ξ.comp K.subtype = T.comp K.subtype := by
    ext x
    exact (hT x x.2).symm
  rw [h1]
  calc Polynomial.eval₂ (T.comp K.subtype) (T a) (minpoly K a)
      = T (Polynomial.eval₂ K.subtype a (minpoly K a)) := (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = T (Polynomial.aeval a (minpoly K a)) := rfl
    _ = 0 := by rw [minpoly.aeval, map_zero]

lemma exists_pair_eq_on_finset_ne (Kh K : Subfield E) [FiniteDimensional K E] (s : Finset E)
    (hs : ∀ a ∈ s, IsIntegral Kh a) (ξ : E →+* Q) (S : Set (E →+* Q)) (hS : S.Infinite)
    (hK : ∀ T ∈ S, ∀ x ∈ Kh, T x = ξ x) :
    ∃ T ∈ S, ∃ T' ∈ S, (∀ a ∈ s, T a = T' a) ∧ ∃ x ∈ K, T x ≠ T' x := by
  by_contra hne
  push Not at hne
  apply hS
  let Φ : (E →+* Q) → (s → Q) := fun T a => T a
  have hV : (Φ '' S).Finite := by
    refine (Set.Finite.pi
      (t := fun a : s => {v | ∃ T : E →+* Q, (∀ x ∈ Kh, T x = ξ x) ∧ T a = v})
      fun a => finite_setOf_apply_of_isIntegral Kh a (hs a a.2) ξ).subset ?_
    rintro _ ⟨T, hT, rfl⟩ a _
    exact ⟨T, hK T hT, rfl⟩
  have hsub : S ⊆ ⋃ v ∈ Φ '' S, S ∩ Φ ⁻¹' {v} := fun T hT =>
    Set.mem_biUnion ⟨T, hT, rfl⟩ ⟨hT, rfl⟩
  refine (hV.biUnion fun v hv => ?_).subset hsub
  obtain ⟨T₀, hT₀, rfl⟩ := hv
  refine (finite_setOf_eq_on_subfield K T₀).subset ?_
  rintro T ⟨hT, hTv⟩ x hx
  have hTv' : Φ T = Φ T₀ := hTv
  exact hne T hT T₀ hT₀ (fun a ha => congrFun hTv' ⟨a, ha⟩) x hx

end

end Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

end FiniteAgreementSets

section SeparatedSubstMap

open scoped TensorProduct
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {p : ℕ}

lemma norm_add_add_le {H : Type u} [NormedField H] [IsUltrametricDist H] {u v w : H} {C : ℝ}
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ C) : ‖u + v + w‖ ≤ C := by
  have h1 : ‖u + v‖ ≤ C :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hw)

lemma norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_sub_substMap_le_of_separatesPartners (hPt : GraphPointsFiniteSeparated.{u} k p) {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    {Kh : Subfield G.E} {γ l : ℝ} (L : TowerLevel p G β Kh γ) (hKcl : IsClosed (Kh : Set G.E))
    (hKP : ∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) (hKβ : ∀ m, G.ψ (β m) ∈ Kh)
    (hl0 : 0 < l) (hlγ : l < γ ^ 2) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m₀ r : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {c c₁ : ℝ}
    (hS : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c) (hc1 : c₁ ≤ c)
    {z : G.E ⊗[Kh] G.E → ℝ} (R : GaussRealization Kh l z) (hW : L.DistanceLe M b R c₁) {d : ℝ} (hd : d < 1)
    (hdist : ∀ a, ‖R.ι₁ a - R.ι₂ a‖ ≤ d * ‖a‖) :
    ∀ y, ‖R.ι₁ (L.σ y) - R.ι₂ (L.σ y)‖ ≤ l / γ * ‖y‖ := by
  obtain ⟨ρ, s₀, hρ1, -, hP⟩ := hPt j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1
  have hx : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  obtain ⟨e₁, e₂, T₁, T₂, hP1, hP2, hb, hDl⟩ := hW
  obtain ⟨-, h1iso, h1c, h1P, h1β, -, h1σ, -⟩ := (hP R.H R.ι₁ R.x R.iso.1 hx).1 e₁ T₁ hP1
  obtain ⟨-, h2iso, h2c, h2P, h2β, -, h2σ, -⟩ := (hP R.H R.ι₂ R.x R.iso.2 hx).1 e₂ T₂ hP2
  have hmap : ∀ m, map R.ι₁ (L.tn m) = map R.ι₂ (L.tn m) := fun m => by
    ext I; rw [coeff_map, coeff_map]; exact R.agree _ (L.tn_mem m I)
  have hpart : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β (max ρ d) T₁ T₂ := by
    refine ⟨⟨fun x => ⟨h1iso x, h2iso x⟩, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
    · rw [h1P, h2P]; exact R.agree _ (hKP c)
    · rw [h1β, h2β, hmap]
    · have e : T₂ x - T₁ x = (T₂ x - R.ι₂ x) + (R.ι₂ x - R.ι₁ x) + (R.ι₁ x - T₁ x) := by ring
      have hx0 := norm_nonneg x
      rw [e]
      refine norm_add_add_le ((h2c x).trans ?_) ?_ ?_
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
      · rw [norm_sub_rev]
        exact (hdist x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
      · rw [norm_sub_rev]
        exact (h1c x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
  have hDlc : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c :=
    ⟨hDl.1.trans hc1, fun a b => ⟨(hDl.2 a b).1.trans hc1, (hDl.2 a b).2.trans hc1⟩⟩
  have hT : T₁ = T₂ := hS R.H T₁ T₂ (max ρ d) (max_lt hρ1 hd) hpart hb hDlc
  intro y
  have e : R.ι₁ (L.σ y) - R.ι₂ (L.σ y) =
      (R.ι₁ (L.σ y) - T₁ (L.σ y)) + (T₂ (L.σ y) - R.ι₂ (L.σ y)) + 0 := by rw [hT]; ring
  rw [e]
  refine norm_add_add_le ?_ (h2σ y) (by rw [norm_zero]; positivity)
  rw [norm_sub_rev]
  exact h1σ y

lemma norm_embedding_coordinate {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (m : Fin j) :
    ‖G.ψ (G.u m)‖ = 1 := by
  rw [G.iso, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]

lemma norm_embedding_le_one {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G.O)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma jacobianAtOrigin_sub_C {j : ℕ} {E : Type u} [NormedField E] (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (x : Fin j → E) :
    jacobianAtOrigin (fun m => F m - C (x m)) = jacobianAtOrigin F := by
  unfold jacobianAtOrigin; congr 1; ext a b
  simp [coeff_C, Finsupp.single_eq_zero]

theorem apply_substMap_eq_of_dist_le [Fact p.Prime] [CharP k p] (hUU : RingHomUniqueAndDisplaced.{u} p) (hN : UltrametricInverseFunction.{u}) {j : ℕ}
    {P : Type u} [NormedField P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
    {Kh : Subfield G.E} {γ l : ℝ} (L : TowerLevel p G β Kh γ) (hl0 : 0 < l) (hlγ : l < γ ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] (T T' : G.E →+* Q) (hT : IsIsometric T) (hKh : ∀ a ∈ Kh, T a = T' a)
    (hclose : ∀ y, ‖T (L.σ y) - T' (L.σ y)‖ ≤ l / γ * ‖y‖) :
    ∀ y, T (L.σ y) = T' (L.σ y) := by
  have : CharP G.E p := charP_field (k := k) G
  set φ : G.E →+* Q := T.comp L.σ with hφ
  set φ' : G.E →+* Q := T'.comp L.σ with hφ'
  have hφiso : ∀ x, ‖φ x‖ = ‖x‖ := fun x => by rw [hφ, RingHom.comp_apply, hT, L.sig.1]
  set c' := l / γ with hc'
  have hc'0 : 0 ≤ c' := div_nonneg hl0.le hγ0.le
  have hc'γ : c' < γ := by rw [hc', div_lt_iff₀ hγ0]; nlinarith
  have hc'1 : c' < 1 := hc'γ.trans hγ1
  have hcl : ∀ x, ‖φ' x - φ x‖ ≤ c' * ‖x‖ := fun x => by
    rw [norm_sub_rev]; exact hclose x
  set u : Fin j → G.E := fun m => G.ψ (G.u m) with hu
  set z' : Fin j → Q := fun m => φ' (u m) - φ (u m) with hz'
  have hz'c : ∀ m, ‖z' m‖ ≤ c' := fun m => by
    have := hcl (u m); rw [hu, norm_embedding_coordinate, mul_one] at this; exact this
  have hUφ := hUU G.E (Fin j) u G.opb Q φ (fun x => (hφiso x).le)
  obtain ⟨φ'', h''u, h''c, h''s⟩ := hUφ.2 inferInstance G.taylor ⟨G.constantCoeff_taylor, G.taylor_coordinate, G.norm_coeff_taylor_le⟩ z' c'
    hc'0 hc'1 hz'c
  have hU'' := hUU G.E (Fin j) u G.opb Q φ'' (fun x => (norm_apply_eq_of_norm_sub_le hφiso hc'1 h''c x).le)
  have heq : φ' = φ'' := by
    refine hU''.1 φ' c' hc'1 (fun x => ?_) (fun m => ?_)
    · have e : φ' x - φ'' x = (φ' x - φ x) - (φ'' x - φ x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le (hcl x) (h''c x))
    · rw [h''u m, hz']; ring
  set V : Fin j → G.E := fun m => G.ψ (L.U m) with hV
  have hV1 : ∀ m, ‖V m‖ ≤ 1 := fun m => norm_embedding_le_one G (L.U m) (L.U_int m)
  have hVK : ∀ m, φ' (V m) = φ (V m) := fun m => (hKh _ (L.U_mem m)).symm
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map φ (G.taylor (V m) - C (V m)) with hf
  have hfi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f m) ∧ constantCoeff (f m) = 0 := by
    intro m
    refine ⟨fun I => ?_, ?_⟩
    · rw [hf, coeff_map, hφiso, map_sub]
      refine (norm_sub_le_max _ _).trans (max_le ((G.norm_coeff_taylor_le _ _).trans (hV1 m)) ?_)
      rw [coeff_C]; split_ifs
      · exact hV1 m
      · rw [norm_zero]; exact zero_le_one
    · rw [hf, constantCoeff_map, map_sub, constantCoeff_C, G.constantCoeff_taylor, sub_self, map_zero]
  have hlin : γ ≤ ‖jacobianAtOrigin f‖ := by
    have e : jacobianAtOrigin f = φ (jacobianAtOrigin fun m => G.taylor (G.ψ (L.U m))) := by
      rw [hf, jacobianAtOrigin_map, jacobianAtOrigin_sub_C]
    rw [e, hφiso]; exact L.big
  have hlin0 : jacobianAtOrigin f ≠ 0 := by
    intro h; rw [h, norm_zero] at hlin; linarith
  obtain ⟨-, hinj⟩ := hN j Q f hfi hlin0
  have hz'1 : ∀ m, ‖z' m‖ < 1 := fun m => (hz'c m).trans_lt hc'1
  have hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z' (f m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (f m) := by
    intro m
    rw [evalTsum_zero, (hfi m).2]
    show Desingularization.NonarchimedeanAnalysis.evalTsum z' (map φ (G.taylor (V m) - C (V m))) = 0
    rw [map_sub, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz'1 (hasBoundedCoeffs_map_taylor G φ hφiso _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    have hs := (h''s (V m)).tsum_eq
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum z' (map φ (G.taylor (V m))) = φ'' (V m) := by
      rw [← hs, Desingularization.NonarchimedeanAnalysis.evalTsum]; congr 1
    rw [e2, ← heq, hVK, sub_self]
  have hz0 : z' = 0 := hinj z' 0
    (((pi_norm_le_iff_of_nonneg hc'0).2 hz'c).trans_lt (hc'γ.trans_le hlin))
    (by rw [norm_zero]; exact hγ0.trans_le hlin) hev
  have hφφ : φ' = φ := hUφ.1 φ' c' hc'1 hcl fun m => by
    have := congrFun hz0 m; rw [hz'] at this; exact sub_eq_zero.1 this
  intro y
  exact (RingHom.congr_fun hφφ y).symm

end Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

end SeparatedSubstMap

section FiberFiniteOfSeparated

open scoped TensorProduct
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

noncomputable abbrev normedAlgebraSubfield {E : Type u} [NormedField E] (Kh : Subfield E) : NormedAlgebra Kh E :=
  { (inferInstance : Algebra Kh E) with
    norm_smul_le := fun a b => le_of_eq (by rw [Algebra.smul_def, norm_mul]; rfl) }

variable {p : ℕ}

lemma matrixDistanceLE_self {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {m₀ : ℕ}
    (M : Matrix (Fin m₀) (Fin m₀) G.E) {H : Type u} [NormedField H] (T : G.E →+* H) {c : ℝ}
    (hc : 1 ≤ c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T T c := by
  refine ⟨hc, fun a b => ?_⟩
  have h : ‖(M.map T * (M.map T)⁻¹) a b‖ ≤ 1 := by
    by_cases hu : IsUnit (M.map T).det
    · rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
      split_ifs <;> simp
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.mul_zero]
      simp
  exact ⟨h.trans hc, h.trans hc⟩

lemma apply_tmul_add_neg_tmul_eq_norm_sub {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {Kh : Subfield G.E} {l : ℝ}
    {z : G.E ⊗[Kh] G.E → ℝ} (R : GaussRealization Kh l z) (a : G.E) :
    z (a ⊗ₜ 1 + (-1) ⊗ₜ a) = ‖R.ι₁ a - R.ι₂ a‖ := by
  have h := R.real 2 ![a, -1] ![1, a]
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    mul_one, neg_one_mul] at h
  rw [h, sub_eq_add_neg]

end Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

namespace Desingularization.LogResolution.FiberSystems
open Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem fiberFiniteOfSeparated {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTO : FiberFiniteOrTowerLevels.{u} k p) (hFC : ExistsDistanceGap.{u} k p) (hFCl : IsClopenDistanceLeOfGap.{u} k p)
    (hWI : DistanceLeIndependentOfRealization.{u} k p) (hPt : GraphPointsFiniteSeparated.{u} k p) (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p)
    (hN : UltrametricInverseFunction.{u}) (hUU : RingHomUniqueAndDisplaced.{u} p) : Desingularization.NonarchimedeanAnalysis.Polydisc.FiberFiniteOfSeparated k p := by
  intro j P _ _ _ G β hH m₀ r M b c hF hW hc hS
  rcases hTO j P G β hH with hfin | ⟨Kh, hKcl, hKP, hKβ, hKpart, hLev⟩
  · exact hfin
  by_contra hinf
  obtain ⟨c₁, c₂, l₀, h1c₁, hc12, hc2c, hl₀, hgap⟩ := hFC j P G β hH m₀ r M b c hF hW hc hS
  set l : ℝ := (max l₀ 0 + 1) / 2 with hl
  have hm1 := le_max_left l₀ 0
  have hm2 := le_max_right l₀ 0
  have hm3 := max_lt hl₀ zero_lt_one
  have hl0 : 0 < l := by rw [hl]; linarith
  have hll₀ : l₀ < l := by rw [hl]; linarith
  have hl1 : l < 1 := by rw [hl]; linarith
  set γ : ℝ := Real.sqrt ((l + 1) / 2) with hγ
  have hγsq : γ ^ 2 = (l + 1) / 2 := Real.sq_sqrt (by linarith)
  have hlγ : l < γ ^ 2 := by rw [hγsq]; linarith
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγ1 : γ < 1 := by rw [hγ, Real.sqrt_lt' one_pos]; linarith
  obtain ⟨L⟩ := hLev γ hγ0 hγ1
  have hcl := hFCl j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 m₀ r M b c₁ c₂ hF hc12
    (fun z R hw => hgap Kh γ l L hKcl hKP hKβ hll₀ hl0 hlγ hγ0 hγ1 z R hw)
  have : CompleteSpace Kh := hKcl.completeSpace_coe
  have : CharP G.E p := charP_field (k := k) G
  have : CharP Kh p := RingHom.charP Kh.subtype Subtype.val_injective p
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ c : Kh, ‖c‖ = r := fun r hr => by
    obtain ⟨a, ha⟩ := hH.big.onto r hr
    exact ⟨⟨G.ψ (algebraMap P G.O a), hKP a⟩, by rw [← ha]; exact norm_embedding_algebraMap G a⟩
  obtain ⟨ρ, s₀, -, -, hP⟩ := hPt j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1
  have hdiag : (fun w => ‖Algebra.TensorProduct.lmul' Kh w‖) ∈
      {z | ∃ R : GaussRealization Kh l z, L.DistanceLe M b R c₁} := by
    have hz₀ : (fun w => ‖Algebra.TensorProduct.lmul' Kh w‖) ∈ tensorSpectrum Kh G.E G.E := by
      refine ⟨fun a b => by simp only [map_mul, norm_mul], fun a b => ?_, fun a b => ?_⟩
      · simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
      · simp only [Algebra.TensorProduct.lmul'_apply_tmul, norm_mul]
    obtain ⟨⟨R⟩, -⟩ := hWI j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 _ hz₀
    have h12 : R.ι₁ = R.ι₂ := by
      ext a
      have h := apply_tmul_add_neg_tmul_eq_norm_sub R a
      rw [← sub_eq_zero, ← norm_eq_zero, ← h]
      simp [Algebra.TensorProduct.lmul'_apply_tmul]
    have hx : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
    have hcard := (hP R.H R.ι₁ R.x R.iso.1 hx).2.2 inferInstance
    obtain ⟨e, T, he⟩ : ∃ e T, L.IsGraphPoint R.ι₁ R.x e T := by
      by_contra hno
      push Not at hno
      have h0 : {e | ∃ T, L.IsGraphPoint R.ι₁ R.x e T} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨T, hT⟩ => hno e T hT
      rw [h0, Set.encard_empty] at hcard
      have hne : (p ^ L.r : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      exact hne (by exact_mod_cast hcard.symm)
    have he' : L.IsGraphPoint R.ι₂ R.x e T := by rw [← h12]; exact he
    exact ⟨R, e, e, T, T, he, he', fun _ => rfl, matrixDistanceLE_self M T h1c₁⟩
  obtain ⟨s, hsep, hs⟩ := @hCF Kh G.E _ _ _ _ _ _ (normedAlgebraSubfield Kh) _
    {z | ∃ R : GaussRealization Kh l z, L.DistanceLe M b R c₁} honto hcl hdiag
  obtain ⟨Q, _, _, _, ξ, S, hξ, hSinf, hSp⟩ := exists_infinite_agreeWithinDistance_of_infinite_fiber (k := k) hUU hN G β hH hinf
  have hagree : ∀ T ∈ S, ∀ x ∈ Kh, T x = ξ x := fun T hT x hx => by
    obtain ⟨d, hd, hp⟩ := hSp T hT
    exact (hKpart Q ξ T d hd hp x hx).symm
  have hpos : 0 < Module.finrank L.σ.fieldRange G.E := by
    rw [L.deg]; exact pow_pos (Fact.out : p.Prime).pos _
  have : FiniteDimensional L.σ.fieldRange G.E := Module.finite_of_finrank_pos hpos
  obtain ⟨T, hT, T', hT', hsTT, x, hx, hne⟩ := exists_pair_eq_on_finset_ne Kh L.σ.fieldRange s
    (fun a ha => (hsep a ha).isIntegral) ξ S hSinf hagree
  obtain ⟨dT, hdT, hpT⟩ := hSp T hT
  obtain ⟨dT', hdT', hpT'⟩ := hSp T' hT'
  have hKTT : ∀ a ∈ Kh, T a = T' a := fun a ha =>
    (hagree T hT a ha).trans (hagree T' hT' a ha).symm
  let _ : Algebra Kh Q := (ξ.comp Kh.subtype).toAlgebra
  let fT : G.E →ₐ[Kh] Q := { T with commutes' := fun r => hagree T hT r r.2 }
  let fT' : G.E →ₐ[Kh] Q := { T' with commutes' := fun r => hagree T' hT' r r.2 }
  have hpm : ∀ a b : G.E, Algebra.TensorProduct.productMap fT fT' (a ⊗ₜ b) = T a * T' b :=
    fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  let z : G.E ⊗[Kh] G.E → ℝ := fun w => ‖Algebra.TensorProduct.productMap fT fT' w‖
  have hz : z ∈ tensorSpectrum Kh G.E G.E := by
    refine ⟨fun a b => by simp only [z, map_mul, norm_mul], fun a b => ?_, fun a b => ?_⟩
    · simp only [z, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
    · simp only [z, hpm, norm_mul, (hpT.1.1 a).2, (hpT'.1.1 b).2]
  have hzs : ∀ a ∈ s, z (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0 := fun a ha => by
    simp only [z, map_sub, hpm, map_one, mul_one, one_mul, hsTT a ha, sub_self, norm_zero]
  obtain ⟨R, hWR⟩ := hs z hz hzs
  have hreal : ∀ a, ‖R.ι₁ a - R.ι₂ a‖ = ‖T a - T' a‖ := fun a => by
    rw [← apply_tmul_add_neg_tmul_eq_norm_sub R a]
    simp only [z, map_add, hpm, map_one, map_neg, mul_one, neg_one_mul, sub_eq_add_neg]
  have hdist : ∀ a, ‖R.ι₁ a - R.ι₂ a‖ ≤ max dT dT' * ‖a‖ := fun a => by
    rw [hreal]
    have e : T a - T' a = (T a - ξ a) - (T' a - ξ a) := by ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact (hpT.2 a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hpT'.2 a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hclose := norm_sub_substMap_le_of_separatesPartners hPt hH L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 hS (hc12.le.trans hc2c) R hWR
    (max_lt hdT hdT') hdist
  have hclose' : ∀ y, ‖T (L.σ y) - T' (L.σ y)‖ ≤ l / γ * ‖y‖ := fun y => by
    rw [← hreal]; exact hclose y
  have heq := apply_substMap_eq_of_dist_le (k := k) hUU hN L hl0 hlγ hγ0 hγ1 T T' (fun y => (hpT.1.1 y).2) hKTT hclose'
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
  exact hne (heq y)

end Desingularization.LogResolution.FiberSystems

end FiberFiniteOfSeparated
