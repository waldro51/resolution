import Desingularization.LogResolution.IsometricExtensions.TowerDecomposition

section TowerFieldMapTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma subst_algebraMap {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (c : P) :
    subst w (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero hw0)]; exact AlgHom.commutes _ c

lemma apply_embedding_algebraMap_of_isTowerFieldMap {w : Fin j → G.O} (hw0 : ∀ m, constantCoeff (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) {σ : G.E →+* G.E}
    (hσ : IsTowerFieldMap G w σ) (c : P) : σ (G.ψ (algebraMap P G.O c)) = G.ψ (algebraMap P G.O c) :=
  hσ.2.1 _ _ (by rw [Subalgebra.coe_algebraMap]; exact (subst_algebraMap hw0 c).symm)

lemma isClosed_range_of_isIsometric (σ : G.E →+* G.E) (h : IsIsometric σ) : IsClosed (Set.range σ) :=
  (AddMonoidHomClass.isometry_of_norm σ h).isClosedEmbedding.isClosed_range

theorem isClosed_iInf_fieldRange_and_mem (hFE : FibersUnderBaseChange k p) {β : Fin j → G.O} (sq : ℕ → TowerDecomposition k p G β)
    (hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) (σ : ℕ → G.E →+* G.E)
    (hσ : ∀ n, IsTowerFieldMap G (sq n).w (σ n))
    (hd : ∀ d : ℝ, d < 1 → ∃ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 → d < ‖a‖) :
    IsClosed ((⨅ n, (σ n).fieldRange : Subfield G.E) : Set G.E) ∧
    (∀ c : P, G.ψ (algebraMap P G.O c) ∈ (⨅ n, (σ n).fieldRange)) ∧
    (∀ m, G.ψ (β m) ∈ (⨅ n, (σ n).fieldRange)) ∧
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
      d < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂ → ∀ a ∈ (⨅ n, (σ n).fieldRange), T₁ a = T₂ a) := by
  refine ⟨?_, fun c => Subfield.mem_iInf.2 fun n => ⟨_, apply_embedding_algebraMap_of_isTowerFieldMap G (hw0 n) (hσ n) c⟩,
    fun m => Subfield.mem_iInf.2 fun n => ⟨_, (hσ n).2.1 _ _ ((sq n).eq m)⟩, ?_⟩
  · rw [Subfield.coe_iInf]
    exact isClosed_iInter fun n => by
      rw [RingHom.coe_fieldRange]; exact isClosed_range_of_isIsometric G _ (hσ n).1
  · intro H _ _ _ T₁ T₂ d hd1 hP a ha
    obtain ⟨n, hn⟩ := hd d hd1
    have heq : T₁.comp (σ n) = T₂.comp (σ n) := by
      by_contra hne
      have hP' : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G (sq n).b d (T₁.comp (σ n)) (T₂.comp (σ n)) := by
        refine ⟨⟨fun x => ?_, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
        · simp only [RingHom.comp_apply]
          exact ⟨((hP.1.1 _).1).trans ((hσ n).1 x), ((hP.1.1 _).2).trans ((hσ n).1 x)⟩
        · simp only [RingHom.comp_apply, apply_embedding_algebraMap_of_isTowerFieldMap G (hw0 n) (hσ n) c]; exact hP.1.2.1 c
        · simp only [RingHom.comp_apply, (hσ n).2.1 _ _ ((sq n).eq m)]; exact hP.1.2.2 m
        · simp only [RingHom.comp_apply]; rw [← (hσ n).1 x]; exact hP.2 _
      obtain ⟨a', ha', hane, hale⟩ :=
        (hFE j P G (sq n).b (sq n).hpd).2.2.1 H _ _ d hd1 hP' hne
      linarith [hn a' ha' hane]
    obtain ⟨y, rfl⟩ := (Subfield.mem_iInf.1 ha) n
    exact RingHom.congr_fun heq y

end

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma constantCoeff_taylor_sub_C_eq_zero (x : G.E) : constantCoeff (G.taylor x - C x) = 0 := by
  rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasIntegralCoeffs_taylor_sub_C (x : G.E) (hx : ‖x‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G.taylor x - C x) := fun I => by
  classical
  rw [map_sub, coeff_C]
  split_ifs with h
  · subst h; rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (G.norm_coeff_taylor_le x I).trans hx

lemma jacobianAtOrigin_taylor_sub_C (x : Fin j → G.E) :
    jacobianAtOrigin (fun a => G.taylor (x a) - C (x a)) = jacobianAtOrigin (fun a => G.taylor (x a)) := by
  unfold jacobianAtOrigin
  congr 1
  ext a b
  simp only [Matrix.of_apply, map_sub, coeff_single_one_C, sub_zero]

lemma norm_embedding_le_one (f : G.O) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma subst_injective_of_jacobianAtOrigin_ne_zero (hN : UltrametricInverseFunction.{u}) (V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)
    (hV : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V a) ∧ constantCoeff (V a) = 0) (hl : jacobianAtOrigin V ≠ 0) {t t' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E}
    (h : subst V t = subst V t') : t = t' := by
  obtain ⟨⟨sV, hsV, -⟩, -⟩ := hN j G.E V hV hl
  have key : ∀ t, subst sV (subst V t) = t := fun t => by
    rw [subst_subst (fun a => (hV a).2) (fun a => (hsV a).1),
      show (fun a => subst sV (V a)) = fun a => X a from funext fun a => (hsV a).2.1, subst_X]
  rw [← key t, h, key]

lemma taylor_eq_subst_map_subst_of_isTowerFieldMap {w : Fin j → G.O} {σ : G.E →+* G.E} (hσ : IsTowerFieldMap G w σ) (U : Fin j → G.O)
    (s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (hsc : ∀ a, constantCoeff (s a) = 0)
    (hsF : ∀ a, subst (fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c))) (s a) = X a)
    (bb bt : G.O) (hb : σ (G.ψ bb) = G.ψ bt) :
    G.taylor (G.ψ bt) = subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a))))
      (map σ (subst s (G.taylor (G.ψ bb)))) := by
  set e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun a => G.taylor (G.ψ (w a)) - C (G.ψ (w a)) with he
  have he0 : ∀ a, constantCoeff (e a) = 0 := fun a => constantCoeff_taylor_sub_C_eq_zero G _
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c)) with hF
  have hF0 : ∀ c, constantCoeff (F c) = 0 := fun c => constantCoeff_taylor_sub_C_eq_zero G _
  have hmF0 : ∀ c, constantCoeff (map σ (F c)) = 0 := fun c => by
    rw [constantCoeff_map, hF0, map_zero]
  have hV : (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) = fun a => subst e (map σ (F a)) := by
    funext a
    rw [hσ.2.2, hF, map_sub, map_C, subst_sub (hasSubst_of_constantCoeff_eq_zero he0), subst_C]
  rw [← hb, hσ.2.2, hV, ← subst_subst hmF0 he0]
  congr 1
  rw [← map_subst (hasSubst_of_constantCoeff_eq_zero hF0), subst_subst hsc hF0, show (fun a => subst F (s a)) = fun a => X a from
    funext hsF, subst_X]

lemma norm_mul_pow_two_mul_le_of_le {γ l : ℝ} (hγ0 : 0 < γ) (hγl : γ ≤ l) {x : G.E} {d : ℕ} (hd : d ≠ 0)
    (h : ‖x‖ * l ^ (2 * d) ≤ l) : ‖x‖ * γ ^ (2 * d) ≤ γ := by
  have hl0 : 0 < l := hγ0.trans_le hγl
  have hq0 : 0 ≤ γ / l := (div_pos hγ0 hl0).le
  have hq1 : γ / l ≤ 1 := (div_le_one hl0).2 hγl
  have e1 : γ ^ (2 * d) = l ^ (2 * d) * (γ / l) ^ (2 * d) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hl0 _).ne']
  have e2 : (γ / l) ^ (2 * d) ≤ γ / l := pow_le_of_le_one hq0 hq1 (by omega)
  calc ‖x‖ * γ ^ (2 * d) = (‖x‖ * l ^ (2 * d)) * (γ / l) ^ (2 * d) := by rw [e1]; ring
    _ ≤ l * (γ / l) := mul_le_mul h e2 (pow_nonneg hq0 _) hl0.le
    _ = γ := by field_simp

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end TowerFieldMapTaylor

section TowerLevel

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.DerivativeDefect

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

theorem nonempty_towerLevel (hN : UltrametricInverseFunction.{u}) (β : Fin j → G.O) (Kh : Subfield G.E) (γ : ℝ) (hγ0 : 0 < γ)
    (r : ℕ) (w : Fin j → G.O) (htow : IsArtinSchreierTower p r fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (σ : G.E →+* G.E) (hsig : IsTowerFieldMap G w σ) (hdeg : Module.finrank σ.fieldRange G.E = p ^ r)
    (htowT : IsArtinSchreierTower p r fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) (hKh : Kh ≤ σ.fieldRange)
    (U : Fin j → G.O) (hUint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hUmem : ∀ m, σ (G.ψ (U m)) ∈ Kh)
    (hbig : γ ≤ ‖jacobianAtOrigin fun m => G.taylor (G.ψ (U m))‖)
    (bb : Fin j → G.O) (hbb : ∀ m, σ (G.ψ (bb m)) = G.ψ (β m))
    (hmem : ∀ tn : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m, G.taylor (G.ψ (β m)) =
      subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) (tn m)) → ∀ m I, coeff I (tn m) ∈ Kh) :
    Nonempty (TowerLevel p G β Kh γ) := by
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c)) with hF
  have hFint : ∀ c, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F c) ∧ constantCoeff (F c) = 0 := fun c =>
    ⟨hasIntegralCoeffs_taylor_sub_C G _ (norm_embedding_le_one G _ (hUint c)), constantCoeff_taylor_sub_C_eq_zero G _⟩
  have hlF : jacobianAtOrigin F = jacobianAtOrigin fun m => G.taylor (G.ψ (U m)) := jacobianAtOrigin_taylor_sub_C G _
  have hbig' : γ ≤ ‖jacobianAtOrigin F‖ := by rw [hlF]; exact hbig
  have hl0 : jacobianAtOrigin F ≠ 0 := by
    intro h
    rw [h, norm_zero] at hbig'
    linarith
  obtain ⟨⟨s, hs, hsb⟩, -⟩ := hN j G.E F hFint hl0
  have htn : ∀ m, G.taylor (G.ψ (β m)) = subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a))))
      (map σ (subst s (G.taylor (G.ψ (bb m))))) := fun m =>
    taylor_eq_subst_map_subst_of_isTowerFieldMap G hsig U s (fun a => (hs a).1) (fun a => (hs a).2.2) (bb m) (β m) (hbb m)
  have hsle : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ := by
    intro m I
    by_cases hI : I.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff I).1 hI, coeff_zero_eq_constantCoeff_apply, (hs m).1, norm_zero,
        zero_mul]
      exact hγ0.le
    · exact norm_mul_pow_two_mul_le_of_le G hγ0 hbig' hI (hsb m I)
  let L : TowerLevel p G β Kh γ :=
    { r := r
      w := w
      tower := htow
      σ := σ
      sig := hsig
      deg := hdeg
      towT := htowT
      Kh_le := hKh
      U := U
      U_int := hUint
      U_mem := hUmem
      big := hbig
      tn := fun m => map σ (subst s (G.taylor (G.ψ (bb m))))
      tn_mem := hmem _ htn
      tn_eq := htn
      s := s
      s_inv := hs
      s_le := hsle }
  exact ⟨L⟩

end

end Desingularization.LogResolution.FiberSystems.DerivativeDefect

end TowerLevel

section FiberFiniteOrTowerLevels

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.DerivativeDefect

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem fiberFiniteOrTowerLevels_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hExistsTowerQuotient : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap k p) (hLI : ExistsLimitLatticeOfBoundedDet.{u}) (hLC : Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u})
    (hN : UltrametricInverseFunction.{u}) : FiberFiniteOrTowerLevels k p := by
  intro j P _ _ _ G β hβ
  classical
  right
  have hbig := hβ.big
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  haveI : CharP P p := charP_of_algebra k
  haveI : IsAlgClosed P := hbig.ac
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  choose nxt wn rn htw hwn hlin using fun S : TowerDecomposition k p G β => exists_towerDecomposition_succ G hBD hExistsTowerQuotient hQuotientHomogeneous hFE hTL S
  let sq : ℕ → TowerDecomposition k p G β := fun n => nxt^[n] (towerDecompositionBase G β hβ)
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have hw : ∀ n m, ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (wn (sq n) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun n m => by
    rw [hsq]; exact hwn _ m
  have hTs : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun n m => ((hTs n).1.1 m).2
  obtain ⟨⟨c, hc0, hc⟩, hd⟩ := exists_jacobianAtOrigin_lower_bound_and_fiber_norm_gt G hTL hβ sq (fun n => wn (sq n)) hw
    (fun n => hlin (sq n)) (jacobianAtOrigin_towerDecompositionBase G β hβ)
  choose σ hσ hdeg using fun n => (hExistsTowerFieldMap j P G hbig (sq n).r (sq n).w (sq n).tower).2
  have htowT : ∀ n, IsArtinSchreierTower p (sq n).r fun m => G.taylor (G.ψ ((sq n).w m)) - C (G.ψ ((sq n).w m)) :=
    fun n => (hExistsTowerFieldMap j P G hbig (sq n).r (sq n).w (sq n).tower).1
  obtain ⟨hKcl, hKP, hKβ, hKpart⟩ := isClosed_iInf_fieldRange_and_mem G hFE sq hw0 σ hσ hd
  obtain ⟨Uinf, Un, hUinf, hUn, hUn0, hUnb⟩ := exists_limit_subst_of_jacobianAtOrigin_bounded_below hLI hLC hN hmaxi
    (fun n m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun n m => (hTs n).1.1 m)
    (fun n => ⟨fun m => (wn (sq n) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), fun m => (hTL j P hmaxi _ _ (htw (sq n))).1.1 m,
      fun m => hw n m⟩) hc0 hc
  let UO : ℕ → Fin j → G.O := fun n i => ⟨Un n i, (G.O_eq _).2 ⟨1, (hUn n i).1⟩⟩
  let UiO : Fin j → G.O := fun i => ⟨Uinf i, (G.O_eq _).2 ⟨1, hUinf i⟩⟩
  have hσU : ∀ n i, σ n (G.ψ (UO n i)) = G.ψ (UiO i) := fun n i => (hσ n).2.1 _ _ (hUn n i).2.2
  set Kh : Subfield G.E := ⨅ n, (σ n).fieldRange with hKh
  have hUmem : ∀ i, G.ψ (UiO i) ∈ Kh := fun i => Subfield.mem_iInf.2 fun n => ⟨_, hσU n i⟩
  set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun a => G.taylor (G.ψ (UiO a)) - C (G.ψ (UiO a)) with hV
  have hVint : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V a) ∧ constantCoeff (V a) = 0 := fun a =>
    ⟨hasIntegralCoeffs_taylor_sub_C G _ (norm_embedding_le_one G _ (hUinf a)), constantCoeff_taylor_sub_C_eq_zero G _⟩
  have hlV : jacobianAtOrigin V ≠ 0 := by
    rw [hV, jacobianAtOrigin_taylor_sub_C]
    intro h
    have h1 := norm_jacobianAtOrigin_le_taylor_embedding G UiO
    rw [h, norm_zero] at h1
    have e : (fun a => (UiO a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        fun a => subst (fun m => ((sq 0).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (Un 0 a) := funext fun a => (hUn 0 a).2.2
    rw [e, jacobianAtOrigin_subst (hw0 0)] at h1
    rcases mul_eq_zero.1 (norm_le_zero_iff.1 h1) with h2 | h2
    · exact hUn0 0 h2
    · have := hc 0; rw [h2, norm_zero] at this; linarith
  have hVeq : ∀ n, (fun a => G.taylor (σ n (G.ψ (UO n a))) - C (σ n (G.ψ (UO n a)))) = V := fun n =>
    funext fun a => by rw [hσU]
  have hsol : ∀ N, ∃ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m I, coeff I (t m) ∈ (σ N).fieldRange) ∧
      ∀ m, G.taylor (G.ψ (β m)) = subst V (t m) := by
    intro N
    set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (UO N c)) - C (G.ψ (UO N c)) with hF
    have hFint : ∀ c, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F c) ∧ constantCoeff (F c) = 0 := fun c =>
      ⟨hasIntegralCoeffs_taylor_sub_C G _ (norm_embedding_le_one G _ (hUn N c).1), constantCoeff_taylor_sub_C_eq_zero G _⟩
    have hl0 : jacobianAtOrigin F ≠ 0 := by
      rw [hF, jacobianAtOrigin_taylor_sub_C]
      intro h
      have h1 := norm_jacobianAtOrigin_le_taylor_embedding G (UO N)
      rw [h, norm_zero] at h1
      exact hUn0 N (norm_le_zero_iff.1 h1)
    obtain ⟨⟨s, hs, -⟩, -⟩ := hN j G.E F hFint hl0
    refine ⟨fun m => map (σ N) (subst s (G.taylor (G.ψ ((sq N).b m)))),
      fun m I => RingHom.mem_fieldRange.2 ⟨_, rfl⟩, fun m => ?_⟩
    rw [taylor_eq_subst_map_subst_of_isTowerFieldMap G (hσ N) (UO N) s (fun a => (hs a).1) (fun a => (hs a).2.2) ((sq N).b m) (β m)
      ((hσ N).2.1 _ _ ((sq N).eq m)), hVeq N]
  have hKmem : ∀ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m, G.taylor (G.ψ (β m)) = subst V (t m)) →
      ∀ m I, coeff I (t m) ∈ Kh := by
    intro t ht m I
    refine Subfield.mem_iInf.2 fun N => ?_
    obtain ⟨t', ht'm, ht'⟩ := hsol N
    have : t m = t' m := subst_injective_of_jacobianAtOrigin_ne_zero G hN V hVint hlV ((ht m).symm.trans (ht' m))
    rw [this]; exact ht'm m I
  refine ⟨Kh, hKcl, hKP, hKβ, hKpart, fun γ hγ0 hγ1 => ?_⟩
  obtain ⟨n, hn⟩ := hUnb γ hγ1
  exact nonempty_towerLevel G hN β Kh γ hγ0 (sq n).r (sq n).w (sq n).tower (σ n) (hσ n) (hdeg n) (htowT n)
    (iInf_le _ n) (UO n) (fun m => (hUn n m).1) (fun m => by rw [hσU]; exact hUmem m)
    (hn.trans (norm_jacobianAtOrigin_le_taylor_embedding G (UO n))) (sq n).b (fun m => (hσ n).2.1 _ _ ((sq n).eq m))
    (fun tn htn => hKmem tn fun m => by rw [htn m, hVeq n])

end Desingularization.LogResolution.FiberSystems

end FiberFiniteOrTowerLevels
