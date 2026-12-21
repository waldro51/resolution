module

public import Desingularization.LogResolution.PolydiscSubstitutions.QuotientPolydiscSubstitution
public import Desingularization.SeparableResidueExtensions.SeparableRootTower

@[expose] public section

section PullbackImage

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

noncomputable def pullbackHom (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (map (g.symm : P →+* P)).comp
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.2.2 (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.1 (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.2.1).toRingHom

lemma pullbackHom_apply (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    pullbackHom g hτ f = pullback g τ f := rfl

noncomputable def substHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.2.2 (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.1 (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.2.1).toRingHom

open Classical in
noncomputable def substImage (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if hW : IsAdmissible W then (substHom hW).range else ⊥

open Classical in
noncomputable def pullbackImage (g : P ≃+* P) (τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if h : IsAdmissible τ ∧ IsAdmissible W then
    ((substImage W).comap ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map (pullbackHom g h.1)
  else ⊥

lemma mem_substImage {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ substImage W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h := by
  rw [substImage, dif_pos hW, RingHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

lemma mem_pullbackImage {g : P ≃+* P} {τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hW : IsAdmissible W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ pullbackImage g τ W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = pullback g τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h) := by
  rw [pullbackImage, dif_pos ⟨hτ, hW⟩, Subring.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subring.mem_comap, mem_substImage hW] at hx
    obtain ⟨h, hh, he⟩ := hx
    exact ⟨h, hh, by rw [pullbackHom_apply]; exact congrArg (pullback g τ) he⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hW hh⟩, ?_, rfl⟩
    rw [Subring.mem_comap, mem_substImage hW]; exact ⟨h, hh, rfl⟩

lemma pullback_sum_mul (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {d : ℕ} (a b : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b i)) :
    pullback g τ (∑ i, a i * b i) = ∑ i, pullback g τ (a i) * pullback g τ (b i) := by
  have e : (∑ i, a i * b i) =
      ((∑ i, (⟨a i, ha i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * ⟨b i, hb i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by simp
  rw [e, ← pullbackHom_apply g hτ, map_sum]
  simp only [map_mul, pullbackHom_apply]

lemma pullback_zero (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : pullback g τ 0 = 0 := by
  simp [pullback, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem mem_pullbackImage_of_mem_closure {K : Type*} [Field K] [Algebra (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K]
    (hinj : Function.Injective (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K))
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s)
    (hcl : algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K s ∈ Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K '' (pullbackImage g τ W))) :
    s ∈ pullbackImage g τ W := by
  obtain ⟨σ', -, -, -, hg', hinv1, hinv2⟩ := h.exists_symm hβ
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hA' := isAdmissible_of_isPolydiscAutomorphism hg'.aut
  obtain ⟨d, bas, hbI, hspanQ, hindQ⟩ := hQ.2.2.1
  have hsb : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W f) := fun f hf => by
    rw [subst_eq_comp_of_isQuotientPolydisc hQ]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAW hf
  refine Desingularization.NilpotentDerivations.SeparableTowers.mem_of_mem_subfieldClosure_of_finite_free_basis (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) hinj (O := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring)
    (fun i => pullback g τ (bas i)) (fun i => hasBoundedCoeffs_pullback h.iso hA (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))) ?_ ?_ hs hcl
  · intro s' hs'
    have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) s') :=
      hasBoundedCoeffs_pullback hg'.iso hA' hs'
    obtain ⟨c, hcb, hc⟩ := hspanQ _ hb'
    refine ⟨fun i => pullback g τ (subst W (c i)),
      fun i => (mem_pullbackImage hA hAW).2 ⟨c i, hcb i, by simp only [subst_eq_comp_of_isQuotientPolydisc hQ]⟩, ?_⟩
    rw [← hinv2 s' hs', hc, pullback_sum_mul g hA _ _ (fun i => hsb _ (hcb i))
      (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))]
  · intro c hc hsum
    choose hh hhb hhe using fun i => (mem_pullbackImage hA hAW).1 (hc i)
    have hXb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i, subst W (hh i) * bas i) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hsb _ (hhb i)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))
    have hX : ∑ i, subst W (hh i) * bas i = 0 := by
      have e : pullback g τ (∑ i, subst W (hh i) * bas i) = 0 := by
        rw [pullback_sum_mul g hA _ _ (fun i => hsb _ (hhb i)) (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i)), ← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hhe i, subst_eq_comp_of_isQuotientPolydisc hQ]
      rw [← hinv1 _ hXb, e, pullback_zero]
    intro i
    have h0 : hh i = 0 := by
      have := hindQ hh hhb i
      rw [hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hhb i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
    rw [hhe i, h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, pullback_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end PullbackImage

section ArtinSchreierTowerCoordinates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ}

lemma levelCoords_congr (T T' : ArtinSchreierTower j P) (n : ℕ) (hv : ∀ i ≤ n, T.v i = T'.v i) (ha : ∀ i < n, T.a i = T'.a i)
    (hπ : ∀ i < n, T.π i = T'.π i) : ∀ l ≤ n, T.levelCoords p l = T'.levelCoords p l := by
  intro l
  induction l with
  | zero => intro _; simp only [ArtinSchreierTower.levelCoords]; exact hv 0 (Nat.zero_le _)
  | succ l ih =>
    intro hl
    simp only [ArtinSchreierTower.levelCoords]
    rw [ih (by omega), hv (l + 1) hl, ha l (by omega), hπ l (by omega)]

theorem exists_artinSchreierTower_levelCoords_eq (hj : 0 < j) (π₀ : P) (hπ₀ : π₀ ≠ 0 ∧ ‖π₀‖ < 1) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) :
    ∃ T : ArtinSchreierTower j P, T.r = r ∧ T.levelCoords p r = w ∧ ∀ l ≤ r, IsArtinSchreierTower p l (T.levelCoords p l) := by
  induction hw with
  | base v hv =>
    refine ⟨⟨0, fun _ => v, fun _ => ⟨0, hj⟩, fun _ => π₀, fun _ => hv, fun _ => hπ₀⟩, rfl, rfl, ?_⟩
    intro l hl
    have : l = 0 := by omega
    subst this
    exact IsArtinSchreierTower.base _ hv
  | step r w a π v hw hπ hπ1 hv ih =>
    obtain ⟨T, -, hW, hlev⟩ := ih
    let T' : ArtinSchreierTower j P := ⟨r + 1, fun i => if i = r + 1 then v else T.v i,
      fun i => if i = r then a else T.a i, fun i => if i = r then π else T.π i,
      fun i => by split_ifs; exacts [hv, T.aut i],
      fun i => by split_ifs; exacts [⟨hπ, hπ1⟩, T.π_lt i]⟩
    have hag : ∀ l ≤ r, T'.levelCoords p l = T.levelCoords p l := levelCoords_congr T' T r
      (fun i hi => by simp only [T', if_neg (show i ≠ r + 1 by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
    have htop : T'.levelCoords p (r + 1) =
        fun m => (subst w (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m
      simp only [ArtinSchreierTower.levelCoords]
      rw [hag r le_rfl, hW]
      simp [T']
    refine ⟨T', rfl, htop, fun l hl => ?_⟩
    rcases eq_or_lt_of_le hl with h | h
    · subst h; rw [htop]; exact IsArtinSchreierTower.step r w a π v hw hπ hπ1 hv
    · rw [hag l (by omega)]; exact hlev l (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

variable {W W' v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}

lemma subst_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    W' = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  rw [hW']; funext m
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => constantCoeff_eq_zero_of_isAdmissibleSubst hA l), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => constantCoeff_eq_zero_of_isAdmissibleSubst hW l)]

lemma exists_comp_subst_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) : ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h' := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv)
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAv le_rfl zero_le_one hh, ?_⟩
  rw [subst_artinSchreierSubst_eq_comp hW hπ hv hW', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hW hAv hh]

lemma exists_comp_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    ∃ u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u ∧ ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h →
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) h) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u h) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv)
  obtain ⟨u, hu, h1, -⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine ⟨u, hu, fun h hh => ?_⟩
  have hub : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u h) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hh
  rw [subst_artinSchreierSubst_eq_comp hW hπ hv hW', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hW hAv hub, Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv) hub,
    ← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu hh, show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (u m)) = fun m => X m from funext h1,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

variable {W W' v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}

lemma exists_comp_eq_sum_mul_pow (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ e, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G e)) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f = ∑ e : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' (G e) * W a ^ (e : ℕ) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_comp_artinSchreierSubst_eq_comp hW hπ hv hW'
  obtain ⟨G0, hG0, hT⟩ := exists_sumCompMulXPow_eq (p := p) (a := a) hπ hf
  refine ⟨fun e => Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (G0 e), fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hG0 e), ?_⟩
  have hb1 : ∀ e, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G0 e)) := fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hG0 e)
  rw [← hT, sumCompMulXPow, comp_sum hW _ _ (fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb1 e) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hW le_rfl zero_lt_one (hb1 e) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _), comp_pow hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, hup _ (hG0 e)]

lemma exists_pow_sub_mul_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    ∃ b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b ∧ W a ^ p - C (π ^ (p - 1)) * W a = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' b := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_comp_artinSchreierSubst_eq_comp hW hπ hv hW'
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), ?_⟩
  rw [← hup _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, artinSchreierSubst_self, comp_sub hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a)), comp_pow hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end ArtinSchreierTowerCoordinates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

instance instIsDomainPolydiscSeries : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _

lemma isAdmissibleSubst_zero_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W := isAdmissibleSubst_zero_iff.2 hQ.1

lemma levelCoords_succ (T : ArtinSchreierTower j P) (l : ℕ) : T.levelCoords p (l + 1) =
    fun m => subst (T.levelCoords p l) (subst (artinSchreierSubst p (T.a l) (T.π l) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T.v (l + 1) m)) := rfl

theorem exists_comp_numLevels_eq_comp (T : ArtinSchreierTower j P) (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l)) :
    ∀ n l, T.r ≤ l + n → l ≤ T.r → ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h →
      ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p T.r) h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p l) h' := by
  intro n
  induction n with
  | zero =>
    intro l h1 h2 h hh
    have : l = T.r := by omega
    subst this
    exact ⟨h, hh, rfl⟩
  | succ n ih =>
    intro l h1 h2 h hh
    rcases eq_or_lt_of_le h2 with e | e
    · subst e
      exact ⟨h, hh, rfl⟩
    · obtain ⟨h1', hb1, he1⟩ := ih (l + 1) (by omega) e h hh
      obtain ⟨h2', hb2, he2⟩ := exists_comp_subst_artinSchreierSubst_eq_comp (isAdmissibleSubst_zero_of_isQuotientPolydisc (hQ l h2)) (T.π_lt l).2 (T.aut (l + 1))
        (levelCoords_succ T l) hb1
      exact ⟨h2', hb2, he1.trans he2⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_finiteDimensional_isSeparable_substImage (T : ArtinSchreierTower j P) (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l)) :
    ∃ N : IntermediateField (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      FiniteDimensional (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) N ∧
      Algebra.IsSeparable (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) N ∧
      algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (substImage (T.levelCoords p 0) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ N := by
  set K := FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  set ι := algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K
  set B : Subfield K := Subfield.closure (ι '' (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_polydiscSeries p
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) p
  have hι := IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K
  set S : ℕ → Set K := fun l => ι '' (substImage (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  set x : ℕ → K := fun l => ι (T.levelCoords p l (T.a l))
  obtain ⟨h0, h1, h2⟩ := Desingularization.NilpotentDerivations.SeparableTowers.subset_adjoin_finiteDimensional_isSeparable_of_root_tower (F := B) p (r := T.r) S x
    (fun y hy => ⟨⟨y, Subfield.subset_closure hy⟩, rfl⟩)
    (fun l hl => by
      rintro y ⟨z, hz, rfl⟩
      have hQl := hQ l hl.le
      obtain ⟨h, hh, rfl⟩ := (mem_substImage (isAdmissible_of_isQuotientPolydisc hQl)).1 hz
      obtain ⟨G, hG, he⟩ := exists_comp_eq_sum_mul_pow (isAdmissibleSubst_zero_of_isQuotientPolydisc hQl) (T.π_lt l).2 (T.aut (l + 1)) (levelCoords_succ T l) hh
      have hQ1 := hQ (l + 1) hl
      rw [he, map_sum]
      refine sum_mem fun e _ => ?_
      rw [map_mul, map_pow]
      have hxm : x l ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))
      have hgm : ι (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p (l + 1)) (G e)) ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_left _ ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨G e, hG e, rfl⟩, rfl⟩)
      exact mul_mem hgm (pow_mem hxm _))
    (fun l hl => by
      have hQl := hQ l hl.le
      have hQ1 := hQ (l + 1) hl
      obtain ⟨b, hb, he⟩ := exists_pow_sub_mul_eq_comp (isAdmissibleSubst_zero_of_isQuotientPolydisc hQl) (T.π_lt l).2 (T.aut (l + 1)) (levelCoords_succ T l)
      refine ⟨ι (C (T.π l ^ (p - 1))), ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨C (T.π l ^ (p - 1)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _,
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C _ _).symm⟩, rfl⟩, ι (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p (l + 1)) b), ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨b, hb, rfl⟩, rfl⟩,
        ?_, ?_⟩
      · intro h0
        have h1 : (C (T.π l ^ (p - 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := hι (by rw [h0, map_zero])
        have h2 := congrArg constantCoeff h1
        rw [constantCoeff_C, map_zero] at h2
        exact pow_ne_zero _ (T.π_lt l).1 h2
      · simp only [x]
        rw [← map_pow, ← map_mul, ← map_sub, ← map_sub, he, sub_self, map_zero])
  exact ⟨_, h1, h2, h0⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback
