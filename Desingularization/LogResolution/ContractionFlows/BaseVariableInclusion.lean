module

public import Desingularization.LogResolution.ContractionFlows.IteratedFrobeniusInverse

@[expose] public section

section BaseFiberSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {n j : ℕ}

noncomputable def basePart (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (Fin.castLE_injective hj).injOn

noncomputable def fiberPart (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

noncomputable def joinExponent (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) a + Finsupp.mapDomain Subtype.val b

theorem basePart_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : basePart hj I m = I (Fin.castLE hj m) := rfl

theorem fiberPart_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : fiberPart I m = I m.1 := rfl

theorem mapDomain_castLE_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

theorem mapDomain_val_apply (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

theorem mapDomain_val_apply_val (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : Finsupp.mapDomain Subtype.val e y.1 = e y :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective e y

theorem mapDomain_val_castLE (hj : j ≤ n) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain Subtype.val e (Fin.castLE hj m) = 0 := by
  rw [mapDomain_val_apply, dif_neg]; exact not_le.2 m.2

theorem joinExponent_apply (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    joinExponent hj a b x = if h : (x : ℕ) < j then a ⟨x, h⟩ else b ⟨x, by omega⟩ := by
  rw [joinExponent, Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_val_apply]
  split_ifs <;> omega

theorem basePart_joinExponent (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : basePart hj (joinExponent hj a b) = a := by
  ext m; rw [basePart_apply, joinExponent_apply, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j from m.2)]; rfl

theorem fiberPart_joinExponent (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberPart (joinExponent hj a b) = b := by
  ext y; rw [fiberPart_apply, joinExponent_apply, dif_neg (by have := y.2; omega)]

theorem joinExponent_basePart_fiberPart (hj : j ≤ n) (I : Fin n →₀ ℕ) : joinExponent hj (basePart hj I) (fiberPart I) = I := by
  ext x; rw [joinExponent_apply]; split_ifs <;> rfl

theorem joinExponent_smul (hj : j ≤ n) (q : ℕ) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    joinExponent hj (q • a) (q • b) = q • joinExponent hj a b := by
  ext x; rw [Finsupp.smul_apply, joinExponent_apply, joinExponent_apply]; split_ifs <;> rfl

theorem mapDomain_castLE_eq_joinExponent (hj : j ≤ n) (d : Fin j →₀ ℕ) : Finsupp.mapDomain (Fin.castLE hj) d = joinExponent hj d 0 := by
  simp [joinExponent]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem coeff_fiberCoeff (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (DeckTransformations.fiberCoeff hj F I) = coeff (joinExponent hj J I) F := rfl

theorem hasSubst_X_castLE (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

theorem prod_X_castLE_pow_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

theorem coeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (DeckTransformations.baseToAll hj f) = if fiberPart (j := j) I = 0 then coeff (basePart hj I) f else 0 := by
  classical
  unfold DeckTransformations.baseToAll
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
      = if joinExponent hj d 0 = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE_pow_eq_monomial, coeff_monomial, mapDomain_castLE_eq_joinExponent]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (basePart hj I)]
    · rw [if_pos]; conv_rhs => rw [← joinExponent_basePart_fiberPart hj I]
      rw [hI]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, basePart_joinExponent]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; intro h; apply hI; rw [← h, fiberPart_joinExponent]

noncomputable def baseToAllAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := MvPowerSeries.substAlgHom (hasSubst_X_castLE (P := P) hj)

theorem baseToAllAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAllAlgHom hj f = DeckTransformations.baseToAll hj f := by
  rw [baseToAllAlgHom, coe_substAlgHom]; rfl

theorem prod_baseToAll_pow (hj : j ≤ n) (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (r : Fin j →₀ ℕ) :
    (r.prod fun m e => DeckTransformations.baseToAll hj (c m) ^ e) = DeckTransformations.baseToAll hj (r.prod fun m e => c m ^ e) := by
  rw [← baseToAllAlgHom_apply, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow, baseToAllAlgHom_apply]

theorem coeff_baseToAll_mul_monomial (hj : j ≤ n) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (K : Fin n →₀ ℕ) :
    coeff K (DeckTransformations.baseToAll hj h * monomial (Finsupp.mapDomain Subtype.val e) 1) =
      if fiberPart (j := j) K = e then coeff (basePart hj K) h else 0 := by
  classical
  rw [coeff_mul_monomial, mul_one]
  set E := Finsupp.mapDomain Subtype.val e with hE
  have hle : E ≤ K ↔ e ≤ fiberPart (j := j) K := by
    rw [Finsupp.le_def, Finsupp.le_def]
    constructor
    · intro h y; have := h y.1; rwa [hE, mapDomain_val_apply_val] at this
    · intro h x; rw [hE, mapDomain_val_apply]; split_ifs with hx
      · exact h ⟨x, hx⟩
      · exact Nat.zero_le _
  have hv : fiberPart (j := j) (K - E) = fiberPart K - e := by
    ext y; simp only [fiberPart_apply, Finsupp.tsub_apply, hE, mapDomain_val_apply_val]
  have hb : basePart hj (K - E) = basePart hj K := by
    ext m; simp only [basePart_apply, Finsupp.tsub_apply, hE, mapDomain_val_castLE, tsub_zero]
  by_cases hK : fiberPart (j := j) K = e
  · rw [if_pos (hle.2 hK.ge), coeff_baseToAll, if_pos (by rw [hv, hK, tsub_self]), hb, if_pos hK]
  · rw [if_neg hK]; split_ifs with h1
    · rw [coeff_baseToAll, if_neg]; rw [hv]; intro h0
      exact hK (le_antisymm (tsub_eq_zero_iff_le.1 h0) (hle.1 h1))
    · rfl
end

theorem finsum_eq_finsum_comp_of_support_subset_range {α β M : Type*} [AddCommMonoid M] {f : α → M} {g : β → α}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) : ∑ᶠ a, f a = ∑ᶠ b, f (g b) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

section
variable {P : Type u} [NormedField P] {n j : ℕ}

noncomputable def baseFiberPowSubst {P : Type u} [NormedField P] {n j : ℕ} (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)
    (q : ℕ) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  fun m => if h : (m : ℕ) < j + 1 then DeckTransformations.baseToAll hj (c ⟨m, h⟩) else X m ^ q

theorem baseFiberPowSubst_castLE (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (m : Fin (j + 1)) :
    baseFiberPowSubst hj c q (Fin.castLE hj m) = DeckTransformations.baseToAll hj (c m) := by
  rw [baseFiberPowSubst, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j + 1 from m.2)]; rfl

theorem baseFiberPowSubst_val (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1)) :
    baseFiberPowSubst hj c q y.1 = X y.1 ^ q := by
  rw [baseFiberPowSubst, dif_neg (not_lt.2 y.2)]

theorem prod_X_val_pow_eq_monomial (q : ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    (b.prod fun y e => ((X y.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ q) ^ e) = monomial (Finsupp.mapDomain Subtype.val (q • b)) 1 := by
  classical
  induction b using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      smul_add, Finsupp.mapDomain_add, Finsupp.smul_single, Finsupp.mapDomain_single, ← pow_mul, X_pow_eq,
      monomial_mul_monomial, mul_one, smul_eq_mul]

theorem prod_baseFiberPowSubst_pow (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (d : Fin n →₀ ℕ) :
    (d.prod fun s e => baseFiberPowSubst hj c q s ^ e) =
      DeckTransformations.baseToAll hj ((basePart hj d).prod fun m e => c m ^ e) *
        monomial (Finsupp.mapDomain Subtype.val (q • fiberPart (j := j + 1) d)) 1 := by
  classical
  conv_lhs => rw [← joinExponent_basePart_fiberPart hj d]
  rw [joinExponent, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add])]
  simp only [baseFiberPowSubst_castLE, baseFiberPowSubst_val]
  rw [prod_baseToAll_pow, prod_X_val_pow_eq_monomial]

theorem hasSubst_baseFiberPowSubst (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) : HasSubst (baseFiberPowSubst hj c q) :=
  hasSubst_of_constantCoeff_zero fun m => by
    unfold baseFiberPowSubst; split_ifs
    · unfold DeckTransformations.baseToAll; rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _)]; exact hc0 _
    · rw [map_pow, constantCoeff_X, zero_pow hq.ne']

theorem coeff_subst_baseFiberPowSubst (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ) :
    coeff K (subst (baseFiberPowSubst hj c q) G) = ∑ᶠ d : Fin n →₀ ℕ, coeff d G •
      (if fiberPart (j := j + 1) K = q • fiberPart d then coeff (basePart hj K) ((basePart hj d).prod fun m e => c m ^ e)
        else 0) := by
  rw [coeff_subst (hasSubst_baseFiberPowSubst hj c q hq hc0)]
  refine finsum_congr fun d => ?_
  rw [prod_baseFiberPowSubst_pow, coeff_baseToAll_mul_monomial]

theorem coeff_joinExponent_subst_baseFiberPowSubst (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I' : Fin (j + 1) →₀ ℕ) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) →₀ ℕ) :
    coeff (joinExponent hj I' (q • J)) (subst (baseFiberPowSubst hj c q) G) = coeff I' (subst c (DeckTransformations.fiberCoeff hj G J)) := by
  classical
  rw [coeff_subst_baseFiberPowSubst hj c q hq hc0, fiberPart_joinExponent, basePart_joinExponent,
    coeff_subst (hasSubst_of_constantCoeff_zero hc0)]
  have hinj : Function.Injective fun r : Fin (j + 1) →₀ ℕ => joinExponent hj r J := fun r r' h => by
    simpa [basePart_joinExponent] using congrArg (basePart hj) h
  have hsupp : (Function.support fun d : Fin n →₀ ℕ => coeff d G •
      if q • J = q • fiberPart (j := j + 1) d then coeff I' ((basePart hj d).prod fun m e => c m ^ e) else 0) ⊆
      Set.range fun r => joinExponent hj r J := by
    intro d hd
    rw [Function.mem_support] at hd
    refine ⟨basePart hj d, ?_⟩
    have h1 : q • J = q • fiberPart (j := j + 1) d := by
      by_contra h; exact hd (by rw [if_neg h, smul_zero])
    have hJ : fiberPart (j := j + 1) d = J := by
      ext y; have h2 := DFunLike.congr_fun h1 y
      simp only [Finsupp.smul_apply, smul_eq_mul] at h2
      exact (Nat.eq_of_mul_eq_mul_left hq h2).symm
    simp only; rw [← hJ, joinExponent_basePart_fiberPart]
  rw [finsum_eq_finsum_comp_of_support_subset_range hinj hsupp]
  refine finsum_congr fun r => ?_
  simp only [fiberPart_joinExponent, basePart_joinExponent, if_true]
  rfl

theorem coeff_subst_baseFiberPowSubst_eq_zero (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ)
    (hK : ∀ J, fiberPart (j := j + 1) K ≠ q • J) : coeff K (subst (baseFiberPowSubst hj c q) G) = 0 := by
  rw [coeff_subst_baseFiberPowSubst hj c q hq hc0]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (hK _), smul_zero]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem coeffNormLeOne_X {σ : Type} (i : σ) : CoeffNormLeOne (X i : MvPowerSeries σ P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

theorem hasBoundedCoeffs_fiberCoeff (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.fiberCoeff hj F I) := by
  obtain ⟨B, hB⟩ := hF
  exact ⟨B, fun J => by rw [coeff_fiberCoeff]; exact hB _⟩

theorem isCoeffwiseInjectiveSubst_baseFiberPowSubst {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ} (hj : j + 1 ≤ n)
    (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q) (hc : IsCoeffwiseInjectiveSubst c) : IsCoeffwiseInjectiveSubst (baseFiberPowSubst hj c q) := by
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1 m).2
  refine ⟨fun m => ?_, fun g hg I => ?_⟩
  · unfold baseFiberPowSubst; split_ifs
    · unfold DeckTransformations.baseToAll
      exact ⟨coeffNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffNormLeOne_X _) (hc.1 _).1,
        by rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _)]; exact hc0 _⟩
    · exact ⟨coeffNormLeOne_pow (coeffNormLeOne_X _) q, by rw [map_pow, constantCoeff_X, zero_pow hq.ne']⟩
  · obtain ⟨I'', hI''⟩ := hc.2 _ (hasBoundedCoeffs_fiberCoeff hj hg (fiberPart (j := j + 1) I)) (basePart hj I)
    refine ⟨joinExponent hj I'' (q • fiberPart (j := j + 1) I), ?_⟩
    rw [coeff_joinExponent_subst_baseFiberPowSubst hj c q hq hc0]
    calc ‖coeff I g‖ = ‖coeff (basePart hj I) (DeckTransformations.fiberCoeff hj g (fiberPart I))‖ := by rw [coeff_fiberCoeff, joinExponent_basePart_fiberPart]
      _ ≤ _ := hI''

theorem norm_coeff_pow_le_pow [IsUltrametricDist P] {σ : Type} {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ ≤ B) (k : ℕ) (I : σ →₀ ℕ) : ‖coeff I (f ^ k)‖ ≤ B ^ k := by
  classical
  induction k generalizing I with
  | zero => rw [pow_zero, pow_zero]; exact coeffNormLeOne_one I
  | succ k ih => rw [pow_succ, pow_succ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (pow_nonneg hB k) hB ih hf I

theorem fiberCoeff_map {Q : Type u} [NormedField Q] (φ : P →+* Q) (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (map φ F) J = map φ (DeckTransformations.fiberCoeff hj F J) := by
  ext I; rw [coeff_fiberCoeff, coeff_map, coeff_map, coeff_fiberCoeff]

theorem fiberCoeff_expand (q : ℕ) (hq : q ≠ 0) (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (expand q hq F) (q • J) = expand q hq (DeckTransformations.fiberCoeff hj F J) := by
  classical
  ext I
  rw [coeff_fiberCoeff]
  by_cases hI : ∀ m, q ∣ I m
  · set I₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / q
    have hI₀ : I = q • I₀ := by
      ext m; simp only [I₀, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
      exact (Nat.mul_div_cancel' (hI m)).symm
    rw [hI₀, joinExponent_smul, coeff_expand_smul, coeff_expand_smul, coeff_fiberCoeff]
  · push Not at hI
    obtain ⟨m, hm⟩ := hI
    rw [coeff_expand_of_not_dvd q hq _ (i := m) hm, coeff_expand_of_not_dvd q hq _ (i := Fin.castLE hj m)]
    rwa [joinExponent_apply, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j from m.2)]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem fiberCoeff_pow_char_pow {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hj : j ≤ n) (N : ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : DeckTransformations.fiberCoeff hj (F ^ p ^ N) (p ^ N • J) = DeckTransformations.fiberCoeff hj F J ^ p ^ N := by
  rw [pow_pow_eq_expand_map_iterateFrobenius (p := p) N F, pow_pow_eq_expand_map_iterateFrobenius (p := p) N (DeckTransformations.fiberCoeff hj F J), fiberCoeff_expand, fiberCoeff_map (Q := P)]

theorem exists_pow_eq_subst_baseFiberPowSubst {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    {n j : ℕ} (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (N : ℕ) (hc : IsCoeffwiseInjectiveSubst c)
    (H : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧ g ^ p ^ N = subst c g')
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G ∧ f ^ p ^ N = subst (baseFiberPowSubst hj c (p ^ N)) G := by
  classical
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1 m).2
  choose g' hg'b hg' using fun J : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) →₀ ℕ => H (DeckTransformations.fiberCoeff hj f J) (hasBoundedCoeffs_fiberCoeff hj hf J)
  let G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun K => coeff (basePart hj K) (g' (fiberPart K))
  have hG : ∀ J, DeckTransformations.fiberCoeff hj G J = g' J := by
    intro J; ext I; rw [coeff_fiberCoeff]
    show coeff (basePart hj (joinExponent hj I J)) (g' (fiberPart (joinExponent hj I J))) = _
    rw [basePart_joinExponent, fiberPart_joinExponent]
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨G, ⟨B ^ p ^ N, fun K => ?_⟩, ?_⟩
  · obtain ⟨I'', hI''⟩ := hc.2 _ (hg'b (fiberPart K)) (basePart hj K)
    calc ‖coeff K G‖ = ‖coeff (basePart hj K) (g' (fiberPart K))‖ := rfl
      _ ≤ _ := hI''
      _ = ‖coeff I'' (DeckTransformations.fiberCoeff hj f (fiberPart K) ^ p ^ N)‖ := by rw [hg']
      _ ≤ _ := norm_coeff_pow_le_pow hB0 (fun J => by rw [coeff_fiberCoeff]; exact hB _) _ _
  · ext K
    by_cases hK : ∃ J, fiberPart (j := j + 1) K = p ^ N • J
    · obtain ⟨J, hJ⟩ := hK
      have hKe : K = joinExponent hj (basePart hj K) (p ^ N • J) := by
        conv_lhs => rw [← joinExponent_basePart_fiberPart hj K]
        rw [hJ]
      rw [hKe, coeff_joinExponent_subst_baseFiberPowSubst hj c _ hq hc0, hG, ← hg', ← fiberCoeff_pow_char_pow (p := p) hj N f J, coeff_fiberCoeff]
    · push Not at hK
      rw [coeff_subst_baseFiberPowSubst_eq_zero hj c _ hq hc0 G K hK, pow_pow_eq_expand_map_iterateFrobenius (p := p) N f]
      have : ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1), ¬ p ^ N ∣ K y.1 := by
        by_contra h; push Not at h
        apply hK (Finsupp.equivFunOnFinite.symm fun y => K y.1 / p ^ N)
        ext y; simp only [fiberPart_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
        exact (Nat.mul_div_cancel' (h y)).symm
      obtain ⟨y, hy⟩ := this
      exact coeff_expand_of_not_dvd _ _ _ (i := y.1) hy
end

end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

end BaseFiberSubstitution

section IndependenceOfVariable

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {S : Type u} [CommRing S] {m : ℕ}

def IndepOfVar (i : Fin m) (F : MvPowerSeries (Fin m) S) : Prop :=
  ∀ J : Fin m →₀ ℕ, J i ≠ 0 → coeff J F = 0

theorem IndepOfVar.mul {i : Fin m} {F G : MvPowerSeries (Fin m) S} (hF : IndepOfVar i F) (hG : IndepOfVar i G) :
    IndepOfVar i (F * G) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 i = 0
  · have h2 : x.2 i ≠ 0 := by
      intro h2; apply hJ; rw [← hx, Finsupp.add_apply, h1, h2]
    rw [hG _ h2, mul_zero]
  · rw [hF _ h1, zero_mul]

theorem indepOfVar_one (i : Fin m) : IndepOfVar i (1 : MvPowerSeries (Fin m) S) := by
  classical
  intro J hJ; rw [coeff_one, if_neg]; rintro rfl; exact hJ rfl

theorem IndepOfVar.pow {i : Fin m} {F : MvPowerSeries (Fin m) S} (hF : IndepOfVar i F) (e : ℕ) :
    IndepOfVar i (F ^ e) := by
  induction e with
  | zero => simpa using indepOfVar_one (S := S) i
  | succ e ih => rw [pow_succ]; exact ih.mul hF

theorem IndepOfVar.prod {ι : Type*} (s : Finset ι) {i : Fin m} (F : ι → MvPowerSeries (Fin m) S)
    (h : ∀ k ∈ s, IndepOfVar i (F k)) : IndepOfVar i (∏ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using indepOfVar_one (S := S) i
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem indepOfVar_C_add_X (a : S) {k i : Fin m} (hk : k ≠ i) : IndepOfVar i (C a + X k) := by
  classical
  intro J hJ
  rw [map_add, coeff_C, coeff_X, if_neg, if_neg, add_zero]
  · rintro rfl; exact hJ (by simp [hk])
  · rintro rfl; exact hJ (by simp)

theorem pos_and_le_of_le_single {i : Fin m} {n : ℕ} {x : Fin m →₀ ℕ} (hx : x ≤ Finsupp.single i n) (h0 : x ≠ 0) :
    0 < x i ∧ x i ≤ n := by
  classical
  have hle : x i ≤ n := by simpa using hx i
  refine ⟨Nat.pos_of_ne_zero fun hi => h0 ?_, hle⟩
  ext k
  by_cases hk : k = i
  · subst hk; simpa using hi
  · have := hx k; simp [Ne.symm hk] at this; simpa using this

theorem coeff_single_mul_of_indepOfVar (i : Fin m) (n : ℕ) (A' B' : MvPowerSeries (Fin m) S) (hB : IndepOfVar i B') :
    coeff (Finsupp.single i n) (A' * B') = coeff (Finsupp.single i n) A' * constantCoeff B' := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single i n, 0)]
  · simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h2 : x.2 = 0
    · exfalso; apply hne; ext <;> simp [← hx, h2]
    · have hle : x.2 ≤ Finsupp.single i n := by rw [← hx]; exact le_add_self
      rw [hB _ (pos_and_le_of_le_single hle h2).1.ne', mul_zero]
  · intro h; exfalso; exact h (by simp)

theorem coeff_single_C_add_X_pow (a : S) (i : Fin m) (e n : ℕ) :
    coeff (Finsupp.single i n) ((C a + X i) ^ e) = (e.choose n : S) * a ^ (e - n) := by
  classical
  rw [add_comm, add_pow, map_sum]
  have ht : ∀ t, coeff (Finsupp.single i n) (X i ^ t * C a ^ (e - t) * ((e.choose t : ℕ) : MvPowerSeries (Fin m) S))
      = if t = n then (e.choose n : S) * a ^ (e - n) else 0 := by
    intro t
    have : X i ^ t * C a ^ (e - t) * ((e.choose t : ℕ) : MvPowerSeries (Fin m) S) =
        C ((e.choose t : S) * a ^ (e - t)) * X i ^ t := by
      rw [map_mul, map_pow, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_X_pow]
    by_cases h : t = n
    · subst h; simp
    · rw [if_neg, if_neg h, mul_zero]
      intro h'; exact h (Finsupp.single_injective i h').symm
  simp only [ht]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem coeff_single_prod_C_add_X_pow (a : Fin m → S) (e : Fin m → ℕ) (i : Fin m) (n : ℕ) :
    coeff (Finsupp.single i n) (∏ k, (C (a k) + X k) ^ e k) =
      ((e i).choose n : S) * ∏ k, a k ^ (Function.update e i (e i - n) k) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [coeff_single_mul_of_indepOfVar i n _ _ (IndepOfVar.prod _ _ fun k hk => (indepOfVar_C_add_X _ (Finset.ne_of_mem_erase hk)).pow _),
    coeff_single_C_add_X_pow, map_prod]
  simp only [Function.update_self, map_pow, map_add, constantCoeff_C, constantCoeff_X, add_zero]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem prod_X_pow_eq_monomial (e : Fin m → ℕ) :
    ∏ k, (X k : MvPowerSeries (Fin m) S) ^ e k = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  classical
  have h : ∀ s : Finset (Fin m), ∏ k ∈ s, (X k : MvPowerSeries (Fin m) S) ^ e k =
      monomial (∑ k ∈ s, Finsupp.single k (e k)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]
  have he : (∑ k, Finsupp.single k (e k)) = Finsupp.equivFunOnFinite.symm e := by
    ext k; rw [Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]
  rw [h, he]
end

section
variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] {m : ℕ}

theorem coeff_single_mul_pow_pow_of_lt (Y Z : MvPowerSeries (Fin m) S) (i : Fin m) (n N : ℕ) (hn : n < p ^ N) :
    coeff (Finsupp.single i n) (Y * Z ^ p ^ N) =
      coeff (Finsupp.single i n) Y * (constantCoeff Z) ^ p ^ N := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  rw [pow_pow_eq_expand_map_iterateFrobenius (p := p) N Z, coeff_mul, Finset.sum_eq_single (Finsupp.single i n, 0)]
  · simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand]
    congr 1
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h2 : x.2 = 0
    · exfalso; apply hne; ext <;> simp [← hx, h2]
    · have hle : x.2 ≤ Finsupp.single i n := by rw [← hx]; exact le_add_self
      obtain ⟨h3, h4⟩ := pos_and_le_of_le_single hle h2
      rw [coeff_expand_of_not_dvd (p ^ N) hq _ (i := i), mul_zero]
      intro hd; exact absurd (Nat.le_of_dvd h3 hd) (by omega)
  · intro h; exfalso; exact h (by simp)
end

theorem coeff_natCast_mul {R : Type u} [CommRing R] {σ : Type} (c : ℕ) (Y : MvPowerSeries σ R)
    (K : σ →₀ ℕ) : coeff K ((c : MvPowerSeries σ R) * Y) = (c : R) * coeff K Y := by
  rw [← map_natCast (C (σ := σ) (R := R)) c, coeff_C_mul]

theorem scaledIndex_mod {m : ℕ} (q : ℕ) (s : Fin m → Fin q) (I : Fin m →₀ ℕ) (k : Fin m) :
    (scaledIndex q s I) k % q = s k := by
  simp [scaledIndex, Nat.mod_eq_of_lt (s k).2]

theorem scaledIndex_div {m : ℕ} (q : ℕ) (hq : q ≠ 0) (s : Fin m → Fin q) (I : Fin m →₀ ℕ) :
    (Finsupp.equivFunOnFinite.symm fun k => (scaledIndex q s I) k / q) = I := by
  ext k
  simp only [scaledIndex, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Nat.mul_add_div (Nat.pos_of_ne_zero hq), Nat.div_eq_of_lt (s k).isLt, add_zero]

theorem algHom_apply_C {P : Type u} [Field P] {m : ℕ} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P →ₐ[P] MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} (c : P) :
    T (C c) = C (C c) := by
  have e1 : (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) c := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e1, T.commutes, MvPowerSeries.algebraMap_apply, ← e1]

theorem expand_eq_subst_X_pow {R : Type u} [CommRing R] {σ : Type} (q : ℕ) (hq : q ≠ 0) (h : MvPowerSeries σ R) :
    expand q hq h = subst (fun s => (X s : MvPowerSeries σ R) ^ q) h := by
  rw [expand, MvPowerSeries.substAlgHom_apply]

theorem coeff_monomial_mul_expand {R : Type u} [CommRing R] {m : ℕ} (q : ℕ) (hq : q ≠ 0) (e : Fin m → ℕ)
    (he : ∀ k, e k < q) (g : MvPowerSeries (Fin m) R) (K : Fin m →₀ ℕ) :
    coeff K (monomial (Finsupp.equivFunOnFinite.symm e) 1 * expand q hq g) =
      if ∀ k, K k % q = e k then coeff (Finsupp.equivFunOnFinite.symm fun k => K k / q) g else 0 := by
  have := coeff_remainderMonomial_mul_expand q hq (fun k => (⟨e k, he k⟩ : Fin q)) g K
  exact this

section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] [PerfectRing P p] {m : ℕ}
include hp
open Desingularization.LogResolution.FiberSystems

theorem exists_subst_eq_expand_of_isKilledByHasseDerivatives {β : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P →ₐ[P] MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)}
    (hT : IsTaylorExpansionInCoords β T) (i : Fin m) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) {n : ℕ}
    (ψ : Fin m → MvPowerSeries (Fin n) P) (hψ0 : ∀ l, constantCoeff (ψ l) = 0)
    (hψ : ∀ l, l ≠ i → ∃ e, subst ψ (β l) = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) e) :
    ∃ e, subst ψ f = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) e := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := charP_mvPowerSeries
  obtain ⟨B, hAB⟩ := exists_linearCoeff_mul_eq_one_of_isTaylorExpansionInCoords (p := p) hT
  set E : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun l => β l - C (constantCoeff (β l)) with hEdef
  have hE0 : ∀ l, constantCoeff (E l) = 0 := fun l => by simp [E]
  have hE1 : ∀ a l, coeff (Finsupp.single l 1) (E a) =
      Matrix.of (fun a l => coeff (Finsupp.single l 1) (β a)) a l := by
    intro a l; simp [E, coeff_C]
  obtain ⟨G, hG0, hGE, hEG⟩ := exists_subst_inverse_of_linearCoeff_mul_eq_one E _ B hE0 hE1 hAB
  have hsE := hasSubst_of_constantCoeff_zero hE0
  have hsG := hasSubst_of_constantCoeff_zero hG0
  have hGinv : ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, subst G (subst E h) = h := by
    intro h
    rw [subst_comp_subst_apply hsE hsG]
    simp only [hGE]
    exact congrFun subst_self h
  have hEinv : ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, subst E (subst G h) = h := by
    intro h
    rw [subst_comp_subst_apply hsG hsE]
    simp only [hEG]
    exact congrFun subst_self h
  set F := subst G f with hF
  have hfF : f = subst E F := (hEinv f).symm
  have hTE : ∀ l, T (E l) = C (E l) + X l := by
    intro l; simp only [E, map_sub, hT.2, algHom_apply_C]; ring
  set g : (Fin m → Fin (p ^ N)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun r => subst E (map (iterateFrobeniusInv (p := p) (R := P) N) (decompComponent (p ^ N) F r))
  have hsub_xr : ∀ r : Fin m → Fin (p ^ N), subst E (remainderMonomial (R := P) (p ^ N) r) = ∏ k, E k ^ (r k : ℕ) := by
    intro r
    rw [remainderMonomial, ← prod_X_pow_eq_monomial, ← MvPowerSeries.substAlgHom_apply hsE, map_prod]
    simp only [map_pow, MvPowerSeries.substAlgHom_apply, subst_X hsE]
  have hsub_exp : ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P,
      subst E (expand (p ^ N) hq h) = (subst E (map (iterateFrobeniusInv (p := p) (R := P) N) h)) ^ p ^ N := by
    intro h; rw [expand_eq_pow_map_iterateFrobeniusInv (p := p) N, subst_pow hsE]
  have hf2 : f = ∑ r, (∏ k, E k ^ (r k : ℕ)) * g r ^ p ^ N := by
    have h1 : F = ∑ r, remainderMonomial (p ^ N) r * expand (p ^ N) hq (decompComponent (p ^ N) F r) := eq_sum_remainderMonomial_mul_expand_decompComponent (p ^ N) hq F
    rw [hfF]; conv_lhs => rw [h1]
    rw [← MvPowerSeries.substAlgHom_apply hsE, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, hsub_xr, hsub_exp]
  have hK : ∀ n', 0 < n' → n' < p ^ N →
      ∑ r : Fin m → Fin (p ^ N), (((r i : ℕ).choose n' : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) *
        (∏ k, E k ^ (Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - n') k)) * g r ^ p ^ N = 0 := by
    intro n' h0 h1
    have := hf n' h0 h1
    rw [hf2, map_sum, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, map_prod]
    simp only [map_pow, hTE]
    rw [coeff_single_mul_pow_pow_of_lt (p := p) _ _ i n' N h1, coeff_single_prod_C_add_X_pow, hT.1]
  have hK2 : ∀ n', 0 < n' → n' < p ^ N →
      ∑ r : Fin m → Fin (p ^ N), (((r i : ℕ).choose n' : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) *
        (∏ k, (X k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ^ (Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - n') k)) *
          expand (p ^ N) hq (decompComponent (p ^ N) F r) = 0 := by
    intro n' h0 h1
    have := congrArg (MvPowerSeries.substAlgHom hsG) (hK n' h0 h1)
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, map_natCast, map_prod, map_pow, MvPowerSeries.substAlgHom_apply, hGE, g, hGinv]
    rw [expand_eq_pow_map_iterateFrobeniusInv (p := p) N]
  have hd0 : ∀ r₀ : Fin m → Fin (p ^ N), (r₀ i : ℕ) ≠ 0 → decompComponent (p ^ N) F r₀ = 0 := by
    intro r₀ hr₀
    set s : Fin m → Fin (p ^ N) := Function.update r₀ i ⟨0, Nat.pos_of_ne_zero hq⟩ with hs
    ext I
    have h := congrArg (coeff (scaledIndex (p ^ N) s I)) (hK2 (r₀ i : ℕ) (Nat.pos_of_ne_zero hr₀) (r₀ i).2)
    rw [map_sum, map_zero] at h
    have hterm : ∀ r : Fin m → Fin (p ^ N), coeff (scaledIndex (p ^ N) s I)
        ((((r i : ℕ).choose (r₀ i : ℕ) : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) *
          (∏ k, (X k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ^ (Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - (r₀ i : ℕ)) k)) *
            expand (p ^ N) hq (decompComponent (p ^ N) F r)) =
        if r = r₀ then coeff I (decompComponent (p ^ N) F r₀) else 0 := by
      intro r
      have he : ∀ k, Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - (r₀ i : ℕ)) k < p ^ N := by
        intro k; by_cases hk : k = i
        · subst hk; rw [Function.update_self]; have := (r k).2; omega
        · rw [Function.update_of_ne hk]; exact (r k).2
      rw [mul_assoc, coeff_natCast_mul, prod_X_pow_eq_monomial, coeff_monomial_mul_expand _ hq _ he, scaledIndex_div _ hq]
      simp only [scaledIndex_mod]
      by_cases hrr : r = r₀
      · subst hrr
        rw [if_pos, if_pos rfl, Nat.choose_self, Nat.cast_one, one_mul]
        intro k; by_cases hk : k = i
        · subst hk; simp [s]
        · simp [s, Function.update_of_ne hk]
      · rw [if_neg hrr]
        split_ifs with hc
        · have hk' : ∀ k, k ≠ i → r k = r₀ k := by
            intro k hk; have := hc k
            simp only [s, Function.update_of_ne hk] at this; exact Fin.ext this.symm
          have hi' : (r i : ℕ) ≤ r₀ i := by
            have := hc i; simp only [s, Function.update_self] at this; omega
          have hlt : (r i : ℕ) < r₀ i := by
            rcases lt_or_eq_of_le hi' with h1 | h1
            · exact h1
            · exfalso; apply hrr; funext k; by_cases hk : k = i
              · subst hk; exact Fin.ext h1
              · exact hk' k hk
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
        · rw [mul_zero]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite_eq'] at h
    simpa using h
  have hsψ := hasSubst_of_constantCoeff_zero hψ0
  set Eψ : Fin m → MvPowerSeries (Fin n) P := fun k => subst ψ (E k) with hEψdef
  have hEψ0 : ∀ k, constantCoeff (Eψ k) = 0 := fun k => by
    simp only [Eψ]; rw [constantCoeff_subst_of_constantCoeff_eq_zero hψ0, hE0]
  have hsEψ := hasSubst_of_constantCoeff_zero hEψ0
  have hR : ∀ k, k ≠ i → Eψ k ∈ (expand (p ^ N) hq : MvPowerSeries (Fin n) P →ₐ[P] _).range := by
    intro k hk
    obtain ⟨e, he⟩ := hψ k hk
    refine ⟨e - C (constantCoeff (β k)), ?_⟩
    change expand (p ^ N) hq (e - C (constantCoeff (β k))) = subst ψ (E k)
    rw [map_sub, expand_C, ← he]
    simp only [E]; rw [subst_sub hsψ, subst_C]
  have hmem : subst ψ f ∈ (expand (p ^ N) hq : MvPowerSeries (Fin n) P →ₐ[P] _).range := by
    rw [hfF, subst_comp_subst_apply hsE hsψ]
    change subst Eψ F ∈ _
    rw [eq_sum_remainderMonomial_mul_expand_decompComponent (p ^ N) hq F]
    rw [← MvPowerSeries.substAlgHom_apply hsEψ, map_sum]
    refine Subalgebra.sum_mem _ fun r _ => ?_
    rw [map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
    by_cases hri : (r i : ℕ) = 0
    · refine Subalgebra.mul_mem _ ?_ ?_
      · rw [remainderMonomial, ← prod_X_pow_eq_monomial, ← MvPowerSeries.substAlgHom_apply hsEψ, map_prod]
        refine Subalgebra.prod_mem _ fun k _ => ?_
        rw [map_pow, MvPowerSeries.substAlgHom_apply, subst_X hsEψ]
        by_cases hk : k = i
        · subst hk; rw [hri, pow_zero]; exact Subalgebra.one_mem _
        · exact Subalgebra.pow_mem _ (hR k hk) _
      · rw [expand_eq_subst_X_pow, subst_comp_subst_apply (HasSubst.X_pow hq) hsEψ]
        have e1 : (fun s => subst Eψ ((X s : MvPowerSeries (Fin m) P) ^ p ^ N)) =
            fun s => expand (p ^ N) hq (map (iterateFrobenius P p N) (Eψ s)) := by
          funext s; rw [subst_pow hsEψ, subst_X hsEψ, pow_pow_eq_expand_map_iterateFrobenius (p := p) N]
        rw [e1, ← expand_subst (p ^ N) hq (hasSubst_of_constantCoeff_zero (fun s => by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
            hEψ0, map_zero]))]
        exact ⟨_, rfl⟩
    · have h0 : subst Eψ (0 : MvPowerSeries (Fin m) P) = 0 := by
        rw [← MvPowerSeries.substAlgHom_apply hsEψ, map_zero]
      rw [hd0 r hri, map_zero, h0, mul_zero]
      exact Subalgebra.zero_mem _
  obtain ⟨e, he⟩ := hmem
  exact ⟨e, he.symm⟩
end
end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

end IndependenceOfVariable

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem eq_baseToAll_fiberCoeff_zero (hj : j + 1 ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j + 1} f) : f = DeckTransformations.baseToAll hj (DeckTransformations.fiberCoeff hj f 0) := by
  classical
  ext I
  rw [coeff_baseToAll]
  split_ifs with hv
  · rw [coeff_fiberCoeff]; congr 1; rw [← hv, joinExponent_basePart_fiberPart]
  · by_contra hne
    apply hv
    ext y
    rw [fiberPart_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hy
    have := hf I hne y.1 (Finsupp.mem_support_iff.2 hy)
    have := y.2; simp only [Set.mem_setOf_eq] at *; omega

theorem subst_baseToAll {m : ℕ} (hj : j ≤ n) (τ : Fin n → MvPowerSeries (Fin m) P)
    (hτ : ∀ i, constantCoeff (τ i) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (DeckTransformations.baseToAll hj f) = subst (fun l => τ (Fin.castLE hj l)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_X_castLE hj) (hasSubst_of_constantCoeff_zero hτ)]
  congr 1; funext l; rw [subst_X (hasSubst_of_constantCoeff_zero hτ)]

theorem subst_baseFiberPowSubst_baseToAll (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) :
    subst (baseFiberPowSubst hj c q) (DeckTransformations.baseToAll hj g) = DeckTransformations.baseToAll hj (subst c g) := by
  have hs := hasSubst_baseFiberPowSubst hj c q hq hc0
  rw [subst_baseToAll hj _ (fun m => by
    have := hs.const_coeff m
    exact (isNilpotent_iff_eq_zero.1 this)) g]
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0) (hasSubst_X_castLE hj)]
  congr 1; funext l; rw [baseFiberPowSubst_castLE]; rfl

theorem varsSubset_baseToAll_of_varsSubset_ne_last (hj : j + 1 ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)
    (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset {l : Fin (j + 1) | l ≠ Fin.last j} g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (DeckTransformations.baseToAll hj g) := by
  classical
  intro I hI m hm
  rw [coeff_baseToAll] at hI
  split_ifs at hI with hv
  · simp only [Set.mem_setOf_eq]
    by_cases hmj : (m : ℕ) < j + 1
    · have hb : basePart hj I ⟨m, hmj⟩ ≠ 0 := by
        rw [basePart_apply]; exact Finsupp.mem_support_iff.1 hm
      have := hg _ hI ⟨m, hmj⟩ (Finsupp.mem_support_iff.2 hb)
      simp only [Set.mem_setOf_eq, ne_eq, Fin.ext_iff, Fin.val_last] at this
      omega
    · exfalso
      have h1 : fiberPart (j := j + 1) I ⟨m, by omega⟩ = I m := fiberPart_apply I _
      rw [hv] at h1
      exact Finsupp.mem_support_iff.1 hm h1.symm
  · exact absurd rfl hI

theorem hasBoundedCoeffs_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseToAll hj g) := by
  classical
  obtain ⟨B, hB⟩ := hg
  refine ⟨max B 0, fun I => ?_⟩
  rw [coeff_baseToAll]; split_ifs
  · exact (hB _).trans (le_max_left _ _)
  · simp
end

section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] {m : ℕ}

theorem isKilledByHasseDerivatives_pow (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P →ₐ[P] MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) (i : Fin m) (N : ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    IsKilledByHasseDerivatives T i (p ^ N) (g ^ p ^ N) := by
  intro n' h0 h1
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := charP_mvPowerSeries
  rw [map_pow, pow_pow_eq_expand_map_iterateFrobenius (p := p) N]
  refine coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp.out.ne_zero) _ (i := i) ?_
  rw [Finsupp.single_eq_same]
  intro hd; exact absurd (Nat.le_of_dvd h0 hd) (by omega)
end
end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
