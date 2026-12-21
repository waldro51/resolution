module

public import Desingularization.LogResolution.OrthonormalFrames.TaylorMapBaseField
public import Desingularization.LogResolution.OrthonormalFrames.OrthonormalTaylorExpansion

@[expose] public section

section BaseToAllArtinSchreierTower

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation Desingularization.LogResolution.DeckTransformations.RenameVariables

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma hasBoundedCoeffs_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g) :=
  hasBoundedCoeffs_rename (Fin.castLE_injective hj) hg

lemma baseToAll_eq_rename (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj g = MvPowerSeries.rename (baseEmbedding hj) g := Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename hj g

theorem exists_isArtinSchreierTower_subst_baseToAll [Fact p.Prime] [CharP k p] (hTT : TaylorExpansionIsTower.{u} p) (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (hjc : ∀ x, constantCoeff (tayj x) = x)
    (hct : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst c (tayj x))
    (hgen : ∀ (f g : L.O) I, (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g)
    (hw₀i : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w₀ i)) :
    ∃ w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q,
      (∀ i, tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q) = subst c (baseToAll hj (w i))) ∧
      (∀ r, FiberSystems.IsArtinSchreierTower p r w₀ → FiberSystems.IsArtinSchreierTower p r w) ∧ (∀ i, constantCoeff (w i) = 0) ∧
      ∀ i, CoeffNormLeOne (w i) := by
  classical
  have hw₀ : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i) := fun i => ⟨1, hw₀i i⟩
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  let fu : Fin j → L.O := fun i => ⟨baseToAll hj (w₀ i), (L.O_eq _).2 (hasBoundedCoeffs_baseToAll hj (hw₀ i))⟩
  let T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q := fun i => tayj ⟨L.ξ (fu i), L.O_le _⟩ - C (L.ξ (fu i))
  have hTcoef : ∀ i (I : Fin n →₀ ℕ), I ≠ 0 → (g : L.O) → (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I (baseToAll hj (w₀ i)) →
      coeff I (T i) = L.ξ g := by
    intro i I hI g hg
    simp only [T, map_sub, coeff_C, if_neg hI, sub_zero]
    exact hgen (fu i) g I hg
  have honly : ∀ i, Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (T i) := by
    intro i I hI m hm
    by_contra hc
    apply hI
    have hI0 : I ≠ 0 := by rintro rfl; simp at hm
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (baseToAll hj (w₀ i))) := PowerDecomposition.hasBoundedCoeffs_hasseDeriv I (hasBoundedCoeffs_baseToAll hj (hw₀ i))
    rw [hTcoef i I hI0 ⟨_, (L.O_eq _).2 hb⟩ rfl]
    have h0 : hasseDeriv I (baseToAll hj (w₀ i)) = 0 := by
      apply hasseDeriv_eq_zero_of_varsSubset _ I m hm hc
      rw [baseToAll_eq_rename]; exact varsSubset_rename hj _
    have e : (⟨hasseDeriv I (baseToAll hj (w₀ i)), (L.O_eq _).2 hb⟩ : L.O) = 0 := Subtype.ext h0
    rw [e, map_zero]
  let w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun i => killCompl (baseEmbedding hj) (T i)
  have hupw : ∀ i, baseToAll hj (w i) = T i := fun i => by
    rw [baseToAll_eq_rename]; exact rename_killCompl_of_varsSubset hj (honly i)
  have hw0 : ∀ m, constantCoeff (w m) = 0 := by
    intro m
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply]
    simp only [T, map_sub, hjc, constantCoeff_C, sub_self]
  have hwint : ∀ m, CoeffNormLeOne (w m) := by
    intro m I
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, hw0, norm_zero]; exact zero_le_one
    have hI' : Finsupp.embDomain (baseEmbedding hj) I ≠ 0 := by rwa [Ne, Finsupp.embDomain_eq_zero]
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv (Finsupp.embDomain (baseEmbedding hj) I) (baseToAll hj (w₀ m))) :=
      PowerDecomposition.hasBoundedCoeffs_hasseDeriv _ (hasBoundedCoeffs_baseToAll hj (hw₀ m))
    show ‖coeff I (killCompl (baseEmbedding hj) (T m))‖ ≤ 1
    rw [coeff_killCompl, hTcoef m _ hI' ⟨_, (L.O_eq _).2 hb⟩ rfl, L.ξ_iso]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun J => HasseDerivativeBounds.norm_coeff_hasseDeriv_le_one _ _ fun K => ?_
    exact norm_coeff_rename_le (Fin.castLE_injective hj) K zero_le_one (hw₀i m)
  refine ⟨w, fun i => ?_, fun r hr => ?_, hw0, hwint⟩
  · have hu : (L.u i : E.Q) = L.ξ (fu i) := L.u_eq i (fu i) rfl
    have e1 : (⟨(L.u i : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨L.ξ (fu i), by rw [← hu]; exact L.le₂ (L.u i).2⟩ :=
      Subtype.ext hu
    rw [e1, hct ⟨L.ξ (fu i), L.O_le _⟩, hupw, hu]
    simp only [T, subst_sub hs, subst_C]
  · let upH : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O :=
      ((MvPowerSeries.rename (baseEmbedding hj)).toRingHom.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val.toRingHom).codRestrict L.O
        (fun f => (L.O_eq _).2 (by
          show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.rename (baseEmbedding hj) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          rw [← baseToAll_eq_rename]; exact hasBoundedCoeffs_baseToAll hj f.2))
    let ξj : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* E.Q := L.ξ.comp upH
    have hupH : ∀ f, (upH f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun f => by
      rw [baseToAll_eq_rename]; rfl
    have hiso : ∀ f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, ‖ξj f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      intro f
      show ‖L.ξ (upH f)‖ = _
      rw [L.ξ_iso, hupH]
      exact supNorm_rename (Fin.castLE_injective hj) f.2
    refine hTT j P E.Q (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) ξj (fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_boundedSeries) hiso r w₀ w hr
      hw0 (fun m I f hI hf => ?_)
    · rw [coeff_killCompl]
      have hI' : Finsupp.embDomain (baseEmbedding hj) I ≠ 0 := by
        rwa [Ne, Finsupp.embDomain_eq_zero]
      apply hTcoef m _ hI' (upH f)
      rw [hupH, hf, baseToAll_eq_rename, baseToAll_eq_rename, hasseDeriv_rename]
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end BaseToAllArtinSchreierTower

section CoeffVanishInBox

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.RestrictTaylor

section
variable {σ τ : Type} {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma coeffVanishInBox_one_of_constantCoeff_eq_zero {f : MvPowerSeries τ R} (hf : constantCoeff f = 0) : CoeffVanishInBox 1 f := by
  intro I hI
  have : I = 0 := by ext m; have := hI m; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  rw [this, coeff_zero_eq_constantCoeff_apply, hf]

lemma coeffVanishInBox_pow_of_constantCoeff_eq_zero {f : MvPowerSeries τ R} (hf : constantCoeff f = 0) (N : ℕ) :
    CoeffVanishInBox (p ^ N) (f ^ p ^ N) := by
  induction N with
  | zero => simpa using coeffVanishInBox_one_of_constantCoeff_eq_zero hf
  | succ N ih =>
    have := ih.pow_char
    rwa [← pow_mul, ← pow_succ] at this

lemma coeffVanishInBox_subst [Finite σ] {a : σ → MvPowerSeries τ R} (ha0 : ∀ s, constantCoeff (a s) = 0)
    {N : ℕ} {f : MvPowerSeries σ R} (hf : CoeffVanishInBox (p ^ N) f) : CoeffVanishInBox (p ^ N) (subst a f) := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  intro J hJ
  rw [coeff_subst hs]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : coeff d f = 0
  · rw [hd, zero_smul]
  · have : ∃ s, p ^ N ≤ d s := by
      by_contra hc
      push Not at hc
      exact hd (hf d hc)
    obtain ⟨s, hsd⟩ := this
    have hsupp : s ∈ d.support := by
      rw [Finsupp.mem_support_iff]
      have : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
      omega
    have hprod : (d.prod fun s e => a s ^ e) =
        (a s ^ (d s - p ^ N) * ∏ x ∈ d.support.erase s, a x ^ d x) * a s ^ p ^ N := by
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hsupp]
      conv_lhs => rw [show d s = (d s - p ^ N) + p ^ N from (Nat.sub_add_cancel hsd).symm, pow_add]
      ring
    rw [hprod, (coeffVanishInBox_pow_of_constantCoeff_eq_zero (ha0 s) N).mul_left _ J hJ, smul_zero]
end

section
variable {k : Type u} [Field k] {F Q : Type u} [Field F] [Algebra k F] [NormedField Q] [Algebra k Q]
  {p n : ℕ} [Fact p.Prime] [CharP Q p]

theorem eq_of_subst_eq_of_isVirtualCoordinates {η : F →ₐ[k] Q} {Ψ : F →ₐ[k] MvPowerSeries (Fin n) Q} (hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Ψ)
    {τ' : Type} {a b : Fin n → MvPowerSeries τ' Q} (ha0 : ∀ m, constantCoeff (a m) = 0)
    (hb0 : ∀ m, constantCoeff (b m) = 0) (h : ∀ x, subst a (Ψ x) = subst b (Ψ x)) : a = b := by
  classical
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero hb0
  funext m
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  symm
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_coeffVanishInBox hp1
  intro N
  obtain ⟨r, hh, c, -, hcoef⟩ := hvc.gen N m 2 (by norm_num)
  set D : MvPowerSeries (Fin n) Q := ∑ s, c s • Ψ (hh s) - X m with hD
  have hDbox : CoeffVanishInBox (p ^ N) D := by
    intro I hI
    rw [hD, map_sub, hcoef I hI, sub_self]
  have hA := coeffVanishInBox_subst (p := p) ha0 hDbox
  have hB := coeffVanishInBox_subst (p := p) hb0 hDbox
  have e : ∀ (φ : MvPowerSeries (Fin n) Q →ₐ[Q] MvPowerSeries τ' Q),
      φ D = ∑ s, c s • φ (Ψ (hh s)) - φ (X m) := by
    intro φ
    rw [hD, map_sub, map_sum]
    simp only [map_smul]
  have ea : subst a D = ∑ s, c s • subst a (Ψ (hh s)) - a m := by
    have := e (substAlgHom ha)
    simpa only [coe_substAlgHom, subst_X ha] using this
  have eb : subst b D = ∑ s, c s • subst b (Ψ (hh s)) - b m := by
    have := e (substAlgHom hb)
    simpa only [coe_substAlgHom, subst_X hb] using this
  have key : subst a D - subst b D = b m - a m := by
    rw [ea, eb]
    simp only [h]
    abel
  have := hA.sub hB
  rwa [key] at this
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end CoeffVanishInBox

section RadicialSubstitutionInverse

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.RestrictTaylor

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_coeff_subst_lt {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ Q} {r : ℝ} (hr : 0 < r)
    (hf : ∀ I, ‖coeff I f‖ < r) (J : τ →₀ ℕ) : ‖coeff J (subst a f)‖ < r := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  rcases (coeff_subst_finite hs f J).toFinset.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, norm_zero]; exact hr
  · obtain ⟨d, _, hd⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
      (fun d => coeff d f • coeff J (d.prod fun s e => a s ^ e))
    refine lt_of_le_of_lt hd ?_
    rw [smul_eq_mul, norm_mul]
    have h1 : ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ 1 :=
      coeffNormLeOne_prod _ _ (fun s _ => coeffNormLeOne_pow (ha s) _) J
    calc _ ≤ ‖coeff d f‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < r := by rw [mul_one]; exact hf d

lemma hasBoundedCoeffs_subst_and_supNorm_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hb : ∀ J, ‖coeff J (subst a f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
    norm_coeff_subst_le ha ha0 (fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)
  exact ⟨⟨_, hb⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) hb⟩

lemma norm_coeff_subst_le_one {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1) :
    ∀ J, ‖coeff J (subst a f)‖ ≤ 1 :=
  norm_coeff_subst_le ha ha0 hf

variable {n : ℕ} {p : ℕ}

theorem isRadicialSubst_subst_of_subst_inverse {c τ τ' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hc : ArtinSchreierFlows.IsRadicialSubst p c)
    (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) (hτ' : ∀ m, CoeffNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0)
    (hinv : ∀ m, subst τ (τ' m) = X m) (hinv' : ∀ m, subst τ' (τ m) = X m) :
    ArtinSchreierFlows.IsRadicialSubst p (fun m => subst τ (c m)) := by
  obtain ⟨⟨hc1, hc2⟩, ⟨e, he⟩, ⟨d, bas, hbi, hbs, hbo⟩⟩ := hc
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero (fun m => (hτ m).2)
  have hτ's : HasSubst τ' := hasSubst_of_constantCoeff_zero (fun m => (hτ' m).2)
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero (fun m => (hc1 m).2)
  have hτi : ∀ m, CoeffNormLeOne (τ m) := fun m => (hτ m).1
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hτ'i : ∀ m, CoeffNormLeOne (τ' m) := fun m => (hτ' m).1
  have hτ'0 : ∀ m, constantCoeff (τ' m) = 0 := fun m => (hτ' m).2
  have hid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst τ (subst τ' f) = f := by
    intro f
    rw [subst_comp_subst_apply hτ's hτs]
    simp only [hinv]
    show subst X f = f
    rw [subst_self]; rfl
  have hid' : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst τ' (subst τ f) = f := by
    intro f
    rw [subst_comp_subst_apply hτs hτ's]
    simp only [hinv']
    show subst X f = f
    rw [subst_self]; rfl
  have hcomp : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst (fun m => subst τ (c m)) g = subst τ (subst c g) :=
    fun g => (subst_comp_subst_apply hcs hτs g).symm
  have hmap : ∀ (b : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hb : HasSubst b) (a bs : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q),
      subst b (∑ i, a i * bs i) = ∑ i, subst b (a i) * subst b (bs i) := by
    intro b hb a bs
    rw [← coe_substAlgHom hb, map_sum]
    simp only [map_mul]
  refine ⟨⟨fun m => ⟨norm_coeff_subst_le_one hτi hτ0 (hc1 m).1, ?_⟩, fun g hg I => ?_⟩, ⟨e, fun f hf => ?_⟩,
    ⟨d, fun i => subst τ (bas i), fun i => norm_coeff_subst_le_one hτi hτ0 (hbi i), fun f hf => ?_, fun a ha i => ?_⟩⟩
  · rw [constantCoeff_subst_of_constantCoeff_eq_zero hτ0, (hc1 m).2]
  · obtain ⟨I1, hI1⟩ := hc2 g hg I
    by_cases hz : coeff I g = 0
    · exact ⟨I, by rw [hz, norm_zero]; exact norm_nonneg _⟩
    by_contra hcon
    push Not at hcon
    have hr : 0 < ‖coeff I g‖ := norm_pos_iff.2 hz
    have hlt := norm_coeff_subst_lt hτ'i hτ'0 hr (f := subst τ (subst c g))
      (fun I' => by rw [← hcomp]; exact hcon I') I1
    rw [hid'] at hlt
    exact absurd (lt_of_lt_of_le hlt hI1) (lt_irrefl _)
  · have hf' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst τ' f) := norm_coeff_subst_le_one hτ'i hτ'0 hf
    obtain ⟨g, hg, hfg⟩ := he _ hf'
    refine ⟨g, hg, ?_⟩
    rw [hcomp, ← hfg, subst_pow hτs, hid]
  · have hf' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ' f) := (hasBoundedCoeffs_subst_and_supNorm_le hτ'i hτ'0 hf).1
    obtain ⟨a, ha, hfa⟩ := hbs _ hf'
    refine ⟨a, ha, ?_⟩
    have := congrArg (subst τ) hfa
    rw [hid, hmap τ hτs] at this
    rw [this]
    simp only [hcomp]
  · have h1 := hbo a ha i
    have hF : (∑ i', subst c (a i') * bas i') =
        subst τ' (∑ i', subst (fun m => subst τ (c m)) (a i') * subst τ (bas i')) := by
      rw [hmap τ' hτ's]
      simp only [hcomp, hid']
    have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', subst (fun m => subst τ (c m)) (a i') * subst τ (bas i')) := by
      apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum
      intro i' _
      apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
      · rw [hcomp]
        exact (hasBoundedCoeffs_subst_and_supNorm_le hτi hτ0 (hasBoundedCoeffs_subst_and_supNorm_le (fun m => (hc1 m).1) (fun m => (hc1 m).2) (ha i')).1).1
      · exact ⟨1, norm_coeff_subst_le_one hτi hτ0 (hbi i')⟩
    rw [hF] at h1
    exact le_trans h1 (hasBoundedCoeffs_subst_and_supNorm_le hτ'i hτ'0 hFb).2
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end RadicialSubstitutionInverse
