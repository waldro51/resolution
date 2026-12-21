import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RescaleComp
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom

section TranslateVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def translate {τ : Type} (a : K) (b : Bool) (Y : MvPowerSeries τ K) : MvPowerSeries τ K :=
  if b then C a * (1 + Y) else C a + Y

theorem rename_translate {τ τ' : Type} (f : τ → τ') [Filter.TendstoCofinite f] (a : K) (b : Bool) (Y : MvPowerSeries τ K) :
    rename f (translate a b Y) = translate a b (rename f Y) := by
  cases b <;> simp [translate, map_mul, map_add]

theorem killCompl_translate {τ τ' : Type} (e : τ ↪ τ') (a : K) (b : Bool) (Y : MvPowerSeries τ' K) :
    killCompl e (translate a b Y) = translate a b (killCompl e Y) := by
  cases b <;> simp [translate, map_mul, map_add, killCompl_C]

theorem translate_zero {τ : Type} (a : K) (b : Bool) : translate a b (0 : MvPowerSeries τ K) = C a := by
  cases b <;> simp [translate]

theorem hasCoeffsIn_C {τ : Type} (S : Subalgebra k K) {a : K} (ha : a ∈ S) : HasCoeffsIn (S : Set K) (C a : MvPowerSeries τ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem hasCoeffsIn_X {τ : Type} (S : Subalgebra k K) (j : τ) : HasCoeffsIn (S : Set K) (X j : MvPowerSeries τ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_add {τ : Type} {S : Subalgebra k K} {F G : MvPowerSeries τ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F + G) := by
  intro d; rw [map_add]; exact S.add_mem (hF d) (hG d)

theorem hasCoeffsIn_translate_X {τ : Type} (S : Subalgebra k K) {a : K} (ha : a ∈ S) (b : Bool) (j : τ) :
    HasCoeffsIn (S : Set K) (translate a b (X j : MvPowerSeries τ K)) := by
  cases b
  · exact hasCoeffsIn_add (hasCoeffsIn_C S ha) (hasCoeffsIn_X S j)
  · exact hasCoeffsIn_mul (hasCoeffsIn_C S ha) (hasCoeffsIn_add (hasCoeffsIn_one S) (hasCoeffsIn_X S j))

noncomputable def constantAlgHom (k : Type u) [Field k] [Algebra k K] (τ : Type) : PowerSeriesHom k K τ :=
  algHomBotOfRingHom (k := k) (algebraMap K (MvPowerSeries τ K))

theorem constantAlgHom_apply {τ : Type} (f : K) : constantAlgHom k τ f = C f := rfl

theorem rescale_C {τ : Type} (v a : K) : rescale (fun _ => v) (C a : MvPowerSeries τ K) = C a := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem constantCoeff_rescale {τ : Type} (v : K) (F : MvPowerSeries τ K) :
    constantCoeff (rescale (fun _ => v) F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, map_zero Finsupp.degree, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => Fin.last n) Fin.castSucc
  invFun j := if h : (j : ℕ) < n then Sum.inr ⟨j, h⟩ else Sum.inl ()
  left_inv := by
    rintro (⟨⟩ | j)
    · simp
    · simp
  right_inv := by
    intro j
    by_cases h : (j : ℕ) < n
    · simp [h]
    · simp only [h, dif_neg, not_false_eq_true, Sum.elim_inl]
      ext; simp; omega

theorem unitSumFinEquiv_inl (n : ℕ) : unitSumFinEquiv n (Sum.inl ()) = Fin.last n := rfl
theorem unitSumFinEquiv_inr (n : ℕ) (j : Fin n) : unitSumFinEquiv n (Sum.inr j) = Fin.castSucc j := rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord

end TranslateVariables

section MoveOnInitialCoords

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] [DecidableEq σ]

def ExistsMoveOnInitialCoords (k : Type u) [Field k] [Algebra k K] (x : σ → K) (ε : σ → Bool) (α : σ → PowerSeriesHom k K Unit) (n : ℕ)
    (hn : n ≤ Fintype.card σ) : Prop :=
  ∃ τ : PowerSeriesHom k K (Fin n), IsConstantCoeffSection τ ∧
    (∀ i, τ (x i) = if h : ((Fintype.equivFin σ i : Fin _) : ℕ) < n then translate (x i) (ε i) (X ⟨_, h⟩) else C (x i)) ∧
    (∀ (w : SeminormPoint k K) (ρ : σ → ℝ), (∀ l, 0 ≤ ρ l) → (∀ l, IsInvariantUnderPolydisc w (fun _ => ρ l) (α l)) →
      IsInvariantUnderPolydisc w (fun j : Fin n => ρ ((Fintype.equivFin σ).symm (Fin.castLE hn j))) τ) ∧
    (∀ (y : Subalgebra k K) (M : Set K) (v : K), v ∈ M → v ≠ 0 →
      (∀ l, Preserves (rescaleFamily (fun _ => v) (α l)) (y : Set K) ∧ ∀ m ∈ M, IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) (α l)) m) →
      Preserves (rescaleFamily (fun _ => v) τ) (y : Set K) ∧ ∀ m ∈ M, IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) τ) m)

theorem existsMoveOnInitialCoords_zero (hG : GaussBoundRules k) (x : σ → K) (ε : σ → Bool) (α : σ → PowerSeriesHom k K Unit) : ExistsMoveOnInitialCoords k x ε α 0 (Nat.zero_le _) := by
  refine ⟨constantAlgHom k (Fin 0), fun f => by rw [constantAlgHom_apply, constantCoeff_C], fun i => ?_, ?_, ?_⟩
  · rw [constantAlgHom_apply, dif_neg (Nat.not_lt_zero _)]
  · intro w ρ hρ _ f hf
    rw [constantAlgHom_apply]
    exact (hG.const (ρ := fun j : Fin 0 => ρ ((Fintype.equivFin σ).symm (Fin.castLE (Nat.zero_le _) j)))
      (fun j => hρ _)).1 f hf
  · intro y M v _ _ _
    refine ⟨fun f hf => ?_, fun m _ => ⟨1, hasCoeffsIn_one y, by simp, ?_⟩⟩
    · show HasCoeffsIn (y : Set K) (rescale (fun _ => v) (constantAlgHom k (Fin 0) f))
      rw [constantAlgHom_apply, rescale_C]; exact hasCoeffsIn_C y hf
    · show rescale (fun _ => v) (constantAlgHom k (Fin 0) m) = C m * 1
      rw [constantAlgHom_apply, rescale_C, mul_one]

theorem existsMoveOnInitialCoords_succ (hA : PowerSeriesMapProperties k) (hG : GaussBoundRules k) (x : σ → K) (ε : σ → Bool) (α : σ → PowerSeriesHom k K Unit)
    (hα : ∀ l, IsConstantCoeffSection (α l) ∧ ∀ i, α l (x i) = if i = l then translate (x i) (ε i) (X ()) else C (x i))
    (n : ℕ) (hn : n + 1 ≤ Fintype.card σ) (ih : ExistsMoveOnInitialCoords k x ε α n (Nat.le_of_succ_le hn)) : ExistsMoveOnInitialCoords k x ε α (n + 1) hn := by
  obtain ⟨τ, hτm, hτx, hτF, hτS⟩ := ih
  have hnN : n < Fintype.card σ := hn
  set l := (Fintype.equivFin σ).symm ⟨n, hnN⟩ with hl
  have hel : Fintype.equivFin σ l = ⟨n, hnN⟩ := by simp [hl]
  obtain ⟨D, hD⟩ := hA.exists_powerSeriesHom_compose (α l) τ
  let τ' : PowerSeriesHom k K (Fin (n + 1)) := ((rename (unitSumFinEquiv n)).restrictScalars (⊥ : Subfield k)).comp D
  have hτ' : ∀ f, τ' f = rename (unitSumFinEquiv n) (compExpansion (α l) τ f) := fun f => by
    rw [← hD f]; rfl
  refine ⟨τ', fun f => ?_, fun i => ?_, ?_, ?_⟩
  · rw [hτ', constantCoeff_rename]; exact hA.dbl_move (hα l).1 hτm f
  · by_cases hil : i = l
    · subst hil
      have hτl : τ (x l) = C (x l) := by
        rw [hτx, dif_neg]; rw [hel]; exact lt_irrefl n
      rw [hτ', compExpansion_eq_rename_inl_of_eq_C (α l) τ (x l) (x l) hτl, (hα l).2 l, if_pos rfl, rename_rename, rename_translate,
        rename_X, dif_pos (by rw [hel]; exact Nat.lt_succ_self n)]
      congr 2
      apply Fin.ext
      simp [unitSumFinEquiv, hel]
    · have hE : ∀ e, α l (coeff e (τ (x i))) = C (coeff e (τ (x i))) := by
        let E := AlgHom.equalizer (α l) (constantAlgHom k Unit)
        have hxE : x i ∈ E := by
          rw [AlgHom.mem_equalizer, (hα l).2 i, if_neg hil, constantAlgHom_apply]
        have hcoef : HasCoeffsIn (E : Set K) (τ (x i)) := by
          rw [hτx]; split_ifs
          · exact hasCoeffsIn_translate_X E hxE _ _
          · exact hasCoeffsIn_C E hxE
        intro e
        have := hcoef e
        rw [SetLike.mem_coe, AlgHom.mem_equalizer, constantAlgHom_apply] at this
        exact this
      have hne : ((Fintype.equivFin σ i : Fin _) : ℕ) ≠ n := fun h => hil ((Equiv.eq_symm_apply _).2 (Fin.ext h))
      rw [hτ', compExpansion_eq_rename_inr (α l) τ (x i) hE, rename_rename, hτx]
      by_cases h : ((Fintype.equivFin σ i : Fin _) : ℕ) < n
      · rw [dif_pos h, dif_pos (by omega), rename_translate, rename_X]
        congr 2
      · rw [dif_neg h, dif_neg (by omega), rename_C]
  · intro w ρ hρ hfix f hf
    show IsBoundedOnPolydisc w _ (τ' f) (w.v f)
    rw [hτ']
    apply isBoundedOnPolydisc_rename_equiv (unitSumFinEquiv n)
    have hρ' : (fun j : Fin (n + 1) => ρ ((Fintype.equivFin σ).symm (Fin.castLE hn j))) ∘ unitSumFinEquiv n =
        Sum.elim (fun _ : Unit => ρ l) (fun j : Fin n => ρ ((Fintype.equivFin σ).symm (Fin.castLE (Nat.le_of_succ_le hn) j))) := by
      funext s
      rcases s with ⟨⟩ | j
      · simp only [Function.comp_apply, Sum.elim_inl, hl]
        congr 2
      · simp only [Function.comp_apply, Sum.elim_inr]
        congr 2
    rw [hρ']
    exact hG.double_of_fixes (fun j => hρ _) (hfix l) (hτF w ρ hρ hfix f hf)
  · intro y M v hvM hv0 hαs
    have hK1 := (hαs l).1
    have hSv := (hαs l).2 v hvM
    obtain ⟨hK, hS⟩ := hτS y M v hvM hv0 hαs
    refine ⟨fun f hf => ?_, fun m hm => ?_⟩
    · show HasCoeffsIn (y : Set K) (rescale (fun _ => v) (τ' f))
      rw [hτ', rescale_const_rename_equiv, hasCoeffsIn_rename_equiv_iff]
      exact hasCoeffsIn_rescale_compExpansion (α l) τ y hv0 hK1 hSv f (hK f hf)
    · obtain ⟨u, hu, hu1, huv⟩ := isUnitMultiple_rescaleFamily_compExpansion (α l) τ y hv0 hK1 hSv ((hαs l).2 m hm) (hS m hm)
      refine ⟨rename (unitSumFinEquiv n) u, (hasCoeffsIn_rename_equiv_iff _ _ _).2 hu, by rw [constantCoeff_rename, hu1], ?_⟩
      show rescale (fun _ => v) (τ' m) = C m * rename (unitSumFinEquiv n) u
      have huv' : rescale (fun _ => v) (compExpansion (α l) τ m) = C m * u := huv
      rw [hτ', rescale_const_rename_equiv, huv', map_mul, rename_C]

theorem existsMoveOnInitialCoords_of_le_card (hA : PowerSeriesMapProperties k) (hG : GaussBoundRules k) (x : σ → K) (ε : σ → Bool) (α : σ → PowerSeriesHom k K Unit)
    (hα : ∀ l, IsConstantCoeffSection (α l) ∧ ∀ i, α l (x i) = if i = l then translate (x i) (ε i) (X ()) else C (x i)) :
    ∀ n (hn : n ≤ Fintype.card σ), ExistsMoveOnInitialCoords k x ε α n hn := by
  intro n
  induction n with
  | zero => intro _; exact existsMoveOnInitialCoords_zero hG x ε α
  | succ n ih => intro hn; exact existsMoveOnInitialCoords_succ hA hG x ε α hα n hn (ih _)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord

end MoveOnInitialCoords

section BallProductOfAxes

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
universe u

theorem ballIsProductOfAxes_of_gaussBoundRules (k : Type u) [Field k] (hG : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : BallIsProductOfAxes k := by
  intro K _ _ σ _ _ q x ε α hball hα
  obtain ⟨hq, hsep, -, htr, -⟩ := hball
  have htr' : ∀ i, q (x i) = Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.translate (x i) (ε i) (X i) := fun i => by
    rw [htr i]; unfold Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.translate; simp only [map_one, one_mul]
  have hα' : ∀ l, IsConstantCoeffSection (α l) ∧ ∀ i, α l (x i) = if i = l then Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.translate (x i) (ε i) (X ()) else C (x i) :=
    fun l => ⟨(hα l).1, fun i => (hα l).2 i⟩
  refine ⟨fun l f a => ?_, ?_⟩
  · let eL : Unit ↪ σ := ⟨fun _ => l, fun a b _ => Subsingleton.elim a b⟩
    let φ : PowerSeriesHom k K Unit := ((killCompl eL).restrictScalars (⊥ : Subfield k)).comp q
    have hφa : ∀ f, φ f = killCompl eL (q f) := fun f => rfl
    have hφ : φ = α l := by
      refine hB.uniq x φ (α l) hsep (fun f => ?_) (fun i => ?_)
      · rw [hφa, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
          coeff_zero_eq_constantCoeff_apply, hq f, (hα l).1 f]
      · rw [hφa, htr', killCompl_translate, (hα' l).2 i]
        by_cases hil : i = l
        · subst hil
          rw [if_pos rfl]
          congr 1
          exact killCompl_X (e := eL) ()
        · rw [if_neg hil, killCompl_X_eq_zero, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.translate_zero]
          rintro ⟨_, h⟩; exact hil h.symm
    rw [← hφ, hφa, coeff_killCompl, Finsupp.embDomain_single]
    rfl
  obtain ⟨τN, hτm, hτx, hτF, hτS⟩ := existsMoveOnInitialCoords_of_le_card hA hG x ε α hα' (Fintype.card σ) le_rfl
  let ψ : PowerSeriesHom k K (Fin (Fintype.card σ)) := ((rename (Fintype.equivFin σ)).restrictScalars (⊥ : Subfield k)).comp q
  have hψa : ∀ f, ψ f = rename (Fintype.equivFin σ) (q f) := fun f => rfl
  have hψ : τN = ψ := by
    refine hB.uniq x τN ψ hsep (fun f => ?_) (fun i => ?_)
    · rw [hτm f, hψa, constantCoeff_rename, hq f]
    · rw [hτx, dif_pos (Fin.is_lt _), hψa, htr', rename_translate, rename_X]
  refine ⟨fun w ρ hρ hfix f hf => ?_, fun y M v vl hvM hv0 hvl hαs => ?_⟩
  · have h1 := hτF w ρ hρ hfix f hf
    rw [hψ] at h1
    change IsBoundedOnPolydisc w _ (rename (Fintype.equivFin σ) (q f)) _ at h1
    have h2 := isBoundedOnPolydisc_of_rename_equiv (Fintype.equivFin σ) h1
    have h3 : (fun j : Fin (Fintype.card σ) => ρ ((Fintype.equivFin σ).symm (Fin.castLE le_rfl j))) ∘
        (Fintype.equivFin σ) = ρ := by
      funext i; simp
    rwa [h3] at h2
  · have hαs' : ∀ l, Preserves (rescaleFamily (fun _ => v) (α l)) (y : Set K) ∧
        ∀ m ∈ M, IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) (α l)) m := by
      intro l
      have hres : ∀ f, rescaleFamily (fun _ => v) (α l) f =
          rescale (fun _ => v / vl l) (rescaleFamily (fun _ => vl l) (α l) f) := by
        intro f
        simp only [rescaleFamily]
        rw [rescale_rescale]
        congr 2
        funext _
        simp only [Pi.mul_apply]
        rw [mul_div_cancel₀ _ (hvl l).1]
      refine ⟨fun f hf => ?_, fun m hm => ?_⟩
      · rw [hres]; exact hasCoeffsIn_rescale ((hαs l).1 f hf) (hvl l).2
      · obtain ⟨u, hu, hu1, huv⟩ := (hαs l).2 m hm
        refine ⟨rescale (fun _ => v / vl l) u, hasCoeffsIn_rescale hu (hvl l).2, by rw [constantCoeff_rescale, hu1], ?_⟩
        rw [hres, huv, map_mul, rescale_C]
    obtain ⟨hK, hS⟩ := hτS y M v hvM hv0 hαs'
    refine ⟨fun f hf => ?_, fun m hm => ?_⟩
    · have h1 := hK f hf
      rw [hψ] at h1
      change HasCoeffsIn _ (rescale (fun _ => v) (rename (Fintype.equivFin σ) (q f))) at h1
      rw [rescale_const_rename_equiv, hasCoeffsIn_rename_equiv_iff] at h1
      exact h1
    · obtain ⟨u, hu, hu1, huv⟩ := hS m hm
      rw [hψ] at huv
      change rescale (fun _ => v) (rename (Fintype.equivFin σ) (q m)) = C m * u at huv
      rw [rescale_const_rename_equiv] at huv
      refine ⟨rename (Fintype.equivFin σ).symm u, (hasCoeffsIn_rename_equiv_iff _ _ _).2 hu,
        by rw [constantCoeff_rename, hu1], ?_⟩
      show rescale (fun _ => v) (q m) = C m * rename (Fintype.equivFin σ).symm u
      have h2 := congrArg (rename (Fintype.equivFin σ).symm) huv
      rw [rename_symm_rename, map_mul, rename_C] at h2
      exact h2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end BallProductOfAxes
