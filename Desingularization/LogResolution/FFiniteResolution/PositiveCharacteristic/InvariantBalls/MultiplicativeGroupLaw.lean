module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBall
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

section BasisTorus

section TorusTranslations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def constantAlgHom (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Type) : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K :=
  ((Algebra.ofId K (MvPowerSeries σ K)).restrictScalars k).restrictScalars (⊥ : Subfield k)

lemma constantAlgHom_apply (σ : Type) (f : K) : constantAlgHom k K σ f = C f := rfl

noncomputable def compTranslations (θ : Fin r → (MvPowerSeries (Fin r) K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r) K)) :
    ℕ → (K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r) K)
  | 0 => constantAlgHom k K (Fin r)
  | m + 1 => if h : m < r then (θ ⟨m, h⟩).toAlgHom.comp (compTranslations θ m) else compTranslations θ m

variable (θ : Fin r → (MvPowerSeries (Fin r) K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r) K))

lemma compTranslations_succ (m : ℕ) (h : m < r) (f : K) : compTranslations θ (m + 1) f = θ ⟨m, h⟩ (compTranslations θ m f) := by
  rw [compTranslations, dif_pos h]
  rfl

lemma hasCoeffsIn_compTranslations (S : AddSubgroup K) (hθ : ∀ a F, HasCoeffsIn (S : Set K) (θ a F) ↔ HasCoeffsIn (S : Set K) F) :
    ∀ m, ∀ f ∈ S, HasCoeffsIn (S : Set K) (compTranslations θ m f) := by
  intro m
  induction m with
  | zero =>
    intro f hf d
    simp only [compTranslations, constantAlgHom_apply, coeff_C]
    split_ifs
    · exact hf
    · exact S.zero_mem
  | succ m ih =>
    intro f hf
    by_cases h : m < r
    · rw [compTranslations_succ θ m h]; exact (hθ _ _).2 (ih f hf)
    · simp only [compTranslations, h, dite_false]; exact ih f hf
end

section
variable {K : Type u} [Field K] [Algebra k K] {r : ℕ}
  (θ : Fin r → (MvPowerSeries (Fin r) K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r) K))

lemma hasCoeffsIn_mul {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => R.mul_mem (hF _) (hG _)

lemma compTranslations_eq_C_of_forall_apply_C_eq (g : K) (hg : ∀ a, θ a (C g) = C g) : ∀ m, compTranslations θ m g = C g := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < r
    · rw [compTranslations_succ θ m h, ih, hg]
    · simp only [compTranslations, h, dite_false]; exact ih

lemma compTranslations_eq_ite_of_translate_single (y : K) (b : Fin r) (hy : ∀ a, θ a (C y) = if a = b then C y * (1 + X b) else C y)
    (hX : ∀ a i, θ a (X i) = X i) : ∀ m, m ≤ r → compTranslations θ m y = if b.val < m then C y * (1 + X b) else C y := by
  intro m
  induction m with
  | zero => intro _; simp [compTranslations, constantAlgHom_apply]
  | succ m ih =>
    intro hm
    have h : m < r := by omega
    rw [compTranslations_succ θ m h, ih (by omega)]
    by_cases hb : b.val < m
    · have hne : (⟨m, h⟩ : Fin r) ≠ b := by intro e; rw [← e] at hb; simp at hb
      rw [if_pos hb, if_pos (by omega), map_mul, map_add, map_one, hX, hy, if_neg hne]
    · rw [if_neg hb]
      by_cases hb' : b.val = m
      · have he : (⟨m, h⟩ : Fin r) = b := Fin.ext hb'.symm
        rw [hy, if_pos he, if_pos (by omega)]
      · have hne : (⟨m, h⟩ : Fin r) ≠ b := by intro e; rw [← e] at hb'; simp at hb'
        rw [hy, if_neg hne, if_neg (by omega)]

lemma isUnitMultiple_compTranslations (R : Subalgebra k K) (t' : Fin r → PowerSeriesHom k K (Fin r))
    (hC : ∀ a f, θ a (C f) = t' a f) (hθ : ∀ a F, HasCoeffsIn (R : Set K) F → HasCoeffsIn (R : Set K) (θ a F))
    (hcc : ∀ a F, constantCoeff (θ a F) = constantCoeff F) (x : K)
    (hs : ∀ a, IsUnitMultiple (R : Set K) (t' a) x) : ∀ m, IsUnitMultiple (R : Set K) (compTranslations θ m) x := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, fun d => ?_, by simp, by simp [compTranslations, constantAlgHom_apply]⟩
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | succ m ih =>
    by_cases h : m < r
    · obtain ⟨U, hU, hU1, hE⟩ := ih
      obtain ⟨u, hu, hu1, ht⟩ := hs ⟨m, h⟩
      refine ⟨u * θ ⟨m, h⟩ U, hasCoeffsIn_mul R hu (hθ _ _ hU), ?_, ?_⟩
      · rw [map_mul, hcc, hu1, hU1, one_mul]
      · rw [compTranslations_succ θ m h, hE, map_mul, hC, ht, mul_assoc]
    · simp only [compTranslations, h, dite_false]; exact ih
end

section
variable {K : Type u} [Field K] [Algebra k K]

lemma constantCoeff_one_add_X {σ : Type} (i : σ) : constantCoeff (1 + X i : MvPowerSeries σ K) = 1 := by simp

noncomputable def oneAddX {σ : Type} (i : σ) : (MvPowerSeries σ K)ˣ where
  val := 1 + X i
  inv := (1 + X i)⁻¹
  val_inv := MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeff_one_add_X]; exact one_ne_zero)
  inv_val := MvPowerSeries.inv_mul_cancel _ (by rw [constantCoeff_one_add_X]; exact one_ne_zero)

lemma units_zpow_induction {σ : Type} (P : MvPowerSeries σ K → Prop) (h1 : P 1)
    (hmul : ∀ F G, P F → P G → P (F * G)) (w : (MvPowerSeries σ K)ˣ) (hw : P w.val) (hw' : P w⁻¹.val) :
    ∀ n : ℤ, P (w ^ n).val := by
  have hpow : ∀ (v : (MvPowerSeries σ K)ˣ), P v.val → ∀ m : ℕ, P (v ^ m).val := by
    intro v hv m
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [pow_succ, Units.val_mul]; exact hmul _ _ ih hv
  intro n
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow w hw m
  | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact hpow w⁻¹ hw' (m + 1)

lemma hasCoeffsIn_oneAddX_zpow (hA : PowerSeriesMapProperties k) {σ : Type} [DecidableEq σ] (R : Subalgebra k K) (i : σ) (n : ℤ) :
    HasCoeffsIn (R : Set K) ((oneAddX i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) := by
  refine units_zpow_induction _ ?_ (fun F G hF hG => TorusCharacters.hasCoeffsIn_mul R hF hG) _ (LocalRingAtCenter.hasCoeffsIn_one_add_X R i) ?_ n
  · intro d; rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · have h := hA.coefIn_inv (R := R) (LocalRingAtCenter.hasCoeffsIn_one_add_X R i)
      (by rw [constantCoeff_one_add_X]; exact ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩)
    exact h.1

lemma constantCoeff_oneAddX_zpow {σ : Type} (i : σ) (n : ℤ) :
    constantCoeff ((oneAddX i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := by
  refine units_zpow_induction (fun F => constantCoeff F = 1) (by simp)
    (fun F G hF hG => by simp only [map_mul, hF, hG, mul_one]) _ (constantCoeff_one_add_X i) ?_ n
  have h := (oneAddX (K := K) i).inv_val
  have := congrArg constantCoeff h
  rw [map_mul, map_one] at this
  show constantCoeff (oneAddX (K := K) i)⁻¹.val = 1
  have h2 : constantCoeff (oneAddX (K := K) i).val = 1 := constantCoeff_one_add_X i
  rw [h2, mul_one] at this
  exact this

lemma expansion_eq_C_mul_prod_oneAddX_zpow {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) :
    ∃ h : tor.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
      tor.τ f = C f * ∏ i : Fin tor.N, ((oneAddX i ^ l (Fin.cast h i) : (MvPowerSeries (Fin tor.N) K)ˣ) : MvPowerSeries (Fin tor.N) K) := by
  obtain ⟨_, _, h, hT⟩ := hT
  refine ⟨h, fun l f hf => ?_⟩
  have e := hT l f hf
  set Pn : MvPowerSeries (Fin tor.N) K := ∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat
  have hPn : Pn = ((∏ i : Fin tor.N, oneAddX i ^ (-l (Fin.cast h i)).toNat : (MvPowerSeries (Fin tor.N) K)ˣ) :
      MvPowerSeries (Fin tor.N) K) := by
    simp [Pn, Units.coe_prod, oneAddX]
  have hPn0 : Pn ≠ 0 := by rw [hPn]; exact Units.ne_zero _
  apply mul_right_cancel₀ hPn0
  rw [e, mul_assoc]
  congr 1
  rw [hPn, ← Units.coe_prod, ← Units.val_mul, ← Finset.prod_mul_distrib]
  simp only [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_add]
  have : l (Fin.cast h i) + ((-l (Fin.cast h i)).toNat : ℤ) = ((l (Fin.cast h i)).toNat : ℤ) := by omega
  rw [this, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl
end

section
variable {K : Type u} [Field K] [Algebra k K]

lemma spanIn_singleton_one (R : Subalgebra k K) : spanIn R ({1} : Set K) = (R : Set K) := by
  ext f; exact LocalRingAtCenter.mem_spanIn_singleton_one_iff R f

theorem exists_expansion_eq_compSubst_of_isTorusPresentation (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {j r : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K)
    (K₀ : IntermediateField k K) (χ : Fin r → K) {σ : Fin r → Type} [∀ a, Finite (σ a)] (t : ∀ a, PowerSeriesHom k K (σ a))
    (x : ∀ a, σ a) (hT : IsTorusPresentation G tor) (hV : IsPureTranscendentalBy K₀.val χ) (hK₀ : ∀ f ∈ K₀, f ∈ G.pc 0)
    (hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a))
    (ht : ∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) :
    ∃ (E : PowerSeriesHom k K (Fin r)) (c : Fin r → MvPowerSeries (Fin tor.N) K) (hc : ∀ b, constantCoeff (c b) = 0),
      (∀ R : Subalgebra k K, ∀ b, HasCoeffsIn (R : Set K) (c b)) ∧ (∀ f, tor.τ f = LocalRingAtCenter.compSubst c hc E f) ∧
      (∀ (R : Subalgebra k K) (I : Set K), (∀ a, Preserves (t a) (spanIn R I)) →
        ∀ f ∈ spanIn R I, HasCoeffsIn (spanIn R I) (E f)) ∧
      (∀ (R : Subalgebra k K) (m : K), (∀ a, Preserves (t a) (R : Set K)) → (∀ a, IsUnitMultiple (R : Set K) (t a) m) →
        IsUnitMultiple (R : Set K) E m) := by
  classical
  have hgen : IntermediateField.adjoin k ((K₀ : Set K) ∪ Set.range χ) = ⊤ := by
    have := hV.2
    have e : Set.range K₀.val = (K₀ : Set K) := by ext z; simp
    rwa [e] at this
  have hmove : ∀ a, IsConstantCoeffSection (t a) := by
    intro a
    let φ : K →ₐ[k] K :=
      { toRingHom := constantCoeff.comp (t a).toRingHom
        commutes' := fun c => by simp [(ht a).1 _ (K₀.algebraMap_mem c)] }
    have := hB.hom_ext _ φ (AlgHom.id k K) hgen (by
      rintro f (hf | ⟨b, rfl⟩)
      · simp [φ, (ht a).1 f hf]
      · simp only [φ, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, (ht a).2 b, AlgHom.coe_id, id_eq]
        split_ifs <;> simp)
    intro f
    exact DFunLike.congr_fun this f
  let ca : ∀ a, σ a → MvPowerSeries (Fin r) K := fun a s => if s = x a then X a else 0
  have hca : ∀ a s, constantCoeff (ca a s) = 0 := by
    intro a s; simp only [ca]; split_ifs <;> simp
  have hcaR : ∀ (R : Subalgebra k K) a s, HasCoeffsIn (R : Set K) (ca a s) := by
    intro R a s; simp only [ca]; split_ifs
    · exact LocalRingAtCenter.hasCoeffsIn_X R a
    · intro d; simp [R.zero_mem]
  let t' : Fin r → PowerSeriesHom k K (Fin r) := fun a => LocalRingAtCenter.compSubst (ca a) (hca a) (t a)
  have ht'0 : ∀ a, ∀ f ∈ K₀, t' a f = C f := by
    intro a f hf; simp only [t']; rw [LocalRingAtCenter.compSubst_apply, (ht a).1 f hf, subst_C]
  have ht'χ : ∀ a b, t' a (χ b) = if a = b then C (χ b) * (1 + X b) else C (χ b) := by
    intro a b
    have ha := hasSubst_of_constantCoeff_zero (hca a)
    simp only [t']; rw [LocalRingAtCenter.compSubst_apply, (ht a).2 b]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, subst_mul ha, subst_C, subst_add ha, subst_X ha, LocalRingAtCenter.subst_one _ (hca a)]
      simp [ca]
    · rw [if_neg (Ne.symm hab), if_neg hab, subst_C]
  have ht'move : ∀ a, IsConstantCoeffSection (t' a) := fun a => LocalRingAtCenter.isConstantCoeffSection_compSubst _ _ _ (hmove a)
  have ht'keep : ∀ (R : Subalgebra k K) (I : Set K) a, Preserves (t a) (spanIn R I) → Preserves (t' a) (spanIn R I) := by
    intro R I a hk f hf
    simp only [t']; rw [LocalRingAtCenter.compSubst_apply]
    exact hA.coefIn_subst (R := R) (fun s => ⟨hcaR R a s, hca a s⟩) (hk f hf)
  choose θ hθ using fun a => hB.til (t' a) (ht'move a)
  let E := compTranslations θ r
  have hEfix : ∀ g ∈ K₀, E g = C g := fun g hg =>
    compTranslations_eq_C_of_forall_apply_C_eq θ g (fun a => by rw [(hθ a).2.2.1, ht'0 a g hg]) r
  have hEχ : ∀ b, E (χ b) = C (χ b) * (1 + X b) := by
    intro b
    have := compTranslations_eq_ite_of_translate_single θ (χ b) b (fun a => by rw [(hθ a).2.2.1, ht'χ]) (fun a i => (hθ a).2.1 i) r le_rfl
    rw [if_pos b.2] at this; exact this
  choose wt hwt using hχ
  obtain ⟨hN, htor⟩ := expansion_eq_C_mul_prod_oneAddX_zpow G tor hT
  let c : Fin r → MvPowerSeries (Fin tor.N) K := fun b =>
    ∏ i : Fin tor.N, ((oneAddX i ^ wt b (Fin.cast hN i) : (MvPowerSeries (Fin tor.N) K)ˣ) : MvPowerSeries (Fin tor.N) K) - 1
  have hc : ∀ b, constantCoeff (c b) = 0 := by
    intro b; simp only [c, map_sub, map_prod, constantCoeff_oneAddX_zpow, Finset.prod_const_one, map_one, sub_self]
  have hcR : ∀ R : Subalgebra k K, ∀ b, HasCoeffsIn (R : Set K) (c b) := by
    intro R b
    have hp : ∀ s : Finset (Fin tor.N), HasCoeffsIn (R : Set K) (∏ i ∈ s,
        ((oneAddX i ^ wt b (Fin.cast hN i) : (MvPowerSeries (Fin tor.N) K)ˣ) : MvPowerSeries (Fin tor.N) K)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro d; rw [Finset.prod_empty, coeff_one]; split_ifs
        · exact R.one_mem
        · exact R.zero_mem
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]; exact hasCoeffsIn_mul R (hasCoeffsIn_oneAddX_zpow hA R i _) ih
    intro d
    simp only [c, map_sub, coeff_one]
    refine R.sub_mem (hp Finset.univ d) ?_
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  haveI : IsDomain (MvPowerSeries (Fin tor.N) K) := NoZeroDivisors.to_isDomain _
  have hsub : ∀ f, tor.τ f = LocalRingAtCenter.compSubst c hc E f := by
    have hsa := hasSubst_of_constantCoeff_zero hc
    have hK0c : ∀ f ∈ K₀, tor.τ f = LocalRingAtCenter.compSubst c hc E f := fun f hf => by
      rw [LocalRingAtCenter.compSubst_apply, hEfix f hf, subst_C, htor 0 f (hK₀ f hf)]
      simp
    have := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension.ringHom_eqOn_adjoin ((K₀ : Set K) ∪ Set.range χ) tor.τ.toRingHom (LocalRingAtCenter.compSubst c hc E).toRingHom
      (fun c' => hK0c _ (K₀.algebraMap_mem c')) (by
      rintro f (hf | ⟨b, rfl⟩)
      · exact hK0c f hf
      · show tor.τ (χ b) = LocalRingAtCenter.compSubst c hc E (χ b)
        rw [LocalRingAtCenter.compSubst_apply, hEχ b, subst_mul hsa, subst_C, subst_add hsa, subst_X hsa,
            LocalRingAtCenter.subst_one c hc, htor (wt b) (χ b) (hwt b)]
        simp [c])
    intro f; exact this f (by rw [hgen]; trivial)
  refine ⟨E, c, hc, hcR, hsub, ?_, ?_⟩
  · intro R I hk f hf
    have hS : ∀ a F, HasCoeffsIn ((Submodule.span R I).toAddSubgroup : Set K) (θ a F) ↔
        HasCoeffsIn ((Submodule.span R I).toAddSubgroup : Set K) F :=
      fun a F => (hθ a).2.2.2.2 _ (ht'keep R I a (hk a)) F
    exact hasCoeffsIn_compTranslations θ (Submodule.span R I).toAddSubgroup hS r f hf
  · intro R m hk hs
    have hk' : ∀ a, Preserves (t' a) (R : Set K) := by
      intro a
      have := ht'keep R {1} a (by rw [spanIn_singleton_one]; exact hk a)
      rwa [spanIn_singleton_one] at this
    refine isUnitMultiple_compTranslations θ R t' (fun a f => (hθ a).2.2.1 f)
      (fun a F hF => ((hθ a).2.2.2.2 R.toSubring.toAddSubgroup (hk' a) F).2 hF)
      (fun a F => (hθ a).2.2.2.1 F) m (fun a => LocalRingAtCenter.isUnitMultiple_compSubst hA _ _ (hcaR R a) _ (hs a)) r
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters

end TorusTranslations

section WeightLattice

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

def weightLattice : Submodule ℤ (Fin j → ℤ) := Submodule.span ℤ {l | G.pc l ≠ ⊥}

lemma zpow_mem_component {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) : ∀ n : ℤ, x ^ n ∈ G.pc (n • l) := by
  have hnat : ∀ m : ℕ, x ^ m ∈ G.pc ((m : ℤ) • l) := by
    intro m
    induction m with
    | zero => simpa using G.one
    | succ m ih =>
      have := G.mul _ _ _ _ ih hx
      rw [pow_succ]; convert this using 2; push_cast; rw [add_smul, one_smul]
  intro n
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc]
    have := G.inv _ _ (hnat (m + 1))
    convert this using 2
    rw [Int.negSucc_eq, neg_smul]; push_cast; ring_nf

lemma exists_ne_zero_mem_component_of_mem_weightLattice {l : Fin j → ℤ} (hl : l ∈ weightLattice G) : ∃ x ∈ G.pc l, x ≠ 0 := by
  induction hl using Submodule.span_induction with
  | mem l hl => exact Submodule.exists_mem_ne_zero_of_ne_bot hl
  | zero => exact ⟨1, G.one, one_ne_zero⟩
  | add l l' _ _ h h' =>
    obtain ⟨x, hx, hx0⟩ := h; obtain ⟨y, hy, hy0⟩ := h'
    exact ⟨x * y, G.mul _ _ _ _ hx hy, mul_ne_zero hx0 hy0⟩
  | smul n l _ h =>
    obtain ⟨x, hx, hx0⟩ := h
    exact ⟨x ^ n, zpow_mem_component G hx n, zpow_ne_zero _ hx0⟩

lemma mem_weightLattice_of_mem_component {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) : l ∈ weightLattice G := by
  refine Submodule.subset_span ?_
  intro h; rw [h] at hf; exact hf0 ((Submodule.mem_bot k).1 hf)

def degreeZeroField : IntermediateField k K where
  carrier := G.pc 0
  mul_mem' := fun {a b} ha hb => by simpa using G.mul 0 0 a b ha hb
  one_mem' := G.one
  add_mem' := fun ha hb => (G.pc 0).add_mem ha hb
  zero_mem' := (G.pc 0).zero_mem
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
  inv_mem' := fun a ha => by simpa using G.inv 0 a ha

lemma mem_component_zero_of_mem_adjoin (f : K) (hf : f ∈ IntermediateField.adjoin k (G.pc 0 : Set K)) : f ∈ G.pc 0 := by
  have : IntermediateField.adjoin k (G.pc 0 : Set K) ≤ degreeZeroField G :=
    IntermediateField.adjoin_le_iff.2 (fun x hx => hx)
  exact this hf

lemma prod_mem_component {ι : Type} (s : Finset ι) (x : ι → K) (l : ι → Fin j → ℤ) (h : ∀ a ∈ s, x a ∈ G.pc (l a)) :
    ∏ a ∈ s, x a ∈ G.pc (∑ a ∈ s, l a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

noncomputable def weightRank : ℕ := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin j)) (weightLattice G)).1
noncomputable def weightBasis : Module.Basis (Fin (weightRank G)) ℤ (weightLattice G) := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin j)) (weightLattice G)).2
noncomputable def basisWeight (a : Fin (weightRank G)) : Fin j → ℤ := ((weightBasis G a : weightLattice G) : Fin j → ℤ)
noncomputable def basisCharacter (a : Fin (weightRank G)) : K := (exists_ne_zero_mem_component_of_mem_weightLattice G (weightBasis G a).2).choose
lemma basisCharacter_mem_component (a : Fin (weightRank G)) : basisCharacter G a ∈ G.pc (basisWeight G a) := (exists_ne_zero_mem_component_of_mem_weightLattice G (weightBasis G a).2).choose_spec.1
lemma basisCharacter_ne_zero (a : Fin (weightRank G)) : basisCharacter G a ≠ 0 := (exists_ne_zero_mem_component_of_mem_weightLattice G (weightBasis G a).2).choose_spec.2

noncomputable def weightOfExponents (n : Fin (weightRank G) → ℤ) : Fin j → ℤ := ∑ a, n a • basisWeight G a

noncomputable def characterMonomial (n : Fin (weightRank G) → ℤ) : K := ∏ a, basisCharacter G a ^ n a

lemma characterMonomial_mem_component (n : Fin (weightRank G) → ℤ) : characterMonomial G n ∈ G.pc (weightOfExponents G n) :=
  prod_mem_component G _ _ _ fun a _ => zpow_mem_component G (basisCharacter_mem_component G a) (n a)

lemma characterMonomial_ne_zero (n : Fin (weightRank G) → ℤ) : characterMonomial G n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (basisCharacter_ne_zero G a)

lemma weightOfExponents_injective {n m : Fin (weightRank G) → ℤ} (h : weightOfExponents G n = weightOfExponents G m) : n = m := by
  have h' : (∑ a, n a • weightBasis G a : weightLattice G) = ∑ a, m a • weightBasis G a := by
    apply Subtype.ext
    simpa [weightOfExponents, basisWeight] using h
  have := congrArg (weightBasis G).repr h'
  funext a
  have e := congrArg (fun z => z a) this
  simpa [Finsupp.single_apply] using e

noncomputable def weightCoords {l : Fin j → ℤ} (hl : l ∈ weightLattice G) : Fin (weightRank G) → ℤ := fun a => (weightBasis G).repr ⟨l, hl⟩ a

lemma weightOfExponents_weightCoords {l : Fin j → ℤ} (hl : l ∈ weightLattice G) : weightOfExponents G (weightCoords G hl) = l := by
  have h2 : ((∑ a, (weightBasis G).repr ⟨l, hl⟩ a • weightBasis G a : weightLattice G) : Fin j → ℤ) = l := by
    rw [(weightBasis G).sum_repr]
  refine Eq.trans ?_ h2
  rw [Submodule.coe_sum]
  simp only [weightOfExponents, weightCoords, basisWeight, Submodule.coe_smul]

lemma exists_mul_characterMonomial_inv_mem_component_zero {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) :
    ∃ n : Fin (weightRank G) → ℤ, weightOfExponents G n = l ∧ f * (characterMonomial G n)⁻¹ ∈ G.pc 0 := by
  refine ⟨weightCoords G (mem_weightLattice_of_mem_component G hf hf0), weightOfExponents_weightCoords G _, ?_⟩
  have h1 := G.inv _ _ (characterMonomial_mem_component G (weightCoords G (mem_weightLattice_of_mem_component G hf hf0)))
  rw [weightOfExponents_weightCoords] at h1
  simpa using G.mul _ _ _ _ hf h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters

end WeightLattice

section BasisCharacterIndependence

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

lemma algebraicIndependent_basisCharacter (L : IntermediateField k K) (hL : ∀ x ∈ L, x ∈ G.pc 0) : AlgebraicIndependent L (basisCharacter G) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let w : (Fin (weightRank G) →₀ ℕ) → Fin j → ℤ := fun d => weightOfExponents G (fun a => (d a : ℤ))
  have hw : Function.Injective w := by
    intro d e h
    have := weightOfExponents_injective G h
    ext a; exact_mod_cast congrFun this a
  let term : (Fin (weightRank G) →₀ ℕ) → K := fun d => ((AddMonoidAlgebra.coeff p d : L) : K) * ∏ a, basisCharacter G a ^ d a
  have hterm : ∀ d, term d ∈ G.pc (w d) := by
    intro d
    have h1 := hL _ (p.coeff d).2
    have h2 : ∏ a, basisCharacter G a ^ d a = characterMonomial G (fun a => (d a : ℤ)) := by simp [characterMonomial, zpow_natCast]
    have := G.mul _ _ _ _ h1 (h2 ▸ characterMonomial_mem_component G (fun a => (d a : ℤ)))
    simpa [term] using this
  have hsum : ∑ d ∈ p.support, term d = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
    simpa [term] using hp
  have hsum' : ∑ l ∈ p.support.image w, term (Function.invFun w l) = 0 := by
    rw [Finset.sum_image (fun x _ y _ h => hw h)]
    simpa [Function.leftInverse_invFun hw _] using hsum
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).1 G.indep (p.support.image w)
    (fun l => term (Function.invFun w l)) (by
      intro l hl
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hl
      rw [Function.leftInverse_invFun hw d]; exact hterm d) hsum'
  refine MvPolynomial.ext _ _ (fun d => ?_)
  by_contra hd
  rw [MvPolynomial.coeff_zero] at hd
  have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.2 hd
  have := hz (w d) (Finset.mem_image_of_mem w hmem)
  rw [Function.leftInverse_invFun hw d] at this
  simp only [term, mul_eq_zero] at this
  rcases this with h | h
  · exact hd (by simpa using h)
  · exact (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (basisCharacter_ne_zero G a)) h

lemma adjoin_degreeZero_union_basisCharacter_eq_top : IntermediateField.adjoin k (Set.range (IntermediateField.adjoin k (G.pc 0 : Set K)).val ∪
    Set.range (basisCharacter G)) = ⊤ := by
  set M := IntermediateField.adjoin k (Set.range (IntermediateField.adjoin k (G.pc 0 : Set K)).val ∪
    Set.range (basisCharacter G)) with hM
  have h0 : ∀ f ∈ G.pc 0, f ∈ M := by
    intro f hf
    refine IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨f, IntermediateField.subset_adjoin _ _ hf⟩, rfl⟩)
  have hmono : ∀ n, characterMonomial G n ∈ M := by
    intro n
    refine IntermediateField.prod_mem _ fun a _ => ?_
    have hc : basisCharacter G a ∈ M := IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)
    exact M.pow_mem hc (n a)
  have hhom : ∀ l, ∀ f ∈ G.pc l, f ∈ M := by
    intro l f hf
    by_cases hf0 : f = 0
    · rw [hf0]; exact M.zero_mem
    obtain ⟨n, -, hn⟩ := exists_mul_characterMonomial_inv_mem_component_zero G hf hf0
    have : f = f * (characterMonomial G n)⁻¹ * characterMonomial G n := by field_simp [characterMonomial_ne_zero G n]
    rw [this]; exact M.mul_mem (h0 _ hn) (hmono n)
  have hsup : ∀ f ∈ ⨆ l, G.pc l, f ∈ M := by
    intro f hf
    have hle : (⨆ l, G.pc l) ≤ Subalgebra.toSubmodule M.toSubalgebra :=
      iSup_le fun l f hf => hhom l f hf
    exact hle hf
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  exact M.div_mem (hsup a ha) (hsup b hb)

lemma isPureTranscendentalBy_basisCharacter : IsPureTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val (basisCharacter G) := by
  refine ⟨algebraicIndependent_basisCharacter G _ ?_, adjoin_degreeZero_union_basisCharacter_eq_top G⟩
  rintro x ⟨y, rfl⟩
  exact mem_component_zero_of_mem_adjoin G y y.2
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters

end BasisCharacterIndependence

section BasisTorus

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

abbrev degreeZeroAdjoin : IntermediateField k K := IntermediateField.adjoin k (G.pc 0 : Set K)

lemma exists_powerSeriesHom_translating_basisCharacter (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : ∃ τ : PowerSeriesHom k K (Fin 1), IsConstantCoeffSection τ ∧ (∀ f : degreeZeroAdjoin G, τ ((degreeZeroAdjoin G).val f) = C (f : K)) ∧
    ∀ a', τ (basisCharacter G a') = if a' = a then C (basisCharacter G a') * (1 + X 0) else C (basisCharacter G a') := by
  have hV := isPureTranscendentalBy_basisCharacter G
  obtain ⟨τ, h1, h2, h3⟩ := hB.ext (degreeZeroAdjoin G).val (basisCharacter G) ((constantAlgHom k K (Fin 1)).comp ((degreeZeroAdjoin G).val.restrictScalars (⊥ : Subfield k)))
    (fun a' => if a' = a then C (basisCharacter G a') * (1 + X 0) else C (basisCharacter G a')) hV.1 hV.2
    (fun f => by simp [constantAlgHom_apply]) (fun a' => by split_ifs <;> simp)
  exact ⟨τ, h1, fun f => by rw [h2]; rfl, h3⟩

noncomputable def basisTorus (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : PowerSeriesHom k K (Fin 1) := (exists_powerSeriesHom_translating_basisCharacter G hB a).choose

lemma isConstantCoeffSection_basisTorus (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : IsConstantCoeffSection (basisTorus G hB a) := (exists_powerSeriesHom_translating_basisCharacter G hB a).choose_spec.1

lemma basisTorus_apply_of_mem_degreeZeroAdjoin (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : ∀ f ∈ degreeZeroAdjoin G, basisTorus G hB a f = C f :=
  fun f hf => (exists_powerSeriesHom_translating_basisCharacter G hB a).choose_spec.2.1 ⟨f, hf⟩

lemma basisTorus_basisCharacter (hB : PowerSeriesHomExtensionLaws k) (a a' : Fin (weightRank G)) :
    basisTorus G hB a (basisCharacter G a') = if a' = a then C (basisCharacter G a') * (1 + X 0) else C (basisCharacter G a') :=
  (exists_powerSeriesHom_translating_basisCharacter G hB a).choose_spec.2.2 a'

noncomputable def basisTorusPres (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : LocalPresentation k K where
  N := 1
  τ := basisTorus G hB a
  id0 := isConstantCoeffSection_basisTorus G hB a
  T := 1
  ε := fun _ => true
  apply_radius := by rw [map_one, map_one]

lemma mem_degreeZeroAdjoin_of_mem_component_zero {f : K} (hf : f ∈ G.pc 0) : f ∈ degreeZeroAdjoin G := IntermediateField.subset_adjoin _ _ hf

lemma basisTorus_apply_of_mem_component (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) :
    ∃ n : Fin (weightRank G) → ℤ, weightOfExponents G n = l ∧
      basisTorus G hB a f = C f * ((oneAddX 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  obtain ⟨n, hn, hg⟩ := exists_mul_characterMonomial_inv_mem_component_zero G hf hf0
  refine ⟨n, hn, ?_⟩
  set τ := basisTorus G hB a
  let φ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map (τ : K →* MvPowerSeries (Fin 1) K)
  let ψ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map ((C : K →+* MvPowerSeries (Fin 1) K) : K →* MvPowerSeries (Fin 1) K)
  have hφ : ∀ b, φ (Units.mk0 (basisCharacter G b) (basisCharacter_ne_zero G b)) =
      ψ (Units.mk0 (basisCharacter G b) (basisCharacter_ne_zero G b)) * oneAddX 0 ^ (if b = a then (1 : ℤ) else 0) := by
    intro b
    ext1
    simp only [φ, ψ, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, Units.val_mul]
    rw [basisTorus_basisCharacter]
    split_ifs <;> simp [oneAddX]
  let u : Kˣ := ∏ b, Units.mk0 (basisCharacter G b) (basisCharacter_ne_zero G b) ^ n b
  have hu : (u : K) = characterMonomial G n := by simp [u, characterMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hφu : φ u = ψ u * oneAddX 0 ^ n a := by
    simp only [u, map_prod, map_zpow, hφ, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← zpow_mul]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hτu : τ (characterMonomial G n) = C (characterMonomial G n) * ((oneAddX 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
    have := congrArg Units.val hφu
    simpa [φ, ψ, hu] using this
  have hfd : f = f * (characterMonomial G n)⁻¹ * characterMonomial G n := by field_simp [characterMonomial_ne_zero G n]
  rw [hfd, map_mul, basisTorus_apply_of_mem_degreeZeroAdjoin G hB a _ (mem_degreeZeroAdjoin_of_mem_component_zero G hg), hτu, ← mul_assoc, ← map_mul]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters

end BasisTorus

end BasisTorus

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

noncomputable abbrev sumFinsuppEquiv : ((Fin 1 ⊕ Fin 1) →₀ ℕ) ≃ (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

lemma finsupp_fin_one_eq_iff (x y : Fin 1 →₀ ℕ) : x = y ↔ x 0 = y 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact Finsupp.ext fun i => by fin_cases i; exact h

lemma finsupp_sum_fin_one_eq_iff (x y : (Fin 1 ⊕ Fin 1) →₀ ℕ) : x = y ↔ x (Sum.inl 0) = y (Sum.inl 0) ∧ x (Sum.inr 0) = y (Sum.inr 0) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine Finsupp.ext fun i => ?_
    rcases i with i | i <;> fin_cases i
    · exact h1
    · exact h2

lemma X_mul_X_eq_monomial (l r : Fin 1 ⊕ Fin 1) : (X l * X r : MvPowerSeries (Fin 1 ⊕ Fin 1) K) =
    monomial (Finsupp.single l 1 + Finsupp.single r 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

lemma coeff_one_add_multiplicativeGroupLaw (d : (Fin 1 ⊕ Fin 1) →₀ ℕ) :
    coeff d (1 + (X (Sum.inl 0) + X (Sum.inr 0) + C (1 : K) * X (Sum.inl 0) * X (Sum.inr 0)) :
      MvPowerSeries (Fin 1 ⊕ Fin 1) K) =
      (if d (Sum.inl 0) = 0 ∨ d (Sum.inl 0) = 1 then 1 else 0) * (if d (Sum.inr 0) = 0 ∨ d (Sum.inr 0) = 1 then 1 else 0) := by
  rw [map_one, one_mul, X_mul_X_eq_monomial, map_add, map_add, map_add, coeff_one, coeff_X, coeff_X, coeff_monomial]
  simp only [finsupp_sum_fin_one_eq_iff, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Finsupp.add_apply, Finsupp.coe_add,
    Pi.add_apply, reduceCtorEq, if_true, if_false, Sum.inl.injEq, Sum.inr.injEq]
  generalize d (Sum.inl 0) = a
  generalize d (Sum.inr 0) = b
  by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;> by_cases hb0 : b = 0 <;> by_cases hb1 : b = 1 <;>
    simp_all <;> omega
end

section
variable {K : Type u} [Field K] [Algebra k K]

lemma compExpansion_eq_C (τ₁ : PowerSeriesHom k K (Fin 1)) (τ₂ : K → MvPowerSeries (Fin 1) K) (y : K) (h₁ : τ₁ y = C y) (h₂ : τ₂ y = C y) :
    compExpansion τ₁ τ₂ y = C y := by
  refine MvPowerSeries.ext fun d => ?_
  show coeff (sumFinsuppEquiv d).1 (τ₁ (coeff (sumFinsuppEquiv d).2 (τ₂ y))) = coeff d (C y)
  rw [h₂, coeff_C, coeff_C]
  by_cases h2 : (sumFinsuppEquiv d).2 = 0
  · rw [if_pos h2, h₁, coeff_C]
    congr 1
    simp only [finsupp_fin_one_eq_iff, finsupp_sum_fin_one_eq_iff, Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp,
      Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
    simp [h2]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    rintro rfl; exact h2 (by simp [sumFinsuppEquiv])

lemma compExpansion_eq_C_mul_multiplicativeGroupLaw (τ₁ : PowerSeriesHom k K (Fin 1)) (τ₂ : K → MvPowerSeries (Fin 1) K) (y : K) (h₁ : τ₁ y = C y * (1 + X 0))
    (h₂ : τ₂ y = C y * (1 + X 0)) :
    compExpansion τ₁ τ₂ y = C y * (1 + (X (Sum.inl 0) + X (Sum.inr 0) + C (1 : K) * X (Sum.inl 0) * X (Sum.inr 0))) := by
  refine MvPowerSeries.ext fun d => ?_
  show coeff (sumFinsuppEquiv d).1 (τ₁ (coeff (sumFinsuppEquiv d).2 (τ₂ y))) = _
  have e1 : ∀ x : Fin 1 →₀ ℕ, (x = 0 ↔ x 0 = 0) := fun x => by rw [finsupp_fin_one_eq_iff]; rfl
  have e2 : ∀ x : Fin 1 →₀ ℕ, (x = Finsupp.single 0 1 ↔ x 0 = 1) := fun x => by rw [finsupp_fin_one_eq_iff]; simp
  have cx : ∀ x : Fin 1 →₀ ℕ, coeff x (1 + X 0 : MvPowerSeries (Fin 1) K) = if x 0 = 0 ∨ x 0 = 1 then 1 else 0 := by
    intro x
    rw [map_add, coeff_one, coeff_X]
    simp only [e1, e2]
    by_cases h0 : x 0 = 0 <;> by_cases h1' : x 0 = 1 <;> simp_all
  have hs1 : (sumFinsuppEquiv d).1 0 = d (Sum.inl 0) := Finsupp.fst_sumFinsuppEquivProdFinsupp d 0
  have hs2 : (sumFinsuppEquiv d).2 0 = d (Sum.inr 0) := Finsupp.snd_sumFinsuppEquivProdFinsupp d 0
  rw [h₂, coeff_C_mul, coeff_C_mul, coeff_one_add_multiplicativeGroupLaw, cx, hs2]
  by_cases H : d (Sum.inr 0) = 0 ∨ d (Sum.inr 0) = 1
  · rw [if_pos H, mul_one, mul_one, h₁, coeff_C_mul, cx, hs1]
  · rw [if_neg H, mul_zero, mul_zero, map_zero, map_zero, mul_zero]

lemma isGroupLaw_basisTorusPres (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {j : ℕ} (G : TorusGrading k K j) (a : Fin (weightRank G)) : (basisTorusPres G hB a).IsGroupLaw := by
  intro f
  let gg : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) K := fun i =>
    X (Sum.inl i) + X (Sum.inr i) + (if (basisTorusPres G hB a).ε i then C (basisTorusPres G hB a).T * X (Sum.inl i) * X (Sum.inr i) else 0)
  have hgg : ∀ i, constantCoeff (gg i) = 0 := by intro i; simp [gg, basisTorusPres]
  show compExpansion (basisTorus G hB a) (basisTorus G hB a) f = subst gg (basisTorus G hB a f)
  obtain ⟨τ2, hτ2⟩ := hA.exists_powerSeriesHom_compose (basisTorus G hB a) (basisTorus G hB a)
  haveI : IsDomain (MvPowerSeries (Fin 1 ⊕ Fin 1) K) := NoZeroDivisors.to_isDomain _
  have hgen : IntermediateField.adjoin k ((degreeZeroAdjoin G : Set K) ∪ Set.range (basisCharacter G)) = ⊤ := by
    have := (isPureTranscendentalBy_basisCharacter G).2
    have e : Set.range (degreeZeroAdjoin G).val = (degreeZeroAdjoin G : Set K) := by ext z; simp
    rwa [e] at this
  have ha := hasSubst_of_constantCoeff_zero hgg
  have := hB.algHom_ext_of_range_algebraMap_subset _ τ2 (LocalRingAtCenter.compSubst gg hgg (basisTorus G hB a)) hgen (by
    rintro y (hy | ⟨b, rfl⟩)
    · rw [hτ2, LocalRingAtCenter.compSubst_apply, basisTorus_apply_of_mem_degreeZeroAdjoin G hB a y hy, subst_C]
      exact compExpansion_eq_C _ _ y (basisTorus_apply_of_mem_degreeZeroAdjoin G hB a y hy) (basisTorus_apply_of_mem_degreeZeroAdjoin G hB a y hy)
    · rw [hτ2, LocalRingAtCenter.compSubst_apply]
      by_cases hba : b = a
      · subst hba
        have h1 : basisTorus G hB b (basisCharacter G b) = C (basisCharacter G b) * (1 + X 0) := by rw [basisTorus_basisCharacter, if_pos rfl]
        rw [compExpansion_eq_C_mul_multiplicativeGroupLaw _ _ _ h1 h1, h1, subst_mul ha, subst_C, subst_add ha, subst_X ha, LocalRingAtCenter.subst_one gg hgg]
        simp [gg, basisTorusPres]
      · have h1 : basisTorus G hB a (basisCharacter G b) = C (basisCharacter G b) := by rw [basisTorus_basisCharacter, if_neg hba]
        rw [compExpansion_eq_C _ _ _ h1 h1, h1, subst_C])
  rw [← hτ2, this, LocalRingAtCenter.compSubst_apply]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
