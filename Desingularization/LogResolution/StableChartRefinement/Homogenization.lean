module

public import Desingularization.LogResolution.StableChartRefinement.TestPoints
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionOverconvergence

@[expose] public section

section UnitDescent

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem restrictPoint_comp_inclusion (P : K →ₐ[k] F) {R R' : Subring K} (h : R' ≤ R) :
    (restrictPoint P R).comp (Subring.inclusion h) = restrictPoint P R' := RingHom.ext fun _ => rfl

theorem exists_presentedFunction_descent (hγ : ∀ c ∈ γg, c ≠ 0 → v c = 1) {e : ℕ} (f : (MvPolynomial (Fin e) v.integer →+* F) → F) (hf : IsPresentedFunction (groundPolynomial γg v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    (θ : ℝ≥0) (ϖ : K) (hϖ1 : v ϖ ≤ 1) (hθ : ‖f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀)‖₊ ≤ θ) (hθϖ : θ < v ϖ)
    (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → γg.toSubring ≤ R → (↑S : Set K) ⊆ R →
        ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial γg R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
          ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
            f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) = P ϖ * f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun i => P ν * s i) := by
  obtain ⟨ρ, hρ, h⟩ := presentedFunctionOverconvergence K v γg hγ F e f hf (restrictPoint P₀ v.integer) s₀ θ ⟨ϖ, hϖ1⟩
    (fun r => hP₀ r) hs₀ hθ hθϖ hr
  refine ⟨ρ, hρ, fun ν hν hν1 => ?_⟩
  obtain ⟨S, hS, hS'⟩ := h ⟨ν, hν1⟩ hν
  refine ⟨S, hS, fun R hR hγR hSR => ?_⟩
  obtain ⟨f', hf', hf'e⟩ := hS' R hR hγR hSR
  exact ⟨f', hf', fun P s hP hs => by
    rw [hf'e (restrictPoint P v.integer) s (fun r => hP r) hs, restrictPoint_comp_inclusion]; rfl⟩

def UnitDescendsToChart (γ : Subfield K) {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (R : Subring K) (x ν : K) : Prop :=
  ∃ c ∈ R, ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial γ R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
    ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
      ℓ.act P s x = P x * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P ν * s l))

theorem exists_unitDescendsToChart {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (x : K) (hx : x ≠ 0)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → ℓ.gr.toSubring ≤ R → (↑S : Set K) ⊆ R → UnitDescendsToChart ℓ.gr ℓ R x ν := by
  classical
  obtain ⟨c, hc1, g, hg, hge⟩ := ℓ.hf x hx
  have hf : IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (fun π => g π - π (C c)) 0 :=
    of_sub_mem (Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (add hg (neg (const (C c)))) (fun _ _ => by ring)) (by simp)
  have hadm := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint (F := F) v v.integer le_rfl (restrictPoint P₀ v.integer) (fun r => hP₀ r) s₀ hs₀.1
  have hb := (norm_sub_lt_one_and_norm_le_one hf _ hadm).1
  simp only [map_zero, sub_zero] at hb
  have hb' : ‖g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀) - (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀) (C c)‖₊ < 1 := by
    exact_mod_cast hb
  obtain ⟨ρ, hρ, h⟩ := exists_presentedFunction_descent (valuation_eq_one_of_forall_le_one ℓ.gr_ok.2) _ ⟨0, hf⟩ P₀ hP₀ s₀ hs₀ _ 1 (by simp)
    le_rfl (by simpa using hb') hr
  refine ⟨ρ, hρ, fun ν hν hν1 => ?_⟩
  obtain ⟨S, hS, hS'⟩ := h ν hν hν1
  refine ⟨insert (c : K) S, ?_, fun R hR hγR hSR => ?_⟩
  · intro r hr'
    rcases Finset.mem_insert.1 hr' with rfl | hr'
    · exact c.2
    · exact hS r hr'
  obtain ⟨f', hf', hfe⟩ := hS' R hR hγR (fun r hr' => hSR (Finset.mem_insert_of_mem hr'))
  refine ⟨c, hSR (Finset.mem_insert_self _ _), f', hf', fun P s hP hs => ?_⟩
  rw [hge P s hP hs]
  have := hfe P s hP hs
  simp only [map_one, one_mul] at this
  rw [← this]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end UnitDescent

section ChartRingValuationNorm

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

theorem exists_le_chartRing_nnnorm_eq_valuation (i : 𝒜.ι) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, v ψ ≤ 1) :
    ∃ j, 𝒜.le i j ∧ ∀ ψ ∈ Ψ, ∃ h : ψ ∈ 𝒜.R j, ∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ψ, h⟩‖₊ = v ψ := by
  classical
  obtain ⟨j, hij, hj⟩ := 𝒜.elu i (Ψ.erase 0) (Finset.notMem_erase 0 Ψ)
  refine ⟨j, hij, fun ψ hψ => ?_⟩
  by_cases h0 : ψ = 0
  · subst h0
    refine ⟨(𝒜.R j).zero_mem, fun π _ => ?_⟩
    have hz : (⟨0, (𝒜.R j).zero_mem⟩ : 𝒜.R j) = 0 := rfl
    rw [hz, map_zero]
    simp
  have hm : ψ ∈ Ψ.erase 0 := Finset.mem_erase.2 ⟨h0, hψ⟩
  obtain ⟨h1, u, hu, hv, a, ha⟩ := hj ψ hm
  have hR := h1 (hΨ ψ hψ)
  exact ⟨hR, fun π hπ => PointExtension.nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ hR hu hv a ha⟩

theorem isLetterExtension_comp_inclusion {e : ℕ} (ℓ : ParametrizedPointMap k v F e) {i' i j : 𝒜.ι} (h : 𝒜.le i' i) {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T) :
    IsLetterExtension 𝒜 ℓ i' j ν (fun π => (T π).comp (Subring.inclusion (𝒜.le_R i' i h))) := by
  obtain ⟨⟨τ, h1, h2, h3, h6, h7⟩, h4, h5⟩ := hT
  refine ⟨⟨τ.comp (Subring.inclusion (𝒜.le_R i' i h)), fun b a ha => h1 _ a ha, fun b hb => h2 _ hb,
    fun b => h3 _, fun c hc => h6 c hc, h7⟩, fun π hπ σ hσ => PointExtension.comp_inclusion_mem_centredPoints 𝒜 h (h4 π hπ σ hσ),
    fun P s hP hs => ?_⟩
  simp only
  rw [h5 P s hP hs, restrictPoint_comp_inclusion]

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChartRingValuationNorm

section LetterExtensionDescent

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

def IsSeenByPoints (j : 𝒜.ι) (ψ : K) : Prop := ∃ h : ψ ∈ 𝒜.R j, ∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ψ, h⟩‖₊ = v ψ

def LetterExtends {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (i j : 𝒜.ι) (ν : K) : Prop :=
  ∃ h : ν ∈ 𝒜.R j, (∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ν, h⟩‖₊ = v ν) ∧ ∃ T, IsLetterExtension 𝒜 ℓ i j ⟨ν, h⟩ T

variable {F 𝒜}

theorem isSeenByPoints_mono {j j' : 𝒜.ι} (h : 𝒜.le j j') {ψ : K} (hs : IsSeenByPoints F 𝒜 j ψ) : IsSeenByPoints F 𝒜 j' ψ := by
  obtain ⟨hψ, hn⟩ := hs
  exact ⟨𝒜.le_R j j' h hψ, fun π hπ => hn _ (PointExtension.comp_inclusion_mem_centredPoints 𝒜 h hπ)⟩

theorem exists_ne_zero_valuation_lt_one_of_dense (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b) :
    ∃ r : K, r ≠ 0 ∧ v r < 1 := by
  obtain ⟨r, h1, h2⟩ := hden 0 1 zero_lt_one le_rfl
  exact ⟨r, fun h => by simp [h] at h1, h2⟩

variable [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_letterExtends_unitDescendsToChart (hE : LetterExtendsUpTower.{u}) (hL : HasIsometricGaussPoints k v F)
    (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b)
    {Λ : Type} [DecidableEq Λ] {eΛ : Λ → ℕ} (ℓ : ∀ a, ParametrizedPointMap k v F (eΛ a)) (hℓ : ∀ a, (ℓ a).gr = 𝒜.gr)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (sG : ∀ a, Fin (eΛ a) → F)
    (hG : ∀ a, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) (sG a)) (i : 𝒜.ι) (X : Finset K) (hX0 : ∀ x ∈ X, x ≠ 0)
    (r : ℝ≥0) (hr : r < 1) (hXr : ∀ x ∈ X, v x ≤ r) (S : Finset Λ) :
    ∃ (ν : Λ → K) (j₀ : 𝒜.ι), 𝒜.le i j₀ ∧ (∀ a ∈ S, r < v (ν a) ∧ v (ν a) < 1) ∧
      ∀ j, 𝒜.le j₀ j → ∀ a ∈ S, LetterExtends F 𝒜 (ℓ a) i j (ν a) ∧
        (∀ x ∈ X, UnitDescendsToChart 𝒜.gr (ℓ a) (𝒜.R j) x (ν a)) ∧ ∀ x ∈ X, IsSeenByPoints F 𝒜 j (x / ν a) := by
  classical
  have hr0 := exists_ne_zero_valuation_lt_one_of_dense hden
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, i, 𝒜.le_refl i, by simp, fun j _ a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a S ha IH =>
    obtain ⟨ν, j₀, hij₀, hν, hall⟩ := IH
    obtain ⟨ρa, hρa, hExt⟩ := hE k K v F 𝒜 (eΛ a) (ℓ a) (hℓ a) hL hr0 j₀
    have hd : ∀ x ∈ X, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
        ∀ (R : Subring K), R ≤ v.integer → 𝒜.gr.toSubring ≤ R → (↑S : Set K) ⊆ R → UnitDescendsToChart 𝒜.gr (ℓ a) R x ν :=
      fun x hx => hℓ a ▸ exists_unitDescendsToChart (ℓ a) x (hX0 x hx) P₀ hP₀ (sG a) (hG a) hr0
    choose! ρx hρx hdx using hd
    have hm : max (max r ρa) (X.sup ρx) < 1 :=
      max_lt (max_lt hr hρa) ((Finset.sup_lt_iff (by simp)).2 fun x hx => hρx x hx)
    obtain ⟨νa, hνa1, hνa2⟩ := hden _ 1 hm le_rfl
    have hrν : r < v νa := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hνa1
    have hρaν : ρa < v νa := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hνa1
    have hxν : ∀ x ∈ X, ρx x < v νa := fun x hx =>
      lt_of_le_of_lt ((Finset.le_sup (f := ρx) hx).trans (le_max_right _ _)) hνa1
    obtain ⟨j₀', hj₀', hE'⟩ := hExt νa hρaν hνa2.le
    have hS : ∀ x ∈ X, ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
        ∀ (R : Subring K), R ≤ v.integer → 𝒜.gr.toSubring ≤ R → (↑S : Set K) ⊆ R → UnitDescendsToChart 𝒜.gr (ℓ a) R x νa :=
      fun x hx => hdx x hx νa (hxν x hx) hνa2.le
    choose! Sx hSx1 hSx2 using hS
    have hνa0 : 0 < v νa := lt_of_le_of_lt r.2 hrν
    have hΨ : ∀ ψ ∈ X.biUnion Sx ∪ X.image (fun x => x / νa), v ψ ≤ 1 := by
      intro ψ hψ
      rcases Finset.mem_union.1 hψ with h | h
      · obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.1 h
        exact hSx1 x hx ψ hψx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        rw [map_div₀, div_le_one₀ hνa0]
        exact (hXr x hx).trans hrν.le
    obtain ⟨j₁, hj₁, hseen⟩ := exists_le_chartRing_nnnorm_eq_valuation (F := F) 𝒜 j₀' _ hΨ
    refine ⟨Function.update ν a νa, j₁, 𝒜.le_trans i j₀ j₁ hij₀ (𝒜.le_trans j₀ j₀' j₁ hj₀' hj₁), ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [Function.update_self]; exact ⟨hrν, hνa2⟩
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [Function.update_of_ne hba]; exact hν b hb
    · intro j hj b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [Function.update_self]
        obtain ⟨hνj, hn, T, hT⟩ := hE' j (𝒜.le_trans j₀' j₁ j hj₁ hj)
        refine ⟨⟨hνj, hn, _, isLetterExtension_comp_inclusion 𝒜 (ℓ b) hij₀ hT⟩, fun x hx => ?_, fun x hx => ?_⟩
        · refine hSx2 x hx (𝒜.R j) (𝒜.R_le j) (groundField_le_chartRing 𝒜 j) fun y hy => ?_
          obtain ⟨hy', -⟩ := hseen y (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, hy⟩))
          exact 𝒜.le_R j₁ j hj hy'
        · exact isSeenByPoints_mono hj (hseen _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [Function.update_of_ne hba]
        exact hall j (𝒜.le_trans j₀ j₁ j (𝒜.le_trans j₀ j₀' j₁ hj₀' hj₁) hj) b hb

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end LetterExtensionDescent

section FamilyTowers

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {eΛ : Λ → ℕ}
attribute [local instance] Classical.propDecidable

noncomputable def chosenBelow (ν : ℕ → Λ → K) (l : ℕ) : Finset K := (Finset.range l).biUnion fun l' => Finset.univ.image (ν l')

noncomputable def maxValueBelow (v : Valuation K ℝ≥0) (ν : ℕ → Λ → K) (l : ℕ) : ℝ≥0 := (chosenBelow ν l).sup fun x => v x

variable {F 𝒜}

theorem chosenBelow_congr {ν ν' : ℕ → Λ → K} {l : ℕ} (h : ∀ l' < l, ν' l' = ν l') : chosenBelow ν' l = chosenBelow ν l := by
  unfold chosenBelow
  exact Finset.biUnion_congr rfl fun l' hl' => by simp only [h l' (Finset.mem_range.1 hl')]

theorem mem_chosenBelow_iff {ν : ℕ → Λ → K} {l : ℕ} {x : K} : x ∈ chosenBelow ν l ↔ ∃ l' < l, ∃ a, ν l' a = x := by
  simp [chosenBelow]

theorem valuation_le_maxValueBelow {ν : ℕ → Λ → K} {l : ℕ} {x : K} (hx : x ∈ chosenBelow ν l) : v x ≤ maxValueBelow v ν l :=
  Finset.le_sup (f := fun x => v x) hx

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end FamilyTowers

section ChainState

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem nnnorm_sum_le_of_forall_nnnorm_le {ι : Type*} (S : Finset ι) (f : ι → F) (c : ℝ≥0) (h : ∀ i ∈ S, ‖f i‖₊ ≤ c) :
    ‖∑ i ∈ S, f i‖₊ ≤ c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha IH =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _))
        (IH fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

structure ChainState (j0 jt : 𝒜.ι) (m : ℕ) (μ : K) (hμ : μ ∈ 𝒜.R jt) (rm : ℝ≥0) (Y : Finset K) (jc : 𝒜.ι)
    (Pt : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc →+* F))
    (Pk : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F))
    (U : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F)
    (Mk : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)) : Prop where
  h0c : 𝒜.R j0 ≤ 𝒜.R jc
  h0t : 𝒜.R j0 ≤ 𝒜.R jt
  hmap : IsHenselianMap (groundPolynomial 𝒜.gr (𝒜.R jt) m) (groundIn 𝒜.gr (𝒜.R jc)) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (PointExtension.valuationLtOneIdeal v (𝒜.R jc) (𝒜.R_le jc)) C (RingHom.id _) Pt
  pts : ∀ π ∈ 𝒜.centredPoints F jt, ∀ σ : Fin m → F, (∀ l, ‖σ l‖ ≤ 1) → Pt (Desingularization.HenselianFunctions.evalPoint π σ) ∈ 𝒜.centredPoints F jc
  iso : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) → IsIsometricPoint v (Pk P s) ∧
    Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) = restrictPoint (Pk P s) (𝒜.R jc)
  unit : ∀ x ∈ Y, ∃ (hxt : x ∈ 𝒜.R jt) (hxc : x ∈ 𝒜.R jc), IsPresentedFunction (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (U x) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) π → Pt π ⟨x, hxc⟩ = π (C ⟨x, hxt⟩) * U x π
  real : ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
    Mk s (π.comp (Subring.inclusion h0t)) =
      (Pt (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l)).comp (Subring.inclusion h0c)

theorem chainState_nil (j0 jt : 𝒜.ι) (h0t : 𝒜.R j0 ≤ 𝒜.R jt) (m : ℕ) (μ : K) (hμ : μ ∈ 𝒜.R jt) (rm : ℝ≥0)
    (Y : Finset K) (hY : ∀ x ∈ Y, x ∈ 𝒜.R jt) :
    ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y jt (fun π => π.comp C) (fun P _ => P) (fun _ _ => 1) (fun _ Q => Q) where
  h0c := h0t
  h0t := h0t
  hmap := isHenselianMap_comp_C v (𝒜.R jt) (𝒜.R_le jt) m
  pts := fun π hπ σ _ => by
    have : (Desingularization.HenselianFunctions.evalPoint π σ).comp C = π := RingHom.ext fun r => by simp [Desingularization.HenselianFunctions.evalPoint]
    rw [this]
    exact hπ
  iso := fun P s hP _ => ⟨hP, RingHom.ext fun r => by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]⟩
  unit := fun x hx => ⟨hY x hx, hY x hx,
    ⟨1, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const (1 : MvPolynomial (Fin m) (𝒜.R jt))) (fun π _ => by simp)⟩,
    fun π _ => by simp⟩
  real := fun _ _ π _ s _ => RingHom.ext fun r => by simp [Desingularization.HenselianFunctions.evalPoint]

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChainState

section PresentedFunctionOperations

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {I : Ideal A}

theorem isPresentedFunction_mul {f g : (A →+* F) → F} (hf : IsPresentedFunction gA I f) (hg : IsPresentedFunction gA I g) : IsPresentedFunction gA I (fun π => f π * g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, mul ha hb⟩

theorem isPresentedFunction_add {f g : (A →+* F) → F} (hf : IsPresentedFunction gA I f) (hg : IsPresentedFunction gA I g) : IsPresentedFunction gA I (fun π => f π + g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, add ha hb⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_act_eq_mul_of_unitDescendsToChart {γ : Subfield K} {e : ℕ} {ℓ : ParametrizedPointMap k v F e} {R : Subring K} {x ν : K} (h : UnitDescendsToChart γ ℓ R x ν) :
    ∃ (c : R) (f' : (MvPolynomial (Fin e) R →+* F) → F), IsPresentedFunctionWithResidue (groundPolynomial γ R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
      ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
        ℓ.act P s x = P x * (restrictPoint P R c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P ν * s l)) := by
  obtain ⟨c, hc, f', hf', he⟩ := h
  exact ⟨⟨c, hc⟩, f', hf', he⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end PresentedFunctionOperations

section NextLetterParameter

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

noncomputable def nextLetterParameter {jt : 𝒜.ι} {m e' : ℕ} (r : 𝒜.R jt) (Uν : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F)
    (w : Fin e' → Fin m → ℤ) (π : MvPolynomial (Fin m) (𝒜.R jt) →+* F) : Fin e' → F :=
  fun i => π (C r) * Uν π * π (∑ l, ((w i l : ℤ) : MvPolynomial (Fin m) (𝒜.R jt)) * X l)

theorem nextLetterParameter_evalPoint_eq {jt jc : 𝒜.ι} {m e' : ℕ} {μ ν : K} (hμ : μ ∈ 𝒜.R jt) (hμ0 : μ ≠ 0) (hνt : ν ∈ 𝒜.R jt)
    (hνc : ν ∈ 𝒜.R jc) (hνμ : ν / μ ∈ 𝒜.R jt)
    (Pt : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc →+* F))
    (Uν : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F) (w : Fin e' → Fin m → ℤ)
    (π' : 𝒜.R jt →+* F) (s : Fin m → F)
    (hU : Pt (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) ⟨ν, hνc⟩ =
      (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) (C ⟨ν, hνt⟩) * Uν (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l)) :
    nextLetterParameter 𝒜 ⟨ν / μ, hνμ⟩ Uν w (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) =
      fun i => Pt (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s l := by
  funext i
  have hr : (⟨ν / μ, hνμ⟩ : 𝒜.R jt) * ⟨μ, hμ⟩ = ⟨ν, hνt⟩ := Subtype.ext (div_mul_cancel₀ ν hμ0)
  rw [hU]
  simp only [nextLetterParameter, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C, map_sum, map_mul, map_intCast, eval₂Hom_X']
  rw [← hr, map_mul]
  have : ∑ l, ((w i l : ℤ) : F) * (π' ⟨μ, hμ⟩ * s l) = π' ⟨μ, hμ⟩ * ∑ l, ((w i l : ℤ) : F) * s l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  ring

theorem nnnorm_sum_intCast_mul_le {F : Type u} [NormedField F] [IsUltrametricDist F] {m e' : ℕ} (w : Fin e' → Fin m → ℤ)
    (s : Fin m → F) (c : ℝ≥0) (hs : ∀ l, ‖s l‖₊ ≤ c) (i : Fin e') : ‖∑ l, ((w i l : ℤ) : F) * s l‖₊ ≤ c :=
  nnnorm_sum_le_of_forall_nnnorm_le _ _ c fun l _ => by
    rw [nnnorm_mul]
    calc ‖((w i l : ℤ) : F)‖₊ * ‖s l‖₊ ≤ 1 * c :=
          mul_le_mul' (IsUltrametricDist.nnnorm_intCast_le_one F _) (hs l)
      _ = c := one_mul c

theorem norm_sum_intCast_mul_le_one {F : Type u} [NormedField F] [IsUltrametricDist F] {m e' : ℕ} (w : Fin e' → Fin m → ℤ)
    (s : Fin m → F) (hs : ∀ l, ‖s l‖ ≤ 1) (i : Fin e') : ‖∑ l, ((w i l : ℤ) : F) * s l‖ ≤ 1 := by
  have := nnnorm_sum_intCast_mul_le w s 1 (fun l => by have := hs l; exact_mod_cast this) i
  exact_mod_cast this

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end NextLetterParameter

section ChainStateExtension

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

theorem exists_chainState_cons {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y : Finset K} {jc : 𝒜.ι}
    {Pt : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc →+* F)}
    {Pk : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}
    (hS : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y jc Pt Pk U Mk)
    (hμ0 : μ ≠ 0) (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin m → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    {e' : ℕ} (ℓ : ParametrizedPointMap k v F e') {jn : 𝒜.ι} (h0n : 𝒜.R j0 ≤ 𝒜.R jn)
    {ν : K} (hνc : ν ∈ 𝒜.R jc) {T : (MvPolynomial (Fin e') (𝒜.R jc) →+* F) → (𝒜.R jn →+* F)}
    (hT : IsLetterExtension 𝒜 ℓ jn jc ⟨ν, hνc⟩ T) (hνY : ν ∈ Y) (hνμ : ν / μ ∈ 𝒜.R jt)
    (w : Fin e' → Fin m → ℤ) (Y' : Finset K)
    (hY' : ∀ x ∈ Y', x ∈ Y ∧ x ∈ 𝒜.R jn ∧ UnitDescendsToChart 𝒜.gr ℓ (𝒜.R jc) x ν)
    (mℓ : (Fin e' → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F))
    (hm : ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jc, ∀ s' : Fin e' → F, (∀ a, ‖s' a‖₊ ≤ ρ) →
      mℓ s' (π.comp (Subring.inclusion hS.h0c)) =
        (T (Desingularization.HenselianFunctions.evalPoint π fun a => π ⟨ν, hνc⟩ * s' a)).comp (Subring.inclusion h0n)) :
    ∃ Pt' U', ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y' jn Pt' (fun P s => ℓ.act (Pk P s) fun i => ∑ l, ((w i l : ℤ) : F) * s l) U'
      (fun s Q => mℓ (fun i => ∑ l, ((w i l : ℤ) : F) * s l) (Mk s Q)) := by
  classical
  obtain ⟨hνt, hνc', hUν, hUνe⟩ := hS.unit ν hνY
  obtain ⟨aU, haU⟩ := hUν
  set r : 𝒜.R jt := ⟨ν / μ, hνμ⟩ with hr
  set p := nextLetterParameter 𝒜 r (U ν) w with hpdef
  have hp : ∀ i, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (fun π => p π i)
      (C r * aU * ∑ l, ((w i l : ℤ) : MvPolynomial (Fin m) (𝒜.R jt)) * X l) :=
    fun i => mul (mul (const _) haU) (const _)
  have hΞ := isHenselianMap_evalPoint v (𝒜.R_le jc) hS.hmap p _ hp
  have hTm := isHenselianMap_of_isLetterExtension 𝒜 hT
  have hpe : ∀ (π' : 𝒜.R jt →+* F) (s : Fin m → F),
      Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) →
      p (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) =
        fun i => Pt (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s l :=
    fun π' s hadm => nextLetterParameter_evalPoint_eq 𝒜 hμ hμ0 hνt hνc hνμ Pt (U ν) w π' s (hUνe _ hadm)
  have hadmP : ∀ P, IsIsometricPoint v P → ∀ s : Fin m → F, (∀ l, ‖s l‖ ≤ 1) →
      Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) := fun P hP s hs =>
    PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (PointExtension.restrictPoint_mem_centredPoints 𝒜 hP jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (PointExtension.norm_restrictPoint_le_one hP _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hs l)
  have hlin : ∀ s : Fin m → F, (∀ l, ‖s l‖ ≤ 1) → ∀ i, ‖∑ l, ((w i l : ℤ) : F) * s l‖ ≤ 1 :=
    fun s hs i => norm_sum_intCast_mul_le_one w s hs i
  have hisoP : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
      T (Desingularization.HenselianFunctions.evalPoint (Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l)) (p (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l)))
        = restrictPoint (ℓ.act (Pk P s) fun i => ∑ l, ((w i l : ℤ) : F) * s l) (𝒜.R jn) := by
    intro P s hP hs
    obtain ⟨hiso, heq⟩ := hS.iso P s hP hs
    have h1 : p (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) =
        fun i => Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s l :=
      hpe (restrictPoint P (𝒜.R jt)) s (hadmP P hP s hs)
    rw [h1, heq]
    exact hT.2.2 (Pk P s) _ hiso (hlin s hs)
  have hL : ∀ x ∈ Y', ∃ (c : 𝒜.R jc) (f' : (MvPolynomial (Fin e') (𝒜.R jc) →+* F) → F),
      IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R jc) e') (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jc) e') f' 0 ∧ ∀ (P : K →ₐ[k] F) (s : Fin e' → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
        ℓ.act P s x = P x * (restrictPoint P (𝒜.R jc) c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jc)) fun l => P ν * s l)) :=
    fun x hx => exists_act_eq_mul_of_unitDescendsToChart (hY' x hx).2.2
  choose! cx fx hfx hfxe using hL
  refine ⟨fun π => T (Desingularization.HenselianFunctions.evalPoint (Pt π) (p π)),
    fun x π => U x π * (Pt π (cx x) + fx x (Desingularization.HenselianFunctions.evalPoint (Pt π) (p π))), ?_⟩
  exact {
    h0c := h0n
    h0t := hS.h0t
    hmap := isHenselianMap_comp hΞ hTm
    pts := fun π hπ σ hσ => by
      have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
      refine hT.2.1 _ (hS.pts π hπ σ hσ) _ fun i => ?_
      simp only [hpdef, nextLetterParameter]
      rw [norm_mul, norm_mul]
      refine mul_le_one₀ (mul_le_one₀ ?_ (norm_nonneg _) (norm_sub_lt_one_and_norm_le_one haU _ hadm).2) (norm_nonneg _) ?_
      · simpa [Desingularization.HenselianFunctions.evalPoint] using (hπ.2.1 r).1
      · have : (Desingularization.HenselianFunctions.evalPoint π σ) (∑ l, ((w i l : ℤ) : MvPolynomial (Fin m) (𝒜.R jt)) * X l) =
            ∑ l, ((w i l : ℤ) : F) * σ l := by
          simp only [map_sum, map_mul, map_intCast, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_X']
        rw [this]; exact norm_sum_intCast_mul_le_one w σ hσ i
    iso := fun P s hP hs => ⟨PointExtension.isIsometricPoint_act ℓ (hS.iso P s hP hs).1 (hlin s hs), hisoP P s hP hs⟩
    unit := fun x hx => by
      obtain ⟨hxY, hxn, -⟩ := hY' x hx
      obtain ⟨hxt, hxc, hUx, hUxe⟩ := hS.unit x hxY
      have hU' : IsPresentedFunction (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (fun π => U x π * (Pt π (cx x) + fx x (Desingularization.HenselianFunctions.evalPoint (Pt π) (p π)))) :=
        isPresentedFunction_mul hUx (isPresentedFunction_add (isPresentedFunction_apply_of_isHenselianMap hS.hmap _) (isPresentedFunction_comp_of_isHenselianMap hΞ ⟨0, hfx x hx⟩))
      refine ⟨hxt, hxn, hU', ?_⟩
      have hf1 : IsPresentedFunction (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (fun π => T (Desingularization.HenselianFunctions.evalPoint (Pt π) (p π)) ⟨x, hxn⟩) :=
        isPresentedFunction_apply_of_isHenselianMap (isHenselianMap_comp hΞ hTm) _
      have hf2 : IsPresentedFunction (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m)
          (fun π => π (C ⟨x, hxt⟩) * (U x π * (Pt π (cx x) + fx x (Desingularization.HenselianFunctions.evalPoint (Pt π) (p π))))) :=
        isPresentedFunction_mul ⟨_, const _⟩ hU'
      obtain ⟨had0, hinj⟩ := isAdmissible_and_isTestPoint_scaled 𝒜 hP₀ hs₀ jt ⟨μ, hμ⟩ hμ0
      refine eq_of_eq_at_isTestPoint v (𝒜.R jt) (𝒜.R_le jt) (𝒜.normal jt) hf1 hf2 _ had0 hinj ?_
      have hs1 : ∀ l, ‖s₀ l‖ ≤ 1 := hs₀.1
      obtain ⟨hiso, heq⟩ := hS.iso P₀ s₀ hP₀ hs1
      have e1 := hisoP P₀ s₀ hP₀ hs1
      have e2 := hUxe _ (hadmP P₀ hP₀ s₀ hs1)
      have e3 : p (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) =
          fun i => Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s₀ l :=
        hpe (restrictPoint P₀ (𝒜.R jt)) s₀ (hadmP P₀ hP₀ s₀ hs1)
      have key : T (Desingularization.HenselianFunctions.evalPoint (Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))
            (p (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))) ⟨x, hxn⟩ =
          (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) (C ⟨x, hxt⟩) *
            (U x (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) *
              (Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) (cx x) +
                fx x (Desingularization.HenselianFunctions.evalPoint (Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))
                  (p (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))))) := by
        rw [e1, ← mul_assoc, ← e2, e3, heq]
        exact hfxe x hx (Pk P₀ s₀) _ hiso (hlin s₀ hs1)
      exact key
    real := fun ρ hρ π hπ s hs => by
      have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
      have hσ : ∀ l, ‖π ⟨μ, hμ⟩ * s l‖ ≤ 1 := fun l => by
        rw [norm_mul]
        have h1 : ‖π ⟨μ, hμ⟩‖ = v μ := by rw [← coe_nnnorm, hμn π hπ]
        have h2 : ‖s l‖ ≤ ρ := by exact_mod_cast hs l
        calc ‖π ⟨μ, hμ⟩‖ * ‖s l‖ ≤ v μ * ρ := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ 1 := by rw [mul_comm]; exact_mod_cast hμρ'
      have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
      show mℓ _ (Mk s _) = (T (Desingularization.HenselianFunctions.evalPoint (Pt (Desingularization.HenselianFunctions.evalPoint π _)) (p (Desingularization.HenselianFunctions.evalPoint π _)))).comp _
      rw [hS.real ρ hρ π hπ s hs, hm ρ hρ _ (hS.pts π hπ _ hσ) _ (fun a => nnnorm_sum_intCast_mul_le w s ρ hs a),
        hpe π s hadm] }

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChainStateExtension

section PointRescaling

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {K : Type u} [Field K] {γg : Subfield K} (v : Valuation K ℝ≥0)
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

noncomputable def rescalePoint {R R' : Subring K} (h : R ≤ R') {e : ℕ} (r : R') :
    (MvPolynomial (Fin e) R' →+* F) → (MvPolynomial (Fin e) R →+* F) :=
  fun π => Desingularization.HenselianFunctions.evalPoint ((π.comp C).comp (Subring.inclusion h)) fun a => π (C r * X a)

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem rescalePoint_evalPoint {R R' : Subring K} (h : R ≤ R') {e : ℕ} (r : R') (π' : R' →+* F) (σ : Fin e → F) :
    rescalePoint h r (Desingularization.HenselianFunctions.evalPoint π' σ) = Desingularization.HenselianFunctions.evalPoint (π'.comp (Subring.inclusion h)) fun a => π' r * σ a := by
  unfold rescalePoint
  have h1 : (Desingularization.HenselianFunctions.evalPoint π' σ).comp C = π' := RingHom.ext fun x => by simp [Desingularization.HenselianFunctions.evalPoint]
  rw [h1]
  congr 1
  funext a
  simp [Desingularization.HenselianFunctions.evalPoint]

theorem isHenselianMap_rescalePoint {R R' : Subring K} (hR' : R' ≤ v.integer) (h : R ≤ R') (hγ : γg.toSubring ≤ R) {e : ℕ} (r : R') :
    IsHenselianMap (F := F) (groundPolynomial γg R' e) (groundPolynomial γg R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R' e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) C C (rescalePoint h r) := by
  have hb := isHenselianMap_restrict v hR' h hγ (isHenselianMap_comp_C (F := F) v R' hR' e)
  exact isHenselianMap_evalPoint v (h.trans hR') hb (fun π a => π (C r * X a)) (fun a => C r * X a) fun a => const _

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end PointRescaling

section BaseChartExtension

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

open Classical in
noncomputable def baseChartExtension {j0 j1 : 𝒜.ι} (h01 : 𝒜.R j0 ≤ 𝒜.R j1) {e : ℕ} (ν0 : 𝒜.R j1)
    (T0 : (MvPolynomial (Fin e) (𝒜.R j1) →+* F) → (𝒜.R j0 →+* F)) :
    (Fin e → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F) :=
  fun s Q => if h : ∃ π ∈ 𝒜.centredPoints F j1, π.comp (Subring.inclusion h01) = Q then
    T0 (Desingularization.HenselianFunctions.evalPoint h.choose fun a => h.choose ν0 * s a) else Q

theorem baseChartExtension_comp_inclusion {j0 j1 : 𝒜.ι} (h01 : 𝒜.le j0 j1) {e : ℕ} (ν0 : 𝒜.R j1)
    (T0 : (MvPolynomial (Fin e) (𝒜.R j1) →+* F) → (𝒜.R j0 →+* F)) {π : 𝒜.R j1 →+* F}
    (hπ : π ∈ 𝒜.centredPoints F j1) (s : Fin e → F) :
    baseChartExtension 𝒜 (𝒜.le_R j0 j1 h01) ν0 T0 s (π.comp (Subring.inclusion (𝒜.le_R j0 j1 h01))) =
      T0 (Desingularization.HenselianFunctions.evalPoint π fun a => π ν0 * s a) := by
  have hex : ∃ π' ∈ 𝒜.centredPoints F j1, π'.comp (Subring.inclusion (𝒜.le_R j0 j1 h01)) =
      π.comp (Subring.inclusion (𝒜.le_R j0 j1 h01)) := ⟨π, hπ, rfl⟩
  unfold baseChartExtension
  rw [dif_pos hex]
  have := PointExtension.centredPoints_ext_of_le 𝒜 h01 hex.choose_spec.1 hex.choose_spec.2
  rw [this]

theorem baseChartExtension_eq_of_isLetterExtension_above {e : ℕ} (ℓ : ParametrizedPointMap k v F e) {j0 j1 jl jl1 : 𝒜.ι} (h01 : 𝒜.le j0 j1)
    (h0l : 𝒜.R j0 ≤ 𝒜.R jl) (h1L : 𝒜.le j1 jl1)
    {ν0 : K} (hν0 : ν0 ∈ 𝒜.R j1) {T0 : (MvPolynomial (Fin e) (𝒜.R j1) →+* F) → (𝒜.R j0 →+* F)}
    (hT0 : IsLetterExtension 𝒜 ℓ j0 j1 ⟨ν0, hν0⟩ T0)
    {νl : K} (hνl : νl ∈ 𝒜.R jl1) {Tl : (MvPolynomial (Fin e) (𝒜.R jl1) →+* F) → (𝒜.R jl →+* F)}
    (hTl : IsLetterExtension 𝒜 ℓ jl jl1 ⟨νl, hνl⟩ Tl)
    (hνln : ∀ π ∈ 𝒜.centredPoints F jl1, ‖π ⟨νl, hνl⟩‖₊ = v νl) (hνl0 : νl ≠ 0) (hrat : ν0 / νl ∈ 𝒜.R jl1)
    (ρ : ℝ≥0) (hρ : ρ * v νl ≤ 1) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀) (h0L : 𝒜.R j0 ≤ 𝒜.R jl1) :
    ∀ π ∈ 𝒜.centredPoints F jl1, ∀ s : Fin e → F, (∀ a, ‖s a‖₊ ≤ ρ) →
      baseChartExtension 𝒜 (𝒜.le_R j0 j1 h01) ⟨ν0, hν0⟩ T0 s (π.comp (Subring.inclusion h0L)) =
        (Tl (Desingularization.HenselianFunctions.evalPoint π fun a => π ⟨νl, hνl⟩ * s a)).comp (Subring.inclusion h0l) := by
  intro π hπ s hs
  have hπ1 : π.comp (Subring.inclusion (𝒜.le_R j1 jl1 h1L)) ∈ 𝒜.centredPoints F j1 :=
    PointExtension.comp_inclusion_mem_centredPoints 𝒜 h1L hπ
  have hQ : π.comp (Subring.inclusion h0L) =
      (π.comp (Subring.inclusion (𝒜.le_R j1 jl1 h1L))).comp
        (Subring.inclusion (𝒜.le_R j0 j1 h01)) := RingHom.ext fun _ => rfl
  rw [hQ, baseChartExtension_comp_inclusion 𝒜 h01 _ T0 hπ1 s]
  have hσ : ∀ a, ‖π ⟨νl, hνl⟩ * s a‖ ≤ 1 := fun a => by
    rw [norm_mul]
    have h1 : ‖π ⟨νl, hνl⟩‖ = v νl := by rw [← coe_nnnorm, hνln π hπ]
    have h2 : ‖s a‖ ≤ ρ := by exact_mod_cast hs a
    calc ‖π ⟨νl, hνl⟩‖ * ‖s a‖ ≤ v νl * ρ := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := by rw [mul_comm]; exact_mod_cast hρ
  have hg := isHenselianMap_comp (isHenselianMap_rescalePoint (F := F) v (𝒜.R_le jl1) (𝒜.le_R j1 jl1 h1L) (groundField_le_chartRing 𝒜 j1)
    (e := e) ⟨ν0 / νl, hrat⟩) (isHenselianMap_of_isLetterExtension 𝒜 hT0)
  obtain ⟨had0, hinj⟩ := isAdmissible_and_isTestPoint_scaled 𝒜 hP₀ hs₀ jl1 ⟨νl, hνl⟩ hνl0
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have hr : ∀ q : 𝒜.R jl1 →+* F,
      q ⟨ν0 / νl, hrat⟩ * q ⟨νl, hνl⟩ = q ⟨ν0, 𝒜.le_R j1 jl1 h1L hν0⟩ := by
    intro q; rw [← map_mul]; congr 1; exact Subtype.ext (div_mul_cancel₀ ν0 hνl0)
  ext b
  have key := eq_of_eq_at_isTestPoint v (𝒜.R jl1) (𝒜.R_le jl1) (𝒜.normal jl1) (isPresentedFunction_apply_of_isHenselianMap hg b)
    (isPresentedFunction_apply_of_isHenselianMap (isHenselianMap_of_isLetterExtension 𝒜 hTl) ⟨b, h0l b.2⟩) _ had0 hinj ?_ _ hadm
  · simp only [rescalePoint_evalPoint] at key
    have hfun : (fun a => π ⟨ν0 / νl, hrat⟩ * (π ⟨νl, hνl⟩ * s a)) =
        fun a => (π.comp (Subring.inclusion (𝒜.le_R j1 jl1 h1L))) ⟨ν0, hν0⟩ * s a := by
      funext a; rw [← mul_assoc, hr]; rfl
    rw [hfun] at key
    exact key
  · simp only [rescalePoint_evalPoint]
    rw [hTl.2.2 P₀ s₀ hP₀ hs₀.1, restrictPoint_comp_inclusion]
    have : (fun a => restrictPoint P₀ (𝒜.R jl1) ⟨ν0 / νl, hrat⟩ *
          (P₀ ((⟨νl, hνl⟩ : 𝒜.R jl1) : K) * s₀ a)) =
        fun a => P₀ ((⟨ν0, hν0⟩ : 𝒜.R j1) : K) * s₀ a := by
      funext a; rw [← mul_assoc]; congr 1; exact hr (restrictPoint P₀ (𝒜.R jl1))
    rw [this, hT0.2.2 P₀ s₀ hP₀ hs₀.1]
    rfl

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end BaseChartExtension

section ChainStateCancellation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

theorem norm_mul_le_one_of_mul_valuation_le_one {j : 𝒜.ι} {μ : K} (hμ : μ ∈ 𝒜.R j) {π : 𝒜.R j →+* F} (hμn : ‖π ⟨μ, hμ⟩‖₊ = v μ)
    {ρ : ℝ≥0} (hρ : ρ * v μ ≤ 1) {m : ℕ} {s : Fin m → F} (hs : ∀ l, ‖s l‖₊ ≤ ρ) :
    ∀ l, ‖π ⟨μ, hμ⟩ * s l‖ ≤ 1 := fun l => by
  rw [norm_mul]
  have h1 : ‖π ⟨μ, hμ⟩‖ = v μ := by rw [← coe_nnnorm, hμn]
  have h2 : ‖s l‖ ≤ ρ := by exact_mod_cast hs l
  calc ‖π ⟨μ, hμ⟩‖ * ‖s l‖ ≤ v μ * ρ := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 := by rw [mul_comm]; exact_mod_cast hρ

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChainStateCancellation

section ScaledValuationIntegerMap

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

noncomputable def scaledMapToValuationInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) v.integer :=
  ((Desingularization.HenselianFunctions.scaleVars μ : MvPolynomial (Fin m) v.integer →ₐ[v.integer] _).toRingHom).comp
    (MvPolynomial.map (Subring.inclusion hR))

omit [CompleteSpace F] [IsAlgClosed F] in
theorem evalPoint_comp_scaledMapToValuationInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) (Q : v.integer →+* F)
    (s : Fin m → F) : (Desingularization.HenselianFunctions.evalPoint Q s).comp (scaledMapToValuationInteger hR μ) = Desingularization.HenselianFunctions.evalPoint (Q.comp (Subring.inclusion hR)) fun i => Q μ * s i := by
  unfold scaledMapToValuationInteger
  rw [← RingHom.comp_assoc, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map]

theorem isHenselianMap_comp_scaledMapToValuationInteger {R : Subring K} (hR : R ≤ v.integer) (hγ : γg.toSubring ≤ R) {m : ℕ} (μ : v.integer) :
    IsHenselianMap (F := F) (groundPolynomial γg v.integer m) (groundPolynomial γg R m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m) C C (fun ω => ω.comp (scaledMapToValuationInteger hR μ)) := by
  refine isHenselianMap_comp_ringHom _ (fun p hp => ?_) (fun c => ⟨Subring.inclusion hR c, by simp [scaledMapToValuationInteger, Desingularization.HenselianFunctions.scaleVars]⟩)
    (groundPolynomial_map hγ hR _ fun r => by simp [scaledMapToValuationInteger, Desingularization.HenselianFunctions.scaleVars])
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer m).comap (scaledMapToValuationInteger hR μ) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have : scaledMapToValuationInteger hR μ (C r : MvPolynomial (Fin m) R) = C (Subring.inclusion hR r) := by simp [scaledMapToValuationInteger, Desingularization.HenselianFunctions.scaleVars]
    rw [this]
    exact Ideal.subset_span ⟨_, hr, rfl⟩)
  exact this hp

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ScaledValuationIntegerMap

section Homogenization

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {R : Type u} [CommRing R] {e M M' : ℕ}

noncomputable def homogenize (μ : R) (q : ℕ) (Lo : MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    MvPolynomial (Fin M') (MvPolynomial (Fin M) R) :=
  ∑ d ∈ Lo.support, monomial d (∑ a ∈ (Lo.coeff d).support,
    monomial a ((Lo.coeff d).coeff a * μ ^ (q - (a.degree + d.degree))))

variable {F : Type u} [NormedField F]

theorem prod_const_mul_pow (c : F) (s : Fin e → F) (d : Fin e →₀ ℕ) :
    (d.prod fun n k => (c * s n) ^ k) = c ^ d.degree * d.prod fun n k => s n ^ k := by
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem eval₂_homogenize_scaled (μ : R) (q : ℕ) (Lo : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (h : ∀ d ∈ Lo.support, ∀ a ∈ (Lo.coeff d).support, a.degree + d.degree ≤ q)
    (π : R →+* F) (s : Fin M → F) (s' : Fin M' → F) :
    eval₂ (Desingularization.HenselianFunctions.evalPoint π fun i => π μ * s i) (fun i => π μ * s' i) (homogenize μ q Lo) =
      π μ ^ q * eval₂ (Desingularization.HenselianFunctions.evalPoint π s) s' Lo := by
  conv_rhs => rw [Lo.as_sum]
  simp only [homogenize, eval₂_sum, eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  conv_rhs => rw [(Lo.coeff d).as_sum]
  simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_sum, eval₂_monomial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, prod_const_mul_pow, prod_const_mul_pow]
  have hp : π μ ^ (q - (a.degree + d.degree)) * (π μ ^ a.degree * π μ ^ d.degree) = π μ ^ q := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (h d hd a ha)]
  linear_combination ((π ((Lo.coeff d).coeff a)) * (a.prod fun n k => s n ^ k) *
    (d.prod fun n k => s' n ^ k)) * hp

theorem totalDegree_homogenize_lt (μ : R) {q : ℕ} (hq : 0 < q)
    (Lo : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (h : ∀ d ∈ Lo.support, d.degree < q) : (homogenize μ q Lo).totalDegree < q := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_lt_iff hq]
  intro d hd
  refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
  have := h d hd
  rwa [Finsupp.degree] at this

end

section
variable {B : Type u} [CommRing B] {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ}

theorem nnnorm_prod_pow_le_pow_degree (s : Fin e → F) (M : ℝ≥0) (hM : ∀ l, ‖s l‖₊ ≤ M) (d : Fin e →₀ ℕ) :
    ‖d.prod fun n k => s n ^ k‖₊ ≤ M ^ d.degree := by
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.degree_eq_sum, nnnorm_prod,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => by
    rw [nnnorm_pow]; exact pow_le_pow_left₀ zero_le (hM i) _

theorem nnnorm_le_one_of_pow_add_eval₂_eq_zero (φ : B →+* F) (hφ : ∀ c, ‖φ c‖₊ ≤ 1) {q : ℕ} (Lo : Fin e → MvPolynomial (Fin e) B)
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q) (s' : Fin e → F)
    (hs' : ∀ l, s' l ^ q + eval₂ φ s' (Lo l) = 0) : ∀ l, ‖s' l‖₊ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨l₀, hl₀⟩ := hc
  set M : ℝ≥0 := Finset.univ.sup fun l => ‖s' l‖₊
  have hM : ∀ l, ‖s' l‖₊ ≤ M := fun l =>
    Finset.le_sup (f := fun l => ‖s' l‖₊) (Finset.mem_univ l)
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩
    fun l => ‖s' l‖₊
  have hM1 : 1 < M := lt_of_lt_of_le hl₀ (hM l₀)
  have hq : 0 < q := by
    by_contra hq0
    push Not at hq0
    have : q = 0 := by omega
    subst this
    have h1 := hs' l
    have h2 : eval₂ φ s' (Lo l) = 0 := by
      rw [(Lo l).as_sum, eval₂_sum]
      exact Finset.sum_eq_zero fun d hd => absurd (hdeg l d hd) (Nat.not_lt_zero _)
    rw [h2, pow_zero, add_zero] at h1
    exact one_ne_zero h1
  have hbound : ‖eval₂ φ s' (Lo l)‖₊ ≤ M ^ (q - 1) := by
    rw [(Lo l).as_sum, eval₂_sum]
    refine nnnorm_sum_le_of_forall_nnnorm_le _ _ _ fun d hd => ?_
    rw [eval₂_monomial, nnnorm_mul]
    calc ‖φ ((Lo l).coeff d)‖₊ * ‖d.prod fun n k => s' n ^ k‖₊ ≤ 1 * M ^ d.degree :=
          mul_le_mul' (hφ _) (nnnorm_prod_pow_le_pow_degree s' M hM d)
      _ ≤ M ^ (q - 1) := by
          rw [one_mul]; exact pow_le_pow_right₀ hM1.le (by have := hdeg l d hd; omega)
  have h1 : ‖s' l ^ q‖₊ = ‖eval₂ φ s' (Lo l)‖₊ := by
    rw [eq_neg_of_add_eq_zero_left (hs' l), nnnorm_neg]
  rw [nnnorm_pow, ← hl] at h1
  have : M ^ q ≤ M ^ (q - 1) := h1 ▸ hbound
  have h3 : M ^ (q - 1) < M ^ q := pow_lt_pow_right₀ hM1 (by omega)
  exact absurd this (not_le.2 h3)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end Homogenization
