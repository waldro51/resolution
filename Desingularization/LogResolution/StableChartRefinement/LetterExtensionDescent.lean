import Desingularization.LogResolution.StableChartRefinement.TestPoints
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionOverconvergence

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
