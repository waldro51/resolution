import Desingularization.LogResolution.StableChartRefinement.ExtensionTower

section NearWordComparison

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}
variable {W : WordRelations k v F n e M M' D} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
  {rm : ℝ≥0} {mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)}

theorem norm_evalWord_nearRight_sub_nearLeft_lt_one (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (S₀ : Fin (M + M') → F)
    (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (r : Fin W.nr)
    (LoD : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j D))))
    (hLoD : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j D)))) (LoD l) = W.Lo r l)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))) (π : 𝒜.R (j (D+1)) →+* F)
    (hπ : π ∈ 𝒜.centredPoints F (j (D+1))) (z : Fin M → F) (z' : Fin M' → F) (hz : ∀ a, ‖z a‖₊ ≤ ρ)
    (hz' : ∀ a, ‖z' a‖₊ ≤ ρ)
    (hrel : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z'
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) (LoD l)) = 0)
    (f : 𝒜.R (j 0)) :
    ‖evalWord mm (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f -
      evalWord mm (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f‖ < 1 := by
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₁ r) (W.N_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₂ r) (W.N_len r).2
  obtain ⟨hμ0, hμn, hμρ⟩ := lastParameter_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  have hdegs := fun l => degree_bounds_of_map_inclusion (𝒜.R_le (j D)) (LoD l) (by rw [hLoD l]; exact W.Lo_deg r l)
  have hπD := PointExtension.comp_inclusion_mem_centredPoints 𝒜 (hT.hle D (by omega)) hπ
  have hrelD : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) z) z'
      (LoD l) = 0 := fun l => by rw [← eval₂_map_inclusion]; exact hrel l
  have hfv : v (f : K) ≤ 1 := 𝒜.R_le _ f.2
  have key := norm_append_sub_lt_one_of_relation 𝒜 hS₁ hS₂ hμ0 hμn hμρ W.P₀ W.P₀_iso W.z₀ W.gauss.1 W.q_pos LoD
    (fun l => (hdegs l).1) (fun l => (hdegs l).2) f (fun z'' hz'' _ => by
      have h1 := W.near r z'' (fun l => by rw [← hLoD l, eval₂_restrictPoint_map_inclusion]; exact hz'' l) f
      have h2 : W.θ * v (f : K) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right zero_le hfv) W.θ_lt
      have h3 := lt_of_le_of_lt h1 h2
      exact_mod_cast h3) ρ hρ _ hπD z z' hz hz' hrelD hS₁.h0t
  rw [norm_sub_rev]
  exact key

theorem exists_lt_one_norm_evalWord_near_sub_le (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (S₀ : Fin (M + M') → F)
    (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (r : Fin W.nr)
    (LoD : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j D))))
    (hLoD : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j D)))) (LoD l) = W.Lo r l)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))) (π : 𝒜.R (j (D+1)) →+* F)
    (hπ : π ∈ 𝒜.centredPoints F (j (D+1))) (z : Fin M → F) (z' : Fin M' → F) (hz : ∀ a, ‖z a‖₊ ≤ ρ)
    (hz' : ∀ a, ‖z' a‖₊ ≤ ρ)
    (hrel : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z'
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) (LoD l)) = 0) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖evalWord mm (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f -
      evalWord mm (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f‖ ≤ θ := by
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₁ r) (W.N_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₂ r) (W.N_len r).2
  obtain ⟨-, hμn, hμρ⟩ := lastParameter_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  exact exists_uniform_norm_sub_le_lt_one 𝒜 hS₁ hS₂ hμn hμρ ρ hρ _ (PointExtension.comp_inclusion_mem_centredPoints 𝒜 (hT.hle D (by omega)) hπ) _
    (nnnorm_append_le z z' ρ hz hz') hS₁.h0t (norm_evalWord_nearRight_sub_nearLeft_lt_one 𝒜 hT S₀ hS₀ r LoD hLoD ρ hρ h π hπ z z' hz hz' hrel)
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end NearWordComparison

section NearWordValuationBound

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}
variable {W : WordRelations k v F n e M M' D} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
  {rm : ℝ≥0} {mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)}

theorem nnnorm_evalWord_near_sub_le_valuation (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (S₀ : Fin (M + M') → F)
    (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (r : Fin W.nr)
    (LoD : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j D))))
    (hLoD : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j D)))) (LoD l) = W.Lo r l)
    (x : K) (hx : x ∈ 𝒜.R (j 0)) (ϖb : K) (hϖb : IsSeenByPoints F 𝒜 (j (D+1)) ϖb) (ρb : ℝ≥0) (Sf : K → Finset K)
    (hMonicRelationWithDescents : HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) ϖb ρb Sf)
    (hτ : ρb < v (ν D none)) (hSf : ∀ ψ ∈ Sf (ν D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))) (π : 𝒜.R (j (D+1)) →+* F)
    (hπ : π ∈ 𝒜.centredPoints F (j (D+1))) (z : Fin M → F) (z' : Fin M' → F) (hz : ∀ a, ‖z a‖₊ ≤ ρ)
    (hz' : ∀ a, ‖z' a‖₊ ≤ ρ)
    (hrel : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z'
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) (LoD l)) = 0) :
    ‖evalWord mm (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)) ⟨x, hx⟩ -
      evalWord mm (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)) ⟨x, hx⟩‖₊ ≤ v ϖb := by
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₁ r) (W.N_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₂ r) (W.N_len r).2
  obtain ⟨hμ0, hμn, hμρ⟩ := lastParameter_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  obtain ⟨-, h1, h2, hνS, hxtop, -, -⟩ := hT.hlev D (by omega)
  have hν0 : ν D none ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)
  have hμ5 : IsSeenByPoints F 𝒜 (j (D+1)) (ν (D - 1) none / ν D none) :=
    hxtop _ (mem_chosenBelow_iff.2 ⟨D - 1, by have := hT.hD; omega, none, rfl⟩)
  obtain ⟨-, N, c, hSolutionBound, hdesc⟩ := hMonicRelationWithDescents
  obtain ⟨-, hR⟩ := hdesc (ν D none) hτ h2.le
  obtain ⟨f', hf'0, hf'e⟩ := hR (𝒜.R (j (D+1))) (𝒜.R_le _) (groundField_le_chartRing 𝒜 _) (fun ψ hψ => (hSf ψ hψ).1)
  have hD5 : 𝒜.R (j D) ≤ 𝒜.R (j (D+1)) := 𝒜.le_R _ _ (hT.hle D (by omega))
  set Lo5 := fun l => MvPolynomial.map (MvPolynomial.map (Subring.inclusion hD5)) (LoD l)
  have hLo5 : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j (D+1))))) (Lo5 l) = W.Lo r l :=
    fun l => by simp only [Lo5]; rw [map_inclusion_map_inclusion]; exact hLoD l
  have hdegs := fun l => degree_bounds_of_map_inclusion (𝒜.R_le (j (D+1))) (Lo5 l) (by rw [hLo5 l]; exact W.Lo_deg r l)
  have hρν : ρ * v (ν D none) ≤ 1 := (mul_le_mul_of_nonneg_left (hT.hrm D (by omega) none) ρ.2).trans hρ
  have key := nnnorm_append_sub_le_of_integral_relation 𝒜 hS₁ hS₂ hμn hμρ W.P₀ W.P₀_iso W.z₀ W.gauss W.q_pos (W.Lo r)
    (fun l d hd => (W.Lo_deg r l d hd).1) ⟨x, hx⟩ N c hSolutionBound (hT.hle D (by omega)) hνS hν0 hμ5 ϖb hϖb f' hf'0 hf'e
    Lo5 hLo5 (fun l => (hdegs l).1) (fun l => (hdegs l).2) ρ hρ hρν π hπ z z' hz hz' hrel h
  rw [← nnnorm_neg, neg_sub]
  exact key

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end NearWordValuationBound

section CloseOnChart

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}

theorem coeff_coeff_mem_of_forall_mem_support {R : Subring K} {M M' : ℕ} (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (h : ∀ d ∈ p.support, ∀ a ∈ (p.coeff d).support, (((p.coeff d).coeff a : v.integer) : K) ∈ R) :
    ∀ d a, (((p.coeff d).coeff a : v.integer) : K) ∈ R := by
  intro d a
  by_cases hd : d ∈ p.support
  · by_cases ha : a ∈ (p.coeff d).support
    · exact h d hd a ha
    · rw [MvPolynomial.notMem_support_iff.1 ha]; exact R.zero_mem
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp only [MvPolynomial.coeff_zero]; exact R.zero_mem

theorem isCloseOnChart_self (i : 𝒜.ι) (tt : Finset (𝒜.R i)) (θ' : ℝ≥0) (Q : 𝒜.R i →+* F) : IsCloseOnChart 𝒜 i tt θ' Q Q :=
  ⟨⟨0, zero_lt_one, fun f => by simp⟩, fun t _ => by simp, fun x hx => by simp⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end CloseOnChart

section InducedPointMaps

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}

open Classical in
theorem exists_induced_pointMaps_of_isTowerLevel (W : WordRelations k v F n e M M' D) (i : 𝒜.ι) (tt : Finset K) (θ' : ℝ≥0) (L : ℕ)
    (Ψ : ℕ → 𝒜.ι → Finset K) (hDL : D + 1 ≤ L) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) s₀)
    (S₀ : Fin (M + M') → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (ϖ : K) (hϖθ' : v ϖ ≤ θ')
    (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K) (Ψg : Finset K)
    (hj0 : j 0 = i) (hle : ∀ l, 𝒜.le (j l) (j (l+1)))
    (hlev : ∀ l < L, IsTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψ l (j l)))
    (hg : ∀ l < L, ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j (l+1)) ψ)
    (hLog : ∀ r l, ∀ d ∈ (W.Lo r l).support, ∀ a ∈ ((W.Lo r l).coeff d).support,
      ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ Ψg)
    (hϖg : ϖ ∈ Ψg) (hϖxg : ∀ x ∈ 𝒜.X i, ϖ * x ∈ Ψg)
    (hpk1 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ t ∈ tt, t ∈ 𝒜.R i → ∃ ρb Sf,
      HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P t -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P t) W.q (W.Lo r) ϖ ρb Sf ∧
      ρb < v (ν D none) ∧ ∀ ψ ∈ Sf (ν D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ)
    (hpk2 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ x ∈ 𝒜.X i, ∃ ρb Sf,
      HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) (ϖ * x) ρb Sf ∧
      ρb < v (ν D none) ∧ ∀ ψ ∈ Sf (ν D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ) :
    ∃ (ρ : ℝ≥0) (m : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)),
      1 < ρ ∧ (∀ a, IsInducedPointMap 𝒜 (W.ℓ a) L j ρ (m a)) ∧
      (∀ l < L, ∀ ψ ∈ Ψ l (j l), (v ψ ≤ 1 → ψ ∈ 𝒜.R (j (l+1))) ∧
        ∃ u ∈ 𝒜.R (j (l+1)), v u = 1 ∧ ∃ a : K → ℤ, ψ = u * ∏ y ∈ 𝒜.X (j (l+1)), y ^ a y) ∧
      (∀ r, ∀ Q ∈ 𝒜.extendablePoints F (j 0) (j D), ∀ z, (∀ a, ‖z a‖₊ ≤ ρ) → evalWord m (W.E₁ r) z Q = evalWord m (W.E₂ r) z Q) ∧
      ∃ Lo' : Fin W.nr → Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j (D+1)))),
        (∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j (D+1))))) (Lo' r l) = W.Lo r l) ∧
        ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))), ∀ π ∈ 𝒜.centredPoints F (j (D+1)), ∀ r z z', (∀ a, ‖z a‖₊ ≤ ρ) →
          (∀ a, ‖z' a‖₊ ≤ ρ) → (∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo' r l) = 0) →
          IsCloseOnChart 𝒜 (j 0) (tt.subtype _) θ' (evalWord m (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)))
            (evalWord m (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h))) := by
  classical
  have hL1 : 1 ≤ L := by omega
  set rm := maxValueBelow v ν L
  have hrm : ∀ l < L, ∀ o, v (ν l o) ≤ rm := fun l hl o => valuation_le_maxValueBelow (mem_chosenBelow_iff.2 ⟨l, hl, o, rfl⟩)
  have hrm1 : rm < 1 := (Finset.sup_lt_iff (by simp)).2 fun x hx => by
    obtain ⟨l', hl', o, rfl⟩ := mem_chosenBelow_iff.1 hx
    obtain ⟨-, h1, h2, -, -, h3, -⟩ := hlev l' hl'
    cases o with
    | none => exact h2
    | some a => exact (h3 a).2.1.trans h2
  have hrm0 : 0 < rm := by
    obtain ⟨-, h1, -⟩ := hlev 0 hL1
    exact lt_of_le_of_lt zero_le (lt_of_lt_of_le h1 (hrm 0 hL1 none))
  set ρ : ℝ≥0 := rm⁻¹
  have hρ1 : 1 < ρ := one_lt_inv₀ hrm0 |>.2 hrm1
  have hρrm : ρ * rm ≤ 1 := by rw [inv_mul_cancel₀ hrm0.ne']
  obtain ⟨mm, hm⟩ := exists_chartMaps_of_isTowerLevel 𝒜 W.ℓ W.P₀ W.P₀_iso s₀ hs₀ hL1 j (fun l _ => hle l) ν _ hlev rm hrm
  refine ⟨ρ, mm, hρ1, fun a l hl => ?_, fun l hl ψ hψ => (hlev l hl).2.2.2.2.2.2 ψ hψ, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, hlet, -⟩ := hlev l hl
    obtain ⟨-, -, ⟨hν, hνn, T, hT⟩, -⟩ := hlet a
    exact ⟨⟨_, hν⟩, T, hT, (mul_le_mul_of_nonneg_left (hrm l hl _) ρ.2).trans hρrm, hνn,
      fun h h' π hπ s hs => hm a l hl hν T hT ρ hρrm h h' π hπ s hs⟩
  · intro r Q hQ z hz
    rcases Nat.eq_zero_or_pos D with hD0 | hD1
    · subst hD0
      have h1 : W.E₁ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.E_len r).1; omega)
      have h2 : W.E₂ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.E_len r).2; omega)
      rw [h1, h2]
    · have hFT : IsExtensionTower 𝒜 W j ν (fun l => Ψ l (j l)) rm mm :=
        ⟨hD1, fun l _ => hle l, fun l hl => hlev l (by omega), fun l hl => hrm l (by omega),
          fun a l hl => hm a l (by omega)⟩
      exact evalWord_exactLeft_eq_exactRight 𝒜 hFT r ρ hρrm Q hQ z hz
  · rcases Nat.eq_zero_or_pos D with hD0 | hD1
    · subst hD0
      have hlift := fun r l => exists_map_inclusion_eq (𝒜.R_le (j (0 + 1))) (W.Lo r l)
        (coeff_coeff_mem_of_forall_mem_support _ fun d hd a ha => (hg 0 hL1 _ (hLog r l d hd a ha)).1)
      choose Lo' hLo' using hlift
      refine ⟨Lo', hLo', fun h π hπ r z z' hz hz' hrel => ?_⟩
      have h1 : W.N₁ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.N_len r).1; omega)
      have h2 : W.N₂ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.N_len r).2; omega)
      rw [h1, h2]
      exact isCloseOnChart_self 𝒜 _ _ _ _
    · have hFT : IsExtensionTower 𝒜 W j ν (fun l => Ψ l (j l)) rm mm :=
        ⟨hD1, fun l _ => hle l, fun l hl => hlev l (by omega), fun l hl => hrm l (by omega),
          fun a l hl => hm a l (by omega)⟩
      have hgD : ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j D) ψ := by
        have := hg (D - 1) (by omega); rwa [show D - 1 + 1 = D by omega] at this
      have hlift := fun r l => exists_map_inclusion_eq (𝒜.R_le (j D)) (W.Lo r l)
        (coeff_coeff_mem_of_forall_mem_support _ fun d hd a ha => (hgD _ (hLog r l d hd a ha)).1)
      choose LoD hLoD using hlift
      have hD5 : 𝒜.R (j D) ≤ 𝒜.R (j (D+1)) := 𝒜.le_R _ _ (hle D)
      refine ⟨fun r l => MvPolynomial.map (MvPolynomial.map (Subring.inclusion hD5)) (LoD r l),
        fun r l => by rw [map_inclusion_map_inclusion]; exact hLoD r l, fun h π hπ r z z' hz hz' hrel =>
        ⟨exists_lt_one_norm_evalWord_near_sub_le 𝒜 hFT S₀ hS₀ r (LoD r) (hLoD r) ρ hρrm h π hπ z z' hz hz' hrel,
          fun t ht => ?_, fun x hx => ?_⟩⟩
      · rw [Finset.mem_subtype] at ht
        have htR : (t : K) ∈ 𝒜.R i := hj0 ▸ t.2
        obtain ⟨ρb, Sf, hpack, hτ, hSf⟩ := hpk1 hD1 r t ht htR
        have hϖS : IsSeenByPoints F 𝒜 (j (D+1)) ϖ := hg D (by omega) ϖ hϖg
        exact (nnnorm_evalWord_near_sub_le_valuation 𝒜 hFT S₀ hS₀ r (LoD r) (hLoD r) t t.2 ϖ hϖS ρb Sf hpack hτ hSf ρ hρrm h π hπ
          z z' hz hz' hrel).trans hϖθ'
      · have hxi : x ∈ 𝒜.X i := hj0 ▸ hx
        obtain ⟨ρb, Sf, hpack, hτ, hSf⟩ := hpk2 hD1 r x hxi
        have hϖS : IsSeenByPoints F 𝒜 (j (D+1)) (ϖ * x) := hg D (by omega) _ (hϖxg x hxi)
        have := nnnorm_evalWord_near_sub_le_valuation 𝒜 hFT S₀ hS₀ r (LoD r) (hLoD r) x (𝒜.X_mem (j 0) x hx).1 (ϖ * x) hϖS ρb Sf hpack
          hτ hSf ρ hρrm h π hπ z z' hz hz' hrel
        calc _ ≤ v (ϖ * x) := this
          _ = v ϖ * v x := map_mul _ _ _
          _ ≤ θ' * v x := mul_le_mul_of_nonneg_right hϖθ' zero_le

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end InducedPointMaps
