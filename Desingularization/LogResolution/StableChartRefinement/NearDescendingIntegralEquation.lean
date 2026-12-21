import Desingularization.LogResolution.StableChartRefinement.TowerExistence
import Desingularization.LogResolution.StableChartRefinement.LetterWordRelations

section WordEvaluationAppend

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

theorem evalWord_append {X F : Type*} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X) (w : LetterWord n e M)
    (a : Fin n × (Fin e → Fin M → ℤ)) (z : Fin M → F) (Q : X) :
    evalWord act (w ++ [a]) z Q = act a.1 (fun i => ∑ m, ((a.2 i m : ℤ) : F) * z m) (evalWord act w z Q) := by
  simp [evalWord, List.foldl_append]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {e n : ℕ}

theorem le_of_forall_le_succ {j : ℕ → 𝒜.ι} {N : ℕ} (hle : ∀ l < N, 𝒜.le (j l) (j (l+1))) :
    ∀ a b, a ≤ b → b ≤ N → 𝒜.le (j a) (j b) := by
  intro a b hab hbN
  induction b, hab using Nat.le_induction with
  | base => exact 𝒜.le_refl _
  | succ b _ ih => exact 𝒜.le_trans _ _ _ (ih (by omega)) (hle b (by omega))

theorem chosenBelow_mem_chartRing {ℓ : Fin n → ParametrizedPointMap k v F e} {j : ℕ → 𝒜.ι} {D : ℕ} (hle : ∀ l < D, 𝒜.le (j l) (j (l+1)))
    {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
    (hlev : ∀ l < D, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l)) :
    ∀ l ≤ D, ∀ x ∈ chosenBelow ν l, x ∈ 𝒜.R (j l) := by
  intro l hl x hx
  obtain ⟨l', hl', o, rfl⟩ := mem_chosenBelow_iff.1 hx
  have hm : ν l' o ∈ 𝒜.R (j (l' + 1)) := by
    obtain ⟨-, -, -, ⟨h1, -⟩, -, hlet, -⟩ := hlev l' (by omega)
    cases o with
    | none => exact h1
    | some a => exact (hlet a).2.2.1.1
  exact 𝒜.le_R _ _ (le_of_forall_le_succ 𝒜 hle _ _ (by omega) hl) hm

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end WordEvaluationAppend

section ChainStateWordEvaluation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {e n : ℕ}

theorem exists_chainState_evalWord (ℓ : Fin n → ParametrizedPointMap k v F e) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) {D m : ℕ} (hD : 1 ≤ D)
    (j : ℕ → 𝒜.ι) (hle : ∀ l < D, 𝒜.le (j l) (j (l+1))) (ν : ℕ → Option (Fin n) → K) (Ψe : ℕ → Finset K)
    (hlev : ∀ l < D, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l))
    (rm : ℝ≥0) (hrm : ∀ l < D, ∀ o, v (ν l o) ≤ rm)
    (mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F))
    (hm : ∀ a : Fin n, ∀ l < D, ∀ (hν : ν l (some a) ∈ 𝒜.R (j (l+1)))
      (T : (MvPolynomial (Fin e) (𝒜.R (j (l+1))) →+* F) → (𝒜.R (j l) →+* F)),
      IsLetterExtension 𝒜 (ℓ a) (j l) (j (l+1)) ⟨_, hν⟩ T → ∀ ρ : ℝ≥0, ρ * rm ≤ 1 →
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s' : Fin e → F, (∀ b, ‖s' b‖₊ ≤ ρ) →
        mm a s' (π.comp (Subring.inclusion h)) = (T (Desingularization.HenselianFunctions.evalPoint π fun b => π ⟨_, hν⟩ * s' b)).comp (Subring.inclusion h'))
    (S₀ : Fin m → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) S₀) (hμ : ν (D - 1) none ∈ 𝒜.R (j D)) :
    ∀ (w : LetterWord n e m) (l : ℕ), w.length + l = D → ∃ Pt U, ChainState (F := F) 𝒜 (j 0) (j D) m (ν (D - 1) none) hμ rm
      (chosenBelow ν l) (j l) Pt (fun P z => evalWord (fun i s Q => (ℓ i).act Q s) w z P) U
      (fun z Q => evalWord mm w z Q) := by
  have hD1 : D - 1 + 1 = D := by omega
  obtain ⟨-, -, -, hSeen, hxtop, hlet, -⟩ := hlev (D - 1) (by omega)
  have hμS : IsSeenByPoints F 𝒜 (j D) (ν (D - 1) none) := hD1 ▸ hSeen
  have hμn : ∀ π ∈ 𝒜.centredPoints F (j D), ‖π ⟨ν (D - 1) none, hμ⟩‖₊ = v (ν (D - 1) none) :=
    fun π hπ => hμS.2 π hπ
  have hμ0 : ν (D - 1) none ≠ 0 := by
    obtain ⟨-, h1, -⟩ := hlev (D - 1) (by omega)
    intro h; rw [h, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)
  have hμρ : v (ν (D - 1) none) ≤ rm := hrm _ (by omega) none
  have hrat : ∀ l < D, ∀ a, ν l (some a) / ν (D - 1) none ∈ 𝒜.R (j D) := by
    intro l hl a
    rcases Nat.lt_or_ge l (D - 1) with h | h
    · have hx : ν l (some a) ∈ chosenBelow ν (D - 1) := mem_chosenBelow_iff.2 ⟨l, h, some a, rfl⟩
      have := (hxtop _ hx).1
      rwa [hD1] at this
    · have hl' : l = D - 1 := by omega
      subst hl'
      have := ((hlet a).2.2.2.2.2).1
      rwa [hD1] at this
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro l hl
    obtain rfl : l = D := by simpa using hl
    exact ⟨_, _, chainState_nil 𝒜 (j 0) (j l) (𝒜.le_R _ _ (le_of_forall_le_succ 𝒜 hle 0 l (by omega) le_rfl)) m _ hμ rm (chosenBelow ν l)
      (chosenBelow_mem_chartRing 𝒜 hle hlev l le_rfl)⟩
  | append_singleton w a ih =>
    intro l hl
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨Pt, U, hS⟩ := ih (l + 1) (by omega)
    have hlD : l < D := by omega
    obtain ⟨-, -, -, -, -, hlet', -⟩ := hlev l hlD
    obtain ⟨-, -, ⟨hνc, -, T, hT⟩, hLD, -, -⟩ := hlet' a.1
    have hY' : ∀ x ∈ chosenBelow ν l, x ∈ chosenBelow ν (l + 1) ∧ x ∈ 𝒜.R (j l) ∧ UnitDescendsToChart 𝒜.gr (ℓ a.1) (𝒜.R (j (l + 1))) x (ν l (some a.1)) :=
      fun x hx => ⟨by obtain ⟨l', hl', o, rfl⟩ := mem_chosenBelow_iff.1 hx; exact mem_chosenBelow_iff.2 ⟨l', by omega, o, rfl⟩,
        chosenBelow_mem_chartRing 𝒜 hle hlev l hlD.le x hx, hLD x hx⟩
    have h0n : 𝒜.R (j 0) ≤ 𝒜.R (j l) := 𝒜.le_R _ _ (le_of_forall_le_succ 𝒜 hle 0 l (by omega) (by omega))
    obtain ⟨Pt', U', hS'⟩ := exists_chainState_cons 𝒜 hS hμ0 hμn hμρ P₀ hP₀ S₀ hS₀ (ℓ a.1) h0n hνc hT
      (mem_chosenBelow_iff.2 ⟨l, by omega, some a.1, rfl⟩) (hrat l hlD a.1) a.2 (chosenBelow ν l) hY' (mm a.1)
      (fun ρ hρ π hπ s' hs' => hm a.1 l hlD hνc T hT ρ hρ _ _ π hπ s' hs')
    refine ⟨Pt', U', ?_⟩
    have e1 : (fun P z => (ℓ a.1).act (evalWord (fun i s Q => (ℓ i).act Q s) w z P)
        fun i => ∑ l, ((a.2 i l : ℤ) : F) * z l) =
        (fun P z => evalWord (fun i s Q => (ℓ i).act Q s) (w ++ [a]) z P) := by
      funext P z; rw [evalWord_append]
    have e2 : (fun z Q => mm a.1 (fun i => ∑ l, ((a.2 i l : ℤ) : F) * z l) (evalWord mm w z Q)) =
        (fun z Q => evalWord mm (w ++ [a]) z Q) := by
      funext z Q; rw [evalWord_append]
    rw [← e1, ← e2]
    exact hS'

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChainStateWordEvaluation

section DescendingIntegralEquation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

def HasDescendingIntegralEquation (γg : Subfield K) {M M' : ℕ} (val : (K →ₐ[k] F) → (Fin (M + M') → F) → F) (q : ℕ)
    (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer)) (ϖ : K) (ρb : ℝ≥0)
    (Sf : K → Finset K) : Prop :=
  ρb < 1 ∧ ∃ (N : ℕ) (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F),
    (∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) → ∀ z' : Fin M' → F,
      (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) →
      val P (Fin.append z z') ^ N + ∑ j : Fin N, c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) * val P (Fin.append z z') ^ (j : ℕ) = 0) ∧
    ∀ ν'' : K, ρb < v ν'' → v ν'' ≤ 1 → (∀ r ∈ Sf ν'', v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → γg.toSubring ≤ R → (↑(Sf ν'') : Set K) ⊆ R →
        ∃ f' : Fin N → (MvPolynomial (Fin M) R →+* F) → F, (∀ j, IsPresentedFunctionWithResidue (groundPolynomial γg R M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) (f' j) 0) ∧
          ∀ (j : Fin N) (P : K →ₐ[k] F) (z : Fin M → F), IsIsometricPoint v P → (∀ i, ‖z i‖ ≤ 1) →
            c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) = P (ϖ ^ (N - j)) * f' j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun i => P ν'' * z i)

variable (𝒜 : ChartAtlas k K v)
variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem hasDescendingIntegralEquation_of_chainState (hS₁ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (hμ0 : μ ≠ 0)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F) (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) z₀)
    {q : ℕ} (hq : 0 < q)
    (LoA : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R jt)))
    (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (hLo : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le jt))) (LoA l) = LoV l)
    (hdeg : ∀ l, ∀ d ∈ (LoA l).support, d.degree < q)
    (hdegV : ∀ l, ∀ d ∈ (LoV l).support, d.degree < q)
    (hd : ∀ l, ∀ d ∈ (LoA l).support, ∀ a ∈ ((LoA l).coeff d).support, a.degree + d.degree ≤ q)
    (b : 𝒜.R j0) (θb : ℝ≥0) (ϖ : K) (hϖ1 : v ϖ ≤ 1) (hθϖ : θb < v ϖ) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1)
    (hiso : ∀ z' : Fin M' → F, (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) z' (LoV l) = 0) →
      ‖Pk₁ P₀ (Fin.append z₀ z') b - Pk₂ P₀ (Fin.append z₀ z') b‖₊ ≤ θb) :
    ∃ ρb Sf, HasDescendingIntegralEquation 𝒜.gr (fun P Z => Pk₁ P Z b - Pk₂ P Z b) q LoV ϖ ρb Sf := by
  classical
  obtain ⟨N, c, hc, hK2, hSolutionBound⟩ := exists_monic_equation_of_chainState 𝒜 hS₁ hS₂ hμ0 P₀ hP₀ z₀ hz₀.1 hq LoA LoV hLo hdeg hdegV hd b θb hiso
  obtain ⟨ρb, hρb, hk⟩ := exists_descended_coeffs_of_nnnorm_le_pow (valuation_eq_one_of_mem_groundField 𝒜 jt) c hc P₀ hP₀ z₀ hz₀ θb hK2 ϖ hϖ1 hθϖ hr
  refine ⟨ρb, fun ν'' => if h : ρb < v ν'' ∧ v ν'' ≤ 1 then Classical.choose (hk ν'' h.1 h.2) else ∅,
    hρb, N, c, hSolutionBound, fun ν'' h1 h2 => ?_⟩
  have hh : ρb < v ν'' ∧ v ν'' ≤ 1 := ⟨h1, h2⟩
  simp only [dif_pos hh]
  exact Classical.choose_spec (hk ν'' h1 h2)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end DescendingIntegralEquation

section TowerLevelChartMaps

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {e n : ℕ}

theorem exists_chartMaps_of_isTowerLevel (ℓ : Fin n → ParametrizedPointMap k v F e) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ → 𝒜.ι) (hle : ∀ l < N, 𝒜.le (j l) (j (l+1))) (ν : ℕ → Option (Fin n) → K) (Ψe : ℕ → Finset K)
    (hlev : ∀ l < N, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l))
    (rm : ℝ≥0) (hrm : ∀ l < N, ∀ o, v (ν l o) ≤ rm) :
    ∃ mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F),
      ∀ a : Fin n, ∀ l < N, ∀ (hν : ν l (some a) ∈ 𝒜.R (j (l+1)))
      (T : (MvPolynomial (Fin e) (𝒜.R (j (l+1))) →+* F) → (𝒜.R (j l) →+* F)),
      IsLetterExtension 𝒜 (ℓ a) (j l) (j (l+1)) ⟨_, hν⟩ T → ∀ ρ : ℝ≥0, ρ * rm ≤ 1 →
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s' : Fin e → F, (∀ b, ‖s' b‖₊ ≤ ρ) →
        mm a s' (π.comp (Subring.inclusion h)) = (T (Desingularization.HenselianFunctions.evalPoint π fun b => π ⟨_, hν⟩ * s' b)).comp (Subring.inclusion h') := by
  have hE0 : ∀ a, ∃ (h : ν 0 (some a) ∈ 𝒜.R (j (0 + 1)))
      (T0 : (MvPolynomial (Fin e) (𝒜.R (j (0 + 1))) →+* F) → (𝒜.R (j 0) →+* F)),
      IsLetterExtension 𝒜 (ℓ a) (j 0) (j (0 + 1)) ⟨_, h⟩ T0 := fun a => by
    obtain ⟨-, -, -, -, -, hlet, -⟩ := hlev 0 hN
    obtain ⟨-, -, ⟨h, -, T, hT⟩, -⟩ := hlet a
    exact ⟨h, T, hT⟩
  choose h0m T0 hT0 using hE0
  refine ⟨fun a => baseChartExtension 𝒜 (𝒜.le_R (j 0) (j (0 + 1)) (hle 0 hN)) ⟨ν 0 (some a), h0m a⟩ (T0 a), ?_⟩
  intro a l hl hν T hT ρ hρ h h' π hπ s' hs'
  obtain ⟨-, -, -, -, -, hlet, -⟩ := hlev l hl
  obtain ⟨h1, -, ⟨hνm', hνn, -⟩, -, hxs, -⟩ := hlet a
  have hνl0 : ν l (some a) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)
  have hrat : ν 0 (some a) / ν l (some a) ∈ 𝒜.R (j (l+1)) := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0; rw [div_self hνl0]; exact (𝒜.R (j (0+1))).one_mem
    · exact (hxs _ (mem_chosenBelow_iff.2 ⟨0, hl0, some a, rfl⟩)).1
  have hρ' : ρ * v (ν l (some a)) ≤ 1 := (mul_le_mul_of_nonneg_left (hrm l hl _) ρ.2).trans hρ
  exact baseChartExtension_eq_of_isLetterExtension_above 𝒜 (ℓ a) (hle 0 hN) h' (le_of_forall_le_succ 𝒜 hle 1 (l+1) (by omega) (by omega)) (h0m a) (hT0 a) hν hT
    (fun π hπ => hνn π hπ) hνl0 hrat ρ hρ' P₀ hP₀ s₀ hs₀ h π hπ s' hs'

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem exists_map_inclusion_eq {R : Subring K} (hR : R ≤ v.integer) {M M' : ℕ}
    (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (h : ∀ d a, (((p.coeff d).coeff a : v.integer) : K) ∈ R) :
    ∃ p' : MvPolynomial (Fin M') (MvPolynomial (Fin M) R),
      MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p' = p := by
  have : p ∈ Set.range (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR) :
      MvPolynomial (Fin M) R →+* MvPolynomial (Fin M) v.integer)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [Set.mem_range, ← Set.mem_range, mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, h d a⟩, rfl⟩
  obtain ⟨p', hp'⟩ := this
  exact ⟨p', hp'⟩

theorem degree_bounds_of_map_inclusion {R : Subring K} (hR : R ≤ v.integer) {M M' q : ℕ}
    (p' : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (h : ∀ d ∈ (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p').support,
      d.degree < q ∧ ((MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p').coeff d).totalDegree + d.degree ≤ q) :
    (∀ d ∈ p'.support, d.degree < q) ∧ ∀ d ∈ p'.support, ∀ a ∈ (p'.coeff d).support, a.degree + d.degree ≤ q := by
  have hinj : Function.Injective (Subring.inclusion hR) := Subring.inclusion_injective hR
  have hinj' : Function.Injective (MvPolynomial.map (σ := Fin M) (Subring.inclusion hR)) := map_injective _ hinj
  have hs : (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p').support = p'.support :=
    support_map_of_injective _ hinj'
  refine ⟨fun d hd => (h d (hs ▸ hd)).1, fun d hd a ha => ?_⟩
  have h2 := (h d (hs ▸ hd)).2
  rw [coeff_map] at h2
  have h3 : a ∈ (MvPolynomial.map (Subring.inclusion hR) (p'.coeff d)).support := by
    rw [support_map_of_injective _ hinj]; exact ha
  have h4 := le_totalDegree h3
  have h5 : a.degree = a.sum fun _ e => e := by
    rw [Finsupp.degree]; rfl
  omega

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end TowerLevelChartMaps

section NearDescendingIntegralEquation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}

theorem lastParameter_mem_and_ne_zero {ℓ : Fin n → ParametrizedPointMap k v F e} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
    (hD : 1 ≤ D) (hlev : ∀ l < D, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l)) :
    ν (D - 1) none ∈ 𝒜.R (j D) ∧ ν (D - 1) none ≠ 0 := by
  obtain ⟨-, h1, -, ⟨hm, -⟩, -⟩ := hlev (D - 1) (by omega)
  refine ⟨by rwa [show D - 1 + 1 = D by omega] at hm, fun h => ?_⟩
  rw [h, map_zero] at h1
  exact absurd h1 (not_lt.2 zero_le)

theorem exists_hasDescendingIntegralEquation_near (W : WordRelations k v F n e M M' D) (hD : 1 ≤ D) (hr0 : ∃ r : K, r ≠ 0 ∧ v r < 1)
    {i : 𝒜.ι} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {jA : ℕ → 𝒜.ι} {νA : ℕ → Option (Fin n) → K}
    (hA : IsTower F 𝒜 W.ℓ Ψg Ψ i D jA νA) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) s₀)
    (S₀ : Fin (M + M') → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀)
    (hLoD : ∀ r l d a, ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ 𝒜.R (jA D)) :
    ∀ (r : Fin W.nr) (x : K), x ∈ 𝒜.R i → ∀ (θb : ℝ≥0) (ϖb : K), W.θ * v x ≤ θb → θb < v ϖb → v ϖb ≤ 1 →
      ∃ ρb Sf, HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) ϖb ρb Sf := by
  intro r x hx θb ϖb hθb hθϖ hϖ1
  have hle : ∀ l < D, 𝒜.le (jA l) (jA (l+1)) := fun l hl => (hA.2 l hl).1.1
  have hlev : ∀ l < D, IsTowerLevel F 𝒜 W.ℓ (jA l) (jA (l+1)) (νA l) (chosenBelow νA l) (maxValueBelow v νA l) (Ψ l (jA l)) :=
    fun l hl => (hA.2 l hl).1
  have hrm : ∀ l < D, ∀ o, v (νA l o) ≤ maxValueBelow v νA D := fun l hl o => valuation_le_maxValueBelow (mem_chosenBelow_iff.2 ⟨l, hl, o, rfl⟩)
  obtain ⟨mm, hm⟩ := exists_chartMaps_of_isTowerLevel 𝒜 W.ℓ W.P₀ W.P₀_iso s₀ hs₀ hD jA hle νA _ hlev _ hrm
  obtain ⟨hμ, hμ0⟩ := lastParameter_mem_and_ne_zero 𝒜 hD hlev
  obtain ⟨Pt₁, U₁, hS₁⟩ := exists_chainState_evalWord 𝒜 W.ℓ W.P₀ W.P₀_iso hD jA hle νA _ hlev _ hrm mm hm S₀ hS₀ hμ (W.N₁ r)
    (D - (W.N₁ r).length) (by have := (W.N_len r).1; omega)
  obtain ⟨Pt₂, U₂, hS₂⟩ := exists_chainState_evalWord 𝒜 W.ℓ W.P₀ W.P₀_iso hD jA hle νA _ hlev _ hrm mm hm S₀ hS₀ hμ (W.N₂ r)
    (D - (W.N₂ r).length) (by have := (W.N_len r).2; omega)
  have hlift := fun l => exists_map_inclusion_eq (𝒜.R_le (jA D)) (W.Lo r l) (hLoD r l)
  choose LoA hLoA using hlift
  have hdegs := fun l => degree_bounds_of_map_inclusion (𝒜.R_le (jA D)) (LoA l) (by rw [hLoA l]; exact W.Lo_deg r l)
  have hxA : x ∈ 𝒜.R (jA 0) := by rw [hA.1]; exact hx
  exact hasDescendingIntegralEquation_of_chainState 𝒜 hS₁ hS₂ hμ0 W.P₀ W.P₀_iso W.z₀ W.gauss W.q_pos LoA (W.Lo r) hLoA
    (fun l => (hdegs l).1) (fun l d hd => (W.Lo_deg r l d hd).1) (fun l => (hdegs l).2) ⟨x, hxA⟩ θb ϖb hϖ1 hθϖ hr0
    (fun z' hz' => (W.near r z' hz' x).trans hθb)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end NearDescendingIntegralEquation
