module

public import Desingularization.LogResolution.StableChartRefinement.TowerExistence
public import Desingularization.LogResolution.StableChartRefinement.LetterWordRelations

@[expose] public section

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

section ExtensionTower

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}

structure IsExtensionTower (W : WordRelations k v F n e M M' D) (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K)
    (Ψe : ℕ → Finset K) (rm : ℝ≥0) (mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)) : Prop where
  hD : 1 ≤ D
  hle : ∀ l < D + 1, 𝒜.le (j l) (j (l+1))
  hlev : ∀ l < D + 1, IsTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l)
  hrm : ∀ l < D + 1, ∀ o, v (ν l o) ≤ rm
  hm : ∀ a : Fin n, ∀ l < D + 1, ∀ (hν : ν l (some a) ∈ 𝒜.R (j (l+1)))
      (T : (MvPolynomial (Fin e) (𝒜.R (j (l+1))) →+* F) → (𝒜.R (j l) →+* F)),
      IsLetterExtension 𝒜 (W.ℓ a) (j l) (j (l+1)) ⟨_, hν⟩ T → ∀ ρ : ℝ≥0, ρ * rm ≤ 1 →
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s' : Fin e → F, (∀ b, ‖s' b‖₊ ≤ ρ) →
        mm a s' (π.comp (Subring.inclusion h)) = (T (Desingularization.HenselianFunctions.evalPoint π fun b => π ⟨_, hν⟩ * s' b)).comp (Subring.inclusion h')

variable {W : WordRelations k v F n e M M' D} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
  {rm : ℝ≥0} {mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)}

theorem exists_chainState (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) {m : ℕ} (S₀ : Fin m → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀)
    (w : LetterWord n e m) (hw : w.length ≤ D) :
    ∃ (hμ : ν (D - 1) none ∈ 𝒜.R (j D)) (jc : 𝒜.ι) (Y : Finset K) (Pt : _) (U : _),
      ChainState (F := F) 𝒜 (j 0) (j D) m (ν (D - 1) none) hμ rm Y jc Pt
        (fun P z => evalWord (fun i s Q => (W.ℓ i).act Q s) w z P) U (fun z Q => evalWord mm w z Q) := by
  have hle : ∀ l < D, 𝒜.le (j l) (j (l+1)) := fun l hl => hT.hle l (by omega)
  have hlev : ∀ l < D, IsTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l) :=
    fun l hl => hT.hlev l (by omega)
  obtain ⟨hμ, -⟩ := lastParameter_mem_and_ne_zero 𝒜 hT.hD hlev
  obtain ⟨Pt, U, hS⟩ := exists_chainState_evalWord 𝒜 W.ℓ W.P₀ W.P₀_iso hT.hD j hle ν Ψe hlev rm (fun l hl o => hT.hrm l (by omega) o)
    mm (fun a l hl => hT.hm a l (by omega)) S₀ hS₀ hμ w (D - w.length) (by omega)
  exact ⟨hμ, _, _, Pt, U, hS⟩

theorem lastParameter_ne_zero_and_nnnorm_eq_valuation (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (hμ : ν (D - 1) none ∈ 𝒜.R (j D)) :
    ν (D - 1) none ≠ 0 ∧ (∀ π ∈ 𝒜.centredPoints F (j D), ‖π ⟨_, hμ⟩‖₊ = v (ν (D - 1) none)) ∧ v (ν (D - 1) none) ≤ rm := by
  obtain ⟨-, h1, -, hS, -⟩ := hT.hlev (D - 1) (by have := hT.hD; omega)
  have hS' : IsSeenByPoints F 𝒜 (j D) (ν (D - 1) none) := (show D - 1 + 1 = D by have := hT.hD; omega) ▸ hS
  refine ⟨fun h => ?_, fun π hπ => hS'.2 π hπ, hT.hrm _ (by have := hT.hD; omega) none⟩
  rw [h, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)

theorem evalWord_exactLeft_eq_exactRight (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (r : Fin W.ne) (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) :
    ∀ Q ∈ 𝒜.extendablePoints F (j 0) (j D), ∀ z : Fin M → F, (∀ a, ‖z a‖₊ ≤ ρ) →
      evalWord mm (W.E₁ r) z Q = evalWord mm (W.E₂ r) z Q := by
  rintro _ ⟨h, π, hπ, rfl⟩ z hz
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_chainState 𝒜 hT W.z₀ W.gauss (W.E₁ r) (W.E_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_chainState 𝒜 hT W.z₀ W.gauss (W.E₂ r) (W.E_len r).2
  obtain ⟨hμ0, hμn, hμρ⟩ := lastParameter_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  exact eq_of_eq_at_isGaussPoint 𝒜 hS₁ hS₂ hμ0 hμn hμρ W.P₀ W.P₀_iso W.z₀ W.gauss
    (W.E_eq r W.P₀ W.z₀ W.P₀_iso W.gauss.1) ρ hρ π hπ z hz h

theorem map_inclusion_map_inclusion {R₁ R₂ : Subring K} (h₁₂ : R₁ ≤ R₂) (h₂ : R₂ ≤ v.integer) {M M' : ℕ}
    (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) R₁)) :
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion h₂))
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion h₁₂)) p) =
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion (h₁₂.trans h₂))) p := by
  have hAB : ((MvPolynomial.map (Subring.inclusion h₂)).comp (MvPolynomial.map (Subring.inclusion h₁₂)) :
      MvPolynomial (Fin M) R₁ →+* MvPolynomial (Fin M) v.integer) =
      MvPolynomial.map (Subring.inclusion (h₁₂.trans h₂)) := by
    apply RingHom.ext; intro r; rw [RingHom.comp_apply, MvPolynomial.map_map]; rfl
  rw [MvPolynomial.map_map, hAB]

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem eval₂_map_inclusion {R₁ R₂ : Subring K} (h₁₂ : R₁ ≤ R₂) {M M' : ℕ} (π : R₂ →+* F) (z : Fin M → F) (z' : Fin M' → F)
    (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) R₁)) :
    MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (MvPolynomial.map (MvPolynomial.map (Subring.inclusion h₁₂)) p) =
      MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion h₁₂)) z) z' p := by
  rw [eval₂_map, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map]

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ExtensionTower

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
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact R.zero_mem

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
