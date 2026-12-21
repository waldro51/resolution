module

public import Desingularization.LogResolution.StableChartRefinement.EventuallyOnCharts

@[expose] public section

section NearAutomorphisms

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

theorem isNear_symm {P Q : K →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (hQ : PreservesValuation (normValuation Ω) Q) (h : IsNear P Q) :
    IsNear Q P := by
  obtain ⟨θ, hθ, hf⟩ := h
  refine ⟨θ, hθ, fun f => ?_⟩
  have h1 : ‖P f‖ = ‖Q f‖ := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) ((hP f).trans (hQ f).symm)
    simpa using this
  rw [norm_sub_rev, ← h1]
  exact hf f

theorem preservesValuation_act (hT : ShiftLetterData k Ω p K a FF Θ Θi) {P : K →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) : PreservesValuation (normValuation Ω) (Θ.act P s) := by
  intro f
  by_cases hf : f = 0
  · subst hf
    simp
  · have h := hT.gr.1 P s (fun g => hP g) hs f hf
    have hn : ‖Θ.act P s f‖ = ‖P f‖ := by
      have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (x := Θ.act P s f - P f) (y := P f) (ne_of_lt h)
      rw [sub_add_cancel] at h2
      rw [h2, max_eq_right h.le]
    rw [← hP f]
    exact Subtype.ext hn

theorem isNear_act_zero (hT : ShiftLetterData k Ω p K a FF Θ Θi) : ∀ P, PreservesValuation (normValuation Ω) P → IsNear P (Θ.act P 0) := by
  intro P hP
  have h0 : ∀ i, ‖(0 : Fin e → Ω) i‖ ≤ 1 := fun i => by simp
  have hQ := preservesValuation_act hT hP h0
  have hQ2 := preservesValuation_act hT hQ h0
  have hadd := hT.add P 0 0 hP h0 h0
  rw [add_zero] at hadd
  have hc := (hT.cont _ _ 0 0 hQ2 hadd h0 (fun i => by simp)).2
  rw [(hT.inv _ 0 hQ h0).1, (hT.inv _ 0 hP h0).1] at hc
  exact isNear_symm hQ hP hc

end DominatingCharts
end Desingularization.LogResolution.PushedBall

end NearAutomorphisms

section ChartTowerOfPointTower

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

noncomputable def towerOfChartPointTower (X₀ : ChartPointTower k Ω p K a FF ℓA Θ Θi C₁) (hT : ShiftLetterData k Ω p K a FF Θ Θi)
    (hθ : X₀.θ < C₁.infLogJacobianNorm ^ 4) (hV : IsValuedFunctionFieldOverGround κg K) (hF : IsFull (normValuation Ω) K) (hG₁ : C₁.IsCenterOfFiniteType κg)
    (hgA : ∀ l, (ℓA l).gr = groundComapSubfield κg K)
    (C₂ C₃ C₄ : ValuationChart (normValuation Ω) K) (hC₂ : X₀.Ctop.IsDominatedBy C₂) (ρ ρA : ℝ≥0) (hρ : 1 < ρ) (hρX : ρ ≤ X₀.ρ)
    (hρA : ρA ≤ X₀.ρ) (νA ν₂ : centerSubring C₂) (ν₃ : centerSubring C₃) (ν₄ : centerSubring C₄) (hνA : ρA * ‖((νA : K) : Ω)‖₊ ≤ 1)
    (hν : ρ * ‖((ν₂ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₃ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₄ : K) : Ω)‖₊ ≤ 1)
    (T₂ : Bool → (MvPolynomial (Fin e) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω))
    (T₃ : Bool → (MvPolynomial (Fin e) (centerSubring C₃) →+* Ω) → (centerSubring C₂ →+* Ω))
    (T₄ : (MvPolynomial (Fin e) (centerSubring C₄) →+* Ω) → (centerSubring C₃ →+* Ω))
    (TA : Fin nA → (MvPolynomial (Fin 1) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω))
    (h₂ : ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₁ C₂ ν₂ (T₂ b))
    (h₃ : ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₂ C₃ ν₃ (T₃ b))
    (h₄ : IsHenselianLetterExtension Θ C₃ C₄ ν₄ T₄) (hA : ∀ l, IsHenselianLetterExtension (ℓA l) C₁ C₂ νA (TA l))
    (ratio : ((ν₂ : K) : Ω) / ((ν₃ : K) : Ω) ∈ C₃.R ∧ ((ν₃ : K) : Ω) / ((ν₄ : K) : Ω) ∈ C₄.R)
    (hmeq : ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C₂ a) (h₁ : C₁.R ≤ centerSubalgebraSupAdjoin C₁ a) (h₂ : C₂.R ≤ centerSubalgebraSupAdjoin C₂ a) π, IsCentredPoint (centerSubalgebraSupAdjoin C₂ a) C₂.x π →
      (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → restrictToCenterSubring C₁ h₁ (X₀.mΘ b s (π.comp (Subalgebra.inclusion h))) =
        T₂ b (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C₂ h₂ π) fun i => restrictToCenterSubring C₂ h₂ π ν₂ * s i)) ∧
      ∀ l c, ‖c‖₊ ≤ ρA → restrictToCenterSubring C₁ h₁ (X₀.mA l c (π.comp (Subalgebra.inclusion h))) =
        TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C₂ h₂ π) fun _ => restrictToCenterSubring C₂ h₂ π νA * c)) :
    ChartTower p K a FF ℓA where
  e := e
  Θ := Θ
  Θi := Θi
  C₁ := C₁
  C₂ := C₂
  C₃ := C₃
  C₄ := C₄
  ρ := ρ
  ρ_gt := hρ
  ρA := ρA
  νA := νA
  νA_le := hνA
  ν₂ := ν₂
  ν₃ := ν₃
  ν₄ := ν₄
  ν_le := hν
  T₂ := T₂
  T₃ := T₃
  T₄ := T₄
  TA := TA
  h₂ := h₂
  h₃ := h₃
  h₄ := h₄
  hA := hA
  ratio := ratio
  notNull := hT.notNull K.val (fun _ => rfl)
  zero := isNear_act_zero hT
  g_mem := fun t f hf => ⟨localHenselization_centerSubalgebraAdjoin_mono hC₂ a (X₀.g_mem t f hf).1, localHenselization_centerSubalgebraAdjoin_mono hC₂ a (X₀.g_mem t f hf).2⟩
  θ := X₀.θ
  θ_lt := hθ
  Lev := X₀.Lev
  lev_anti := X₀.lev_anti
  lev_pt := X₀.lev_pt
  lev_top := fun h π hπ => X₀.lev_top C₂ hC₂ h π hπ
  mΘ := X₀.mΘ
  mφ := X₀.mφ
  mA := X₀.mA
  m_lev := fun l hl Q hQ => ⟨fun b s hs => (X₀.m_lev l hl Q hQ).1 b s (fun i => (hs i).trans hρX),
    (X₀.m_lev l hl Q hQ).2.1, fun l' c hc => (X₀.m_lev l hl Q hQ).2.2 l' c (hc.trans hρA)⟩
  moves_apply_eq_of_mem_pointLevel_one := fun Q hQ i f hf => ⟨fun b s hs => (X₀.moves_apply_generator_eq Q hQ i f hf).1 b s (fun i => (hs i).trans hρX),
    (X₀.moves_apply_generator_eq Q hQ i f hf).2.1, fun l' c hc => (X₀.moves_apply_generator_eq Q hQ i f hf).2.2 l' c (hc.trans hρA)⟩
  m_inv := fun Q hQ b => ⟨fun s hs => (X₀.m_inv Q hQ b).1 s (fun i => (hs i).trans hρX), (X₀.m_inv Q hQ b).2⟩
  mΘ_eq := hmeq
  mφ_eq := X₀.mφ_eq C₂ hC₂
  D := X₀.D
  ψ := X₀.ψ
  ψ_mem := fun t l j i => ⟨centerSubalgebraAdjoin_mono hC₂ a (X₀.ψ_mem t l j i).1, localHenselization_centerSubalgebraAdjoin_mono hC₂ a (X₀.ψ_mem t l j i).2⟩
  ψ_deg := X₀.ψ_deg
  ψ_lead := X₀.ψ_lead
  Psi := X₀.Psi
  psi_def := X₀.psi_def C₂ hC₂
  Close := X₀.Close
  close_def := X₀.close_def
  close_add := fun Q hQ s c hs hc =>
    X₀.close_add Q hQ s c (fun i => (hs i).trans hρX) (fun i => (hc i).trans hρX)
  close_φ := fun Q hQ t s s' hs hs' hP =>
    X₀.close_φ Q hQ t s s' (fun i => (hs i).trans hρX) (fun i => (hs' i).trans hρX) hP
  close_k := fun Q hQ t s s' hs hs' hP =>
    X₀.close_k Q hQ t s s' (fun i => (hs i).trans hρX) (fun i => (hs' i).trans hρX) hP
  close_A := fun Q hQ l s c hs hc =>
    X₀.close_A Q hQ l s c (fun i => (hs i).trans hρX) (hc.trans hρA)
  vff := hV
  full := hF
  G₁ := hG₁
  grΘ := ⟨hT.grΘ.1, hT.grΘ.2, hgA⟩

end DominatingCharts
end Desingularization.LogResolution.PushedBall

end ChartTowerOfPointTower

section GroupLawData

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

structure GroupLawData (Φ : AutomorphismFamily κg K a) where
  c : Fin N → K
  a' : Fin N → Ω
  a'' : Fin N → Ω
  Q₁ : K →ₐ[k] Ω
  Q₂ : K →ₐ[k] Ω
  Q₃ : K →ₐ[k] Ω
  j' : Ω ≃ₐ[k] Ω
  j'' : Ω ≃ₐ[k] Ω
  jm : Ω ≃ₐ[k] Ω
  θ : ℝ
  hc : ∀ i, ‖(c i : Ω)‖ ≤ 1
  gauss : IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1
  iso : ∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖
  apply_eq_self_of_mem : ∀ f ∈ K, j' f = f ∧ jm f = f
  j''K : ∀ f : K, j'' f = Q₁ f
  onA : ∀ i, j' (a i) = a' i ∧ j'' (a i) = a'' i ∧ jm (a i) = a' i + a'' i + c i * a' i * a'' i
  Qdef : ∀ f : K, Q₁ f = j' (Φ.g f) ∧ Q₂ f = j'' (Φ.g f) ∧ Q₃ f = jm (Φ.g f)
  θ_lt : θ < 1
  near : ∀ f : K, ‖Q₃ f - Q₂ f‖ ≤ θ * ‖Q₂ f‖
  hensQ : ∀ f : K, Q₂ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append a' a'')) ∧ Q₃ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append a' a''))

theorem nonempty_groupLawData_of_hasGroupLaw [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (Φ : AutomorphismFamily κg K a) (hΦ : Φ.HasGroupLaw) : Nonempty (GroupLawData Φ) := by
  obtain ⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_groupLaw_data hB hK ha Φ hΦ
  exact ⟨⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

variable {Φ : AutomorphismFamily κg K a}

theorem GroupLawData.norm_secondEmbedding (G : GroupLawData Φ) (f : K) : ‖G.Q₂ f‖ = ‖(f : Ω)‖ := by
  rw [(G.Qdef f).2.1, (G.iso _).2.1, Φ.iso]

theorem logNormalizer_mem_and_ne_zero_and_norm_coords_le (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ K ∧ C.logNormalizer i ≠ 0 ∧ ‖C.coords i‖ ≤ ‖C.logNormalizer i‖ := by
  rcases i with j | j
  · exact ⟨C.mem_of_mem_centerRing (C.x_mem j).1, C.monomialCoords_ne_zero j, le_rfl⟩
  · refine ⟨K.one_mem, one_ne_zero, ?_⟩
    change ‖C.coords (Sum.inr j)‖ ≤ ‖(1 : Ω)‖
    rw [norm_one]
    have := C.valuation_le_one (C.coords_mem (Sum.inr j))
    exact_mod_cast this

theorem GroupLawData.exists_lt_one_norm_sub_le_of_mem_centerRing (G : GroupLawData Φ) (C : ValuationChart (normValuation Ω) K) :
    ∃ θu : ℝ, θu < 1 ∧ ∀ f : K, (f : Ω) ∈ C.R → ‖G.Q₂ f - G.Q₃ f‖ ≤ θu := by
  refine ⟨max G.θ 0, max_lt G.θ_lt one_pos, fun f hf => ?_⟩
  have h1 : ‖(f : Ω)‖ ≤ 1 := by have := C.valuation_le_one hf; exact_mod_cast this
  rw [norm_sub_rev]
  refine (G.near f).trans ?_
  rw [G.norm_secondEmbedding]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg _)).trans
    (mul_le_of_le_one_right (le_max_right _ _) h1)

theorem GroupLawData.embedding_sub_div_mem_henselizationOver [CompleteSpace Ω] (G : GroupLawData Φ) (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) (τ : K)
    (hτ : (τ : Ω) = C.coords i) (ϖ : K) (hϖ : max G.θ 0 ≤ ‖(ϖ : Ω)‖) (hϖ0 : (ϖ : Ω) ≠ 0) :
    (G.Q₂ τ - G.Q₃ τ) / ((ϖ : Ω) * C.logNormalizer i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append G.a' G.a'')) ∧
      ‖(G.Q₂ τ - G.Q₃ τ) / ((ϖ : Ω) * C.logNormalizer i)‖ ≤ 1 := by
  obtain ⟨hnK, hn0, htn⟩ := logNormalizer_mem_and_ne_zero_and_norm_coords_le C i
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k Ω,
      (E : Set Ω) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append G.a' G.a'')) := ⟨RelativeHenselization.sharpClosureIntermediateField κg _, rfl⟩
  have hKE : ∀ x ∈ K, x ∈ E := fun x hx => by
    rw [← SetLike.mem_coe, hE]; exact mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K _) hx)
  have h2 : G.Q₂ τ ∈ E := by rw [← SetLike.mem_coe, hE]; exact (G.hensQ τ).1
  have h3 : G.Q₃ τ ∈ E := by rw [← SetLike.mem_coe, hE]; exact (G.hensQ τ).2
  refine ⟨?_, ?_⟩
  · rw [← hE]; exact E.div_mem (E.sub_mem h2 h3) (E.mul_mem (hKE _ ϖ.2) (hKE _ hnK))
  · have hpos : 0 < ‖(ϖ : Ω)‖ * ‖C.logNormalizer i‖ := mul_pos (norm_pos_iff.2 hϖ0) (norm_pos_iff.2 hn0)
    rw [norm_div, norm_mul, div_le_one hpos, norm_sub_rev]
    calc ‖G.Q₃ τ - G.Q₂ τ‖ ≤ G.θ * ‖G.Q₂ τ‖ := G.near τ
      _ ≤ max G.θ 0 * ‖C.logNormalizer i‖ := by
        rw [G.norm_secondEmbedding, hτ]; exact mul_le_mul (le_max_left _ _) htn (norm_nonneg _) (le_max_right _ _)
      _ ≤ ‖(ϖ : Ω)‖ * ‖C.logNormalizer i‖ := mul_le_mul_of_nonneg_right hϖ (norm_nonneg _)

theorem toAlgEquiv_monomialCoords_div_mem_henselizationOver [CompleteSpace Ω] (Φ : AutomorphismFamily κg K a) (C : ValuationChart (normValuation Ω) K) (i : Fin C.r) :
    Φ.g (C.x i) / C.x i ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧ ‖Φ.g (C.x i) / C.x i‖ ≤ 1 := by
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) :=
    ⟨RelativeHenselization.sharpClosureIntermediateField κg _, rfl⟩
  have hx : C.x i ∈ K := C.mem_of_mem_centerRing (C.x_mem i).1
  have h1 : C.x i ∈ E := by
    rw [← SetLike.mem_coe, hE]; exact mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hx)
  have h2 : Φ.g (C.x i) ∈ E := by
    rw [← SetLike.mem_coe, hE, ← Φ.hens_eq]; exact ⟨_, mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hx), rfl⟩
  refine ⟨by rw [← hE]; exact E.div_mem h2 h1, ?_⟩
  rw [norm_div, Φ.iso, div_self (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))]

end DominatingCharts
end Desingularization.LogResolution.PushedBall

end GroupLawData

section HenselianLetterExtension

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_dominating_chart_isHenselianLetterExtension [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (hHE : LeadingTermTrivialLetterExtends k Ω) (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < ‖r‖₊ ∧ ‖r‖₊ < y)
    {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) (hg : IsLeadingTermTrivial k Ω Θ ∧ IsLeadingTermTrivial k Ω Θi)
    (hgr : Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K) (Cb : ValuationChart (normValuation Ω) K) (hCbG : Cb.IsCenterOfFiniteType κg) (lo : ℝ≥0) (hlo : lo < 1) (P : K → ValuationChart (normValuation Ω) K → Prop)
    (hP : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → EventuallyOnCharts κg (P ν)) (Ψ : K → Finset Ω)
    (hΨ : ∀ ν : K, (ν : Ω) ≠ 0 → ∀ ψ ∈ Ψ ν, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ (ν : K) (C : ValuationChart (normValuation Ω) K) (hν : ν ∈ centerSubring C)
      (T : Bool → (MvPolynomial (Fin e) (centerSubring C) →+* Ω) → (centerSubring Cb →+* Ω)),
      lo < ‖(ν : Ω)‖₊ ∧ ‖(ν : Ω)‖₊ < 1 ∧ Cb.IsDominatedBy C ∧ P ν C ∧ (∀ ψ ∈ Ψ ν, C.IsAdaptedMonomial ψ) ∧ C.IsAdaptedMonomial (ν : Ω) ∧
      ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) Cb C ⟨ν, hν⟩ (T b) := by
  classical
  obtain ⟨r1, hr1, H1⟩ := hHE κg hB K hV hE e Θ hg.1 hgr.1 hF Cb hCbG
  obtain ⟨r2, hr2, H2⟩ := hHE κg hB K hV hE e Θi hg.2 hgr.2 hF Cb hCbG
  obtain ⟨r, hrK, hlt, hr1'⟩ := hdense (max lo (max r1 r2)) 1 (max_lt hlo (max_lt hr1 hr2)) le_rfl
  set ν : K := ⟨r, hrK⟩ with hνdef
  have hν1 : ‖(ν : Ω)‖₊ < 1 := hr1'
  have hν0 : (ν : Ω) ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hlt)
  have hlo' : lo < ‖(ν : Ω)‖₊ := lt_of_le_of_lt (le_max_left _ _) hlt
  obtain ⟨C01, g1, h1⟩ := H1 ν (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt) hν1
  obtain ⟨C02, g2, h2⟩ := H2 ν (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt) hν1
  have hEv := eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy Cb hCbG) (eventuallyOnCharts_and hO hE (hP ν hν1) (eventuallyOnCharts_and hO hE
    (⟨C01, isCenterOfFiniteType_of_isDominatedBy hCbG g1, h1⟩ : EventuallyOnCharts κg _) (⟨C02, isCenterOfFiniteType_of_isDominatedBy hCbG g2, h2⟩ : EventuallyOnCharts κg _)))
  obtain ⟨C, ⟨hCb, hPC, hT1, hT2⟩, hS⟩ := exists_of_eventuallyOnCharts_adapted hE hEv (insert (ν : Ω) (Ψ ν)) (by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact ⟨ν.2, hν0⟩
    · exact hΨ ν hν0 ψ hψ)
  have hSν : C.IsAdaptedMonomial (ν : Ω) := hS _ (Finset.mem_insert_self _ _)
  obtain ⟨hν, T1, hT1'⟩ := hT1 hSν
  obtain ⟨hν', T2, hT2'⟩ := hT2 hSν
  refine ⟨ν, C, hν, fun b => if b then T1 else T2, hlo', hν1, hCb, hPC,
    fun ψ hψ => hS ψ (Finset.mem_insert_of_mem hψ), hSν, fun b => ?_⟩
  cases b
  · exact hT2'
  · exact hT1'

end DominatingCharts
end Desingularization.LogResolution.PushedBall

end HenselianLetterExtension

section CenterRingNormBounds

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem one_lt_inv_of_lt_one {x : ℝ≥0} (h0 : x ≠ 0) (h1 : x < 1) : 1 < x⁻¹ :=
  (one_lt_inv₀ (pos_iff_ne_zero.2 h0)).2 h1

theorem mul_le_one_of_le_inv {ρ x : ℝ≥0} (h0 : x ≠ 0) (h : ρ ≤ x⁻¹) : ρ * x ≤ 1 :=
  (mul_le_mul_of_nonneg_right h zero_le).trans (inv_mul_cancel₀ h0).le

theorem mem_centerRing_of_isAdaptedMonomial {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {ψ : Ω} (h : C.IsAdaptedMonomial ψ) (h1 : ‖ψ‖₊ ≤ 1) :
    ψ ∈ C.R := h.2.1 h1

theorem nnnorm_div_le_one_of_lt {x y : Ω} (h : ‖x‖₊ < ‖y‖₊) : ‖x / y‖₊ ≤ 1 := by
  rw [nnnorm_div]
  exact div_le_one_of_le₀ h.le zero_le

theorem mem_centerSubring_of_mem_centerRing {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {ν : K} (h : (ν : Ω) ∈ C.R) : ν ∈ centerSubring C := h

end DominatingCharts
end Desingularization.LogResolution.PushedBall

end CenterRingNormBounds

section ChartTowerExtension

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartTower
open Desingularization.LogResolution.PushedBall.DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

theorem exists_chartTower_extending_chartPointTower [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hHE : LeadingTermTrivialLetterExtends k Ω) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω))
    (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K) (hG₁ : C₁.IsCenterOfFiniteType κg)
    (hgA : ∀ l, (ℓA l).gr = groundComapSubfield κg K)
    (hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < ‖r‖₊ ∧ ‖r‖₊ < y)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (hT : ShiftLetterData k Ω p K a FF Θ Θi)
    (G : ∀ t, GroupLawData (FF t)) (X₀ : ChartPointTower k Ω p K a FF ℓA Θ Θi C₁) (hθX : X₀.θ < C₁.infLogJacobianNorm ^ 4)
    (hcR : ∀ t i, (((G t).c i : K) : Ω) ∈ C₁.R)
    (ϖ : K) (hϖ0 : (ϖ : Ω) ≠ 0) (hϖ : ∀ t, max (G t).θ 0 ≤ ‖(ϖ : Ω)‖) (hϖX : ‖(ϖ : Ω)‖₊ ≤ X₀.θ)
    (ρA : ℝ≥0) (νA : K) (hνA0 : (νA : Ω) ≠ 0) (hνA1 : ‖(νA : Ω)‖₊ < 1) (hρAX : ρA ≤ X₀.ρ)
    (hρAν : ρA * ‖(νA : Ω)‖₊ ≤ 1)
    (hEvA : ∀ l, EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K =>
      D.IsAdaptedMonomial (νA : Ω) → ∃ (hν : νA ∈ centerSubring D) (T : _), IsHenselianLetterExtension (ℓA l) C₁ D ⟨νA, hν⟩ T))
    (Fx : ∀ {e' : ℕ}, ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → Prop)
    (hfix : Fx Θ Θi)
    (S₂ : Finset Ω) (hS₂ : ∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ ((X.νA : K) : Ω) = (νA : Ω) ∧ 1 ≤ X.e ∧ (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ GroupLawCompatible X ∧
      Fx X.Θ X.Θi := by
  classical
  have hgK : ∀ t, ∀ f ∈ K, (FF t).g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun t f hf => by
    rw [← (FF t).hens_eq]; exact ⟨f, mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hf), rfl⟩
  have hiso : ∀ t z, ‖(FF t).g z‖ = ‖z‖ := fun t => (FF t).iso
  obtain ⟨C, ⟨hC1, hC8⟩, -⟩ := exists_of_eventuallyOnCharts_adapted hE (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C₁ hG₁)
    (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_apply_mem_localHenselization hHenselizationInProductCharts hO hV hE ha (FF t).g (hiso t) (FF t).isUniformlyNearId_toAlgEquiv (hgK t) C₁ hG₁)) ∅ (by simp)
  have hCG : C.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₁ hC1
  have hTG : X₀.Ctop.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₁ X₀.top_le
  let τ : C₁.CoordinateIndex → K := fun i => ⟨C₁.coords i, C₁.mem_of_mem_centerRing (C₁.coords_mem i)⟩
  let z : Fin n → C₁.CoordinateIndex → Ω := fun t i => ((G t).Q₂ (τ i) - (G t).Q₃ (τ i)) / ((ϖ : Ω) * C₁.logNormalizer i)
  have hz : ∀ t i, z t i ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append (G t).a' (G t).a'')) ∧ ‖z t i‖ ≤ 1 :=
    fun t i => (G t).embedding_sub_div_mem_henselizationOver C₁ i (τ i) rfl ϖ (hϖ t) hϖ0
  let CA := (X₀.mA_eq νA hνA1).choose
  let Fc : ValuationChart (normValuation Ω) K → Prop := fun D => X₀.Ctop.IsDominatedBy D ∧ C.IsDominatedBy D ∧ CA.IsDominatedBy D ∧
      (∀ l, D.IsAdaptedMonomial (νA : Ω) → ∃ (hν : νA ∈ centerSubring D) (T : _), IsHenselianLetterExtension (ℓA l) C₁ D ⟨νA, hν⟩ T) ∧
      (∀ t, ∀ f ∈ C.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a)) ∧
      (∀ t i, (FF t).g (C.x i) / C.x i ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a)) ∧
      ∀ t i, z t i ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D (Fin.append (G t).a' (G t).a''))
  have hFx : EventuallyOnCharts κg Fc :=
    eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy _ hTG) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C hCG) (eventuallyOnCharts_and hO hE
      (eventuallyOnCharts_isDominatedBy CA (isCenterOfFiniteType_of_isDominatedBy hTG (X₀.mA_eq νA hνA1).choose_spec.1)) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C₁ hG₁ hEvA)
      (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_apply_mem_localHenselization hHenselizationInProductCharts hO hV hE ha (FF t).g (hiso t) (FF t).isUniformlyNearId_toAlgEquiv (hgK t) C hCG)
      (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_forall hO hE C₁ hG₁ fun i =>
          eventuallyOnCharts_mem_localHenselization hHenselizationInProductCharts hV hE C₁ hG₁ ha (toAlgEquiv_monomialCoords_div_mem_henselizationOver (FF t) C i).1 (toAlgEquiv_monomialCoords_div_mem_henselizationOver (FF t) C i).2)
        (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_forall hO hE C₁ hG₁ fun i =>
          eventuallyOnCharts_mem_localHenselization hHenselizationInProductCharts hV hE C₁ hG₁ (G t).gauss (hz t i).1 (hz t i).2))))))
  obtain ⟨ν₂, C₂, hν₂, T₂, -, hν₂1, hC₁₂, ⟨hFx₂, hM₂⟩, hSΨ, hSν₂, h₂⟩ :=
    exists_dominating_chart_isHenselianLetterExtension hB hHE hO hV hE hF hdense Θ Θi hT.gr hT.grΘ C₁ hG₁ 0 one_pos
      (fun ν D => Fc D ∧ ∀ h : ‖(ν : Ω)‖₊ < 1, (X₀.mΘ_eq ν h).choose.IsDominatedBy D)
      (fun ν h => eventuallyOnCharts_and hO hE hFx ⟨(X₀.mΘ_eq ν h).choose, isCenterOfFiniteType_of_isDominatedBy hTG (X₀.mΘ_eq ν h).choose_spec.1, fun D hD _ => hD⟩)
      (fun _ => insert (νA : Ω) (insert (ϖ : Ω) S₂)) (by
        intro ν _ ψ hψ
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact ⟨νA.2, hνA0⟩
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact ⟨ϖ.2, hϖ0⟩
        exact hS₂ ψ hψ)
  obtain ⟨hCtop, hCC₂, hCA, hEA, h8, h9, h10⟩ := hFx₂
  have hG₂ : C₂.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₁ hC₁₂
  have hν₂0 : (ν₂ : Ω) ≠ 0 := (hSν₂.1).ne_zero
  obtain ⟨ν₃, C₃, hν₃, T₃, hlo3, hν₃1, hC₂₃, -, hS3, hSν₃, h₃⟩ :=
    exists_dominating_chart_isHenselianLetterExtension hB hHE hO hV hE hF hdense Θ Θi hT.gr hT.grΘ C₂ hG₂ ‖(ν₂ : Ω)‖₊ hν₂1 (fun _ _ => True)
      (fun _ _ => ⟨C₂, hG₂, fun _ _ => trivial⟩) (fun ν => {(ν₂ : Ω) / ν}) (by
        intro ν hν ψ hψ
        rw [Finset.mem_singleton] at hψ; subst hψ
        exact ⟨K.div_mem ν₂.2 ν.2, div_ne_zero hν₂0 hν⟩)
  have hG₃ : C₃.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₂ hC₂₃
  have hν₃0 : (ν₃ : Ω) ≠ 0 := (hSν₃.1).ne_zero
  obtain ⟨ν₄, C₄, hν₄, T₄, hlo4, hν₄1, hC₃₄, -, hS4, hSν₄, h₄⟩ :=
    exists_dominating_chart_isHenselianLetterExtension hB hHE hO hV hE hF hdense Θ Θi hT.gr hT.grΘ C₃ hG₃ ‖(ν₃ : Ω)‖₊ hν₃1 (fun _ _ => True)
      (fun _ _ => ⟨C₃, hG₃, fun _ _ => trivial⟩) (fun ν => {(ν₃ : Ω) / ν}) (by
        intro ν hν ψ hψ
        rw [Finset.mem_singleton] at hψ; subst hψ
        exact ⟨K.div_mem ν₃.2 ν.2, div_ne_zero hν₃0 hν⟩)
  have hν₄0 : (ν₄ : Ω) ≠ 0 := (hSν₄.1).ne_zero
  have hn2 : ‖(ν₂ : Ω)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hν₂0
  have hn3 : ‖(ν₃ : Ω)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hν₃0
  have hn4 : ‖(ν₄ : Ω)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hν₄0
  set ρ : ℝ≥0 := min X₀.ρ (min (‖(ν₂ : Ω)‖₊⁻¹) (min ‖(ν₃ : Ω)‖₊⁻¹ ‖(ν₄ : Ω)‖₊⁻¹)) with hρdef
  have hρ : 1 < ρ :=
    lt_min X₀.ρ_gt (lt_min (one_lt_inv_of_lt_one hn2 hν₂1) (lt_min (one_lt_inv_of_lt_one hn3 hν₃1) (one_lt_inv_of_lt_one hn4 hν₄1)))
  have hρX : ρ ≤ X₀.ρ := min_le_left _ _
  have hρ2 : ρ ≤ ‖(ν₂ : Ω)‖₊⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ‖(ν₃ : Ω)‖₊⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ ‖(ν₄ : Ω)‖₊⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSA : C₂.IsAdaptedMonomial (νA : Ω) := hSΨ _ (Finset.mem_insert_self _ _)
  have hSϖ : C₂.IsAdaptedMonomial (ϖ : Ω) := hSΨ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hνAR : νA ∈ centerSubring C₂ := mem_centerSubring_of_mem_centerRing (mem_centerRing_of_isAdaptedMonomial hSA hνA1.le)
  have hEA' := fun l => hEA l hSA
  choose hνAl TA hTA using hEA'
  have hratio : ((ν₂ : Ω) / (ν₃ : Ω) ∈ C₃.R) ∧ ((ν₃ : Ω) / (ν₄ : Ω) ∈ C₄.R) :=
    ⟨mem_centerRing_of_isAdaptedMonomial (hS3 _ (Finset.mem_singleton_self _)) (nnnorm_div_le_one_of_lt hlo3),
      mem_centerRing_of_isAdaptedMonomial (hS4 _ (Finset.mem_singleton_self _)) (nnnorm_div_le_one_of_lt hlo4)⟩
  have HΘ := (X₀.mΘ_eq ν₂ hν₂1).choose_spec.2 C₂ (hM₂ hν₂1) hν₂ T₂ h₂
  have HA := (X₀.mA_eq νA hνA1).choose_spec.2 C₂ hCA hνAR TA hTA
  refine ⟨towerOfChartPointTower X₀ hT hθX hV hF hG₁ hgA C₂ C₃ C₄ hCtop ρ ρA hρ hρX hρAX ⟨νA, hνAR⟩ ⟨ν₂, hν₂⟩ ⟨ν₃, hν₃⟩ ⟨ν₄, hν₄⟩ hρAν
    ⟨mul_le_one_of_le_inv hn2 hρ2, mul_le_one_of_le_inv hn3 hρ3, mul_le_one_of_le_inv hn4 hρ4⟩ T₂ T₃ (T₄ true) TA h₂ h₃ (h₄ true) hTA hratio
    (fun h h₁ h₂' π hπ => ⟨fun b s hs => HΘ h h₁ h₂' π hπ b s (fun i => (hs i).trans hρX)
        (fun i => (mul_le_mul_of_nonneg_right (hs i) zero_le).trans (mul_le_one_of_le_inv hn2 hρ2)),
      fun l c hc => HA h h₁ h₂' π hπ l c (hc.trans hρAX)
        ((mul_le_mul_of_nonneg_right hc zero_le).trans hρAν)⟩),
    rfl, rfl, rfl, hT.e_pos, fun ψ hψ => hSΨ ψ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hψ)), ?_,
    hfix⟩
  intro t
  refine ⟨(G t).c, (G t).a', (G t).a'', (G t).Q₁, (G t).Q₂, (G t).Q₃, C, (G t).j', (G t).j'', (G t).jm, ϖ,
    hcR t, (G t).gauss, hC1, hCC₂, (G t).iso, (G t).apply_eq_self_of_mem, (G t).j''K, (G t).onA, (G t).Qdef, hC8 t, h8 t, h9 t,
    hSϖ.1, hϖX, (G t).exists_lt_one_norm_sub_le_of_mem_centerRing C₁, fun i f hf => ?_⟩
  have : f = τ i := Subtype.ext hf
  subst this
  exact h10 t i

end ChartTower
end Desingularization.LogResolution.PushedBall

end ChartTowerExtension

section FirstChartOfTowers

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartTower
open Desingularization.LogResolution.PushedBall.DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_firstChart_forall_exists_chartTower [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hB : IsLargeHahnField k Ω) (hTK : ExistsChartPointTower k Ω) (hHE : LeadingTermTrivialLetterExtends k Ω) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : ValueGroupDense k Ω)
    (K : IntermediateField k Ω) (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hPC : CorankPos κg K) {N : ℕ} (a : Fin N → Ω) (ha : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ}
    (FF : Fin n → AutomorphismFamily κg K a) (hG : ∀ t, (FF t).HasGroupLaw) {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1)
    (hℓA : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hT : ShiftLetterData k Ω p K a FF Θ Θi)
    (Fx : ∀ {e' : ℕ}, ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → Prop)
    (hfix : Fx Θ Θi) (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) (ρ₀ : ℝ≥0) (hρ₀ : 1 < ρ₀) (D : Finset Ω)
    (hD : ∀ d ∈ D, d ∈ K ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1) :
    ∃ (C₁ : ValuationChart (normValuation Ω) K) (ρA : ℝ≥0), C₁.HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
      ∀ S₂ : Finset Ω, (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : K) : Ω)‖₊ = 1 ∧ (∀ d ∈ D, X.C₂.IsAdaptedMonomial (d / ((X.νA : K) : Ω))) ∧
        1 ≤ X.e ∧ (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ GroupLawCompatible X ∧ Fx X.Θ X.Θi := by
  classical
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := hB.normValuation_algebraMap_eq_one
  have hO := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.localMonomializationOneModelDirected_of_isTrivialOn hw
  let G : ∀ t, GroupLawData (FF t) := fun t => (nonempty_groupLawData_of_hasGroupLaw hB hV.1 ha (FF t) (hG t)).some
  let Sc : Finset Ω := (Finset.univ.biUnion fun t => Finset.univ.image fun i => (((G t).c i : K) : Ω)).filter
    (· ≠ 0)
  have hSc : ∀ ψ ∈ S₁ ∪ Sc, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hS₁ ψ h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨((G t).c i).2, h2⟩
  let θ₀ : ℝ≥0 := Finset.univ.sup fun t => Real.toNNReal (G t).θ
  have hθ₀ : θ₀ < 1 := (Finset.sup_lt_iff one_pos).2 fun t _ => Real.toNNReal_lt_one.2 (G t).θ_lt
  obtain ⟨C₁, X₀, hDen, hSees, hθ₀X, hX₀θ⟩ :=
    hTK κg p hB K hV hE hF hPC N a ha n FF nA ℓA hℓA e Θ Θi ⟨hT⟩ A hA (S₁ ∪ Sc) hSc θ₀ hθ₀
  have hG₁ : C₁.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_hasMonomialDenominators hA hDen
  have hgA : ∀ l, (ℓA l).gr = groundComapSubfield κg K := fun l => by obtain ⟨t, j, h⟩ := hℓA l; exact h.2.2.2
  have hdense := hDV κg hB K hV hE hF hPC
  obtain ⟨r, hrK, hr1, hr2⟩ := hdense θ₀ (min X₀.θ 1) (lt_min hθ₀X hθ₀) (min_le_right _ _)
  have hϖ0 : r ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hr1)
  have hϖ : ∀ t, max (G t).θ 0 ≤ ‖((⟨r, hrK⟩ : K) : Ω)‖ := fun t => by
    rw [← Real.coe_toNNReal']
    have h1 : Real.toNNReal (G t).θ ≤ θ₀ := Finset.le_sup (f := fun t => Real.toNNReal (G t).θ) (Finset.mem_univ t)
    exact_mod_cast (h1.trans hr1.le)
  have hϖX : ‖((⟨r, hrK⟩ : K) : Ω)‖₊ ≤ X₀.θ := hr2.le.trans (min_le_left _ _)
  have hcR : ∀ t i, (((G t).c i : K) : Ω) ∈ C₁.R := fun t i => by
    by_cases h0 : (((G t).c i : K) : Ω) = 0
    · rw [h0]; exact C₁.R.zero_mem
    · refine mem_centerRing_of_isAdaptedMonomial (hSees _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
        ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩, h0⟩))) ?_
      have := (G t).hc i
      exact_mod_cast this
  have hgr : ∀ l, IsLeadingTermTrivial k Ω (ℓA l) := fun l P s hP hs f hf => by
    obtain ⟨t, j, hlet⟩ := hℓA l
    exact hlet.2.1 P s (fun g => hP g) hs f hf
  have hAx := fun l => hHE κg hB K hV hE 1 (ℓA l) (hgr l) (hgA l) hF C₁ hG₁
  choose ρl hρl Hl using hAx
  have hρm : Finset.univ.sup ρl < 1 := (Finset.sup_lt_iff one_pos).2 fun l _ => hρl l
  have hm : max (Finset.univ.sup ρl) (max ρ₀⁻¹ X₀.ρ⁻¹) < 1 :=
    max_lt hρm (max_lt (inv_lt_one_of_one_lt₀ hρ₀) (inv_lt_one_of_one_lt₀ X₀.ρ_gt))
  obtain ⟨rA, hrAK, hrA1, hrA2⟩ := hdense _ 1 hm le_rfl
  have hνA0 : rA ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hrA1)
  have hnA : ‖rA‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hνA0
  have hsup : Finset.univ.sup ρl < ‖rA‖₊ := lt_of_le_of_lt (le_max_left _ _) hrA1
  have hle₀ : ‖rA‖₊⁻¹ ≤ ρ₀ :=
    inv_le_of_inv_le₀ (zero_lt_one.trans hρ₀) (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hrA1).le
  have hleX : ‖rA‖₊⁻¹ ≤ X₀.ρ :=
    inv_le_of_inv_le₀ (zero_lt_one.trans X₀.ρ_gt) (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hrA1).le
  have hEvA : ∀ l, EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K => D.IsAdaptedMonomial ((⟨rA, hrAK⟩ : K) : Ω) →
      ∃ (hν : (⟨rA, hrAK⟩ : K) ∈ centerSubring D) (T : _), IsHenselianLetterExtension (ℓA l) C₁ D ⟨⟨rA, hrAK⟩, hν⟩ T) := fun l => by
    obtain ⟨C0', h0, h⟩ := Hl l ⟨rA, hrAK⟩
      (lt_of_le_of_lt (Finset.le_sup (f := ρl) (Finset.mem_univ l)) hsup) hrA2
    exact ⟨C0', isCenterOfFiniteType_of_isDominatedBy hG₁ h0, h⟩
  have hone : ‖rA‖₊⁻¹ * ‖rA‖₊ = 1 := inv_mul_cancel₀ hnA
  refine ⟨C₁, ‖rA‖₊⁻¹, hDen, fun ψ hψ => hSees ψ (Finset.mem_union_left _ hψ),
    one_lt_inv_of_lt_one hnA hrA2, hle₀, fun S₂ hS₂ => ?_⟩
  have hS₂' : ∀ ψ ∈ S₂ ∪ D.image (fun d => d / rA), ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hS₂ ψ h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
      exact ⟨K.div_mem (hD d hd).1 hrAK, div_ne_zero (hD d hd).2.1 hνA0⟩
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartTower_extending_chartPointTower hB hHE hHenselizationInProductCharts hO hV hE hF hG₁ hgA hdense ha hT G X₀ hX₀θ hcR
    ⟨r, hrK⟩ hϖ0 hϖ hϖX ‖rA‖₊⁻¹ ⟨rA, hrAK⟩ hνA0 hrA2 hleX hone.le hEvA Fx hfix _ hS₂'
  refine ⟨X, h1, h2, ?_, fun d hd => ?_, h4, fun ψ hψ => h5 ψ (Finset.mem_union_left _ hψ), h6, h7⟩
  · rw [h2, h3]
    exact hone
  · rw [h3]
    exact h5 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, rfl⟩))

end ChartTower
end Desingularization.LogResolution.PushedBall

end FirstChartOfTowers
