module

public import Desingularization.LogResolution.PushedValuations.AlmostInvariantElements
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussTupleAppend

@[expose] public section

section PushedSubalgebra

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace AlmostInvariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_eq_one_of_normValuation_eq_one {x : Ω} (h : normValuation Ω x = 1) : ‖x‖ = 1 := by
  have : ‖x‖₊ = 1 := h
  rw [← coe_nnnorm, this, NNReal.coe_one]

theorem normValuation_eq_one_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : normValuation Ω x = 1 := by
  show ‖x‖₊ = 1
  ext; simpa using h

theorem coe_div (Y : PushedValuationWithFamilies X) (g h : adjoinTuple K ![Y.u]) : ((g / h : adjoinTuple K ![Y.u]) : Ω) = (g : Ω) / h :=
  map_div₀ (adjoinTuple K ![Y.u]).val g h

theorem embedding_mem_centerLocalization_map (Y : PushedValuationWithFamilies X) (B : Subalgebra k Ω) (hBK : ∀ x ∈ B, x ∈ adjoinTuple K ![Y.u])
    (hBg : ∀ x ∈ B, ‖x‖ = 1 → IsAlmostInvariantInUnitBall Y x) (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) ∈ centerLocalization (normValuation Ω) B) :
    Y.Q f ∈ centerLocalization (normValuation Ω) ((B.comap (adjoinTuple K ![Y.u]).val).map Y.Q) := by
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := hf
  have h1' : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  let g' : adjoinTuple K ![Y.u] := ⟨g, hBK g hg⟩
  let h' : adjoinTuple K ![Y.u] := ⟨h, hBK h hh⟩
  have hF : f = g' / h' := Subtype.ext (by rw [hfe, coe_div])
  obtain ⟨f₀, hf₀, -, hq⟩ := hBg h hh h1'
  have hf₀' : f₀ = h' := Subtype.ext hf₀
  have hQh : ‖Y.Q h'‖ = 1 := by
    rw [← hf₀', norm_eq_of_norm_sub_lt (x := h) (by rw [h1']; exact hq), h1']
  exact ⟨Y.Q g', ⟨g', hg, rfl⟩, Y.Q h', ⟨h', hh, rfl⟩, normValuation_eq_one_of_norm_eq_one hQh, by rw [hF, map_div₀]⟩

abbrev pushedSubalgebra (Y : PushedValuationWithFamilies X) (A : FormalFlow K) : Subalgebra k Ω :=
  Algebra.adjoin k ((fun f : adjoinTuple K ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k {Y.u}

def comapPushedSubalgebra (Y : PushedValuationWithFamilies X) (A : FormalFlow K) : Subalgebra k Ω where
  carrier := {x | ∃ f : adjoinTuple K ![Y.u], (f : Ω) = x ∧ Y.Q f ∈ pushedSubalgebra Y A}
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f * g, rfl, by rw [map_mul]; exact mul_mem hf hg⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, by rw [map_add]; exact add_mem hf hg⟩
  algebraMap_mem' c := ⟨algebraMap k (adjoinTuple K ![Y.u]) c, rfl, by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c⟩

theorem exists_preimage_embedding_mem_of_mem_sup_adjoin (Y : PushedValuationWithFamilies X) (A : FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R) {x : Ω}
    (hx : x ∈ A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) : ∃ f : adjoinTuple K ![Y.u], (f : Ω) = x ∧ Y.Q f ∈ pushedSubalgebra Y A := by
  have hle : A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u]) ≤ comapPushedSubalgebra Y A := by
    refine sup_le (fun z hz => ?_) (Algebra.adjoin_le ?_)
    · have hK : z ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ (hSg hz)
      exact ⟨⟨z, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩, rfl,
        (le_sup_left : _ ≤ pushedSubalgebra Y A) (Algebra.subset_adjoin ⟨⟨z, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩, hz, rfl⟩)⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩, rfl, ?_⟩
      rw [Y.Q_u _ rfl]
      exact (le_sup_right : _ ≤ pushedSubalgebra Y A) (Algebra.subset_adjoin rfl)
  exact hle hx

theorem centerLocalization_map_embedding_eq [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (A : FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R)
    (B : Subalgebra k Ω) (hBaff : IsAffineModel κg (normValuation Ω) (adjoinTuple K ![Y.u]) B)
    (hB : centerLocalization (normValuation Ω) B = (centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) : Set Ω)) :
    centerLocalization (normValuation Ω) ((B.comap (adjoinTuple K ![Y.u]).val).map Y.Q) = (centerSubalgebra (normValuation Ω) (pushedSubalgebra Y A) : Set Ω) := by
  have hBK : ∀ x ∈ B, x ∈ adjoinTuple K ![Y.u] := fun x hx => (hBaff.2.2 x).2 ⟨x, hx, 1, one_mem _, (div_one x).symm⟩
  have hBc : ∀ x ∈ B, x ∈ (centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) : Set Ω) := fun x hx => by
    rw [← hB]; exact MonomialElements.le_centerSubalgebra B hx
  have hBg : ∀ x ∈ B, ‖x‖ = 1 → IsAlmostInvariantInUnitBall Y x := fun x hx _ => isAlmostInvariantInUnitBall_of_mem_centerLocalization Y A hSg (hBc x hx)
  have aux : ∀ g' : adjoinTuple K ![Y.u], (g' : Ω) ∈ B → Y.Q g' ∈ centerSubalgebra (normValuation Ω) (pushedSubalgebra Y A) := by
    intro g' hg'
    obtain ⟨x, hx, y, hy, hy1, hge⟩ := hBc _ hg'
    obtain ⟨fx, hfx, hQx⟩ := exists_preimage_embedding_mem_of_mem_sup_adjoin Y A hSg hx
    obtain ⟨fy, hfy, hQy⟩ := exists_preimage_embedding_mem_of_mem_sup_adjoin Y A hSg hy
    obtain ⟨f₀, hf₀, -, hq⟩ := isAlmostInvariantInUnitBall_of_mem_centerLocalization Y A hSg (MonomialElements.le_centerSubalgebra _ hy)
    have hf₀' : f₀ = fy := Subtype.ext (hf₀.trans hfy.symm)
    have hy1' : ‖y‖ = 1 := norm_eq_one_of_normValuation_eq_one hy1
    have hQy1 : ‖Y.Q fy‖ = 1 := by
      rw [← hf₀', norm_eq_of_norm_sub_lt (x := y) (by rw [hy1']; exact hq), hy1']
    have hG : g' = fx / fy := Subtype.ext (by rw [hge, coe_div, hfx, hfy])
    exact ⟨Y.Q fx, hQx, Y.Q fy, hQy, normValuation_eq_one_of_norm_eq_one hQy1, by rw [hG, map_div₀]⟩
  ext z
  constructor
  · rintro ⟨g₁, hg₁, h₁, hh₁, hw, rfl⟩
    obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.mp hg₁
    obtain ⟨h', hh', rfl⟩ := Subalgebra.mem_map.mp hh₁
    exact PushedFamilies.centerLocalization_centerSubalgebra_subset _ ⟨_, aux g' hg', _, aux h' hh', hw, rfl⟩
  · intro hz
    have hle : pushedSubalgebra Y A ≤ centerSubalgebra (normValuation Ω) ((B.comap (adjoinTuple K ![Y.u]).val).map Y.Q) := by
      refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
      · rintro _ ⟨f, hf, rfl⟩
        refine embedding_mem_centerLocalization_map Y B hBK hBg f ?_
        rw [hB]
        exact MonomialElements.le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) hf)
      · rintro _ rfl
        have h := embedding_mem_centerLocalization_map Y B hBK hBg ⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩ (by
          rw [hB]
          exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range ![Y.u]) ≤ A.Sg ⊔ _)
            (Algebra.subset_adjoin ⟨0, rfl⟩)))
        rwa [Y.Q_u _ rfl] at h
    obtain ⟨g, hg, h, hh, hw, rfl⟩ := hz
    exact PushedFamilies.centerLocalization_centerSubalgebra_subset _ ⟨g, hle hg, h, hle hh, hw, rfl⟩

end AlmostInvariance
end Desingularization.LogResolution.PushedBall.PushedRefinement

end PushedSubalgebra

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsTransportedFormalFlow_of_flowProperties (hFormalFlowExtends : FlowExtendsToGaussExtension k Ω) (hAT : FlowTransportsAlongEmbedding k Ω) (hAF : FormalFlowRadiusProperties k Ω) : ExistsTransportedFormalFlow k Ω := by
  intro κg _ _ _ hBig K N a n FF p nA ℓA X Y A hAG hLocalMonomialization hSg hlaw γ hγ hwit
  have hG : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := by
    have h1 := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.isGaussTuple_of_append Y.gauss
    refine ⟨h1.1, fun q d => ?_⟩
    have h2 := h1.2 (MvPolynomial.map (inclusion (le_sup_left : K ≤ adjoinTuple K a)).toRingHom q) d
    rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
    exact h2
  obtain ⟨A', hExt, -, hlaw', hSg', hG', -, -⟩ := hFormalFlowExtends κg hBig K A 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact ⟨Y.ru_pos, Y.ru_lt.le⟩) hG
  have hQ1 : ∀ f' : adjoinTuple K ![Y.u], (f' : Ω) ∈ A'.Sg → ‖Y.Q f'‖ ≤ 1 := by
    intro f' hf'
    have h2 : (f' : Ω) ∈ (A'.Sg : Set Ω) := hf'
    rw [hSg'] at h2
    obtain ⟨f₀, hf₀, h1, hq⟩ := AlmostInvariance.isAlmostInvariantInUnitBall_of_mem_centerLocalization Y A hSg h2
    have h3 : f₀ = f' := Subtype.ext hf₀
    subst h3
    exact AlmostInvariance.norm_le_one_of_norm_sub_lt_one hq h1
  have hQl : ‖Y.Q A'.lawc‖ ≤ 1 := by
    obtain ⟨f₀, hf₀, h1, hq⟩ := AlmostInvariance.isAlmostInvariantInUnitBall_of_mem_thirdChart Y ((X.h₃ true).le.1.1 hlaw)
    have h3 : f₀ = A'.lawc := Subtype.ext (hf₀.trans hlaw'.symm)
    subst h3
    exact AlmostInvariance.norm_le_one_of_norm_sub_lt_one hq h1
  obtain ⟨A₁, hTr, hGT, hSgT, -⟩ := hAT κg hBig (adjoinTuple K ![Y.u]) A' Y.Q hQ1 hQl
  have hA₁G : A₁.IsAffineOver Y.pushedGround := hGT (hG' κg hAG)
  have hcap : A₁.cap = A.cap := hTr.1.trans hExt.1
  have hco : ∀ (f₀ : K) (f g : adjoinTuple K ![Y.u]) (f' : Y.Q.fieldRange) (e : ℕ), (f : Ω) = f₀ →
      (g : Ω) = A.coeff e f₀ → (f' : Ω) = Y.Q f → A₁.coeff e f' = Y.Q g := by
    intro f₀ f g f' e hf hg hf'
    rw [hTr.2 f f' e hf']
    congr 1
    apply Subtype.ext
    have hfi : f = inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f₀ := Subtype.ext hf
    rw [hg, ← hExt.2.1 f₀ e, hfi]
    rfl
  have hth_pos : 0 < A₁.radius := (hAF Y.pushedGround hBig _ A₁ hA₁G Y.vff.1.2).2.1 Y.full hLocalMonomialization
  have hth_lt : A₁.radius < A.radius * γ := by
    have hthcap : A.radius ≤ A.cap := min_le_left _ _
    rcases lt_or_eq_of_le hthcap with hlt | heq
    · obtain ⟨f, e, hratio, hmono⟩ := hwit hlt
      let F : adjoinTuple K ![Y.u] := inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f
      let G := PowerSeries.coeff e (A'.τ F)
      have hGc : (G : Ω) = A.coeff e f := hExt.2.1 f e
      have hquot : ((G / F : adjoinTuple K ![Y.u]) : Ω) = A.coeff e f / (f : Ω) :=
        congrArg (fun g => g / (f : Ω)) hGc
      -- The pushed valuation only has to preserve one quotient.
      have hQ : ‖Y.Q G / Y.Q F‖₊ = ‖A.coeff e f / (f : Ω)‖₊ := by
        rw [← map_div₀, ← hquot]
        exact NNReal.eq (AlmostInvariance.norm_embedding_eq_of_isMonomial_secondChart Y (G / F)
          (by rw [hquot]; exact hmono))
      have hbound := (hAF Y.pushedGround hBig _ A₁ hA₁G Y.vff.1.2).1 ⟨Y.Q F, F, rfl⟩ e
      rw [hTr.2 F ⟨Y.Q F, F, rfl⟩ e rfl] at hbound
      change ‖Y.Q G‖₊ * A₁.radius ^ e ≤ ‖Y.Q F‖₊ at hbound
      rw [← hQ, nnnorm_div, div_mul_eq_mul_div] at hratio
      refine lt_of_not_ge fun hle => hratio.not_ge (div_le_one_of_le₀ ?_ zero_le)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hle e) zero_le).trans hbound
    · have h0 : 0 < A.radius := by rw [heq]; exact A.cap_pos
      calc A₁.radius ≤ A₁.cap := min_le_left _ _
        _ = A.radius := hcap.trans heq.symm
        _ < A.radius * γ := lt_mul_of_one_lt_right h0 hγ
  refine ⟨A₁, hA₁G, hcap, hth_pos, hth_lt, hco, ?_, ?_⟩
  · obtain ⟨B, hBaff, hBeq⟩ := hG' κg hAG
    rw [hSgT B hBaff hBeq]
    exact AlmostInvariance.centerLocalization_map_embedding_eq Y A hSg B hBaff (hBeq.symm.trans hSg')
  · intro f' hf'
    have hfix := hExt.2.2 ⟨Y.u, AlmostInvariance.gaussVariable_mem_adjoinTuple Y⟩ ⟨0, rfl⟩
    refine PowerSeries.ext fun e => Subtype.ext ?_
    have h1 := hTr.2 ⟨Y.u, AlmostInvariance.gaussVariable_mem_adjoinTuple Y⟩ f' e (by rw [hf', Y.Q_u _ rfl])
    show A₁.coeff e f' = _
    rw [h1, hfix, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · rw [Y.Q_u _ rfl, hf']
    · simp

end Desingularization.LogResolution.PushedBall.PushedRefinement
