module

public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
public import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple

@[expose] public section

section HenselianMaps

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction
section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
variable {B B₀ B' B₀' B'' B₀'' : Type u} [CommRing B] [CommRing B₀] [CommRing B'] [CommRing B₀']
  [CommRing B''] [CommRing B₀''] {g : Subring B} {g' : Subring B'} {g'' : Subring B''}

def IsHenselianMap (g : Subring B) (g' : Subring B') (J : Ideal B) (J' : Ideal B') (κ : B₀ →+* B) (κ' : B₀' →+* B')
    (Ξ : (B →+* F) → (B' →+* F)) : Prop :=
  ∃ τ : B' →+* B ⧸ J, (∀ b a, Ideal.Quotient.mk J a = τ b → IsPresentedFunctionWithResidue g J (fun π => Ξ π b) a) ∧
    (∀ b ∈ J', τ b = 0) ∧ (∀ c, ∃ c', τ (κ' c) = Ideal.Quotient.mk J (κ c')) ∧ (J = ⊤ ∨ IsGroundLinked B F g J g' Ξ τ)

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem not_isAdmissible_top {π : B →+* F} : ¬ Desingularization.HenselianFunctions.IsAdmissible (⊤ : Ideal B) π := fun h => by
  simpa using h.2 1 trivial

omit [IsAlgClosed F] in
theorem isPresentedFunctionWithResidue_top (f : (B →+* F) → F) (a : B) : IsPresentedFunctionWithResidue g ⊤ f a :=
  Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const a) fun _ h => (not_isAdmissible_top h).elim

omit [IsAlgClosed F] in
theorem isPresentedFunctionWithResidue_comp_of_isGroundLinked {J : Ideal B} {J' : Ideal B'} {Ξ : (B →+* F) → (B' →+* F)} {τ : B' →+* B ⧸ J}
    (h1 : ∀ b a, Ideal.Quotient.mk J a = τ b → IsPresentedFunctionWithResidue g J (fun π => Ξ π b) a) (h2 : ∀ b ∈ J', τ b = 0)
    (h4 : J = ⊤ ∨ IsGroundLinked B F g J g' Ξ τ) (f : (B' →+* F) → F) (b : B') (a : B) (hf : IsPresentedFunctionWithResidue g' J' f b)
    (ha : Ideal.Quotient.mk J a = τ b) : IsPresentedFunctionWithResidue g J (fun π => f (Ξ π)) a := by
  rcases h4 with rfl | h4
  · exact isPresentedFunctionWithResidue_top _ _
  · exact (presentedFunctionComp B' g' J' Ξ τ h4 h1 h2).2 f b a hf ha

variable {J : Ideal B} {J' : Ideal B'} {J'' : Ideal B''} {κ : B₀ →+* B} {κ' : B₀' →+* B'} {κ'' : B₀'' →+* B''}
  {Ξ : (B →+* F) → (B' →+* F)} {Ξ' : (B' →+* F) → (B'' →+* F)}

theorem isPresentedFunction_comp_of_isHenselianMap (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) {f : (B' →+* F) → F} (hf : IsPresentedFunction g' J' f) :
    IsPresentedFunction g J (fun π => f (Ξ π)) := by
  obtain ⟨τ, h1, h2, -, h4⟩ := hΞ
  obtain ⟨b, hb⟩ := hf
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
  exact ⟨a, isPresentedFunctionWithResidue_comp_of_isGroundLinked h1 h2 h4 f b a hb ha⟩

theorem isPresentedFunction_apply_of_isHenselianMap (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) (b : B') : IsPresentedFunction g J (fun π => Ξ π b) := by
  obtain ⟨τ, h1, -, -⟩ := hΞ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
  exact ⟨a, h1 b a ha⟩

theorem exists_isPresentedFunctionWithResidue_apply_const (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) (c : B₀') :
    ∃ c', IsPresentedFunctionWithResidue g J (fun π => Ξ π (κ' c)) (κ c') := by
  obtain ⟨τ, h1, -, h3, -⟩ := hΞ
  obtain ⟨c', hc'⟩ := h3 c
  exact ⟨c', h1 _ _ hc'.symm⟩

theorem isGround_and_exists_near_of_isHenselianMap (hΞ : IsHenselianMap g g' J J' κ κ' Ξ) (hg : IsGround g') {π : B →+* F} (hπ : Desingularization.HenselianFunctions.IsAdmissible J π) :
    IsGround g ∧ ∃ ι : g' →+* g, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g', ‖Ξ π c - π (ι c)‖ ≤ θ := by
  obtain ⟨τ, -, -, -, rfl | h4⟩ := hΞ
  · exact (not_isAdmissible_top hπ).elim
  obtain ⟨h, ι, -, -, hl⟩ := h4 hg
  exact ⟨h, ι, hl π hπ⟩

theorem isHenselianMap_comp (h : IsHenselianMap g g' J J' κ κ' Ξ) (h' : IsHenselianMap g' g'' J' J'' κ' κ'' Ξ') :
    IsHenselianMap g g'' J J'' κ κ'' (fun π => Ξ' (Ξ π)) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := h
  obtain ⟨τ', h1', h2', h3', h4'⟩ := h'
  refine ⟨(Ideal.Quotient.lift J' τ h2).comp τ', fun b a ha => ?_, fun b hb => ?_, fun c => ?_, ?_⟩
  · obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (τ' b)
    refine isPresentedFunctionWithResidue_comp_of_isGroundLinked h1 h2 h4 (fun π' => Ξ' π' b) a' a (h1' b a' ha') ?_
    rw [ha, RingHom.comp_apply, ← ha', Ideal.Quotient.lift_mk]
  · rw [RingHom.comp_apply, h2' b hb, map_zero]
  · obtain ⟨c', hc'⟩ := h3' c
    obtain ⟨c'', hc''⟩ := h3 c'
    exact ⟨c'', by rw [RingHom.comp_apply, hc', Ideal.Quotient.lift_mk, hc'']⟩
  · rcases h4 with h4 | h4
    · exact Or.inl h4
    rcases h4' with rfl | h4'
    · left
      have := h2 1 trivial
      rw [map_one, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem] at this
      exact (Ideal.eq_top_iff_one J).2 this
    refine Or.inr fun hg => ?_
    obtain ⟨hg', ι', hs', hτ', hl'⟩ := h4' hg
    obtain ⟨hg0, ι, hs, hτ, hl⟩ := h4 hg'
    refine ⟨hg0, ι.comp ι', hs.comp hs', fun c => ?_, fun π hπ => ?_⟩
    · rw [RingHom.comp_apply, hτ', Ideal.Quotient.lift_mk, hτ]; rfl
    · obtain ⟨θ, hθ, hb⟩ := hl π hπ
      obtain ⟨θ', hθ', hb'⟩ := hl' _ (isAdmissible_apply_of_forall h1 h2 π hπ)
      refine ⟨max θ' θ, max_lt hθ' hθ, fun c => ?_⟩
      have := IsUltrametricDist.norm_add_le_max (Ξ' (Ξ π) c - Ξ π (ι' c)) (Ξ π (ι' c) - π (ι (ι' c)))
      rw [sub_add_sub_cancel] at this
      exact this.trans (max_le_max (hb' c) (hb _))

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem isGround_map [Nontrivial B] (φ : B' →+* B) (hg : IsGround g') : IsGround (g'.map φ) := by
  letI : Field g' := hg.1.toField
  have hi : Function.Injective (φ.restrict g' (g'.map φ) fun x hx => ⟨x, hx, rfl⟩) := RingHom.injective _
  refine RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective _ ⟨hi, ?_⟩) hg
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem isHenselianMap_comp_ringHom (φ : B' →+* B) (hJ : ∀ b ∈ J', φ b ∈ J) (hκ : ∀ c, ∃ c', φ (κ' c) = κ c')
    (hg : g'.map φ = g) : IsHenselianMap g g' J J' κ κ' (fun π : B →+* F => π.comp φ) := by
  subst hg
  refine ⟨(Ideal.Quotient.mk J).comp φ, fun b a ha => ?_, fun b hb => ?_, fun c => ?_, ?_⟩
  · exact of_sub_mem (const (I := J) (F := F) (φ b)) (Ideal.Quotient.eq.1 ha.symm)
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hJ b hb
  · obtain ⟨c', hc'⟩ := hκ c
    exact ⟨c', by rw [RingHom.comp_apply, hc']⟩
  · by_cases hJt : J = ⊤
    · exact Or.inl hJt
    haveI : Nontrivial B := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      exact hJt (Subsingleton.elim _ _)
    refine Or.inr fun hg => ⟨isGround_map φ hg, φ.restrict g' (g'.map φ) fun x hx => ⟨x, hx, rfl⟩, ?_, fun c => rfl,
      fun π _ => ⟨0, zero_lt_one, fun c => by
        show ‖π (φ c) - π (φ c)‖ ≤ 0
        simp⟩⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end HenselianMaps

section GroundFieldInChartRing

open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} (𝒜 : ChartAtlas k K v)

theorem groundField_le_chartRing (j : 𝒜.ι) : 𝒜.gr.toSubring ≤ 𝒜.R j := fun c hc => 𝒜.gr_mem j c hc

theorem valuation_eq_one_of_forall_le_one {γ : Subfield K} (h : ∀ c ∈ γ, v c ≤ 1) : ∀ c ∈ γ, c ≠ 0 → v c = 1 := fun c hc h0 => by
  refine le_antisymm (h c hc) ?_
  have h1 := h _ (γ.inv_mem hc)
  have hv : 0 < v c := zero_lt_iff.2 ((map_ne_zero v).2 h0)
  rwa [map_inv₀, inv_le_one₀ hv] at h1

theorem valuation_eq_one_of_mem_groundField (j : 𝒜.ι) : ∀ c ∈ 𝒜.gr, c ≠ 0 → v c = 1 := valuation_eq_one_of_forall_le_one fun c hc => 𝒜.R_le j (𝒜.gr_mem j c hc)

theorem exists_eq_div_chartRing (i : 𝒜.ι) (f : K) : ∃ a ∈ 𝒜.R i, ∃ b ∈ 𝒜.R i, b ≠ 0 ∧ f = a / b := by
  classical
  have key : ∀ f : K, f ≠ 0 → v f ≤ 1 → ∃ b ∈ 𝒜.R i, b ≠ 0 ∧ f * b ∈ 𝒜.R i := fun f h0 h1 => by
    obtain ⟨j, hij, hj⟩ := 𝒜.elu i {f} (by simpa using h0.symm)
    obtain ⟨b, hb, hfb, u, -, hu, a, hba⟩ := 𝒜.den i j hij f ((hj f (Finset.mem_singleton_self f)).1 h1)
    refine ⟨b, hb, ?_, hfb⟩
    rw [hba]
    refine mul_ne_zero (by rintro rfl; simp at hu) (Finset.prod_ne_zero_iff.2 fun y hy => ?_)
    exact zpow_ne_zero _ (𝒜.X_mem j y hy).2
  by_cases h0 : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
  rcases le_total (v f) 1 with h | h
  · obtain ⟨b, hb, hb0, hfb⟩ := key f h0 h
    exact ⟨_, hfb, b, hb, hb0, by field_simp⟩
  · obtain ⟨b, hb, hb0, hfb⟩ := key f⁻¹ (inv_ne_zero h0) (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    exact ⟨b, hb, _, hfb, mul_ne_zero (inv_ne_zero h0) hb0, by field_simp⟩

theorem exists_isThickPBasisRing_chartRing (hg : IsFFiniteSubfield 𝒜.gr) (j : 𝒜.ι) : ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP K p),
    Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p v (𝒜.R j) (𝒜.t j) := by
  classical
  have hp : (ringChar 𝒜.gr).Prime := hg.2.1
  haveI : Fact (ringChar 𝒜.gr).Prime := ⟨hp⟩
  haveI hc : CharP K (ringChar 𝒜.gr) := (𝒜.gr.subtype.charP_iff_charP _).1 (ringChar.charP _)
  have hq : ringExpChar K = ringChar 𝒜.gr := ringExpChar.eq K _
  have hpb := 𝒜.pb j
  have hth := 𝒜.thick
  rw [hq] at hpb hth
  generalize ringChar 𝒜.gr = p at *
  refine ⟨p, inferInstance, hc, hth, fun f => ?_, hpb.2, 𝒜.t_mem j, 𝒜.R_le j, 𝒜.noetherian j⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_chartRing 𝒜 j f
  obtain ⟨c, -, hc'⟩ := hpb.2 (a * b ^ (p - 1)) (mul_mem ha (pow_mem hb _))
  have hbp : b ^ p = b ^ (p - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  have hex : a / b = ∑ I, (∏ i, 𝒜.t j i ^ (I i : ℕ)) * (c I / b) ^ p := by
    have : a / b = a * b ^ (p - 1) / b ^ p := by rw [hbp]; field_simp
    rw [this, hc', Finset.sum_div]
    exact Finset.sum_congr rfl fun I _ => by rw [div_pow, mul_div_assoc]; rfl
  refine ⟨fun I => c I / b, hex, fun y hy => funext fun I => sub_eq_zero.1 (hpb.1 (fun I => y I - c I / b) ?_ I)⟩
  simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 (hy.symm.trans hex)

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem exists_uniform_bound_of_groundField_bound (i : 𝒜.ι) (Q Q' : 𝒜.R i →+* F) (hQ : ∀ f, ‖Q f‖ ≤ 1) (hQ' : ∀ f, ‖Q' f‖ ≤ 1)
    (h1 : ∀ f, ‖Q' f - Q f‖ < 1)
    (h2 : ∃ θ : ℝ, θ < 1 ∧ ∀ c (hc : c ∈ 𝒜.gr), ‖Q' ⟨c, 𝒜.gr_mem i c hc⟩ - Q ⟨c, 𝒜.gr_mem i c hc⟩‖ ≤ θ) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q' f - Q f‖ ≤ θ := by
  classical
  obtain ⟨θ₀, hθ₀, h2⟩ := h2
  obtain ⟨s, hs, hgen⟩ := 𝒜.gensG i
  obtain ⟨θ, hθ, hθ0, hθs⟩ : ∃ θ : ℝ, θ < 1 ∧ θ₀ ≤ θ ∧ ∀ x : s, ‖Q' ⟨x, hs x.2⟩ - Q ⟨x, hs x.2⟩‖ ≤ θ := by
    obtain ⟨θ, hθ, hall⟩ := (Set.finite_range fun x : s => ‖Q' ⟨x, hs x.2⟩ - Q ⟨x, hs x.2⟩‖).insert θ₀ |>.exists_maximal
      ⟨θ₀, Set.mem_insert _ _⟩
    refine ⟨θ, ?_, le_of_not_gt fun h => (hall (Set.mem_insert _ _) h.le).not_gt h, fun x => le_of_not_gt fun h =>
      (hall (Set.mem_insert_of_mem _ ⟨x, rfl⟩) h.le).not_gt h⟩
    rcases hθ with rfl | ⟨x, rfl⟩
    · exact hθ₀
    · exact h1 _
  have hθn : 0 ≤ θ := le_trans (le_trans (norm_nonneg _) (h2 0 (zero_mem _))) hθ0
  have hmul : ∀ a b : 𝒜.R i, ‖Q' a - Q a‖ ≤ θ → ‖Q' b - Q b‖ ≤ θ → ‖Q' (a * b) - Q (a * b)‖ ≤ θ := fun a b ha hb => by
    have e : Q' (a * b) - Q (a * b) = Q' a * (Q' b - Q b) + (Q' a - Q a) * Q b := by rw [map_mul, map_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hQ' a)).trans hb
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hQ b)).trans ha
  have hcl : ∀ x ∈ Subring.closure ((𝒜.gr : Set K) ∪ ↑s), ∃ h : x ∈ 𝒜.R i, ‖Q' ⟨x, h⟩ - Q ⟨x, h⟩‖ ≤ θ := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨_, (h2 x hx).trans hθ0⟩
      · exact ⟨_, hθs ⟨x, hx⟩⟩
    | zero => exact ⟨zero_mem _, by rw [show (⟨0, _⟩ : 𝒜.R i) = 0 from rfl]; simpa using hθn⟩
    | one => exact ⟨one_mem _, by rw [show (⟨1, _⟩ : 𝒜.R i) = 1 from rfl]; simpa using hθn⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx, ex⟩ := hx; obtain ⟨hy, ey⟩ := hy
      refine ⟨add_mem hx hy, ?_⟩
      rw [show (⟨x + y, _⟩ : 𝒜.R i) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ex ey)
    | neg x _ hx =>
      obtain ⟨hx, ex⟩ := hx
      refine ⟨neg_mem hx, ?_⟩
      rw [show (⟨-x, _⟩ : 𝒜.R i) = -⟨x, hx⟩ from rfl, map_neg, map_neg, neg_sub_neg, norm_sub_rev]
      exact ex
    | mul x y _ _ hx hy =>
      obtain ⟨hx, ex⟩ := hx; obtain ⟨hy, ey⟩ := hy
      exact ⟨mul_mem hx hy, hmul ⟨x, hx⟩ ⟨y, hy⟩ ex ey⟩
  refine ⟨θ, hθ, fun f => ?_⟩
  obtain ⟨a, ha, b, hb, hb1, hf⟩ := hgen f f.2
  obtain ⟨ha', ea⟩ := hcl a ha
  obtain ⟨hb', eb⟩ := hcl b hb
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
  have hi := 𝒜.inv_mem i b hb' hb1
  have hone : (⟨b, hb'⟩ : 𝒜.R i) * ⟨b⁻¹, hi⟩ = 1 := Subtype.ext (by simp [hb0])
  have ei : ‖Q' ⟨b⁻¹, hi⟩ - Q ⟨b⁻¹, hi⟩‖ ≤ θ := by
    have e : Q' ⟨b⁻¹, hi⟩ - Q ⟨b⁻¹, hi⟩ = Q' ⟨b⁻¹, hi⟩ * Q ⟨b⁻¹, hi⟩ * (Q ⟨b, hb'⟩ - Q' ⟨b, hb'⟩) := by
      have e1 := congrArg Q hone; have e2 := congrArg Q' hone
      rw [map_mul, map_one] at e1 e2
      linear_combination (-Q' ⟨b⁻¹, hi⟩) * e1 + Q ⟨b⁻¹, hi⟩ * e2
    rw [e, norm_mul, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hQ' _) (norm_nonneg _) (hQ _))).trans eb
  have : f = ⟨a, ha'⟩ * ⟨b⁻¹, hi⟩ := Subtype.ext (by simp [hf, div_eq_mul_inv])
  rw [this]
  exact hmul _ _ ea ei
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end GroundFieldInChartRing

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction
section
variable {K : Type u} [Field K] {γg : Subfield K} (v : Valuation K ℝ≥0)
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
variable {B B₀ : Type u} [CommRing B] {gB : Subring B} [CommRing B₀]

theorem isHenselianMap_evalPoint {R : Subring K} (hR : R ≤ v.integer) {gR : Subring R} {J : Ideal B} {κ : B₀ →+* B}
    {Pt : (B →+* F) → (R →+* F)} (hPt : IsHenselianMap gB gR J (PointExtension.valuationLtOneIdeal v R hR) κ (RingHom.id R) Pt)
    {e : ℕ} (p : (B →+* F) → Fin e → F) (p₀ : Fin e → B) (hp : ∀ i, IsPresentedFunctionWithResidue gB J (fun π => p π i) (p₀ i)) :
    IsHenselianMap gB (gR.map (C : R →+* MvPolynomial (Fin e) R)) J (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) κ C (fun π => Desingularization.HenselianFunctions.evalPoint (Pt π) (p π)) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := hPt
  refine ⟨eval₂Hom τ (fun i => Ideal.Quotient.mk J (p₀ i)), fun b a ha => ?_, fun b hb => ?_, fun c => ?_, ?_⟩
  · exact Desingularization.LogResolution.PushedBall.IsPresentedFunction.eval₂ Pt τ h1 p p₀ hp b a ha
  · have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ RingHom.ker (eval₂Hom τ (fun i => Ideal.Quotient.mk J (p₀ i))) :=
      Ideal.span_le.2 (by
        rintro _ ⟨r, hr, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, eval₂Hom_C]
        exact h2 r hr)
    exact this hb
  · obtain ⟨c', hc'⟩ := h3 c
    exact ⟨c', by simpa using hc'⟩
  · refine h4.imp id fun h4 hg => ?_
    obtain ⟨hg0, ι, hs, hτ, hl⟩ := h4 ((isGround_map_iff _ (C_injective _ _)).1 hg)
    let E := gR.equivMapOfInjective (C : R →+* MvPolynomial (Fin e) R) (C_injective _ _)
    have hE : ∀ c, ((E c : gR.map (C : R →+* MvPolynomial (Fin e) R)) : MvPolynomial (Fin e) R) = C (c : R) :=
      fun c => rfl
    refine ⟨hg0, ι.comp E.symm.toRingHom, hs.comp E.symm.surjective, fun c => ?_, fun π hπ => ?_⟩
    · obtain ⟨c, rfl⟩ := E.surjective c
      rw [hE, eval₂Hom_C, hτ]; simp
    · obtain ⟨θ, hθ, hb⟩ := hl π hπ
      refine ⟨θ, hθ, fun c => ?_⟩
      obtain ⟨c, rfl⟩ := E.surjective c
      rw [hE]
      simpa [Desingularization.HenselianFunctions.evalPoint] using hb c

theorem isHenselianMap_comp_C (R : Subring K) (hR : R ≤ v.integer) (m : ℕ) :
    IsHenselianMap (F := F) (groundPolynomial γg R m) (groundIn γg R) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m) (PointExtension.valuationLtOneIdeal v R hR) (C : R →+* MvPolynomial (Fin m) R)
      (RingHom.id R) (fun π => π.comp C) :=
  isHenselianMap_comp_ringHom C (fun r hr => Ideal.subset_span ⟨r, hr, rfl⟩) (fun c => ⟨c, rfl⟩) rfl

theorem groundIn_map_inclusion {R R' : Subring K} (hγ : γg.toSubring ≤ R') (h : R' ≤ R) :
    (groundIn γg R').map (Subring.inclusion h) = groundIn γg R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hγ hx⟩, hx, rfl⟩

theorem groundPolynomial_map {R R' : Subring K} (hγ : γg.toSubring ≤ R') (h : R' ≤ R) {e e' : ℕ}
    (φ : MvPolynomial (Fin e') R' →+* MvPolynomial (Fin e) R) (hφ : ∀ r, φ (C r) = C (Subring.inclusion h r)) :
    (groundPolynomial γg R' e').map φ = groundPolynomial γg R e := by
  unfold groundPolynomial
  rw [← groundIn_map_inclusion hγ h, Subring.map_map, Subring.map_map]
  congr 1
  exact RingHom.ext hφ

theorem isHenselianMap_restrict {R R' : Subring K} (hR : R ≤ v.integer) (h : R' ≤ R) (hγ : γg.toSubring ≤ R') {J : Ideal B}
    {κ : B₀ →+* B} {Pt : (B →+* F) → (R →+* F)}
    (hPt : IsHenselianMap gB (groundIn γg R) J (PointExtension.valuationLtOneIdeal v R hR) κ (RingHom.id R) Pt) :
    IsHenselianMap gB (groundIn γg R') J (PointExtension.valuationLtOneIdeal v R' (h.trans hR)) κ (RingHom.id R')
      (fun π => (Pt π).comp (Subring.inclusion h)) :=
  isHenselianMap_comp hPt (isHenselianMap_comp_ringHom (Subring.inclusion h) (fun _ hb => hb) (fun c => ⟨Subring.inclusion h c, rfl⟩)
    (groundIn_map_inclusion hγ h))

def IsTestPoint (R : Subring K) {e : ℕ} (π₀ : MvPolynomial (Fin e) R →+* F) : Prop :=
  ∀ (g : Subring R) (f f' : (MvPolynomial (Fin e) R →+* F) → F), IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f →
    IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' → f π₀ = f' π₀ → ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = f' π

theorem eq_of_eq_at_isTestPoint (R : Subring K) (_hR : R ≤ v.integer) (_hn : IsIntegrallyClosed R) {e : ℕ}
    {f g : (MvPolynomial (Fin e) R →+* F) → F} (hf : IsPresentedFunction (groundPolynomial γg R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f)
    (hg : IsPresentedFunction (groundPolynomial γg R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) g)
    (π₀ : MvPolynomial (Fin e) R →+* F) (_hπ₀ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π₀) (hinj : IsTestPoint v R π₀)
    (h0 : f π₀ = g π₀) : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = g π := hinj _ f g hf hg h0
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

theorem isAdmissible_and_isTestPoint_scaled {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {e : ℕ} {s : Fin e → F}
    (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) ∧
      IsTestPoint v (𝒜.R j) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) := by
  refine ⟨(PointExtension.isAdmissible_and_injective_evalPoint_mul_gaussPoint 𝒜 hP hs j ν hν).1, fun g f f' hf hf' h0 => ?_⟩
  obtain ⟨p, _, _, hT⟩ := exists_isThickPBasisRing_chartRing 𝒜 𝒜.gr_fgr j
  exact IsPresentedFunction.eq_of_eq_at_gaussPoint p hT (P : K →+* F) hP s ν hν (𝒜.R_le j ν.2) hs hf hf' h0

theorem isHenselianMap_of_isLetterExtension {e : ℕ} {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T) :
    IsHenselianMap (groundPolynomial 𝒜.gr (𝒜.R j) e) (groundIn 𝒜.gr (𝒜.R i)) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (PointExtension.valuationLtOneIdeal v (𝒜.R i) (𝒜.R_le i)) C
      (RingHom.id _) T := by
  obtain ⟨⟨τ, h1, h2, h3, h4, h5⟩, -, -⟩ := hT
  refine ⟨τ, h1, fun b hb => h2 b hb, fun c => h3 c, Or.inr (isGroundLinked_groundPolynomial_groundIn (groundField_le_chartRing 𝒜 i) (groundField_le_chartRing 𝒜 j)
    (fun c => h4 c c.2) fun π hπ => ?_)⟩
  obtain ⟨θ, hθ, hb⟩ := h5 π hπ
  exact ⟨θ, hθ, fun c => hb c c.2⟩
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
