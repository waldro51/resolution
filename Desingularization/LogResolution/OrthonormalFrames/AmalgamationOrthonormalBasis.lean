module

public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation

@[expose] public section

section AmalgamData

universe u
namespace Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  [IsUltrametricDist S]

theorem norm_eq_of_sub_lt {F : Type u} [NormedField F] [IsUltrametricDist F] {a b : F}
    (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : b = a + (-(a - b)) := by ring
  rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact ne_of_gt h),
    norm_neg]
  exact max_eq_left h.le

theorem exists_norm_sub_map_lt_of_immediate {f : E' →+* N} (hImm : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖) {d : ℕ} (c : Fin d → N)
    {m : ℝ} (hm : 0 < m) (hc : ∀ i, ‖c i‖ ≤ m) : ∃ g : Fin d → E', ∀ i, ‖c i - f (g i)‖ < m := by
  have key : ∀ i, ∃ g : E', ‖c i - f g‖ < m := by
    intro i
    rcases lt_or_eq_of_le (hc i) with h | h
    · exact ⟨0, by simpa using h⟩
    · have hne : c i ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h
        linarith
      obtain ⟨g, hg⟩ := hImm (c i) hne
      exact ⟨g, h ▸ hg⟩
  choose g hg using key
  exact ⟨g, hg⟩

theorem norm_sum_mul_le {d : ℕ} (f₁ : N →+* S) (hf₁ : ∀ x, ‖f₁ x‖ = ‖x‖) (f₂ : E →+* S)
    (hf₂ : ∀ x, ‖f₂ x‖ = ‖x‖) (b : Fin d → E) (hb : ∀ i, ‖b i‖ ≤ 1) (c : Fin d → N) {r : ℝ}
    (hr : 0 ≤ r) (hc : ∀ i, ‖c i‖ ≤ r) : ‖∑ i, f₁ (c i) * f₂ (b i)‖ ≤ r := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro i _
  rw [norm_mul, hf₁, hf₂]
  calc ‖c i‖ * ‖b i‖ ≤ r * 1 := mul_le_mul (hc i) (hb i) (norm_nonneg _) hr
    _ = r := mul_one r

end

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  [IsUltrametricDist S] [IsUltrametricDist N] {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S}
  {f₂ : E →+* S} {d : ℕ} {b : Fin d → E}

structure AmalgamData (σ : E' →+* E) (f : E' →+* N) (f₁ : N →+* S) (f₂ : E →+* S) (b : Fin d → E) : Prop where
  hc : ∀ x, f₁ (f x) = f₂ (σ x)
  hf : ∀ x, ‖f x‖ = ‖x‖
  hf₁ : ∀ x, ‖f₁ x‖ = ‖x‖
  hf₂ : ∀ x, ‖f₂ x‖ = ‖x‖
  exists_norm_sub_map_lt : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖
  hb : ∀ i, ‖b i‖ ≤ 1
  horth : ∀ (c : Fin d → E') i, ‖c i‖ ≤ ‖∑ i', σ (c i') * b i'‖

theorem exists_norm_sub_lt_and_le_norm_of_max_coord (D : AmalgamData σ f f₁ f₂ b) (c : Fin d → N) (i0 : Fin d) (h0 : 0 < ‖c i0‖)
    (hmax : ∀ i, ‖c i‖ ≤ ‖c i0‖) :
    ∃ e : E, ‖(∑ i, f₁ (c i) * f₂ (b i)) - f₂ e‖ < ‖c i0‖ ∧ ‖c i0‖ ≤ ‖f₂ e‖ := by
  obtain ⟨g, hg⟩ := exists_norm_sub_map_lt_of_immediate D.exists_norm_sub_map_lt c h0 hmax
  refine ⟨∑ i, σ (g i) * b i, ?_, ?_⟩
  · have hrw : (∑ i, f₁ (c i) * f₂ (b i)) - f₂ (∑ i, σ (g i) * b i) =
        ∑ i, f₁ (c i - f (g i)) * f₂ (b i) := by
      simp only [map_sum, map_mul, ← D.hc, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hrw]
    obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.univ) ⟨i0, Finset.mem_univ _⟩ (fun i => f₁ (c i - f (g i)) * f₂ (b i))
    refine lt_of_le_of_lt hi ?_
    rw [norm_mul, D.hf₁, D.hf₂]
    calc _ ≤ ‖c i - f (g i)‖ * 1 := mul_le_mul_of_nonneg_left (D.hb i) (norm_nonneg _)
      _ < _ := by rw [mul_one]; exact hg i
  · rw [D.hf₂]
    have h1 := D.horth g i0
    have h2 : ‖f (g i0)‖ = ‖c i0‖ := norm_eq_of_sub_lt (hg i0)
    rw [D.hf] at h2
    linarith

theorem le_norm_of_sub_lt {a b : S} {m : ℝ} (h : ‖a - b‖ < m) (hb : m ≤ ‖b‖) : m ≤ ‖a‖ := by
  have hab : a = b + (a - b) := by ring
  rw [hab, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_trans hb (le_max_left _ _)

theorem norm_coord_le_norm_sum (D : AmalgamData σ f f₁ f₂ b) (c : Fin d → N) (i : Fin d) :
    ‖c i‖ ≤ ‖∑ i, f₁ (c i) * f₂ (b i)‖ := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖c i‖)
  rcases eq_or_lt_of_le (norm_nonneg (c i0)) with h | h
  · have hle := hi0 i
    rw [← h] at hle
    exact le_trans hle (norm_nonneg _)
  · obtain ⟨e, he1, he2⟩ := exists_norm_sub_lt_and_le_norm_of_max_coord D c i0 h hi0
    exact le_trans (hi0 i) (le_norm_of_sub_lt he1 he2)

theorem exists_norm_sub_lt_norm_sum (D : AmalgamData σ f f₁ f₂ b) (c : Fin d → N) (hx : (∑ i, f₁ (c i) * f₂ (b i)) ≠ 0) :
    ∃ e : E, ‖(∑ i, f₁ (c i) * f₂ (b i)) - f₂ e‖ < ‖∑ i, f₁ (c i) * f₂ (b i)‖ := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · exact absurd (by simp) hx
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖c i‖)
  rcases eq_or_lt_of_le (norm_nonneg (c i0)) with h | h
  · exfalso
    apply hx
    have hz : ∀ i, c i = 0 := fun i => norm_eq_zero.1 (le_antisymm (h ▸ hi0 i) (norm_nonneg _))
    simp [hz]
  · obtain ⟨e, he1, he2⟩ := exists_norm_sub_lt_and_le_norm_of_max_coord D c i0 h hi0
    exact ⟨e, lt_of_lt_of_le he1 (norm_coord_le_norm_sum D c i0)⟩

end
end Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

end AmalgamData

section SpanSubfield

universe u
namespace Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  {d : ℕ}

def spanSet (f₁ : N →+* S) (f₂ : E →+* S) (b : Fin d → E) : Set S :=
  {x | ∃ c : Fin d → N, x = ∑ i, f₁ (c i) * f₂ (b i)}

variable {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S} {f₂ : E →+* S} {b : Fin d → E}

theorem zero_mem_spanSet : (0 : S) ∈ spanSet f₁ f₂ b := ⟨0, by simp⟩

theorem add_mem_spanSet {x y : S} (hx : x ∈ spanSet f₁ f₂ b) (hy : y ∈ spanSet f₁ f₂ b) : x + y ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩

theorem neg_mem_spanSet {x : S} (hx : x ∈ spanSet f₁ f₂ b) : -x ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨-c, by simp [neg_mul, Finset.sum_neg_distrib]⟩

theorem map_mul_mem_spanSet (n : N) {x : S} (hx : x ∈ spanSet f₁ f₂ b) : f₁ n * x ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => n * c i, by simp [Finset.mul_sum, mul_assoc]⟩

theorem sum_mem_spanSet {ι : Type} (s : Finset ι) (g : ι → S) (h : ∀ i ∈ s, g i ∈ spanSet f₁ f₂ b) :
    ∑ i ∈ s, g i ∈ spanSet f₁ f₂ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_spanSet (f₁ := f₁) (f₂ := f₂) (b := b))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_spanSet (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    (x : E) : f₂ x ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hspan x
  exact ⟨fun i => f (c i), by simp [map_sum, map_mul, hc]⟩

theorem one_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x))
    (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) : (1 : S) ∈ spanSet f₁ f₂ b := by
  simpa using map_mem_spanSet hc hspan 1

theorem mul_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    {x y : S} (hx : x ∈ spanSet f₁ f₂ b) (hy : y ∈ spanSet f₁ f₂ b) : x * y ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  rw [Finset.sum_mul]
  refine sum_mem_spanSet _ _ fun i _ => ?_
  rw [mul_assoc, Finset.mul_sum]
  refine map_mul_mem_spanSet _ (sum_mem_spanSet _ _ fun j _ => ?_)
  rw [mul_left_comm, ← map_mul]
  exact map_mul_mem_spanSet _ (map_mem_spanSet hc hspan _)

theorem inv_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    {x : S} (hx : x ∈ spanSet f₁ f₂ b) : x⁻¹ ∈ spanSet f₁ f₂ b := by
  let _ : Algebra N S := f₁.toAlgebra
  let A : Submodule N S := Submodule.span N (Set.range fun i => f₂ (b i))
  have hA : ∀ y, y ∈ A ↔ y ∈ spanSet f₁ f₂ b := by
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
  let B : Subalgebra N S := A.toSubalgebra ((hA 1).2 (one_mem_spanSet hc hspan))
    (fun x y hx hy => (hA _).2 (mul_mem_spanSet hc hspan ((hA x).1 hx) ((hA y).1 hy)))
  have hfg : (Subalgebra.toSubmodule B).FG := by
    have hBA : Subalgebra.toSubmodule B = A := rfl
    rw [hBA]
    exact Submodule.fg_span (Set.finite_range _)
  have hxB : x ∈ B := (hA x).2 hx
  have hint : IsIntegral N x := IsIntegral.of_mem_of_fg B hfg x hxB
  have hinv := B.inv_mem_of_algebraic (x := ⟨x, hxB⟩) hint.isAlgebraic
  exact (hA _).1 hinv

def spanSubfield (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) :
    Subfield S where
  carrier := spanSet f₁ f₂ b
  zero_mem' := zero_mem_spanSet
  add_mem' := add_mem_spanSet
  neg_mem' := neg_mem_spanSet
  one_mem' := one_mem_spanSet hc hspan
  mul_mem' := mul_mem_spanSet hc hspan
  inv_mem' := fun _ hx => inv_mem_spanSet hc hspan hx

end
end Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

end SpanSubfield

section SpanSetSphericalCompleteness

universe u
namespace Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  [IsUltrametricDist S] [IsUltrametricDist N] {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S}
  {f₂ : E →+* S} {d : ℕ} {b : Fin d → E}

theorem sphericallyComplete_of_mem_iff_mem_spanSet (D : AmalgamData σ f f₁ f₂ b) (hN : Desingularization.AbsorbingWords.SphericallyComplete N) (Hs : Subfield S)
    (hHs : ∀ x, x ∈ Hs ↔ x ∈ spanSet f₁ f₂ b) : Desingularization.AbsorbingWords.SphericallyComplete Hs := by
  intro T hT hpair
  have hex : ∀ x : Hs, ∃ c : Fin d → N, (x : S) = ∑ i, f₁ (c i) * f₂ (b i) :=
    fun x => (hHs x).1 x.2
  choose co hco using hex
  have hdiff : ∀ x y : Hs, dist x y = ‖∑ i, f₁ (co x i - co y i) * f₂ (b i)‖ := by
    intro x y
    rw [Subtype.dist_eq, dist_eq_norm, hco x, hco y]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  have hcd : ∀ x y : Hs, ∀ i, ‖co x i - co y i‖ ≤ dist x y := by
    intro x y i
    rw [hdiff]
    exact norm_coord_le_norm_sum D (fun i => co x i - co y i) i
  have hr : ∀ a ∈ T, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨z, hz, -⟩ := hpair a ha a ha
    exact le_trans dist_nonneg (Metric.mem_closedBall.1 hz)
  have hcoord : ∀ i, ∃ n : N, ∀ a ∈ T, ‖n - co a.1 i‖ ≤ a.2 := by
    intro i
    let Ti : Set (N × ℝ) := (fun a : Hs × ℝ => (co a.1 i, a.2)) '' T
    obtain ⟨n, hn⟩ := hN Ti (hT.image _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      obtain ⟨z, hz, hz'⟩ := hpair a ha a' ha'
      refine ⟨co z i, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_trans (hcd z a.1 i) (Metric.mem_closedBall.1 hz)
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_trans (hcd z a'.1 i) (Metric.mem_closedBall.1 hz'))
    refine ⟨n, fun a ha => ?_⟩
    have h1 := Set.mem_iInter₂.1 hn (co a.1 i, a.2) ⟨a, ha, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    exact h1
  choose n hn using hcoord
  refine ⟨⟨∑ i, f₁ (n i) * f₂ (b i), (hHs _).2 ⟨n, rfl⟩⟩, Set.mem_iInter₂.2 fun a ha => ?_⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, hco a.1]
  have h2 : (∑ i, f₁ (n i) * f₂ (b i)) - ∑ i, f₁ (co a.1 i) * f₂ (b i) =
      ∑ i, f₁ (n i - co a.1 i) * f₂ (b i) := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h2]
  exact norm_sum_mul_le f₁ D.hf₁ f₂ D.hf₂ b D.hb _ (hr a ha) fun i => hn i a ha

end
end Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

end SpanSetSphericalCompleteness

section AmalgamationOrthonormalBasis

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem amalgamationOrthonormalBasis_of_orthonormalPBasis {p : ℕ} (hPB : AdditivePolynomials.OrthonormalPBasisStability.{u} p) : AmalgamationOrthonormalBasis.{u} p := by
  intro E' E N _ _ _ _ _ _ σ f d j b u hσ hf hN hImm hb hspan horth hu
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomp⟩ :=
    AlgClosedValuedFields.amalgamationProperty.{u} E' N E f σ (fun x => ⟨hf x, hσ x⟩)
  have hc : ∀ x, f₁ (f x) = f₂ (σ x) := fun x => RingHom.congr_fun hcomp x
  have D : AmalgamationSpan.AmalgamData σ f f₁ f₂ b := ⟨hc, hf, hf₁, hf₂, hImm, hb, horth⟩
  let Hs := AmalgamationSpan.spanSubfield hc hspan
  have h1 : ∀ x, f₁ x ∈ Hs := fun x => by
    have := AmalgamationSpan.map_mul_mem_spanSet (f₁ := f₁) (f₂ := f₂) (b := b) x (AmalgamationSpan.one_mem_spanSet hc hspan)
    rwa [mul_one] at this
  let f' : E →+* Hs := f₂.codRestrict Hs (fun x => AmalgamationSpan.map_mem_spanSet hc hspan x)
  let σ' : N →+* Hs := f₁.codRestrict Hs h1
  have hf' : FiberSystems.IsIsometric f' := fun x => hf₂ x
  have hσ' : FiberSystems.IsIsometric σ' := fun x => hf₁ x
  have hsph : Desingularization.AbsorbingWords.SphericallyComplete Hs := AmalgamationSpan.sphericallyComplete_of_mem_iff_mem_spanSet D hN Hs (fun _ => Iff.rfl)
  have hsum : ∀ c : Fin d → N,
      ((∑ i, σ' (c i) * f' (b i) : Hs) : S) = ∑ i, f₁ (c i) * f₂ (b i) := by
    intro c
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  have : CharP E p := charP_of_injective_ringHom σ.injective p
  refine ⟨Hs, inferInstance, inferInstance, f', σ', hf', hσ',
    RingHom.ext fun x => Subtype.ext (hc x).symm, hsph, ?_, ?_, ?_⟩
  · refine hPB.2.2.2 E Hs f' (Fin j) u hf' hu hsph ?_
    intro x hx
    obtain ⟨c, hcx⟩ := x.2
    have hx' : (∑ i, f₁ (c i) * f₂ (b i)) ≠ 0 := by
      rw [← hcx]; exact fun h => hx (Subtype.ext h)
    obtain ⟨e, he⟩ := AmalgamationSpan.exists_norm_sub_lt_norm_sum D c hx'
    refine ⟨e, ?_⟩
    show ‖(x : S) - f₂ e‖ < ‖(x : S)‖
    rw [hcx]
    exact he
  · intro x
    obtain ⟨c, hcx⟩ := x.2
    exact ⟨c, Subtype.ext (by rw [hsum]; exact hcx)⟩
  · intro c i
    show ‖c i‖ ≤ ‖((∑ i', σ' (c i') * f' (b i') : Hs) : S)‖
    rw [hsum]
    exact AmalgamationSpan.norm_coord_le_norm_sum D c i

end Desingularization.LogResolution.DeckTransformations

end AmalgamationOrthonormalBasis
