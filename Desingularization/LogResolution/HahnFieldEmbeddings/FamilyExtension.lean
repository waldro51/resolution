module

public import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyExtensionToAdjoin

@[expose] public section

section TorusActionAdjoin

open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
universe u

variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {m : ℕ} {b : Fin m → Ω}
variable {κg : Subfield Ω}

theorem norm_one_add_eq_one (ha : IsGaussTuple (normValuation Ω) K.val a 1) (l : Fin N) : ‖1 + a l‖ = 1 := by
  have h1 := (norm_eq_and_le_of_isGaussTuple ha).1 l
  have h2 := (norm_eq_and_le_of_isGaussTuple ha).2 (MvPolynomial.C 1 + MvPolynomial.X l) 0
  simp at h2
  refine le_antisymm ?_ h2
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  simp [h1]

theorem exists_isTorusAction_adjoinTuple [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i) (hb : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val b r)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (i : Fin m) (hN : 0 < N) :
    ∃ τ : AutomorphismFamily κg (adjoinTuple K b) a, τ.IsTorusAction K b i ∧ τ.HasGroupLaw := by
  classical
  set l : Fin N := ⟨0, hN⟩
  set L := adjoinTuple K a
  let u : Fin m → L := fun i' => if i' = i then 1 + ⟨a l, apply_mem_sup_adjoin_range K a l⟩ else 1
  have hu : ∀ i', ((u i' : L) : Ω) = if i' = i then 1 + a l else 1 := fun i' => by
    by_cases h : i' = i <;> simp [u, h]
  have hun : ∀ i', ‖((u i' : L) : Ω)‖ = 1 := fun i' => by
    rw [hu]; split_ifs
    · exact norm_one_add_eq_one ha l
    · exact norm_one
  have hb' := isGaussTuple_mul_of_norm_eq_one hb u hun
  set M := L ⊔ adjoin k (range b)
  have hLM : L ≤ M := le_sup_left
  obtain ⟨ψ, hψL, hψb, hψ⟩ := exists_isometric_extension_of_isGaussTuple hLM (apply_mem_sup_adjoin_range L b) le_rfl hr hb (φ := L.val)
    (fun _ => rfl) hb'
  have htr : IsSmall M := (hK.2.adjoinTuple a).adjoinTuple b
  obtain ⟨j, hj, hjψ⟩ := hB.ext M htr ψ hψ
  have hjL : ∀ z ∈ L, j z = z := fun z hz => (hjψ ⟨z, hLM hz⟩).trans (hψL ⟨z, hz⟩)
  have hjb : ∀ i', j (b i') = b i' * u i' := fun i' =>
    (hjψ ⟨b i', apply_mem_sup_adjoin_range L b i'⟩).trans (hψb i')
  have hja : ∀ i', j (a i') = a i' := fun i' => hjL _ (apply_mem_sup_adjoin_range K a i')
  have hjK : ∀ f ∈ K, j f = f := fun f hf => hjL f (mem_sup_adjoin_range_of_mem K a hf)
  have hu0 : ∀ i', ((u i' : L) : Ω) ≠ 0 := fun i' h => by
    have := hun i'; rw [h, norm_zero] at this; exact zero_ne_one this
  have hMm : M.map (j : Ω →ₐ[k] Ω) = M := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap]
      refine sup_le (fun z hz => ?_) (adjoin_le_iff.2 ?_)
      · show j z ∈ M
        rw [hjL z hz]; exact hLM hz
      · rintro _ ⟨i', rfl⟩
        show j (b i') ∈ M
        rw [hjb i']
        exact mul_mem (apply_mem_sup_adjoin_range L b i') (hLM (u i').2)
    · refine sup_le (fun y hy => (IntermediateField.mem_map _).2 ⟨y, hLM hy, hjL y hy⟩)
        (adjoin_le_iff.2 ?_)
      rintro _ ⟨i', rfl⟩
      refine (IntermediateField.mem_map _).2
        ⟨b i' * ((u i' : L) : Ω)⁻¹, mul_mem (apply_mem_sup_adjoin_range L b i') (inv_mem (hLM (u i').2)), ?_⟩
      change j (b i' * ((u i' : L) : Ω)⁻¹) = b i'
      rw [map_mul, map_inv₀, hjb i', hjL _ (u i').2]
      field_simp [hu0 i']
  have hX : adjoinTuple (adjoinTuple K b) a = M := sup_right_comm _ _ _
  let τ : AutomorphismFamily κg (adjoinTuple K b) a := ⟨j, hj, hja, by
    rw [hX]
    refine RelativeHenselization.image_henselizationOver_eq hK.isFFiniteSubfield (fun c hc => hLM (mem_sup_adjoin_range_of_mem K a (hK.mem_of_mem_ground c hc))) (RelativeHenselization.norm_eq_one_of_isAffineModel_of_ne_zero hK.1.choose_spec) j hj
      (isUniformlyNearId_of_forall_eq fun c hc => hjK c (hK.mem_of_mem_ground c hc)) (fun x hx => RelativeHenselization.mem_henselizationOver_of_mem ?_) (fun x hx => RelativeHenselization.mem_henselizationOver_of_mem ?_)
    · rw [← hMm]; exact (IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩
    · rw [← hMm] at hx
      obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
      simpa using hy, isUniformlyNearId_of_forall_eq fun c hc => hjK c (hK.mem_of_mem_ground c hc)⟩
  refine ⟨τ, ⟨l, hjK, fun i' => ?_⟩, ?_⟩
  · change j (b i') = _
    rw [hjb i', hu i']
    split_ifs <;> simp
  have hjU : ∀ (j' : Ω ≃ₐ[k] Ω), (∀ f ∈ K, j' f = f) → ∀ i', j' ((u i' : L) : Ω) =
      if i' = i then 1 + j' (a l) else 1 := fun j' _ i' => by
    rw [hu i']; split_ifs <;> simp
  let c : Fin N → adjoinTuple K b := fun t => if t = l then 1 else 0
  refine ⟨c, fun t => by by_cases h : t = l <;> simp [c, h], fun a' a'' _ Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  obtain ⟨j₁, -, hj₁K, hj₁a, hQ₁'⟩ := hQ₁
  obtain ⟨j₂, -, hj₂K, hj₂a, hQ₂'⟩ := hQ₂
  obtain ⟨j₃, -, hj₃K, hj₃a, hQ₃'⟩ := hQ₃
  simp only [↓reduceIte] at hQ₁' hQ₂' hQ₃'
  have hM1 : K ≤ adjoinTuple K b := le_sup_left
  have hK1 : ∀ f ∈ K, j₁ f = f := fun f hf => hj₁K ⟨f, hM1 hf⟩
  have hj3FixK : ∀ f ∈ K, j₃ f = f := fun f hf => hj₃K ⟨f, hM1 hf⟩
  have hK2 : ∀ f ∈ K, j₂ f = f := fun f hf => by
    rw [show j₂ f = Q₁ ⟨f, hM1 hf⟩ from hj₂K ⟨f, hM1 hf⟩, hQ₁']
    change j₁ (j f) = f
    rw [hjK f hf, hK1 f hf]
  have hb1 : ∀ i', j₁ (b i') = b i' := fun i' => hj₁K ⟨b i', apply_mem_sup_adjoin_range K b i'⟩
  have hb3 : ∀ i', j₃ (b i') = b i' := fun i' => hj₃K ⟨b i', apply_mem_sup_adjoin_range K b i'⟩
  have hb2 : ∀ i', j₂ (b i') = b i' * (if i' = i then 1 + a' l else 1) := fun i' => by
    rw [show j₂ (b i') = Q₁ ⟨b i', apply_mem_sup_adjoin_range K b i'⟩ from hj₂K ⟨b i', apply_mem_sup_adjoin_range K b i'⟩, hQ₁']
    change j₁ (j (b i')) = _
    rw [hjb i', map_mul, hb1, hjU j₁ hK1, hj₁a]
  have hQ : Q₂ = Q₃ := by
    refine algHom_ext_of_eq_on_tuple hM1 (apply_mem_sup_adjoin_range K b) le_rfl (fun f => ?_) (fun i' => ?_)
    · rw [hQ₂', hQ₃']
      change j₂ (j f) = j₃ (j f)
      rw [hjK f f.2, hK2 f f.2, hj3FixK f f.2]
    · rw [hQ₂', hQ₃']
      change j₂ (j (b i')) = j₃ (j (b i'))
      rw [hjb i', map_mul, map_mul, hb2, hb3, hjU j₂ hK2, hjU j₃ hj3FixK, hj₂a, hj₃a]
      split_ifs
      · simp only [c, if_pos rfl]
        push_cast
        ring
      · ring
  exact ⟨0, zero_lt_one, fun f => by rw [hQ]; simp⟩

end Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

end TorusActionAdjoin

section FamilyExtension

open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
universe u
variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

theorem range_append {M : ℕ} (c : Fin M → Ω) : range (Fin.append a c) = range a ∪ range c := by
  ext z
  simp only [mem_range, mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simp⟩
    | right j => exact Or.inr ⟨j, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd M i, by simp⟩
    · exact ⟨Fin.natAdd N j, by simp⟩

theorem adjoinTuple_append {M : ℕ} (c : Fin M → Ω) : adjoinTuple K (Fin.append a c) = adjoinTuple (adjoinTuple K c) a := by
  show K ⊔ adjoin k (range (Fin.append a c)) = (K ⊔ adjoin k (range c)) ⊔ adjoin k (range a)
  rw [range_append, adjoin_union, ← sup_assoc, sup_right_comm]

def restrictPairIndex (N M : ℕ) : Fin (N + N) → Fin ((N + M) + (N + M)) :=
  Fin.append (fun i => Fin.castAdd (N + M) (Fin.castAdd M i))
    (fun i => Fin.natAdd (N + M) (Fin.castAdd M i))

theorem restrictPairIndex_injective (N M : ℕ) : Function.Injective (restrictPairIndex N M) := by
  refine Fin.append_injective_iff.2 ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · simpa [Fin.ext_iff] using h
  · simpa [Fin.ext_iff] using h
  · rw [Fin.ext_iff] at h; simp at h; omega

theorem hasGroupLaw_append_of_eq {M : ℕ} {c : Fin M → Ω} (Φ : AutomorphismFamily κg K a) (Φ'' : AutomorphismFamily κg K (Fin.append a c))
    (h1 : ∀ f ∈ K, Φ''.g f = Φ.g f) (hP : Φ.HasGroupLaw) : Φ''.HasGroupLaw := by
  obtain ⟨c₀, hc₀, hlaw⟩ := hP
  refine ⟨Fin.append c₀ 0, fun t => ?_, fun a' a'' hG Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  · induction t using Fin.addCases with
    | left i => simpa using hc₀ i
    | right j => simp
  have hG2 : IsGaussTuple (normValuation Ω) K.val (Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M)) 1 := by
    have := isGaussTuple_comp_of_injective hG (restrictPairIndex_injective N M)
    have e : Fin.append a' a'' ∘ restrictPairIndex N M = Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M) := by
      funext t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [restrictPairIndex, Function.comp_apply, Fin.append_left]
      · simp only [restrictPairIndex, Function.comp_apply, Fin.append_right]
    rw [e] at this
    exact this
  have res : ∀ (a₁ : Fin (N + M) → Ω) (Q Q' : K →ₐ[k] Ω), Φ''.MovesTo true a₁ Q Q' →
      Φ.MovesTo true (a₁ ∘ Fin.castAdd M) Q Q' := by
    rintro a₁ Q Q' ⟨j, hj, hjK, hja, hQ⟩
    refine ⟨j, hj, hjK, fun i => ?_, fun f => ?_⟩
    · have := hja (Fin.castAdd M i); simpa using this
    · have := hQ f
      simp only [↓reduceIte] at this ⊢
      rw [this, h1 f f.2]
  have h3 := res _ _ _ hQ₃
  have e3 : ((fun t => a' t + a'' t + ((Fin.append c₀ 0 t : K) : Ω) * a' t * a'' t) ∘ Fin.castAdd M) =
      fun i => (a' ∘ Fin.castAdd M) i + (a'' ∘ Fin.castAdd M) i + (c₀ i : Ω) *
        (a' ∘ Fin.castAdd M) i * (a'' ∘ Fin.castAdd M) i := by
    funext i; simp
  rw [e3] at h3
  exact hlaw _ _ hG2 Q₁ Q₂ Q₃ (res _ _ _ hQ₁) (res _ _ _ hQ₂) h3

end Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

namespace Desingularization.LogResolution.AdditiveWords
universe u
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

theorem familiesExtend (k Ω : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : FamiliesExtend k Ω := by
  intro κg hB K N a hK ha
  refine ⟨fun m b r hr hb => ⟨isGaussTuple_swap ha hb, fun Φ => exists_extension_to_adjoinTuple hB hK hr hb Φ,
    fun i hN => exists_isTorusAction_adjoinTuple hB hK hr hb ha i hN⟩, fun M c hc Φ => ?_⟩
  have h11 : (1 : Fin (N + M) → ℝ≥0) = Fin.append (fun _ => (1 : ℝ≥0)) (fun _ => 1) := by
    funext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;> simp
  rw [h11] at hc
  have hcKa : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val c (fun _ => 1) := isGaussTuple_of_append hc
  obtain ⟨Φ', h1, h2, -, -⟩ := exists_extension_to_adjoinTuple hB hK (fun _ => one_pos) hcKa Φ
  have hKh : ∀ f ∈ K, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => RelativeHenselization.mem_henselizationOver_of_mem (mem_sup_adjoin_range_of_mem K a hf)
  let Φ'' : AutomorphismFamily κg K (Fin.append a c) := ⟨Φ'.g, Φ'.iso, fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · rw [Fin.append_left]; exact Φ'.apply_param_eq i
      · rw [Fin.append_right]; exact h2 j, by rw [adjoinTuple_append]; exact Φ'.hens_eq, Φ'.linked⟩
  refine ⟨Φ'', h1, fun hP => hasGroupLaw_append_of_eq Φ Φ'' (fun f hf => h1 f (hKh f hf)) hP,
    fun hT' f hf hf0 => ?_⟩
  change ‖Φ'.g f - f‖ < ‖f‖
  rw [h1 f (hKh f hf)]; exact hT' f hf hf0

end Desingularization.LogResolution.AdditiveWords

end FamilyExtension
