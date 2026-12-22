module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
public import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
public import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange

@[expose] public section

section GaussTupleChartExtension

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}


open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

def congModIdeal (R R' : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (hR : R ≤ R') : Subalgebra k Ω where
  carrier := {g | g ∈ R' ∧ ∃ g₀ ∈ R, MemIdealSpan R' z (g - g₀)}
  mul_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨mul_mem ha hb, a₀ * b₀, mul_mem ha₀ hb₀, ?_⟩
    have : a * b - a₀ * b₀ = a * (b - b₀) + b₀ * (a - a₀) := by ring
    rw [this]; exact (hB.mul_left ha).add (hA.mul_left (hR hb₀))
  add_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨add_mem ha hb, a₀ + b₀, add_mem ha₀ hb₀, ?_⟩
    have : a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) := by ring
    rw [this]; exact hA.add hB
  algebraMap_mem' c := ⟨R'.algebraMap_mem c, algebraMap k Ω c, R.algebraMap_mem c, by
    rw [sub_self]; exact MemIdealSpan.zero⟩

def polyEvalSubalgebra {l : IntermediateField k Ω} (R : Subalgebra k Ω) {N : ℕ} (z : Fin N → Ω) : Subalgebra k Ω where
  carrier := {g | ∃ P : MvPolynomial (Fin N) l, (∀ d, ((P.coeff d : l) : Ω) ∈ R) ∧ g = MvPolynomial.aeval z P}
  mul_mem' := by
    classical
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, fun d => ?_, (map_mul _ _ _).symm⟩
    rw [MvPolynomial.coeff_mul]
    push_cast
    exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact add_mem (hP d) (hQ d), (map_add _ _ _).symm⟩
  algebraMap_mem' c := by
    classical
    refine ⟨MvPolynomial.C (algebraMap k l c), fun d => ?_, by rw [MvPolynomial.aeval_C]; rfl⟩
    rw [MvPolynomial.coeff_C]
    split_ifs
    exacts [R.algebraMap_mem c, zero_mem _]

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

def SpannedModMaximal (w : Valuation Ω ℝ≥0) (R : Subalgebra k Ω) {n : ℕ} (W : Fin n → Ω) (f : Ω) : Prop :=
  ∃ g : (Fin n → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    w (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) < 1

theorem SpannedModMaximal.add {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} {f f' : Ω} (h : SpannedModMaximal w R W f) (h' : SpannedModMaximal w R W f') :
    SpannedModMaximal w R W (f + f') := by
  obtain ⟨g, hg, h1⟩ := h
  obtain ⟨g', hg', h2⟩ := h'
  refine ⟨g + g', fun I => add_mem (hg I) (hg' I), ?_⟩
  have : f + f' - ∑ I, pMonomial (ringExpChar Ω) W I * (g + g') I ^ (ringExpChar Ω) =
      (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) +
        (f' - ∑ I, pMonomial (ringExpChar Ω) W I * g' I ^ (ringExpChar Ω)) := by
    simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]; ring
  rw [this]; exact Valuation.map_add_lt _ h1 h2

omit [CharP Ω (ringExpChar Ω)] in
theorem SpannedModMaximal.of_valuation_lt_one {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} {f : Ω} (h : w f < 1) : SpannedModMaximal w R W f :=
  ⟨0, fun _ => zero_mem _, by simpa [hq.out.ne_zero] using h⟩

omit [CharP Ω (ringExpChar Ω)] in
theorem SpannedModMaximal.pMonomial_mul_pow {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} (I : Fin n → Fin (ringExpChar Ω)) {g : Ω}
    (hg : g ∈ R) : SpannedModMaximal w R W (pMonomial (ringExpChar Ω) W I * g ^ (ringExpChar Ω)) := by
  classical
  refine ⟨Pi.single I g, fun J => ?_, ?_⟩
  · rw [Pi.single_apply]; split_ifs; exacts [hg, zero_mem _]
  · rw [Finset.sum_eq_single I (fun J _ hJ => by simp [Pi.single_apply, hJ, hq.out.ne_zero]) (by simp)]
    simp

omit hq [CharP Ω (ringExpChar Ω)] in
theorem SpannedModMaximal.mul_pow {R : Subalgebra k Ω} (hR : ∀ f ∈ R, w f ≤ 1) {n : ℕ} {W : Fin n → Ω} {f u : Ω} (h : SpannedModMaximal w R W f)
    (hu : u ∈ R) : SpannedModMaximal w R W (f * u ^ (ringExpChar Ω)) := by
  obtain ⟨g, hg, h1⟩ := h
  refine ⟨fun I => g I * u, fun I => mul_mem (hg I) hu, ?_⟩
  have : f * u ^ (ringExpChar Ω) - ∑ I, pMonomial (ringExpChar Ω) W I * (g I * u) ^ (ringExpChar Ω) =
      (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) * u ^ (ringExpChar Ω) := by
    simp only [_root_.mul_pow, sub_mul, Finset.sum_mul, mul_assoc]
  rw [this, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one' (hR u hu) _)) h1

theorem SpannedModMaximal.sum {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} {α : Type*} (s : Finset α) {F : α → Ω}
    (h : ∀ a ∈ s, SpannedModMaximal w R W (F a)) : SpannedModMaximal w R W (∑ a ∈ s, F a) :=
  Finset.sum_induction F (SpannedModMaximal w R W) (fun _ _ => SpannedModMaximal.add) (SpannedModMaximal.of_valuation_lt_one (by simp)) h

theorem exists_chart_extension_of_isGaussTuple (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {l K' : IntermediateField k Ω} (C : ValuationChart w l)
    {N : ℕ} (z : Fin N → Ω) (hG : IsGaussTuple w l z) (hz1 : ∀ i, w (z i) = 1) (s : Finset Ω) {r' c' : ℕ} (x' : Fin r' → Ω)
    (y' : Fin c' → Ω) (R' : Subalgebra k Ω) (hK' : K' = l ⊔ IntermediateField.adjoin k (Set.range z ∪ (s : Set Ω)))
    (hR' : R' = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range z ∪ (s : Set Ω)))) (hs : ∀ a ∈ s, w a ≤ 1)
    (hx : ∀ i, x' i ∈ R' ∧ w (x' i) < 1) (hy : ∀ j, y' j ∈ R' ∧ w (y' j) < 1)
    (hsI : ∀ a ∈ s, MemIdealSpan R' (Sum.elim x' y') a) (hxy : ∀ i, MemIdealSpan R' (Sum.elim x' y') (C.params i))
    (hvi : Desingularization.MultiplicativelyIndependentValues w x') (hr : r' = Desingularization.rationalRank (Desingularization.restrict w K')) (hint : ResidueIntegral w K' R')
    (hpb : IsPBasisIn (ringExpChar Ω) K' (Sum.elim x' (Sum.elim y' (Fin.append C.W z)))) :
    ∃ C' : ValuationChart w K', C'.R = R' ∧ C'.HasParams x' y' ∧ C'.HasResidueCoords (Fin.append C.W z) ∧ ∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ := by
  classical
  set u : Fin r' ⊕ Fin c' → Ω := Sum.elim x' y' with hu
  set T : Set Ω := Set.range z ∪ (s : Set Ω) with hT
  set B := C.R ⊔ Algebra.adjoin k T with hB
  have hT1 : ∀ a ∈ T, w a ≤ 1 := by rintro a (⟨i, rfl⟩ | ha); exacts [(hz1 i).le, hs a ha]
  have hle1 : ∀ f ∈ R', w f ≤ 1 := by
    rw [hR']; exact centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) hT1)
  have hBR : B ≤ R' := by rw [hR']; exact le_centerSubalgebra _
  have hCR : C.R ≤ R' := le_sup_left.trans hBR
  have hTR : ∀ a ∈ T, a ∈ R' := fun a ha =>
    hBR ((le_sup_right : Algebra.adjoin k T ≤ _) (Algebra.subset_adjoin ha))
  have hzR : ∀ i, z i ∈ R' := fun i => hTR _ (Or.inl ⟨i, rfl⟩)
  have hI : ∀ f, MemIdealSpan R' u f → w f < 1 := fun f hf =>
    MemIdealSpan.valuation_lt_one hle1 (by rintro (i | j); exacts [(hx i).2, (hy j).2]) hf
  have hmonR : ∀ d : Fin N →₀ ℕ, laurentMonomial z (fun i => (d i : ℤ)) ∈ R' := fun d => Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hzR fun i => by simp
  have hPR : polyEvalSubalgebra (l := l) C.R z ≤ R' := by
    rintro _ ⟨P, hP, rfl⟩
    rw [aeval_eq_sum_monomialTerm]; exact sum_mem fun d _ => mul_mem (hCR (hP d)) (hmonR d)
  have hcong : ∀ g ∈ B, ∃ P : MvPolynomial (Fin N) l, (∀ d, ((P.coeff d : l) : Ω) ∈ C.R) ∧
      MemIdealSpan R' u (g - MvPolynomial.aeval z P) := by
    intro g hg
    have : B ≤ congModIdeal (polyEvalSubalgebra (l := l) C.R z) R' u hPR := by
      refine sup_le (fun g hg => ⟨hCR hg, g, ⟨MvPolynomial.C ⟨g, C.mem_of_mem_centerRing hg⟩, fun d => ?_, ?_⟩,
        by rw [sub_self]; exact MemIdealSpan.zero⟩) (Algebra.adjoin_le ?_)
      · rw [MvPolynomial.coeff_C]; split_ifs; exacts [hg, zero_mem _]
      · rw [MvPolynomial.aeval_C]; rfl
      · rintro a (⟨i, rfl⟩ | ha)
        · refine ⟨hzR i, z i, ⟨MvPolynomial.X i, fun d => ?_, by simp⟩, by rw [sub_self]; exact MemIdealSpan.zero⟩
          rw [MvPolynomial.coeff_X']; split_ifs; exacts [one_mem _, zero_mem _]
        · exact ⟨hTR a (Or.inr ha), 0, zero_mem _, by rw [sub_zero]; exact hsI a ha⟩
    obtain ⟨-, _, ⟨P, hP, rfl⟩, h⟩ := this hg
    exact ⟨P, hP, h⟩
  have hco : ∀ (P : MvPolynomial (Fin N) l) d, w (P.coeff d : l) ≤ w (MvPolynomial.aeval z P) := fun P d => by
    simpa [hz1] using hG.2 P d
  have hPs : ∀ P : MvPolynomial (Fin N) l, (∀ d, ((P.coeff d : l) : Ω) ∈ C.R) → (∀ d, w (P.coeff d : l) < 1) →
      MemIdealSpan R' u (MvPolynomial.aeval z P) := fun P hP h1 => by
    rw [aeval_eq_sum_monomialTerm]
    refine MemIdealSpan.sum _ fun d _ => ?_
    rw [monomialTerm, mul_comm]
    exact (MemIdealSpan.trans hCR hxy (C.memIdealSpan_params (hP d) (h1 d))).mul_left (hmonR d)
  have hsmall : ∀ g ∈ B, w g < 1 → MemIdealSpan R' u g := by
    intro g hg h1
    obtain ⟨P, hP, hd⟩ := hcong g hg
    have h0 : w (MvPolynomial.aeval z P) < 1 := by
      rw [show MvPolynomial.aeval z P = g - (g - MvPolynomial.aeval z P) by ring]
      exact Valuation.map_sub_lt _ h1 (hI _ hd)
    rw [show g = (g - MvPolynomial.aeval z P) + MvPolynomial.aeval z P by ring]
    exact hd.add (hPs P hP fun d => (hco P d).trans_lt h0)
  have hmem : ∀ f ∈ R', ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := fun f hf => by rw [hR'] at hf; exact hf
  have hinv : ∀ h ∈ B, w h = 1 → h⁻¹ ∈ R' := fun h hh h1 => by rw [hR']; exact inv_mem_centerSubalgebra (le_centerSubalgebra _ hh) h1
  have haff : ∀ κ B₀, IsAffineModel κ w l B₀ → C.R = centerSubalgebra w B₀ →
      ∃ B₁, IsAffineModel κ w K' B₁ ∧ (R' : Set Ω) = centerLocalization w B₁ := by
    intro κ B₀ hB₀ hRB
    have e : T = ((Finset.univ.image z ∪ s : Finset Ω) : Set Ω) := by simp [hT]
    refine ⟨B₀ ⊔ Algebra.adjoin k T, ?_, by rw [hR', hB, hRB, centerSubalgebra_sup_centerSubalgebra]; exact coe_centerSubalgebra _⟩
    rw [hK', e]
    exact hB₀.sup_adjoin hw _ fun a ha => hT1 a (by rw [e]; exact ha)
  have hspan : ∀ g ∈ B, SpannedModMaximal w R' (Fin.append C.W z) g := by
    intro g hg
    obtain ⟨P, hP, hd⟩ := hcong g hg
    rw [show g = (g - MvPolynomial.aeval z P) + MvPolynomial.aeval z P by ring]
    refine (SpannedModMaximal.of_valuation_lt_one (hI _ hd)).add ?_
    rw [aeval_eq_sum_monomialTerm]
    refine SpannedModMaximal.sum _ fun d _ => ?_
    obtain ⟨c, hc, h1⟩ := C.res_pb _ (hP d)
    set m := laurentMonomial z (fun i => (d i : ℤ)) with hm
    rw [show monomialTerm z P d = ((P.coeff d : l) - ∑ I, (∏ j, C.W j ^ (I j : ℕ)) * c I ^ (ringExpChar Ω)) * m +
      ∑ I, (∏ j, C.W j ^ (I j : ℕ)) * c I ^ (ringExpChar Ω) * m by rw [← Finset.sum_mul, monomialTerm]; ring]
    refine (SpannedModMaximal.of_valuation_lt_one ?_).add (SpannedModMaximal.sum _ fun I _ => ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hle1 _ (hmonR d))) h1
    · let J : Fin N → Fin (ringExpChar Ω) := fun i => ⟨d i % (ringExpChar Ω), Nat.mod_lt _ hq.out.pos⟩
      have e : (∏ j, C.W j ^ (I j : ℕ)) * c I ^ (ringExpChar Ω) * m =
          pMonomial (ringExpChar Ω) (Fin.append C.W z) (Fin.append I J) *
            (c I * ∏ i, z i ^ (d i / (ringExpChar Ω))) ^ (ringExpChar Ω) := by
        have e1 : m = (∏ i, z i ^ (d i % (ringExpChar Ω))) *
            (∏ i, z i ^ (d i / (ringExpChar Ω))) ^ (ringExpChar Ω) := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [zpow_natCast, ← pow_mul, ← pow_add, Nat.mod_add_div']
        simp only [pMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, J, mul_pow, e1]
        ring
      rw [e]
      exact SpannedModMaximal.pMonomial_mul_pow _ (mul_mem (hCR (hc I)) (prod_mem fun i _ => pow_mem (hzR i) _))
  have hpind : ∀ g : (Fin (C.s + N) → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R') →
      w (∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I * g I ^ (ringExpChar Ω)) < 1 → ∀ I, w (g I) < 1 := by
    intro g hg h1
    choose n hn h hh hh1 e using fun I => hmem _ (hg I)
    set H := ∏ I, h I with hH
    have hH1 : w H = 1 := by rw [hH, map_prod]; exact Finset.prod_eq_one fun I _ => hh1 I
    have hgB : ∀ I, g I * H ∈ B := fun I => by
      have h0 : h I ≠ 0 := fun h0 => by have := hh1 I; rw [h0] at this; simp at this
      rw [hH, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I), e I, ← mul_assoc, div_mul_cancel₀ _ h0]
      exact mul_mem (hn I) (prod_mem fun J _ => hh J)
    choose P hP hd using fun I => hcong _ (hgB I)
    haveI : CharP l (ringExpChar Ω) := (RingHom.charP_iff_charP l.val.toRingHom (ringExpChar Ω)).2 inferInstance
    let b : (Fin C.s → Fin (ringExpChar Ω)) → l := fun I =>
      ⟨pMonomial (ringExpChar Ω) C.W I, C.mem_of_mem_centerRing (prod_mem fun j _ => pow_mem (C.W_mem j) _)⟩
    let Q : MvPolynomial (Fin N) l := ∑ t : (Fin C.s → Fin (ringExpChar Ω)) × (Fin N → Fin (ringExpChar Ω)),
      MvPolynomial.monomial (GaussTupleExponents.exponentFinsupp t.2) (b t.1) * P (Fin.append t.1 t.2) ^ (ringExpChar Ω)
    have hQ : MvPolynomial.aeval z Q = ∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I *
        (MvPolynomial.aeval z (P I)) ^ (ringExpChar Ω) := by
      rw [GaussTupleExponents.sum_pMonomial_append, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_mul, map_pow, GaussTupleExponents.aeval_monomial_exponentFinsupp]; rfl
    have hW1 : ∀ I, w (pMonomial (ringExpChar Ω) (Fin.append C.W z) I) ≤ 1 := fun I =>
      hle1 _ (prod_mem fun j _ => pow_mem (by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left]; exact hCR (C.W_mem i)
        · rw [Fin.append_right]; exact hzR i) _)
    have hQ1 : w (MvPolynomial.aeval z Q) < 1 := by
      have e2 : MvPolynomial.aeval z Q =
          (∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I * g I ^ (ringExpChar Ω)) * H ^ (ringExpChar Ω) -
          ∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I *
            (g I * H - MvPolynomial.aeval z (P I)) ^ (ringExpChar Ω) := by
        rw [hQ, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ => by rw [sub_pow_char, mul_pow]; ring
      rw [e2]
      refine Valuation.map_sub_lt _ (by rw [map_mul, map_pow, hH1]; simpa using h1)
        (Valuation.map_sum_lt _ one_ne_zero fun I _ => ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hW1 I))
        (pow_lt_one₀ zero_le (hI _ (hd I)) hq.out.ne_zero)
    intro I
    obtain ⟨⟨I₁, J⟩, rfl⟩ := (Fin.appendEquiv C.s N).surjective I
    have hc : ∀ d, w ((P (Fin.append I₁ J)).coeff d : l) < 1 := fun d => by
      refine C.res_pind (fun I => ((P (Fin.append I J)).coeff d : l)) (fun I => hP _ d) ?_ I₁
      have := (hco Q (GaussTupleExponents.exponentFinsupp J + (ringExpChar Ω) • d)).trans_lt hQ1
      rw [GaussTupleExponents.coeff_sum_monomial_mul_pow b (fun t => P (Fin.append t.1 t.2)) J d] at this
      simpa [b, pMonomial] using this
    have h2 := hI _ ((hd (Fin.append I₁ J)).add (hPs _ (hP _) hc))
    rw [sub_add_cancel, map_mul, hH1, mul_one] at h2
    exact h2
  obtain ⟨κ₀, B₀, hB₀, hRB⟩ := C.exists_isAffineModel
  refine ⟨⟨r', c', C.s + N, x', y', Fin.append C.W z, R', ⟨κ₀, haff κ₀ B₀ hB₀ hRB⟩, hx, hy, fun j => ?_, ?_,
    hvi, hr, ?_, hpind, hint, hpb⟩, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩,
    ⟨rfl, fun l => by rw [Fin.cast_eq_self]⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hCR (C.W_mem i)
    · rw [Fin.append_right]; exact hzR i
  · intro f hf h1
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmem f hf
    have hg1 : w g < 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
    rw [div_eq_mul_inv, mul_comm]; exact memIdealSpan_sum_elim.mp ((hsmall g hg hg1).mul_left (hinv h hh hh1))
  · intro f hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmem f hf
    have h0 : h ≠ 0 := by rintro rfl; simp at hh1
    have := (hspan _ (mul_mem hg (pow_mem hh ((ringExpChar Ω) - 1)))).mul_pow hle1 (hinv h hh hh1)
    rwa [show g * h ^ ((ringExpChar Ω) - 1) * h⁻¹ ^ (ringExpChar Ω) = g / h by
      rw [inv_pow, ← Nat.sub_add_cancel hq.out.one_lt.le, pow_succ]; simp; field_simp] at this
  · rintro κ ⟨B₁, hB₁, h⟩
    exact haff κ B₁ hB₁ (SetLike.coe_injective (h.trans (coe_centerSubalgebra (w := w) B₁).symm))

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end GaussTupleChartExtension

section ChartAdjoinGaussUnits

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}


theorem isGaussTuple_fin_zero (K : IntermediateField k Ω) : IsGaussTuple w K (Fin.elim0 : Fin 0 → Ω) := by
  refine ⟨fun i => i.elim0, fun P d => ?_⟩
  obtain rfl : d = 0 := Subsingleton.elim _ _
  rw [MvPolynomial.eq_C_of_isEmpty P]
  simp

theorem exists_basis_multiplicativelyIndependentValues_laurentMonomial (ι : Type) [Fintype ι] (u : ι → Ω) (hu : ∀ i, u i ≠ 0) (S : Finset (ι → ℤ)) (hS : ∀ a ∈ S, w (laurentMonomial u a) < 1) :
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧ (∀ j, w (laurentMonomial u (b (.inl j))) < 1) ∧
      (∀ l, w (laurentMonomial u (b (.inr l))) = 1) ∧ (∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)) ∧
      (∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a) :=
  Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (Desingularization.LogResolution.LocalUniformizationCharts.existsPositiveLatticeBasis_of_perronPositiveBasis Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis) ι u hu S hS

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents in
theorem exists_isPBasis_coords {K : IntermediateField k Ω} (C : ValuationChart w K) :
    ∃ t : Fin (Fintype.card C.CoordinateIndex) → K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) t ∧ ∀ i, ∃ j, (t i : Ω) = C.coords j := by
  classical
  have h := (isPBasisIn_iff_isPBasis (ringExpChar Ω) (fun i : C.CoordinateIndex => (⟨C.coords i, C.mem_of_mem_centerRing (C.coords_mem i)⟩ : K))).1 C.pb
  exact ⟨_, isPBasis_comp_equiv_symm (ringExpChar Ω) (Fintype.equivFin _) h, fun i => ⟨_, rfl⟩⟩

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents in
theorem isPBasisIn_sup_adjoin_of_isGaussTuple {K K' : IntermediateField k Ω} (C : ValuationChart w K) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w K a)
    (hK' : K' = K ⊔ adjoin k (Set.range a)) {ι : Type} [Fintype ι] [DecidableEq ι] (t' : ι → Ω) (ht' : ∀ j, t' j ∈ K')
    (hc : Fintype.card ι = Fintype.card C.CoordinateIndex + N)
    (hF : ∀ F : Subfield Ω, (∀ j, t' j ∈ F) → (∀ i, C.coords i ∈ F) ∧ ∀ i, a i ∈ F) : IsPBasisIn (ringExpChar Ω) K' t' := by
  have hle : K ≤ K' := hK' ▸ le_sup_left
  have ha : ∀ i, a i ∈ K' := fun i => hK' ▸ (le_sup_right : adjoin k (Set.range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  haveI : CharP K' (ringExpChar Ω) := (RingHom.charP_iff_charP K'.val.toRingHom (ringExpChar Ω)).2 inferInstance
  obtain ⟨t, ht, htt⟩ := exists_isPBasis_coords C
  have h1 := (isPBasis_append_and_isThick_iff_of_isGaussTuple (ringExpChar Ω) hG hK' hle ha t ht).1
  let τ : ι → K' := fun j => ⟨t' j, ht' j⟩
  let V := Submodule.span (frobeniusFieldRange (ringExpChar Ω) K') (Set.range (pMonomial (ringExpChar Ω) τ))
  let F₀ : Subfield K' :=
    { carrier := V, mul_mem' := fun h h' => mul_mem_span_pMonomial (ringExpChar Ω) τ h h',
      one_mem' := mem_span_pMonomial_of_mem_frobeniusFieldRange (ringExpChar Ω) τ (one_mem _)
      add_mem' := fun h h' => V.add_mem h h', zero_mem' := V.zero_mem, neg_mem' := fun h => V.neg_mem h
      inv_mem' := fun _ h => inv_mem_span_pMonomial (ringExpChar Ω) τ h }
  obtain ⟨h2, h3⟩ := hF (F₀.map K'.val.toRingHom) fun j => ⟨τ j, mem_span_pMonomial (ringExpChar Ω) τ j, rfl⟩
  have hback : ∀ x : K', (x : Ω) ∈ F₀.map K'.val.toRingHom → x ∈ V := by
    rintro x ⟨y, hy, e⟩
    rw [← (Subtype.ext e : y = x)]; exact hy
  refine (isPBasisIn_iff_isPBasis (ringExpChar Ω) τ).2 (isPBasis_of_mem_span_pMonomial_of_card_eq (ringExpChar Ω) h1 τ (by simp [hc]) fun i => hback _ ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    obtain ⟨j, hj⟩ := htt i
    show (t i : Ω) ∈ _
    rw [hj]; exact h2 j
  · rw [Fin.append_right]; exact h3 i

theorem existsChartAdjoinGaussUnits_of_valuation_algebraMap_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsChartAdjoinGaussUnits k Ω w := by
  classical
  intro K C N a ha hG0
  have hG : IsGaussTuple w K a := ⟨fun i h => by have := ha i; rw [h] at this; simp at this, fun P d => by
    simp only [ha, one_pow, Finset.prod_const_one, mul_one]; exact hG0 P d⟩
  have hE : Set.range a ∪ ((∅ : Finset Ω) : Set Ω) = Set.range a := by simp
  set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have haR : ∀ i, a i ∈ R' := fun i =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hR1 : ∀ f ∈ R', w f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by
    rintro _ ⟨i, rfl⟩; exact (ha i).le))
  have hm1 : ∀ β, w (laurentMonomial a β) = 1 := fun β => by simp [valuation_laurentMonomial, ha]
  have hle : K ≤ K ⊔ adjoin k (Set.range a) := le_sup_left
  obtain ⟨C', h1, h2, ⟨hs, hW⟩, h4⟩ := exists_chart_extension_of_isGaussTuple (K' := K ⊔ adjoin k (Set.range a)) hw C a hG ha ∅ C.x C.y R'
    (by rw [hE]) (by rw [hE]) (by simp) (fun i => ⟨hCR (C.x_mem i).1, (C.x_mem i).2⟩)
    (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩) (by simp) (fun i => MemIdealSpan.apply (z := Sum.elim C.x C.y) i) C.valIndep
    (eq_rationalRank_restrict (fun i => hle (C.mem_of_mem_centerRing (C.x_mem i).1)) C.valIndep fun f hf h0 => by
      obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hG rfl hf h0
      rw [e, map_mul, hm1, mul_one]; exact monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C h hh hh0)
    (residueIntegral_sup_adjoin_of_isGaussTuple hG rfl hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) fun h hh β hβ => by
      rw [map_mul, hm1, mul_one] at hβ
      obtain ⟨G, hG1, hG2, hG3⟩ := C.res_int h hh hβ.le
      exact IsResidueIntegral.mul hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) ⟨hβ.le, G, hG1, fun i => hCR (hG2 i), hG3⟩
        (IsResidueIntegral.of_mem hR1 (prod_mem fun i _ => zpow_mem_of_inv_mem (haR i) (inv_mem_centerSubalgebra (haR i) (ha i)) _)))
    (isPBasisIn_sup_adjoin_of_isGaussTuple C hG rfl _ (by
        rintro (i | j | l)
        · exact hle (C.mem_of_mem_centerRing (C.x_mem i).1)
        · exact hle (C.mem_of_mem_centerRing (C.y_mem j).1)
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
          · simpa using hle (C.mem_of_mem_centerRing (C.W_mem i))
          · simpa using (le_sup_right : adjoin k (Set.range a) ≤ K ⊔ _) (subset_adjoin k _ ⟨i, rfl⟩))
      (by simp [ValuationChart.CoordinateIndex, add_assoc]) fun F hF => ⟨by
        rintro (i | j | l)
        · exact hF (.inl i)
        · exact hF (.inr (.inl j))
        · show C.W l ∈ F
          simpa using hF (.inr (.inr (Fin.castAdd N l))), fun i => by simpa using hF (.inr (.inr (Fin.natAdd C.s i)))⟩)
  refine ⟨C', h1, h2, h4, (finCongr hs).trans finSumFinEquiv.symm, fun l => ?_⟩
  rw [hW l, Equiv.trans_apply, finCongr_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast hs l) <;> simp

theorem rationalRank_eq_and_residueIntegral_of_optionFrame_basis {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (hG : IsGaussVariable w K a) (hSp : MonomialValuesSpan w K C.x)
    {r' cP : ℕ} (b : Module.Basis (Fin r' ⊕ Fin cP) ℤ (Option (Fin C.r) → ℤ)) (u : Option (Fin C.r) → Ω) (hu : u = optionFrame C a)
    (hVI : Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r' => laurentMonomial u (b (.inl j)))) (heq1 : ∀ l, w (laurentMonomial u (b (.inr l))) = 1)
    (hzero : ∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0)
    (hmon : ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a))
    (hx'K : ∀ j, laurentMonomial u (b (.inl j)) ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    r' = Desingularization.rationalRank (Desingularization.restrict w (K ⊔ k⟮a⟯)) ∧
    (∀ R' : Subalgebra k Ω, C.R ≤ R' → (∀ f ∈ R', w f ≤ 1) → (∀ f ∈ R', w f = 1 → f⁻¹ ∈ R') →
      (∀ l, laurentMonomial u (b (.inr l)) ∈ R') → ResidueIntegral w (K ⊔ k⟮a⟯) R') ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t' : ι → Ω), (∀ j, t' j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) →
      Fintype.card ι = C.r + C.c + C.s + 1 → (∀ F : Subfield Ω, (∀ j, t' j ∈ F) →
        (∀ q', laurentMonomial u (b q') ∈ F) ∧ (∀ j, C.y j ∈ F) ∧ ∀ l, C.W l ∈ F) → IsPBasisIn (ringExpChar Ω) (K ⊔ k⟮a⟯) t' := by
  classical
  have hK1 : (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ adjoin k (Set.range fun _ : Fin 1 => a) := by simp
  have hGT := isGaussTuple_fin_one_of_isGaussVariable hG
  have hux : ∀ (α : Fin C.r → ℤ) (β : Fin 1 → ℤ), laurentMonomial u (fun o => Option.elim o (β 0) α) =
      laurentMonomial C.x α * laurentMonomial (fun _ : Fin 1 => a) β := fun α β => by
    simp [laurentMonomial, Fintype.prod_option, hu, optionFrame, mul_comm]
  have hwx : ∀ α, w (laurentMonomial u α) = w (laurentMonomial (fun j => laurentMonomial u (b (.inl j))) fun j => b.repr α (.inl j)) := fun α => by
    rw [hmon α, valuation_laurentMonomial, valuation_laurentMonomial, Fintype.prod_sum_type]
    simp only [heq1, one_zpow, Finset.prod_const_one, mul_one]
  have hrk : r' = Desingularization.rationalRank (Desingularization.restrict w (K ⊔ k⟮a⟯)) := by
    refine eq_rationalRank_restrict hx'K hVI fun f hf h0 => ?_
    obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hGT hK1 hf h0
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    refine ⟨n, hn, _, Eq.trans ?_ (hwx fun o => Option.elim o (((n : ℤ) • β) 0) α)⟩
    rw [hux, e, map_mul, map_mul, mul_pow, hα, laurentMonomial_zsmul, map_zpow₀, zpow_natCast]
  have hResidueIntegral : ∀ R' : Subalgebra k Ω, C.R ≤ R' → (∀ f ∈ R', w f ≤ 1) → (∀ f ∈ R', w f = 1 → f⁻¹ ∈ R') →
      (∀ l, laurentMonomial u (b (.inr l)) ∈ R') → ResidueIntegral w (K ⊔ k⟮a⟯) R' := by
    intro R' hCR h1 hi hζ
    refine residueIntegral_sup_adjoin_of_isGaussTuple hGT hK1 h1 hi fun h hh β hβ => ?_
    have hh0 : h ≠ 0 := by rintro rfl; simp at hβ
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    have hm0 := laurentMonomial_ne_zero C.monomialCoords_ne_zero α
    have hw1 : w (h ^ n / laurentMonomial C.x α) = 1 := by
      rw [map_div₀, map_pow, hα, div_self ((Valuation.ne_zero_iff w).2 hm0)]
    set γ : Option (Fin C.r) → ℤ := fun o => Option.elim o (((n : ℤ) • β) 0) α with hγ
    have e : (h * laurentMonomial (fun _ : Fin 1 => a) β) ^ n = h ^ n / laurentMonomial C.x α * laurentMonomial u γ := by
      rw [hγ, hux, laurentMonomial_zsmul, zpow_natCast, mul_pow]; field_simp
    have hγ1 : w (laurentMonomial u γ) = 1 := by
      have := congrArg w e
      rw [map_pow, hβ, one_pow, map_mul, hw1, one_mul] at this
      exact this.symm
    refine IsResidueIntegral.of_pow h1 hi hn ?_
    rw [e]
    refine IsResidueIntegral.mul h1 hi ?_ (IsResidueIntegral.of_mem h1 ?_)
    · obtain ⟨G, hG1, hG2, hG3⟩ := C.res_int _ (K.div_mem (pow_mem hh n)
        (laurentMonomial_mem K (fun i => C.mem_of_mem_centerRing (C.x_mem i).1) α)) hw1.le
      exact ⟨hw1.le, G, hG1, fun i => hCR (hG2 i), hG3⟩
    · rw [hmon γ, show laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr γ) = ∏ i, laurentMonomial u (b i) ^ b.repr γ i from rfl,
        Fintype.prod_sum_type]
      refine mul_mem (prod_mem fun j _ => by rw [hzero γ hγ1 j, zpow_zero]; exact one_mem _)
        (prod_mem fun l _ => zpow_mem_of_inv_mem (hζ l) (hi _ (hζ l) (heq1 l)) _)
  have hPB : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t' : ι → Ω), (∀ j, t' j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) →
      Fintype.card ι = C.r + C.c + C.s + 1 → (∀ F : Subfield Ω, (∀ j, t' j ∈ F) →
        (∀ q', laurentMonomial u (b q') ∈ F) ∧ (∀ j, C.y j ∈ F) ∧ ∀ l, C.W l ∈ F) →
        IsPBasisIn (ringExpChar Ω) (K ⊔ k⟮a⟯) t' := by
    intro ι _ _ t' ht' hc hF
    refine isPBasisIn_sup_adjoin_of_isGaussTuple C hGT hK1 t' ht' (by simp [hc, ValuationChart.CoordinateIndex, add_assoc]) fun F hF' => ?_
    obtain ⟨h1, h2, h3⟩ := hF F hF'
    have hm : ∀ o, u o ∈ F := fun o => by
      have := hmon (Pi.single o 1)
      rw [laurentMonomial_single] at this
      rw [this]; exact prod_mem fun j _ => zpow_mem (h1 j) _
    exact ⟨by rintro (i | j | l); exacts [by have := hm (some i); rwa [hu] at this, h2 j, h3 l],
      fun _ => by have := hm none; rwa [hu] at this⟩
  exact ⟨hrk, hResidueIntegral, hPB⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end ChartAdjoinGaussUnits

section AdaptedProductCharts

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem exists_isProductChart_isAdaptedMonomial (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω)
    (hG : IsGaussVariable w K a) (S : Finset (Option (Fin C.r) → ℤ)) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), C'.c = C.c ∧ IsProductChart C a C' ∧ (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧
      ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n) := by
  classical
  have ha : a ≠ 0 := hG.1
  have hSp := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C
  have hKle : K ≤ K ⊔ k⟮a⟯ := le_sup_left
  set u := optionFrame C a with hu
  have hu0 := optionFrame_ne_zero C ha
  set S' : Finset (Option (Fin C.r) → ℤ) :=
    S.filter (fun n => w (laurentMonomial u n) < 1) ∪ Finset.univ.image (fun i : Fin C.r => Pi.single (some i) 1) with hS'
  have hS'lt : ∀ n ∈ S', w (laurentMonomial u n) < 1 := by
    intro n hn
    rcases Finset.mem_union.1 hn with hn | hn
    · exact (Finset.mem_filter.1 hn).2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn
      rw [laurentMonomial_single]
      exact (C.x_mem _).2
  have hSS' : ∀ n ∈ S, w (laurentMonomial u n) < 1 → n ∈ S' := fun n hn h1 =>
    Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn, h1⟩)
  have hsing : ∀ i : Fin C.r, (Pi.single (some i) 1 : Option (Fin C.r) → ℤ) ∈ S' := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨r', cP, b, hrc, hVI, hlt, heq1, hpos, hzero, hmon⟩ := exists_basis_multiplicativelyIndependentValues_laurentMonomial (Option (Fin C.r)) u hu0 S' hS'lt
  have huK : ∀ o, u o ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun o => by
    cases o
    · exact (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    · exact (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_of_mem_centerRing (C.x_mem _).1)
  have hr2 : C.r ≤ r' := by
    let E : (Fin C.r → ℤ) →ₗ[ℤ] (Option (Fin C.r) → ℤ) :=
      { toFun := fun a o => Option.elim o 0 a
        map_add' := fun a a' => by funext o; cases o <;> simp
        map_smul' := fun m a => by funext o; cases o <;> simp }
    let f : (Fin C.r → ℤ) →ₗ[ℤ] (Fin r' → ℤ) := LinearMap.pi fun j => (b.coord (.inl j)).comp E
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hj : ∀ j, b.repr (E a) (.inl j) = 0 := fun j => by
        have := congrFun ha j
        simpa [f] using this
      have hw1 : w (laurentMonomial u (E a)) = 1 := by
        rw [hmon (E a)]
        simp only [laurentMonomial, map_prod, map_zpow₀]
        refine Finset.prod_eq_one fun i _ => ?_
        rcases i with j | j
        · rw [hj j, zpow_zero]
        · rw [show (∏ x, w (u x) ^ (b (.inr j)) x) = w (laurentMonomial u (b (.inr j))) by simp [laurentMonomial, map_prod, map_zpow₀],
            heq1 j, one_zpow]
      have hprod : laurentMonomial u (E a) = laurentMonomial C.x a := by
        simp [laurentMonomial, Fintype.prod_option, E, u, optionFrame]
      rw [hprod] at hw1
      refine C.valIndep.2 a ?_
      simpa [laurentMonomial, map_prod, map_zpow₀] using hw1
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  have hcard : r' + cP = C.r + 1 := by simpa using hrc
  have hx'K : ∀ j, laurentMonomial u (b (.inl j)) ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun j => laurentMonomial_mem _ huK _
  have hx'0 : ∀ j, laurentMonomial u (b (.inl j)) ≠ 0 := fun j => laurentMonomial_ne_zero hu0 _
  obtain ⟨hrk, hResidueIntegral, hPB⟩ := rationalRank_eq_and_residueIntegral_of_optionFrame_basis C hG hSp b u hu hVI heq1 hzero hmon hx'K
  rcases (by omega : cP = 0 ∨ cP = 1) with hc | hc
  · subst hc
    have hr' : r' = C.r + 1 := by omega
    set x' : Fin r' → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
    have hdec : ∀ α, laurentMonomial u α = laurentMonomial x' (fun j => b.repr α (.inl j)) := by
      intro α
      rw [hmon α]
      simp only [laurentMonomial, Fintype.prod_sum_type, Fin.prod_univ_zero, mul_one]
      rfl
    set s : Finset Ω := Finset.univ.image x' with hs
    have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
    have hK'eq : (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
      apply le_antisymm
      · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
        have : a = laurentMonomial x' (fun j => b.repr (Pi.single none 1) (.inl j)) := by
          rw [← hdec, laurentMonomial_single]; rfl
        rw [this]
        exact laurentMonomial_mem _ (fun j => (le_sup_right : IntermediateField.adjoin k _ ≤ _)
          (IntermediateField.subset_adjoin k _ (by rw [hs_coe]; exact ⟨j, rfl⟩))) _
      · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
        intro z hz
        rw [hs_coe] at hz
        obtain ⟨j, rfl⟩ := hz
        exact hx'K j
    set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) with hR'
    have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
    have hx'R : ∀ j, x' j ∈ R' := fun j =>
      le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (by rw [hs_coe]; exact ⟨j, rfl⟩)))
    have hR1 : ∀ f ∈ R', w f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by
      intro z hz; rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact (hlt j).le))
    have hE : Set.range (Fin.elim0 : Fin 0 → Ω) ∪ (s : Set Ω) = s := by simp
    have hA0 : Fin.append C.W (Fin.elim0 : Fin 0 → Ω) = C.W := by
      funext l; exact Fin.append_left C.W _ l
    obtain ⟨C', hC'R, hC'xy, hC'W, hC'G⟩ := exists_chart_extension_of_isGaussTuple hw C (Fin.elim0 : Fin 0 → Ω) (isGaussTuple_fin_zero K) (fun i => i.elim0) s x' C.y R'
      (by rw [hE]; exact hK'eq) (by rw [hE])
      (fun z hz => by rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hlt j).le)
      (fun i => ⟨hx'R i, hlt i⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
      (fun z hz => by
        rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inl j))
      (fun i => by
        rcases i with i | j
        · have := memIdealSpan_laurentMonomial_mul C.y hx'R hx'0 (one_mem R') _ (hpos _ (hsing i)) ⟨0, by omega⟩
          rw [mul_one, ← hdec, laurentMonomial_single] at this
          exact this
        · exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inr j))
      hVI hrk (hResidueIntegral R' hCR hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) fun l => l.elim0)
      (by
        rw [hA0]
        refine hPB _ ?_ (by simp [hr']; ring) fun F hF => ⟨?_, fun j => hF (.inr (.inl j)), fun l => hF (.inr (.inr l))⟩
        · rintro (i | j | l)
          exacts [hx'K i, hKle (C.mem_of_mem_centerRing (C.y_mem j).1), hKle (C.mem_of_mem_centerRing (C.W_mem l))]
        · rintro (j | l)
          exacts [hF (.inl j), l.elim0])
    rw [hA0] at hC'W
    have hT' : ∀ z ∈ (s : Set Ω), ∃ α, z = laurentMonomial u α := by
      intro z hz; rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨_, rfl⟩
    obtain ⟨hmono, hsees, hCR', hden⟩ := isMonomial_and_isAdaptedMonomial_of_basis C C' ha b hmon (fun l => l.elim0) hzero (s : Set Ω) hC'R hT'
      (fun l => l.elim0) hC'xy
    obtain ⟨hr, hc, hxC', hyC'⟩ := hC'xy
    obtain ⟨hs', hWC'⟩ := hC'W
    let ψ : Option (Fin C.r) ≃ Fin r' ⊕ Fin 0 := Fintype.equivOfCardEq (by simp [hr'])
    let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
      Equiv.sumCongr (ψ.trans ((Equiv.sumEmpty (Fin r') (Fin 0)).trans (finCongr hr.symm)))
        (Equiv.sumCongr (finCongr hc.symm) (finCongr hs'.symm))
    obtain ⟨e, he⟩ := exists_equiv_valuation_jacobian_det_eq_one C C' ha ψ b hmon E
      (by
        rintro (j | l)
        · simp [E, ValuationChart.coords, hxC', x']; rfl
        · exact l.elim0)
      (by
        rintro (j | l)
        · simp only [E, ValuationChart.logNormalizer, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.apply_symm_apply,
            Equiv.sumEmpty_apply_inl, finCongr_apply, Sum.elim_inl, hxC', Fin.cast_cast, Fin.cast_eq_self]
          rw [← hu, div_self (hx'0 j), map_one]
        · exact l.elim0)
      (by rintro (j | l) <;> simp [E, ValuationChart.coords, hyC', hWC'])
      (by rintro (j | l) <;> rfl)
    refine ⟨C', hc, ⟨hCR', ?_, fun i => ?_, hden, e, he⟩, hC'G, fun n hn => hsees n fun h1 j => hpos n (hSS' n hn h1) j⟩
    · have := hmono (Pi.single none 1); rwa [laurentMonomial_single] at this
    · have := hmono (Pi.single (some i) 1); rwa [laurentMonomial_single] at this
  · subst hc
    have hr' : r' = C.r := by omega
    subst hr'
    set x' : Fin C.r → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
    set ζ : Ω := laurentMonomial u (b (.inr 0)) with hζ
    have hζ1 : w ζ = 1 := heq1 0
    have hdec : ∀ α, laurentMonomial u α = laurentMonomial x' (fun j => b.repr α (.inl j)) * ζ ^ b.repr α (.inr 0) := by
      intro α
      rw [hmon α, show laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr α) = ∏ i, laurentMonomial u (b i) ^ b.repr α i from rfl,
        Fintype.prod_sum_type, Fin.prod_univ_one]
      rfl
    set v := b (.inr 0) with hv
    set h : Ω := laurentMonomial C.x (fun i => v (some i)) with hh
    have hhK : h ∈ K := prod_mem fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _
    have hζeq : ζ = a ^ v none * h := by
      simp [hζ, laurentMonomial, Fintype.prod_option, u, optionFrame, h, v]
    have he0 : v none ≠ 0 := by
      intro h0
      have h1 : w h = 1 := by rw [← hζ1, hζeq, h0, zpow_zero, one_mul]
      have hv0 : (fun i => v (some i)) = 0 :=
        C.valIndep.2 _ (by simpa [h, laurentMonomial, map_prod, map_zpow₀] using h1)
      apply b.ne_zero (.inr 0)
      funext o
      cases o
      · exact h0
      · exact congrFun hv0 _
    have hgauss : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ K) → ∀ i, w (H.coeff i) ≤ w (H.eval ζ) := by
      intro H hH i
      rcases lt_or_gt_of_ne he0 with hneg | hpos'
      · have hm : (((-(v none)).toNat : ℕ) : ℤ) = -(v none) := Int.toNat_of_nonneg (by omega)
        have e1 : ζ = h / a ^ (-(v none)).toNat := by
          rw [hζeq, div_eq_mul_inv, ← zpow_natCast, hm, zpow_neg, inv_inv, mul_comm]
        have h1 := hζ1
        rw [e1] at h1 ⊢
        exact valuation_coeff_le_eval_div_pow_of_isGaussVariable hG (by omega) hhK h1 H hH i
      · have hm : (((v none).toNat : ℕ) : ℤ) = v none := Int.toNat_of_nonneg hpos'.le
        have e1 : ζ = a ^ (v none).toNat * h := by
          rw [hζeq, ← zpow_natCast, hm]
        have h1 := hζ1
        rw [e1] at h1 ⊢
        exact valuation_coeff_le_eval_pow_mul_of_isGaussVariable hG (by omega) hhK h1 H hH i
    have hζG : IsGaussTuple w K (fun _ : Fin 1 => ζ) := isGaussTuple_fin_one_of_isGaussVariable ⟨fun h0 => by rw [h0] at hζ1; simp at hζ1, fun H hH i => by
      rw [hζ1, one_pow, mul_one]; exact hgauss H hH i⟩
    have hζK : ζ ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := laurentMonomial_mem _ huK _
    set s : Finset Ω := Finset.univ.image x' with hs
    have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
    have hgenF : ∀ F : IntermediateField k Ω, ζ ∈ F → (∀ j, x' j ∈ F) → ∀ α, laurentMonomial u α ∈ F := by
      intro F h1 h2 α
      rw [hdec α]
      exact mul_mem (laurentMonomial_mem F h2 _) (zpow_mem h1 _)
    have hK'eq : (K ⊔ k⟮a⟯ : IntermediateField k Ω) =
        K ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)) := by
      apply le_antisymm
      · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
        have := hgenF (K ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)))
          ((le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))
          (fun j => (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _
            (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩)))) (Pi.single none 1)
        rwa [laurentMonomial_single] at this
      · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
        rintro z (rfl | hz)
        · exact hζK
        · rw [hs_coe] at hz
          obtain ⟨j, rfl⟩ := hz
          exact hx'K j
    set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (insert ζ (s : Set Ω))) with hR'
    have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
    have hadjR : ∀ z ∈ insert ζ (s : Set Ω), z ∈ R' := fun z hz =>
      le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin hz))
    have hζR : ζ ∈ R' := hadjR _ (Set.mem_insert _ _)
    have hx'R : ∀ j, x' j ∈ R' := fun j => hadjR _ (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩))
    have hζpow : ∀ n : ℤ, ζ ^ n ∈ R' := zpow_mem_of_inv_mem hζR (inv_mem_centerSubalgebra hζR hζ1)
    have hR1 : ∀ f ∈ R', w f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by
      rintro z (rfl | hz)
      · exact hζ1.le
      · rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact (hlt j).le))
    have hE : Set.range (fun _ : Fin 1 => ζ) ∪ (s : Set Ω) = insert ζ (s : Set Ω) := by simp
    have hA1 : Fin.append C.W (fun _ : Fin 1 => ζ) = Fin.snoc (α := fun _ => Ω) C.W ζ := Fin.append_right_eq_snoc _ _
    obtain ⟨C', hC'R, hC'xy, hC'W, hC'G⟩ := exists_chart_extension_of_isGaussTuple hw C (fun _ : Fin 1 => ζ) hζG (fun _ => hζ1) s x' C.y R'
      (by rw [hE]; exact hK'eq) (by rw [hE])
      (fun z hz => by rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hlt j).le)
      (fun i => ⟨hx'R i, hlt i⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
      (fun z hz => by
        rw [hs] at hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inl j))
      (fun i => by
        rcases i with i | j
        · have := memIdealSpan_laurentMonomial_mul C.y hx'R hx'0 (hζpow (b.repr (Pi.single (some i) 1) (.inr 0))) _
            (hpos _ (hsing i)) i
          rw [← hdec, laurentMonomial_single] at this
          exact this
        · exact MemIdealSpan.apply (z := Sum.elim x' C.y) (Sum.inr j))
      hVI hrk (hResidueIntegral R' hCR hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) fun l => by
        obtain rfl : l = 0 := Subsingleton.elim _ _; exact hζR)
      (by
        refine hPB _ ?_ (by simp; ring) fun F hF => ⟨?_, fun j => hF (.inr (.inl j)), fun l => ?_⟩
        · rintro (i | j | l)
          · exact hx'K i
          · exact hKle (C.mem_of_mem_centerRing (C.y_mem j).1)
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
            · simpa using hKle (C.mem_of_mem_centerRing (C.W_mem i))
            · simpa using hζK
        · rintro (j | l)
          · exact hF (.inl j)
          · obtain rfl : l = 0 := Subsingleton.elim _ _
            simpa using hF (.inr (.inr (Fin.natAdd C.s 0)))
        · simpa using hF (.inr (.inr (Fin.castAdd 1 l))))
    rw [hA1] at hC'W
    have hT' : ∀ z ∈ insert ζ (s : Set Ω), ∃ α, z = laurentMonomial u α := by
      rintro z (rfl | hz)
      · exact ⟨_, rfl⟩
      · rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact ⟨_, rfl⟩
    obtain ⟨hmono, hsees, hCR', hden⟩ := isMonomial_and_isAdaptedMonomial_of_basis C C' ha b hmon heq1 hzero (insert ζ (s : Set Ω)) hC'R hT'
      (fun l => by obtain rfl : l = 0 := Subsingleton.elim _ _; rw [hC'R]; exact hζR) hC'xy
    obtain ⟨hr, hc, hxC', hyC'⟩ := hC'xy
    obtain ⟨hs', hWC'⟩ := hC'W
    let ψ : Option (Fin C.r) ≃ Fin C.r ⊕ Fin 1 := Fintype.equivOfCardEq (by simp)
    let F : (Fin C.r ⊕ Fin 1) ⊕ (Fin C.c ⊕ Fin C.s) ≃ Fin C.r ⊕ (Fin C.c ⊕ Fin (C.s + 1)) :=
      (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
        (((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
    let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
      ((Equiv.sumCongr ψ (Equiv.refl _)).trans F).trans
        (Equiv.sumCongr (finCongr hr.symm) (Equiv.sumCongr (finCongr hc.symm) (finCongr hs'.symm)))
    have hl : Fin.natAdd C.s (0 : Fin 1) = Fin.last C.s := Fin.ext (by simp)
    have hcl : ∀ l : Fin C.s, (Fin.castAdd 1 l : Fin (C.s + 1)) = Fin.castSucc l := fun l => rfl
    obtain ⟨e, he⟩ := exists_equiv_valuation_jacobian_det_eq_one C C' ha ψ b hmon E
      (by
        rintro (j | l)
        · simp [E, F, ValuationChart.coords, hxC', x']; rfl
        · obtain rfl : l = 0 := Subsingleton.elim _ _
          simp [E, F, ValuationChart.coords, hWC', hl]; rfl)
      (by
        rintro (j | l)
        · simp only [E, F, ValuationChart.logNormalizer, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply,
            Equiv.sumAssoc_apply_inl_inl, Equiv.refl_apply, finCongr_apply, Sum.elim_inl, hxC', Fin.cast_cast,
            Fin.cast_eq_self]
          rw [← hu, div_self (hx'0 j), map_one]
        · obtain rfl : l = 0 := Subsingleton.elim _ _
          simp [E, F, ValuationChart.logNormalizer]
          rw [← hu]; exact hζ1)
      (by rintro (j | l) <;> simp [E, F, ValuationChart.coords, hyC', hWC', hcl])
      (by rintro (j | l) <;> rfl)
    refine ⟨C', hc, ⟨hCR', ?_, fun i => ?_, hden, e, he⟩, hC'G, fun n hn => hsees n fun h1 j => hpos n (hSS' n hn h1) j⟩
    · have := hmono (Pi.single none 1); rwa [laurentMonomial_single] at this
    · have := hmono (Pi.single (some i) 1); rwa [laurentMonomial_single] at this

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end AdaptedProductCharts
