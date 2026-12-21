module

public import Desingularization.LogResolution.IsometricExtensions.FiberSystemOfRelativePBasis

@[expose] public section

section ApproximationBySpan

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [Algebra k P] {σ : Type} (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)

def IsBoundedCombination (c : ℝ) (W : MvPowerSeries σ P) : Prop :=
  ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧
    W = ∑ s, a s • Φ (h s)

def IsApproxBySpan (c : ℝ) (d : ℕ) (W0 : MvPowerSeries σ P) : Prop :=
  ∃ W, IsBoundedCombination Φ η c W ∧ HasOrderAtLeast d (W - W0)

variable {Φ η}

lemma isBoundedCombination_zero {c : ℝ} (_hc : 0 ≤ c) : IsBoundedCombination Φ η c 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simp⟩

lemma isBoundedCombination_one : IsBoundedCombination Φ η 1 1 :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

lemma isBoundedCombination_mono {c c' : ℝ} (hcc : c ≤ c') {W : MvPowerSeries σ P} (h : IsBoundedCombination Φ η c W) :
    IsBoundedCombination Φ η c' W := by
  obtain ⟨r, h, a, ha, rfl⟩ := h
  exact ⟨r, h, a, fun s => (ha s).trans hcc, rfl⟩

lemma isBoundedCombination_add {c : ℝ} {W1 W2 : MvPowerSeries σ P} (h1 : IsBoundedCombination Φ η c W1)
    (h2 : IsBoundedCombination Φ η c W2) : IsBoundedCombination Φ η c (W1 + W2) := by
  obtain ⟨r1, g1, a1, ha1, rfl⟩ := h1
  obtain ⟨r2, g2, a2, ha2, rfl⟩ := h2
  refine ⟨r1 + r2, Fin.append g1 g2, Fin.append a1 a2, fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa [Fin.append_left] using ha1 s
    · simpa [Fin.append_right] using ha2 s
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

lemma isBoundedCombination_smul_of_norm_le_one {c : ℝ} {e : P} (he : ‖e‖ ≤ 1) {W : MvPowerSeries σ P} (h : IsBoundedCombination Φ η c W) :
    IsBoundedCombination Φ η c (e • W) := by
  obtain ⟨r, g, a, ha, rfl⟩ := h
  refine ⟨r, g, fun s => e * a s, fun s => ?_, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) he).trans (ha s)
  · rw [Finset.smul_sum]; simp only [smul_smul]

lemma isBoundedCombination_mul {c1 c2 : ℝ} (hc1 : 0 ≤ c1) {W1 W2 : MvPowerSeries σ P} (h1 : IsBoundedCombination Φ η c1 W1)
    (h2 : IsBoundedCombination Φ η c2 W2) : IsBoundedCombination Φ η (c1 * c2) (W1 * W2) := by
  obtain ⟨r1, g1, a1, ha1, rfl⟩ := h1
  obtain ⟨r2, g2, a2, ha2, rfl⟩ := h2
  let e := (finProdFinEquiv (m := r1) (n := r2)).symm
  refine ⟨r1 * r2, fun s => g1 (e s).1 * g2 (e s).2, fun s => a1 (e s).1 * a2 (e s).2,
    fun s => ?_, ?_⟩
  · rw [map_mul, norm_mul, norm_mul]
    calc ‖a1 (e s).1‖ * ‖a2 (e s).2‖ * (‖η (g1 (e s).1)‖ * ‖η (g2 (e s).2)‖)
        = (‖a1 (e s).1‖ * ‖η (g1 (e s).1)‖) * (‖a2 (e s).2‖ * ‖η (g2 (e s).2)‖) := by ring
      _ ≤ c1 * c2 := mul_le_mul (ha1 _) (ha2 _) (by positivity) hc1
  · have hp : ∀ q : Fin r1 × Fin r2, (a1 q.1 * a2 q.2) • Φ (g1 q.1 * g2 q.2) =
        (a1 q.1 • Φ (g1 q.1)) * (a2 q.2 • Φ (g2 q.2)) := fun q => by
      rw [map_mul, smul_mul_smul_comm]
    rw [e.sum_comp (fun q => (a1 q.1 * a2 q.2) • Φ (g1 q.1 * g2 q.2)), Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (hp (x, y)).symm

lemma isApproxBySpan_one (d : ℕ) : IsApproxBySpan Φ η 1 d 1 := ⟨1, isBoundedCombination_one, by simpa using zero_hasOrderAtLeast d⟩

lemma isApproxBySpan_mono {c c' : ℝ} (hcc : c ≤ c') {d : ℕ} {W0 : MvPowerSeries σ P}
    (h : IsApproxBySpan Φ η c d W0) : IsApproxBySpan Φ η c' d W0 := by
  obtain ⟨W, hW, ho⟩ := h; exact ⟨W, isBoundedCombination_mono hcc hW, ho⟩

lemma isApproxBySpan_mul {c1 c2 : ℝ} (hc1 : 0 ≤ c1) {d : ℕ} {W1 W2 : MvPowerSeries σ P}
    (h1 : IsApproxBySpan Φ η c1 d W1) (h2 : IsApproxBySpan Φ η c2 d W2) : IsApproxBySpan Φ η (c1 * c2) d (W1 * W2) := by
  obtain ⟨V1, hV1, ho1⟩ := h1
  obtain ⟨V2, hV2, ho2⟩ := h2
  refine ⟨V1 * V2, isBoundedCombination_mul hc1 hV1 hV2, ?_⟩
  have e : V1 * V2 - W1 * W2 = V1 * (V2 - W2) + (V1 - W1) * W2 := by ring
  rw [e]
  exact (((hasOrderAtLeast_zero V1).mul ho2).mono (by omega)).add ((ho1.mul (hasOrderAtLeast_zero W2)).mono (by omega))

lemma isApproxBySpan_pow {c : ℝ} (hc : 0 ≤ c) {d : ℕ} {W : MvPowerSeries σ P} (h : IsApproxBySpan Φ η c d W) :
    ∀ e : ℕ, IsApproxBySpan Φ η (c ^ e) d (W ^ e)
  | 0 => by simpa using isApproxBySpan_one d
  | e + 1 => by rw [pow_succ, pow_succ]; exact isApproxBySpan_mul (by positivity) (isApproxBySpan_pow hc h e) h

lemma isApproxBySpan_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) (W : ι → MvPowerSeries σ P)
    (hc : ∀ i, 0 ≤ c i) {d : ℕ} (h : ∀ i ∈ s, IsApproxBySpan Φ η (c i) d (W i)) :
    IsApproxBySpan Φ η (∏ i ∈ s, c i) d (∏ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isApproxBySpan_one d
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact isApproxBySpan_mul (hc i) (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isApproxBySpan_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (W : ι → MvPowerSeries σ P) {d : ℕ} (h : ∀ i ∈ s, IsApproxBySpan Φ η c d (W i)) :
    IsApproxBySpan Φ η c d (∑ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isBoundedCombination_zero hc, by simpa using zero_hasOrderAtLeast d⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨V1, hV1, ho1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨V2, hV2, ho2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨V1 + V2, isBoundedCombination_add hV1 hV2, ?_⟩
    have e : V1 + V2 - (W i + ∑ j ∈ s, W j) = (V1 - W i) + (V2 - ∑ j ∈ s, W j) := by ring
    rw [e]; exact ho1.add ho2

lemma isApproxBySpan_smul_of_norm_le_one {c : ℝ} {e : P} (he : ‖e‖ ≤ 1) {d : ℕ} {W0 : MvPowerSeries σ P}
    (h : IsApproxBySpan Φ η c d W0) : IsApproxBySpan Φ η c d (e • W0) := by
  obtain ⟨W, hW, ho⟩ := h
  refine ⟨e • W, isBoundedCombination_smul_of_norm_le_one he hW, ?_⟩
  rw [← smul_sub]; exact ho.smul e

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

end ApproximationBySpan

section VirtualCoordinatesOfFiberSystem

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
  {y : Fin m → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

theorem isVirtualCoordinates_of_isFiberSystem [CharP k p] (hf : IsFiberSystem ⊥ y η Ψ) (hrel : IsRelativePBasis (⊥ : IntermediateField k L) y)
    (Φ : L →ₐ[k] MvPowerSeries (Fin m) P) (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Ψ := by
  classical
  obtain ⟨l, τ0, hτ0, hτ0T⟩ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.exists_isPBasis_of_isRelativePBasis_bot p hrel
  have hΦf : IsFiberSystem ⊥ y η Φ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isFiberSystem_of_isVirtualCoordinates_of_isPBasis p hVC y τ0 hτ0 hτ0T
  obtain ⟨τ, hτ, hτe⟩ := hΦf.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ
    (by rw [AlgHom.id_comp]; exact hf.ctr)
  have hτe' : ∀ h, Ψ h = subst τ (Φ h) := fun h => by rw [hτe h]; congr 1
  obtain ⟨τ', hτ', hτ'e⟩ := hf.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Φ
    (by rw [AlgHom.id_comp]; exact hΦf.ctr)
  have hτ'e' : ∀ h, Φ h = subst τ' (Ψ h) := fun h => by rw [hτ'e h]; congr 1
  have hτ1 : ∀ c, HasOrderAtLeast 1 (τ c) := fun c => hasOrderAtLeast_one_iff.2 (hτ c).2
  have hτ'1 : ∀ c, HasOrderAtLeast 1 (τ' c) := fun c => hasOrderAtLeast_one_iff.2 (hτ' c).2
  have hs := hasSubst_of_hasOrderAtLeast_one hτ1
  have hinv : ∀ c, subst τ (τ' c) = X c := by
    set E : Fin m → MvPowerSeries (Fin m) P := fun c => Ψ (y c) - C (η (y c)) with hEdef
    have hE0 : ∀ c, constantCoeff (E c) = 0 := fun c => by simp [hEdef, hf.ctr.const]
    set A : Matrix (Fin m) (Fin m) P := Matrix.of fun c l => coeff (Finsupp.single l 1) (E c)
      with hAdef
    have hE1 : ∀ c l, coeff (Finsupp.single l 1) (E c) = A c l := fun _ _ => rfl
    have hdet : A.det ≠ 0 := by
      have : A.det = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) := by
        unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin; congr 1; ext c l; simp [hAdef, hEdef, coeff_C]
      rw [this]; exact hf.et
    have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
    have hρ : ∀ c, HasOrderAtLeast 1 (subst τ (τ' c)) := fun c => hasOrderAtLeast_subst hτ1 _ (hτ'1 c)
    have := eq_X_of_subst_eq_self hE0 hE1 hAB hρ (fun c => by
      simp only [hEdef]
      rw [subst_sub (hasSubst_of_hasOrderAtLeast_one hρ), subst_C,
        ← subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one hτ'1) hs, ← hτ'e', ← hτe'])
    exact fun c => congrFun this c
  refine ⟨hf.ctr.const, hf.ctr.contr, fun N mm c hc => ?_⟩
  have hm : 0 < m := mm.pos
  set D := p ^ N with hDdef
  have hD : 0 < D := pow_pos hp.out.pos N
  set K := m * D with hKdef
  have hK : 0 < K := Nat.mul_pos hm hD
  set c1 : ℝ := c ^ (1 / (K : ℝ)) with hc1def
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hc1 : 1 < c1 := Real.one_lt_rpow hc (by positivity)
  have hc1K : c1 ^ K = c := by
    rw [hc1def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hKr.ne',
      Real.rpow_one]
  have hX : ∀ l, IsApproxBySpan Φ η c1 K (X l) := fun l => by
    obtain ⟨r, h, a, ha, hord⟩ := exists_hasOrderAtLeast_X_sub_sum hVC l K c1 hc1
    refine ⟨_, ⟨r, h, a, ha, rfl⟩, ?_⟩
    have := hord.neg; rwa [neg_sub] at this
  have hmon : ∀ J : Fin m →₀ ℕ, J.degree ≤ K → IsApproxBySpan Φ η c K (monomial J (1 : P)) := by
    intro J hJ
    rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have := isApproxBySpan_prod Finset.univ (fun l => c1 ^ J l) (fun l => X l ^ J l) (fun l => by positivity)
      (fun l _ => isApproxBySpan_pow (by linarith) (hX l) (J l))
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at this
    exact isApproxBySpan_mono ((pow_le_pow_right₀ hc1.le hJ).trans hc1K.le) this
  set S := (Finsupp.finite_of_degree_lt (σ := Fin m) K).toFinset with hSdef
  have hmemS : ∀ J, J ∈ S ↔ J.degree < K := fun J => by simp [hSdef]
  set W0 : MvPowerSeries (Fin m) P := ∑ J ∈ S, coeff J (τ' mm) • monomial J (1 : P) with hW0def
  have hW0 : IsApproxBySpan Φ η c K W0 :=
    isApproxBySpan_sum S (by linarith) _ fun J hJ => isApproxBySpan_smul_of_norm_le_one ((hτ' mm).1 J) (hmon J ((hmemS J).1 hJ).le)
  have hW0σ : HasOrderAtLeast K (W0 - τ' mm) := fun I hI => by
    rw [map_sub, hW0def, map_sum]
    simp only [coeff_smul, coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos ((hmemS I).2 hI), sub_self]
  obtain ⟨W, ⟨r, h, a, ha, rfl⟩, hW⟩ := hW0
  refine ⟨r, h, a, ha, fun I hI => ?_⟩
  have hord : HasOrderAtLeast K ((∑ s, a s • Φ (h s)) - τ' mm) := by
    have := hW.add hW0σ; rwa [sub_add_sub_cancel] at this
  have hsub : HasOrderAtLeast K ((∑ s, a s • Ψ (h s)) - X mm) := by
    have := hasOrderAtLeast_subst hτ1 _ hord
    rw [subst_sub hs, hinv, ← substAlgHom_apply hs, map_sum] at this
    simp only [map_smul, substAlgHom_apply, ← hτe'] at this
    exact this
  have hdeg : I.degree < K := by
    rw [Finsupp.degree_eq_sum, hKdef]
    calc ∑ l, I l < ∑ _l : Fin m, D :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨mm⟩) fun l _ => hI l
      _ = m * D := by simp
  have := hsub I hdeg
  rwa [map_sub, sub_eq_zero] at this

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

end VirtualCoordinatesOfFiberSystem

section VirtualCoordinatesFiberSystem

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem virtualCoordinatesIsFiberSystem {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : VirtualCoordinatesIsFiberSystem k p := by
  intro L P _ _ _ _ _ n η Φ hVC _hSm
  haveI : CharP L p := TwistedDerivationPBasis.charP_of_algebra p k L
  refine ⟨?_, ?_⟩
  · intro t ht
    exact TwistedDerivationPBasis.isFiberSystem_of_isVirtualCoordinates_of_isPBasis p hVC t t (TwistedDerivationPBasis.isPBasis_char_of_isPBasis p ht)
      (fun j => Or.inr ⟨j, rfl⟩)
  · intro j b y hrel hb
    exact VirtualCoordinateFiberSystem.exists_isFiberSystem_restrictToFiber hVC j b y hrel hb

theorem fiberSystemBaseChangeAndVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : FiberSystemBaseChangeAndVolume k p := by
  intro L P _ _ _ _ _ m B y η Ψ _ hrel hfib _hSm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _ _ _ i hi
    exact VirtualCoordinateFiberSystem.exists_isFiberSystem_map hfib Q i hi
  · intro y' hy'
    exact VirtualCoordinateFiberSystem.isFiberSystem_of_isRelativePBasis (p := p) hfib hy'
  · intro Ψ' hc
    exact VirtualCoordinateFiberSystem.norm_jacobianAtOrigin_le_and_isFiberSystem hfib Ψ' hc
  · intro hB Φ hVC
    subst hB
    exact VirtualCoordinateFiberSystem.isVirtualCoordinates_of_isFiberSystem hfib hrel Φ hVC

end Desingularization.LogResolution.FiberSystems

end VirtualCoordinatesFiberSystem
