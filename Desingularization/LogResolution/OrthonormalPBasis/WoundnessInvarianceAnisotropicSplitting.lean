module

public import Desingularization.LogResolution.OrthonormalPBasis.PBasisMonomials
public import Desingularization.LogResolution.OrthonormalPBasis.UnitBallPoints

@[expose] public section

section UnitriangularSubstitution

open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma eq_zero_of_sum_eq_zero_of_isAnisotropicPrincipalPart {p : ℕ} [Fact p.Prime] {κ F : Type u} [Field κ] [Field F] [CharP κ p]
    (ψ : κ →+* F) {j e r : ℕ} {u : Fin j → κ} (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) (v : Fin e → F)
    (hF : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => ψ (u s)) v)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (ha : IsAnisotropicPrincipalPart p d α) (x : Fin r → F) (hx : ∑ l, ψ (α l (d l)) * x l ^ p ^ d l = 0) : x = 0 := by
  classical
  have : CharP F p := charP_of_injective_ringHom ψ.injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let N : F → ℝ := fun x => if x = 0 then 0 else 1
  have hN1 : ∀ x, N x ≤ 1 := fun x => by simp only [N]; split_ifs <;> norm_num
  have hN0 : ∀ x, 0 ≤ N x := fun x => by simp only [N]; split_ifs <;> norm_num
  have hN : IsUltrametricAbsValue N := by
    refine ⟨hN0, by simp [N], by simp [N], fun x y => ?_, fun x y => ?_⟩
    · by_cases hxy : x + y = 0
      · simp only [N, if_pos hxy]; exact le_max_of_le_left (hN0 x)
      · by_cases hx : x = 0
        · subst hx; simp
        · simp only [N, if_neg hxy, if_neg hx]; exact le_max_left _ _
    · by_cases hx : x = 0
      · simp [N, hx]
      by_cases hy : y = 0
      · simp [N, hy]
      simp [N, hx, hy]
  have hon : ∀ (a : (Fin j ⊕ Fin e → Fin p) → F) Q,
      N (a Q) ^ p ≤ N (∑ Q', pBasisMonomial (Sum.elim (fun s => ψ (u s)) v) Q' * a Q' ^ p) := by
    intro a Q
    by_cases hs : ∑ Q', pBasisMonomial (Sum.elim (fun s => ψ (u s)) v) Q' * a Q' ^ p = 0
    · have h0 := eq_zero_of_sum_pBasisMonomial_mul_pow_eq_zero hF a hs
      simp [N, h0, zero_pow (NeZero.ne p)]
    · simp only [N, if_neg hs]
      exact pow_le_one₀ (hN0 _) (hN1 _)
  have hNormPowLe := pow_pow_le_of_isAnisotropicSystem ψ hN (fun c => hN1 _) hu v (fun x => (hF x).exists) hon (fun s => hN1 _)
    (∑ l, d l) (Fin r) Unit d (fun l _ => α l (d l))
    (fun l => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
    (fun x hx => ha x (hx ())) x 0 le_rfl (fun _ => by rw [hx]; simp [N])
  funext l
  by_contra hl
  have hl' : x l ≠ 0 := hl
  have h1 := hNormPowLe l
  simp only [N, if_neg hl', one_pow] at h1
  norm_num at h1

lemma isLowerUnitriangular_mul {R : Type u} [CommRing R] {m : ℕ} (g h : Matrix (Fin m) (Fin m) R) (hg : IsLowerUnitriangular g)
    (hh : IsLowerUnitriangular h) : IsLowerUnitriangular (g * h) := by
  refine ⟨fun a => ?_, fun a l hal => ?_⟩
  · rw [Matrix.mul_apply, sum_eq_single a]
    · rw [hg.1, hh.1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hh.2 k a hk, mul_zero]
      · rw [hg.2 a k hk, zero_mul]
    · simp
  · rw [Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hak : a < k
    · rw [hg.2 a k hak, zero_mul]
    · rw [hh.2 k l (lt_of_le_of_lt (not_lt.mp hak) hal), mul_zero]

lemma isLowerUnitriangular_inv {K : Type u} [Field K] {m : ℕ} (g : Matrix (Fin m) (Fin m) K) (hg : IsLowerUnitriangular g) :
    IsLowerUnitriangular g⁻¹ ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  have hdet : IsUnit g.det := by rw [det_eq_one_of_isLowerUnitriangular g hg]; exact isUnit_one
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hdet
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hdet
  let _ := Matrix.invertibleOfIsUnitDet g hdet
  have hbt : Matrix.BlockTriangular g OrderDual.toDual := fun i j hij => hg.2 i j hij
  have hbt' := Matrix.blockTriangular_inv_of_blockTriangular hbt
  have hlow : ∀ a l, a < l → g⁻¹ a l = 0 := fun a l hal => hbt' hal
  refine ⟨⟨fun a => ?_, hlow⟩, h1, h2⟩
  have h3 := congrFun (congrFun h1 a) a
  rw [Matrix.mul_apply, sum_eq_single a, hg.1, one_mul] at h3
  · simpa using h3
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [hlow k a hk, mul_zero]
    · rw [hg.2 a k hk, zero_mul]
  · simp

lemma isLowerUnitriangular_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) R) (hg : IsLowerUnitriangular g) : IsLowerUnitriangular (g.map f) :=
  ⟨fun a => by simp [hg.1 a], fun a l hal => by simp [hg.2 a l hal]⟩

lemma linearSubst_one {R : Type u} [CommRing R] {m : ℕ} : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro a
  simp [linearSubst, Matrix.one_apply]

lemma map_linearSubst {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (linearSubst g G) = linearSubst (g.map f) (MvPolynomial.map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [linearSubst]
  | add G H hG hH => simp [hG, hH]
  | mul_X G i hG =>
    simp only [map_mul, hG]
    simp [linearSubst, map_sum]

lemma spanMap_image_map {κ κ' R : Type u} [CommRing κ] [CommRing κ'] [CommRing R] (φ : κ →+* κ')
    (ψ : κ' →+* R) {m : ℕ} (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap ψ (MvPolynomial.map φ '' J) = spanMap (ψ.comp φ) J := by
  unfold WoundFrames.spanMap
  congr 1
  rw [Set.image_image]
  simp [MvPolynomial.map_map]

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end UnitriangularSubstitution

section WoundnessLinearSubstitution

open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma map_coeff_zero_eq_map_constantCoeff {F : Type u} [Field F] {m : ℕ} (γ : Matrix (Fin m) (Fin m) (Polynomial F)) :
    γ.map (fun f => f.coeff 0) = γ.map Polynomial.constantCoeff := by
  ext a l; simp [Polynomial.constantCoeff_apply]

lemma spanMap_image_linearSubst {R : Type u} [CommRing R] {κ : Type u} [CommRing κ] (ψ : κ →+* R) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) κ) (J : Set (MvPolynomial (Fin m) κ)) :
    WoundFrames.spanMap ψ (linearSubst g '' J) = (WoundFrames.spanMap ψ J).map (linearSubst (g.map ψ)).toLinearMap := by
  unfold WoundFrames.spanMap
  rw [Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  ext G
  simp only [Set.mem_image]
  constructor <;> rintro ⟨H, hH, rfl⟩ <;> exact ⟨H, hH, by rw [map_linearSubst]; rfl⟩

lemma isWound_image_linearSubst {κ : Type u} [Field κ] {m : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) κ) (hg : IsLowerUnitriangular g) (hW : IsWound J) : IsWound (linearSubst g '' J) := by
  intro γ hγ h0
  let ψ : κ →+* Polynomial (SeparableClosure κ) := Polynomial.C.comp (algebraMap κ _)
  obtain ⟨hgi, hggi, hgig⟩ := isLowerUnitriangular_inv g hg
  set gR := g.map ψ
  set giR := g⁻¹.map ψ
  have h1 : gR * giR = 1 := by
    rw [← Matrix.map_mul, hggi, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have h2 : giR * gR = 1 := by
    rw [← Matrix.map_mul, hgig, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hV := spanMap_image_linearSubst ψ g J
  let γ' := gR * γ * giR
  have hst : MemUnitriangularStabilizer ψ J γ' := by
    refine ⟨isLowerUnitriangular_mul _ _ (isLowerUnitriangular_mul _ _ (isLowerUnitriangular_map ψ g hg) hγ.1) (isLowerUnitriangular_map ψ _ hgi), fun H hH => ?_⟩
    have e1 : linearSubst γ' = (linearSubst giR).comp ((linearSubst γ).comp (linearSubst gR)) := by
      simp only [γ', linearSubst_mul]
    have hH' : linearSubst gR H ∈ WoundFrames.spanMap ψ (linearSubst g '' J) := by
      rw [hV]; exact Submodule.mem_map_of_mem hH
    have hH'' := hγ.2 _ hH'
    rw [hV] at hH''
    obtain ⟨K, hK, hKe⟩ := hH''
    rw [e1, AlgHom.comp_apply, AlgHom.comp_apply, ← hKe]
    change linearSubst giR (linearSubst gR K) ∈ _
    rw [← AlgHom.comp_apply, ← linearSubst_mul, h1, linearSubst_one]
    exact hK
  have h0' : γ'.map (fun f => f.coeff 0) = 1 := by
    rw [map_coeff_zero_eq_map_constantCoeff] at h0 ⊢
    simp only [γ', Matrix.map_mul, h0, mul_one]
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 := hW γ' hst h0'
  calc γ = (giR * gR) * γ * (giR * gR) := by rw [h2, one_mul, mul_one]
    _ = giR * γ' * gR := by simp only [γ', Matrix.mul_assoc]
    _ = 1 := by rw [h3, mul_one, h2]

lemma isWound_iff_isWound_image_linearSubst {κ : Type u} [Field κ] {m : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) κ) (hg : IsLowerUnitriangular g) : IsWound J ↔ IsWound (linearSubst g '' J) := by
  refine ⟨isWound_image_linearSubst J g hg, fun h => ?_⟩
  obtain ⟨hgi, hggi, -⟩ := isLowerUnitriangular_inv g hg
  have := isWound_image_linearSubst _ g⁻¹ hgi h
  have e : linearSubst g⁻¹ '' (linearSubst g '' J) = J := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id J]
    congr 1
    funext G
    rw [← AlgHom.comp_apply, ← linearSubst_mul, hggi, linearSubst_one]
    rfl
  rwa [e] at this

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end WoundnessLinearSubstitution

section WoundnessReflection

open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma map_mem_spanMap_comp {κ R R' : Type u} [CommRing κ] [CommRing R] [CommRing R'] (ψ : κ →+* R)
    (Φ : R →+* R') {m : ℕ} (J : Set (MvPolynomial (Fin m) κ)) (H : MvPolynomial (Fin m) R)
    (hH : H ∈ WoundFrames.spanMap ψ J) : MvPolynomial.map Φ H ∈ WoundFrames.spanMap (Φ.comp ψ) J := by
  unfold WoundFrames.spanMap at *
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    rw [MvPolynomial.map_map]
    exact Submodule.subset_span ⟨G, hG, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

lemma isWound_of_isWound_image_map {κ κ' : Type u} [Field κ] [Field κ'] (φ : κ →+* κ') {m : ℕ}
    (J : Set (MvPolynomial (Fin m) κ)) (hW : IsWound (MvPolynomial.map φ '' J)) : IsWound J := by
  intro γ hγ h0
  let F := SeparableClosure κ
  let F' := SeparableClosure κ'
  let _ : Algebra κ F' := ((algebraMap κ' F').comp φ).toAlgebra
  let lam : F →ₐ[κ] F' := IsSepClosed.lift
  let Φ : Polynomial F →+* Polynomial F' := Polynomial.mapRingHom lam.toRingHom
  let ψ : κ →+* Polynomial F := Polynomial.C.comp (algebraMap κ F)
  let ψ' : κ' →+* Polynomial F' := Polynomial.C.comp (algebraMap κ' F')
  have key : ψ'.comp φ = Φ.comp ψ := by
    refine RingHom.ext fun c => ?_
    simp only [ψ, ψ', Φ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
    congr 1
    change algebraMap κ F' c = _
    rw [← lam.commutes c]
    rfl
  have hext : WoundFrames.spanMap ψ' (MvPolynomial.map φ '' J) = WoundFrames.spanMap (Φ.comp ψ) J := by
    rw [spanMap_image_map, key]
  have hst : MemUnitriangularStabilizer ψ' (MvPolynomial.map φ '' J) (γ.map Φ) := by
    refine ⟨isLowerUnitriangular_map Φ γ hγ.1, fun G hG => ?_⟩
    rw [hext] at hG ⊢
    unfold WoundFrames.spanMap at hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨G0, hG0, rfl⟩ := hx
      rw [← MvPolynomial.map_map, ← map_linearSubst]
      exact map_mem_spanMap_comp ψ Φ J _ (hγ.2 _ (Submodule.subset_span ⟨G0, hG0, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  have h0' : (γ.map Φ).map (fun f => f.coeff 0) = 1 := by
    have e : (γ.map Φ).map (fun f => f.coeff 0) = (γ.map (fun f => f.coeff 0)).map lam := by
      ext a l
      simp [Φ, Polynomial.coeff_map]
    rw [e, h0, Matrix.map_one _ (map_zero lam) (map_one lam)]
  have h1 := hW _ hst h0'
  have hinj : Function.Injective Φ := Polynomial.map_injective _ lam.toRingHom.injective
  refine Matrix.ext fun a l => hinj ?_
  have := congrFun (congrFun h1 a) l
  simp only [Matrix.map_apply] at this
  rw [this]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end WoundnessReflection

section WoundnessPreservation

open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma map_aeval_of_comp_algebraMap {κ R S : Type u} [CommRing κ] [CommRing R] [CommRing S] [Algebra κ R] [Algebra κ S]
    (f : R →+* S) (hf : f.comp (algebraMap κ R) = algebraMap κ S) {σ : Type*} (x : σ → R)
    (q : MvPolynomial σ κ) : f (aeval x q) = aeval (fun i => f (x i)) q := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, hf]
  rfl

lemma isWound_image_map {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) (hCharVanishingOnStab : ExistsIntegralCharacterVanishingOnStabilizer.{u})
    (hCharSplitting : CharacterSplitsAnisotropically.{u} p) (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) {κ κ' : Type u} [Field κ] [Field κ']
    [CharP κ p] (φ : κ →+* κ') {j e m : ℕ} {u : Fin j → κ} (b : Fin e → κ')
    (J : Set (MvPolynomial (Fin m) κ)) (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) (hu' : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => φ (u s)) b))
    (hJ : TotalDegreeBounded J) (hW : IsWound J) : IsWound (MvPolynomial.map φ '' J) := by
  intro γ hγ h0
  obtain ⟨hmo, hUT, hsub, -, -⟩ := hUnitriangularTowers
  obtain ⟨mo, hgood⟩ := hmo m
  let F := SeparableClosure κ'
  let ψ : κ' →+* F := algebraMap κ' F
  let _ : Algebra κ (Polynomial F) := ((Polynomial.C.comp ψ).comp φ).toAlgebra
  let _ : Algebra κ F := (ψ.comp φ).toAlgebra
  have : CharP κ' p := charP_of_injective_ringHom φ.injective p
  have hst : MemUnitriangularStabilizer (algebraMap κ (Polynomial F)) J γ := by
    refine ⟨hγ.1, ?_⟩
    have := hγ.2
    rw [spanMap_image_map] at this
    exact this
  have hF : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => (ψ.comp φ) (u s)) (fun s => ψ (b s))) := by
    have h := isPBasis_algebraMap_of_isSeparable (K := κ') (L := F) hu'
    have e : (fun s => algebraMap κ' F (Sum.elim (fun s => φ (u s)) b s)) =
        Sum.elim (fun s => (ψ.comp φ) (u s)) (fun s => ψ (b s)) := by
      funext s; cases s <;> rfl
    rw [e] at h
    exact h
  have hcomp0 : (Polynomial.constantCoeff : Polynomial F →+* F).comp (algebraMap κ (Polynomial F)) =
      algebraMap κ F := by
    refine RingHom.ext fun c => ?_
    change Polynomial.constantCoeff (Polynomial.C (ψ (φ c))) = ψ (φ c)
    simp
  have claim : ∀ (n : ℕ) (T : UnipotentCoordinateTower κ m n), ∀ g ∈ T.points (Polynomial F),
      MemUnitriangularStabilizer (algebraMap κ (Polynomial F)) J g → g.map Polynomial.constantCoeff = 1 → g = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hgst hg0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, hx⟩ := hg
      change T.S.map (aeval x) = g at hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [hx0, matrix_map_aeval_zero] at hx
      exact hx.symm
    obtain ⟨c, hcC, hcne, hcS, -⟩ := hCharVanishingOnStab κ m n T J mo hgood hn hJ hW
    have hc0 := hcS (Polynomial F) g hg hgst
    obtain ⟨r, e', T', d, α, hr, hre, ha, hchar, hR⟩ := hCharSplitting κ m n T c hcC hcne
    obtain ⟨hIm, hval⟩ := hR (Polynomial F)
    set y : Fin r → Polynomial F := fun l => aeval (entries g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hadd : evalAdditivePolynomial p d α y = 0 := by rw [← hval g hg]; exact hc0
    have hy0 : ∀ l, Polynomial.constantCoeff (y l) = 0 := by
      intro l
      rw [hydef]
      simp only
      rw [map_aeval_of_comp_algebraMap _ hcomp0]
      have : (fun i : Fin m × Fin m => Polynomial.constantCoeff (entries g i)) = entries (1 : Matrix (Fin m) (Fin m) F) := by
        funext i
        have := congrFun (congrFun hg0 i.1) i.2
        simpa [entries] using this
      rw [this]
      exact aeval_entries_one_eq_zero_of_isCharacter T _ (hchar l) F
    let eq := MvPolynomial.pUnitAlgEquiv.{u, 0} F
    let α' : Fin r → ℕ → F := fun l i => (ψ.comp φ) (α l i)
    have ha' : IsAnisotropicPrincipalPart p d α' := fun x hx => eq_zero_of_sum_eq_zero_of_isAnisotropicPrincipalPart (ψ.comp φ) hu (fun s => ψ (b s)) hF d α ha x hx
    let f : Fin r → MvPolynomial PUnit F := fun l => eq.symm (y l)
    have hf : evalAdditivePolynomial p d α' f = 0 := by
      apply eq.injective
      rw [map_zero, ← hadd]
      simp only [evalAdditivePolynomial, map_sum, map_mul, map_pow, f, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      rfl
    have hcc : ∀ l, constantCoeff (f l) = 0 := by
      intro l
      rw [← MvPolynomial.eval_zero]
      show MvPolynomial.eval₂ (RingHom.id F) (0 : PUnit.{1} → F) (eq.symm (y l)) = 0
      rw [MvPolynomial.eval₂_pUnitAlgEquiv_symm, Pi.zero_apply, Polynomial.eval₂_id,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_apply, hy0 l]
    have hf0 := hPA F r d α' ha' PUnit f hf hcc
    have hyz : ∀ l, y l = 0 := by
      intro l
      have := congrFun hf0 l
      simp only [f, Pi.zero_apply] at this
      have h2 := congrArg eq this
      rwa [AlgEquiv.apply_symm_apply, map_zero] at h2
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hgT'' : g ∈ T''.points (Polynomial F) := by
      rw [hT'' (Polynomial F)]
      exact ⟨hIm.symm ▸ hg, hyz⟩
    exact ih e' (by omega) T'' g hgT'' hgst hg0
  obtain ⟨n, T, hT⟩ := hUT κ m
  have hγT : γ ∈ T.points (Polynomial F) := by rw [hT (Polynomial F)]; exact hγ.1
  rw [map_coeff_zero_eq_map_constantCoeff] at h0
  exact claim n T γ hγT hst h0

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end WoundnessPreservation

section WoundnessInvarianceAnisotropicSplitting

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem woundnessInvariance_of_characterSplitsAnisotropically {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) (hCharVanishingOnStab : ExistsIntegralCharacterVanishingOnStabilizer.{u})
    (hCharSplitting : CharacterSplitsAnisotropically.{u} p) (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) : WoundFrames.WoundnessInvariance.{u} p := by
  intro κ κ' _ _ _ φ j e m u b J hu hu' hJ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isWound_image_map hUnitriangularTowers hCharVanishingOnStab hCharSplitting hPA φ b J hu hu' hJ
  · exact isWound_of_isWound_image_map φ J
  · intro g hg
    exact isWound_iff_isWound_image_linearSubst J g hg

end Desingularization.LogResolution.AdditivePolynomials

end WoundnessInvarianceAnisotropicSplitting
