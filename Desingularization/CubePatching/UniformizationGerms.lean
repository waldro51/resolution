module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace Desingularization.Patching
open Set

universe u
structure UniformizationData where
  L : ℕ → Type u
  top : ∀ i, TopologicalSpace (L i)
  cpt : ∀ i, @CompactSpace (L i) (top i)
  t2 : ∀ i, @T2Space (L i) (top i)
  pr : ∀ i, L (i+1) → L i
  pr_cont : ∀ i, @Continuous _ _ (top (i+1)) (top i) (pr i)
  LogFunctionIndex : ℕ → Type u
  lg : ∀ {i}, LogFunctionIndex i → L i → ℝ
  lg_cont : ∀ {i} (J : LogFunctionIndex i), @Continuous _ _ (top i) _ (lg J)
  lg_nonpos : ∀ {i} (J : LogFunctionIndex i) w, lg J w ≤ 0
  one : ∀ i, LogFunctionIndex i
  pi : ∀ i, LogFunctionIndex i
  mul : ∀ {i}, LogFunctionIndex i → LogFunctionIndex i → LogFunctionIndex i
  sup : ∀ {i}, LogFunctionIndex i → LogFunctionIndex i → LogFunctionIndex i
  pow : ∀ {i}, LogFunctionIndex i → {q : ℚ // 0 < q} → LogFunctionIndex i
  mu : ∀ i, LogFunctionIndex (i+1)
  pull : ∀ {i}, LogFunctionIndex i → LogFunctionIndex (i+1)
  lg_one : ∀ i w, lg (one i) w = 0
  lg_pi : ∀ i w, lg (pi i) w = -1
  lg_mul : ∀ {i} (a b : LogFunctionIndex i) w, lg (mul a b) w = lg a w + lg b w
  lg_sup : ∀ {i} (a b : LogFunctionIndex i) w, lg (sup a b) w = max (lg a w) (lg b w)
  lg_pow : ∀ {i} (a : LogFunctionIndex i) q w, lg (pow a q) w = (q.1 : ℝ) * lg a w
  lg_pull : ∀ {i} (a : LogFunctionIndex i) w, lg (pull a) w = lg a (pr i w)
  Str : ℕ → Type u
  str_ne : ∀ i, Nonempty (Str i)
  idl : ∀ {i}, Str i → LogFunctionIndex i
  See : ∀ {i}, Str i → LogFunctionIndex i → Set (L i)
  see_open : ∀ {i} (s : Str i) J, @IsOpen _ (top i) (See s J)
  see_sub : ∀ {i} (s : Str i) J, See s J ⊆ See s (one i)
  see_idl : ∀ {i} (s : Str i), See s (one i) ⊆ See s (idl s)
  see_pi : ∀ {i} (s : Str i), See s (one i) ⊆ See s (pi i)
  see_mu : ∀ {i} (s : Str (i+1)), See s (one (i+1)) ⊆ See s (mu i)
  crd : ∀ i, Fin i → LogFunctionIndex i
  crd_last : ∀ i, crd (i+1) (Fin.last i) = mu i
  crd_cast : ∀ i (l : Fin i), crd (i+1) l.castSucc = pull (crd i l)
  see_crd : ∀ {i} (s : Str i) l, See s (one i) ⊆ See s (crd i l)
  see_trans : ∀ {i} (t s : Str i) J, See t (idl s) ∩ See s J ⊆ See t J
  see_mul : ∀ {i} (s : Str i) a b, See s (mul a b) = See s a ∩ See s b
  see_sup : ∀ {i} (s : Str i) a b, See s a ∩ See s b ⊆ See s (sup a b)
  see_pow : ∀ {i} (s : Str i) a q, See s (pow a q) = See s a
  see_loc : ∀ {i} (s : Str i) (a b J J' : LogFunctionIndex i) (x y : ℝ) w, w ∈ See s a → w ∈ See s b →
    x < lg a w - lg b w → lg a w - lg b w < y →
    (∀ w', x < lg a w' - lg b w' → lg a w' - lg b w' < y → lg J w' = lg J' w') → w ∈ See s J → w ∈ See s J'
  up : ∀ {i}, Str i → Str (i+1)
  idl_up : ∀ {i} (s : Str i), idl (up s) = pull (idl s)
  see_up : ∀ {i} (s : Str i) J, pr i ⁻¹' See s J ⊆ See (up s) (pull J)
  Princ : Str 0 → LogFunctionIndex 0 → LogFunctionIndex 0 → ℚ → Prop
  Ext : Str 0 → Str 0 → LogFunctionIndex 0 → LogFunctionIndex 0 → ℚ → Prop

namespace UniformizationData
variable (G : UniformizationData)
instance instTopologicalSpaceL (i : ℕ) : TopologicalSpace (G.L i) := G.top i
instance instCompactSpaceL (i : ℕ) : CompactSpace (G.L i) := G.cpt i
instance instT2SpaceL (i : ℕ) : T2Space (G.L i) := G.t2 i

structure QFunction (i : ℕ) where
  num : G.LogFunctionIndex i
  den : G.LogFunctionIndex i
variable {G}
def levelClass {i} (w : G.L i) : Set (G.L i) := {w' | ∀ J : G.LogFunctionIndex i, G.lg J w' = G.lg J w}
def IsSaturated {i} (K : Set (G.L i)) : Prop := IsCompact K ∧ ∀ w ∈ K, levelClass w ⊆ K
def pullbackFromZero : (i : ℕ) → G.LogFunctionIndex 0 → G.LogFunctionIndex i
  | 0, J => J
  | i+1, J => G.pull (pullbackFromZero i J)
structure LogBox where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  h : ∀ l, -1 < lo l ∧ lo l < hi l ∧ hi l < 0
def cube (K : Set (G.L 0)) (B : LogBox) : (i : ℕ) → Set (G.L i)
  | 0 => K
  | i+1 => {w | G.pr i w ∈ cube K B i ∧ B.lo i ≤ G.lg (G.mu i) w ∧ G.lg (G.mu i) w ≤ B.hi i}
def cubeBoundary (K : Set (G.L 0)) (B : LogBox) : (i : ℕ) → Set (G.L i)
  | 0 => ∅
  | i+1 => {w ∈ cube K B (i+1) | G.pr i w ∈ cubeBoundary K B i ∨ G.lg (G.mu i) w = B.lo i ∨ G.lg (G.mu i) w = B.hi i}
variable (G)
variable {G}
variable (G)
end UniformizationData
end Desingularization.Patching
