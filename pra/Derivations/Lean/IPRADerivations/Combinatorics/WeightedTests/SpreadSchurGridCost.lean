import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurSum
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCells
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCost
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurReduction

/-! # Directional mass from separated frames and one-dimensional sums

All terms may share a lattice point. Normalize by the cutoff mass
on each frame. The common denominator multiplies the final bound
exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f d U I : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {F G X Y C coord : PTm 2} {N c t l H T Z : PTm n}

open LeanProofs.IPRA.Foundations.Grid (weight costs)

structure Direction (n : ℕ) where
  tag : PTm 2
  addr : PTm 2
  frame : PTm 2
  cutoff : PTm 2
  kernel : PTm 2
  z : PTm n
  a : PTm n
  h : PTm n
  v : PTm n
  m : PTm n
  q : PTm n

namespace Direction

def den (s : Direction n) (N : PTm n) := shareDen s.tag s.addr s.frame s.cutoff N s.z s.a s.h s.v

def body (s : Direction n) := shareWeight s.tag s.addr s.frame s.cutoff (weight s.kernel)

def args (s : Direction n) (N f : PTm n) :=
  shareData N s.z s.a s.h s.v (pairT f (pairT s.m s.q))

def total (s : Direction n) (N f : PTm n) := ap2 (sumF s.body) N (s.args N f)

theorem den_pos (s : Direction n) (N : PTm n) : Γ ⊢[PRAAx] le one (s.den N) :=
  shareDen_pos _ _ _ _ _ _ _ _ _

variable {e ρ δ u : PTm n}

theorem directional (s : Direction n)
    (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le one t)
    (hi : Γ ⊢[PRAAx] le (j+one) t) (hl : Γ ⊢[PRAAx] le l t)
    (hN : Γ ⊢[PRAAx] le H (pw b (num 60*t)))
    (hk : Γ ⊢[PRAAx] le (num 540*pw t (num 3)) k)
    (hρ : Γ ⊢[PRAAx] le ρ t) (hk' : Γ ⊢[PRAAx] le (num 48*pw t (num 4)) k)
    (he : Γ ⊢[PRAAx] le e (two*f*t*ρ))
    (tags : Γ ⊢[PRAAx] covers s.tag N (pw I k) s.z)
    (grid : Γ ⊢[PRAAx] covers s.addr N (pw s.m f) s.a)
    (hd : Γ ⊢[PRAAx] le one δ)
    (range : Γ ⊢[PRAAx] inside coord N u e (pw b (num 6*pw t two)) δ)
    (sep : Γ ⊢[PRAAx] separates s.tag s.addr s.frame coord N s.z s.a s.h u e δ)
    (hw : Γ ⊢[PRAAx] le one (ap2 (prodF G) f c))
    (hm : Γ ⊢[PRAAx] le one s.m) (localSums : Γ ⊢[PRAAx] costs s.kernel F G C f s.m s.q c)
    (hy : Γ ⊢[PRAAx] le one (ap2 (prodF Y) f c)) (hx : Γ ⊢[PRAAx] le one Z)
    (ht : Γ ⊢[PRAAx] le one T) (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (minor : Γ ⊢[PRAAx] le (Z*pw T (two*f)*ap2 (prodF Y) f c) (ap2 (prodF X) f c))
    (perPlace : Γ ⊢[PRAAx] places F G X Y f c M b (box b t H j l) T j k)
    (cost : Γ ⊢[PRAAx] le (pw (ap2 (prodF C) f c) two*pw b (k*f)) (pw (U*d) two)) :
    Γ ⊢[PRAAx] massBound M b j k f Z d (s.den N*U) I (s.total N f) := by
  have cut := normalized_shares (Γ := Γ) s.tag s.addr s.frame s.cutoff (weight s.kernel)
    N s.z s.a s.h s.v (pairT f (pairT s.m s.q))
  have count := cells (pw I k) (pw s.m f) hd range sep cut.andE₂
  refine grid_weights hb hn hi hl hN hk tags grid count (le_refl _) hw hm localSums hy hx ht
    even minor perPlace ?_
  apply frame_cost (frame_space (le_trans Common.one_le_two hb) hρ hk' he)
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (pw (s.den N) two) cost)

#print axioms directional

end Direction
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
