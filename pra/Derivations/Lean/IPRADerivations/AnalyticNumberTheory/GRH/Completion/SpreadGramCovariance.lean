import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramProjection

/-!
# The translate second moment from one set of correlations

The columns are ordered by translate and then by domain coordinate.
For every translate g, comparing (g,i) with (h,j) only requires the
entry of the reference table at (i,g⁻¹h,j). A bounded inverse on the
G translate indices suffices. No permutation of the full matrix is
required.
-/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramCovariance

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse)
open SpreadGramEntries (Coordinates channel)
open SpreadGramDiagonal (magnitude)
open SpreadGramExchange (mass)
open SpreadGramProjection (total second_moment)
open SpreadGramPermutation (window window_bound permuted_windows windows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normBody (X : Coordinates) : PTm 2 :=
  let a := magnitude (channel X true false)
  let b := magnitude (channel X true true)
  addBody (a*a) (b*b)

def data (G d L x : PTm n) := pairT L (pairT (G*d) x)

ipra_subst data

theorem regroup (X : Coordinates) (G d L x : PTm n) :
    Γ ⊢[PRAAx] mass X true (G*d) L x ≐
      ap2 (sumF (BlockSum.blkB (normBody X))) G (pairT (d*(G*d)) (data G d L x)) := by
  have add := sum_add (Γ := Γ)
    (magnitude (channel X true false)*magnitude (channel X true false))
    (magnitude (channel X true true)*magnitude (channel X true true))
    ((G*d)*(G*d)) (data G d L x)
  exact add.eqSymm.eqTrans ((congrAp2 (sumF (normBody X)) (by ipra_ring) (.eqRefl _)).eqTrans
    (BlockSum.block_sum _ _ _ _))

/-- The reference table flattens the triple (i,h,j) in that order. -/
def compare (X : Coordinates) (B p : PTm 2) (g i h j G d L x y : PTm n) : Fm PTm n :=
  le (inst2 (normBody X) ((g*d+i)*(G*d)+(h*d+j)) (data G d L x))
    (inst2 B (i*(G*d)+(inst2 p h (pairT g y)*d+j)) y)

def columns (X : Coordinates) (B p : PTm 2) (g i h G d L x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ compare X B p (Syn.shift g) (Syn.shift i)
    (Syn.shift h) (var 0) (Syn.shift G) (Syn.shift d) (Syn.shift L) (Syn.shift x) (Syn.shift y))

def translates (X : Coordinates) (B p : PTm 2) (g i G d L x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ columns X B p (Syn.shift g) (Syn.shift i)
    (var 0) (Syn.shift G) (Syn.shift d) (Syn.shift L) (Syn.shift x) (Syn.shift y))

def packet (X : Coordinates) (B p : PTm 2) (g G d L x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ translates X B p (Syn.shift g)
    (var 0) (Syn.shift G) (Syn.shift d) (Syn.shift L) (Syn.shift x) (Syn.shift y))

def covariance (X : Coordinates) (B p inv : PTm 2) (G d L x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    boundedLeftInverse p inv (Syn.shift G) (pairT (var 0) (Syn.shift y)) ⋏
    packet X B p (var 0) (Syn.shift G) (Syn.shift d) (Syn.shift L) (Syn.shift x) (Syn.shift y))

theorem columns_le (X : Coordinates) (B p : PTm 2) (g i h G d L x y : PTm n)
    (cells : Γ ⊢[PRAAx] columns X B p g i h G d L x y) :
    Γ ⊢[PRAAx] le (window (normBody X) d (g*(d*(G*d))+i*(G*d)+h*d) (data G d L x))
      (window B d (i*(G*d)+inst2 p h (pairT g y)*d) y) := by
  apply window_bound
  ipra_enter [hj] using [subst_data]
  have read := cells.allOpen.wk.impE hj
  simp only [compare,Syn.shift] at read
  exact le_congr (congrInst2 _ (by ipra_ring) (.eqRefl _))
    (congrInst2 _ (by ipra_ring) (.eqRefl _)) read

theorem translates_le (X : Coordinates) (B p inv : PTm 2) (g i G d L x y : PTm n)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (cells : Γ ⊢[PRAAx] translates X B p g i G d L x y) :
    Γ ⊢[PRAAx] le (window (normBody X) (G*d) (g*(d*(G*d))+i*(G*d)) (data G d L x))
      (window B (G*d) (i*(G*d)) y) := by
  apply permuted_windows _ _ p inv _ _ _ _ _ _ _ perm
  ipra_enter [hh] using [subst_data]
  exact columns_le X B p _ _ _ _ _ _ _ _ (cells.allOpen.wk.impE hh)

theorem packet_le (X : Coordinates) (B p inv : PTm 2) (g G d L x y : PTm n)
    (perm : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y))
    (cells : Γ ⊢[PRAAx] packet X B p g G d L x y) :
    Γ ⊢[PRAAx] le (window (normBody X) (d*(G*d)) (g*(d*(G*d))) (data G d L x))
      (ap2 (sumF B) (d*(G*d)) y) := by
  apply windows
  ipra_enter [hi] with [perm] using [subst_data,HeckeColengthFiniteInvolution.subst_boundedLeftInverse]
  exact translates_le X B p inv _ _ _ _ _ _ _ perm (cells.allOpen.wk.impE hi)

theorem mass_bound (X : Coordinates) (B p inv : PTm 2) (G d L x y V : PTm n)
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(G*d)) y) V)
    (cells : Γ ⊢[PRAAx] covariance X B p inv G d L x y) :
    Γ ⊢[PRAAx] le (mass X true (G*d) L x) (G*V) := by
  refine le_congr (regroup X G d L x).eqSymm (.eqRefl _) (sum_le_uniform_bound _ ?_)
  ipra_enter [hg] with [ref] using [subst_data]
  have h := cells.allOpen.wk.impE hg
  exact le_congr (BlockSum.blk_at _ _ _ _).eqSymm (.eqRefl _)
    (le_trans (packet_le X B p inv _ _ _ _ _ _ h.andE₁ h.andE₂) ref)

theorem projection (X : Coordinates) (B p inv : PTm 2) (r G d L x y V : PTm n)
    (hr : Γ ⊢[PRAAx] le r L) (hL : Γ ⊢[PRAAx] L ≐ succ (pred L))
    (hN : Γ ⊢[PRAAx] G*d ≐ succ (pred (G*d)))
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(G*d)) y) V)
    (cells : Γ ⊢[PRAAx] covariance X B p inv G d L x y) :
    Γ ⊢[PRAAx] le (total X r (G*d) x*total X r (G*d) x) (r*G*V) :=
  le_trans (second_moment X r L (G*d) x hr hL hN)
    (le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left r (mass_bound X B p inv G d L x y V ref cells)))

#print axioms projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramCovariance
