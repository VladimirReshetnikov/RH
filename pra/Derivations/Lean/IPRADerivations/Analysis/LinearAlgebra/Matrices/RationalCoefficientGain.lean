import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # A fixed exponent for the coefficient cost test

Test at the requested order plus the last Smith order of the source.
If the maps have smaller order than requested, increase the clearing
exponent of the source by the difference. Above the last Smith order
the net gain is constant. Larger map orders can simply be weakened. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalLocalDefect (stabilizeExp optCarryGain optCarryGain_stabilizes_at_exp)
open RationalLocalLattice (width_le rowLatticeVal)
open RationalMeasuredLattice (gram_order)
open RationalPrimeValuation (ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W L k c A E h d : PTm n}

def testShift (p W L k : PTm n) (t : ZT n) := t + stabilizeExp p W L k

def pairFits (p P Q h k d c : PTm n) (t s : ZT n) :=
  zle (ZT.ofNat (two*k)*t - ZT.ofNat (two*c))
    (ZT.ofNat (two*k)*s - ZT.ofNat (pairCost P Q h k d s p))

theorem gain_at_shift (w e s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns W L k)
    (hs : Γ ⊢[PRAAx] zle s (w+e))
    (he : Γ ⊢[PRAAx] zle (stabilizeExp p W L k) e)
    (maps : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) A E W h L k d) :
    Γ ⊢[PRAAx] zle (rowLatticeVal p W L k)
      (ZT.ofNat k*e - ZT.ofNat (coefficientCost A h k d s p)) := by
  have cost := cost_shift A h k d w e s hp hs maps
  have eq := optCarryGain_stabilizes_at_exp p W L k e hp (width_le rank) (gram_order hp rank).andE₁ he
  unfold optCarryGain at eq
  ipra_zle sl cost with ZT.toZ_eq eq

theorem coefficient_gain (t w : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns W L k)
    (fee : Γ ⊢[PRAAx] zle (-ZT.ofNat c) (rowLatticeVal p W L k))
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat k*t - ZT.ofNat c) (ZT.ofNat k*w + rowLatticeVal p W L k))
    (maps : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) A E W h L k d) :
    let s := testShift p W L k t
    Γ ⊢[PRAAx] zle (ZT.ofNat k*t - ZT.ofNat c)
      (ZT.ofNat k*s - ZT.ofNat (coefficientCost A h k d s p)) := by
  intro s
  ipra_cases (IntOrder.zle_total w t) as [low,high] with [hp,rank,fee,fit,maps]
  · have bound := gain_at_shift w (s-w) s hp rank (by ipra_zle 0)
      (by ipra_zle [s,testShift] zsl low) maps
    ipra_zle zsl fit + zsl bound
  · have bound := gain_at_shift w (stabilizeExp p W L k) s hp rank
      (by ipra_zle [s,testShift] zsl high) (by ipra_zle 0) maps
    ipra_zle [s,testShift] zsl fee + zsl bound

theorem pair_fits_of_maps {B F : PTm n} (t w : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns W L k)
    (fee : Γ ⊢[PRAAx] zle (-ZT.ofNat c) (rowLatticeVal p W L k))
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat k*t - ZT.ofNat c) (ZT.ofNat k*w + rowLatticeVal p W L k))
    (left : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) A E W h L k d)
    (right : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) B F W h L k d) :
    Γ ⊢[PRAAx] pairFits p A B h k d c t (testShift p W L k t) := by
  have a := coefficient_gain t w hp rank fee fit left
  have b := coefficient_gain t w hp rank fee fit right
  unfold pairFits pairCost
  ipra_zle zsl a + zsl b

#print axioms gain_at_shift
#print axioms coefficient_gain
#print axioms pair_fits_of_maps

end LeanProofs.IPRA.Analysis.RationalGraphColumns
