import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakResidues

/-! Two-by-two programs for local changes of basis, with natural lifts of all entries. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

def fourEntry (a b c d i j : PTm n) :=
  monus one i * (monus one j*a+j*b) + i*(monus one j*c+j*d)

def fourBody : PTm 3 :=
  fourEntry (fstT (fstT (var 2))) (sndT (fstT (var 2)))
    (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def four (a b c d : PTm n) :=
  liftTable fourBody (pairT (pairT a b) (pairT c d)) two

ipra_subst fourEntry
ipra_subst four [subst_liftTable]

theorem four_chart (a b c d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] canonicalCells (four a b c d) two two ⋏ matIntegral p (four a b c d) two two :=
  natural_chart fourBody _ _ hp

theorem lo : Γ ⊢[PRAAx] lt (zero : PTm n) two := by ipra_le!
theorem hi : Γ ⊢[PRAAx] lt (one : PTm n) two := by ipra_le!

theorem natural_congr (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] naturalPoint x ≐ naturalPoint y := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

theorem four_at (a b c d : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] cell (four a b c d) i j ≐ naturalPoint (fourEntry a b c d i j) := by
  refine (lift_at _ _ _ _ _ hi hj).eqTrans (natural_congr ?_)
  ipra_eval [inst3, fourBody, subst_fourEntry]

theorem four00 (a b c d : PTm n) :
    Γ ⊢[PRAAx] cell (four a b c d) zero zero ≐ naturalPoint a := by
  refine (four_at a b c d lo lo).eqTrans (natural_congr ?_)
  unfold fourEntry
  ipra_rw [monus_zero one]
  ipra_ring

theorem four01 (a b c d : PTm n) :
    Γ ⊢[PRAAx] cell (four a b c d) zero one ≐ naturalPoint b := by
  refine (four_at a b c d lo hi).eqTrans (natural_congr ?_)
  unfold fourEntry
  ipra_rw [monus_zero one, monus_self one]
  ipra_ring

theorem four10 (a b c d : PTm n) :
    Γ ⊢[PRAAx] cell (four a b c d) one zero ≐ naturalPoint c := by
  refine (four_at a b c d hi lo).eqTrans (natural_congr ?_)
  unfold fourEntry
  ipra_rw [monus_zero one, monus_self one]
  ipra_ring

theorem four11 (a b c d : PTm n) :
    Γ ⊢[PRAAx] cell (four a b c d) one one ≐ naturalPoint d := by
  refine (four_at a b c d hi hi).eqTrans (natural_congr ?_)
  unfold fourEntry
  ipra_rw [monus_self one]
  ipra_ring

#print axioms four_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
