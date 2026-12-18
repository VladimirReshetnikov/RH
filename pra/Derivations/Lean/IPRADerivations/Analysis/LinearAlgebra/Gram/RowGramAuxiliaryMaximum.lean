import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramCompletion
import IPRADerivations.Analysis.Optimization.RationalIntervalMaximum
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover

/-! # Positive rational bounds for a split Gram matrix

Use the determinant on the first columns and the maximum squared
length on the remaining columns. An empty second block has maximum
zero. In either block a zero bound is replaced by one. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RowGramAuxiliaryMaximum

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalIntervalMaximum (peak subst_peak)
open RationalPositiveCover (fraction subst_fraction covers)
open TerminalGramCompletion (side)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalRowGramPivotOrder (determinantValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def score (w : PTm 2) : PTm 2 :=
  diagonalValue w (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def maximum (w : PTm 2) (A b N r x : PTm n) :=
  peak (score w) r N (pairT A (pairT b x))

ipra_subst maximum

theorem score_at (w : PTm 2) (A b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (score w) i (pairT A (pairT b x)) ≐ diagonalValue w A b x i := by
  ipra_eval [score]

theorem upper (w : PTm 2) (A b x : PTm n) {i r N : PTm n}
    (hi : Γ ⊢[PRAAx] le r i) (hn : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x i) (maximum w A b N r x) :=
  rationalLE_congr (score_at w A b x i) (.eqRefl _) (RationalIntervalMaximum.upper _ _ hi hn)

theorem maximum_at (w : PTm 2) (A b x : PTm n) {r N : PTm n} (h : Γ ⊢[PRAAx] lt r N) :
    let i := RationalIntervalMaximum.point (score w) r N (pairT A (pairT b x))
    Γ ⊢[PRAAx] (le r i ⋏ lt i N) ⋏ maximum w A b N r x ≐ diagonalValue w A b x i :=
  .andI (RationalIntervalMaximum.in_range _ _ h)
    ((RationalIntervalMaximum.attained _ _ h).eqTrans (score_at _ _ _ _ _))

theorem auxiliary (w : PTm 2) (A b N r x : PTm n) :
    Γ ⊢[PRAAx] auxiliaryColumns w A b N r x (fraction (maximum w A b N r x)) := by
  unfold auxiliaryColumns
  ipra_enter [hn,hi] using [subst_diagonalValue,subst_fraction,subst_maximum]
  exact transitive (upper w _ _ _ hi hn) (covers _)

theorem computed (w : PTm 2) (A b N r x : PTm n) :
    Γ ⊢[PRAAx] side w A b N r x
      (fraction (determinantValue w A b r x)) (fraction (maximum w A b N r x)) :=
  .andI (covers _) (auxiliary _ _ _ _ _ _)

#print axioms upper
#print axioms maximum_at
#print axioms computed

end LeanProofs.IPRA.Analysis.RowGramAuxiliaryMaximum
