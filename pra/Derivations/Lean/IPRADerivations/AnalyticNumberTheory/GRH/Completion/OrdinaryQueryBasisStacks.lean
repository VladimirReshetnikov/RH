import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryConstantStacks

/-! # Computable local bases for the two stack slots

The exponent can be any pair of programs in the prime and
the global input. The factor tests need no estimates on it. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm.Stacks

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalFullRankSolver (fullColumns localFrame subst_localFrame full_local_frame)
open RationalPrimeValuation (subst_ratio value_ratio)
open TerminalCorrectedGram (Data)

variable {Γ : List (Fm PTm 1)}

def basisProgram (a : Data 1) (W M k : PTm 1) (x y : PTm 2) :=
  localFrame (var 0) (RationalPrimeValuation.ratio (var 0) x y) (Syn.shift W) (Syn.shift M) (Syn.shift k)
    (Syn.shift a.columnCount) (Syn.shift a.rowCount)

def basisStacks (a : Data 1) (W M k : PTm 1) (x y : PTm 2) :=
  constantStacks a (basisProgram a W M k x y)

theorem basis_factors_at (a : Data 1) (W M k p : PTm 1) (x y : PTm 2)
    (width : a.entryDegree = TerminalThetaRows.width (pred a.degree))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hl : Γ ⊢[PRAAx] le a.columnCount a.rowCount)
    (rank : Γ ⊢[PRAAx] fullColumns W M k) :
    Γ ⊢[PRAAx] (basisStacks a W M k x y).factorTestsAt a p := by
  refine constant_factors_at a (basisProgram a W M k x y) p width hm ?_
  simp only [basisProgram,inst2,subst_localFrame,subst_ratio,subst_shift_unary,
    Syn.subst_var,Matrix.cons_val_zero]
  exact full_local_frame hp (value_ratio p _ _ hp).andE₁ hk hl rank

#print axioms basis_factors_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm.Stacks
