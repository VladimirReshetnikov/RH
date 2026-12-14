import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTriStep

/-! Identify two triangular sums by matching each of their diagonals. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalSum (f : PTm 2) (q F x m : PTm n) :=
  residueVectorSumFold (diagonal f) q F (succ m) (triData q F x m)
ipra_subst diagonalSum [subst_residueVectorSumFold,subst_triData]

def diagonalsAgree (f g : PTm 2) (q F x y : PTm n) :=
  Fm.all (diagonalSum f (Syn.shift q) (Syn.shift F) (Syn.shift x) (var 0) ≐
    diagonalSum g (Syn.shift q) (Syn.shift F) (Syn.shift y) (var 0))
ipra_subst diagonalsAgree [subst_diagonalSum,Syn.subst_shift,Syn.shift_subst]

theorem triangle_by_diagonal (f g : PTm 2) (q F x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] diagonalsAgree f g q F x y) :
    Γ ⊢[PRAAx] triangle f q F x m ≐ triangle g q F y m := by
  ipra_induct m using [subst_triangle]
  · ipra_specialize h at zero as h0 using [diagonalsAgree,subst_diagonalSum]
    exact (triangle_zero_general f _ _ _ hq).eqTrans
      (h0.eqTrans (triangle_zero_general g _ _ _ hq).eqSymm)
  · ipra_step [ih] with [hq,h] using [subst_triangle,subst_diagonalsAgree]
    ipra_scope i sh Δ shifting [q,F,x,y]
    have hd : Δ ⊢[PRAAx] diagonalSum f q' F' x' (succ i) ≐ diagonalSum g q' F' y' (succ i) := by
      ipra_specialize h at (succ i) as e using [diagonalsAgree,subst_diagonalSum]
      exact e
    exact (triangle_succ_general f _ _ _ _ hq).eqTrans
      ((sum_congr _ _ ih hd).eqTrans (triangle_succ_general g _ _ _ _ hq).eqSymm)

#print axioms subst_diagonalSum
#print axioms subst_diagonalsAgree
#print axioms triangle_by_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
