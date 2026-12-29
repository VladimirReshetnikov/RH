import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceDifferenceSums

/-! # A single program for the difference of two rational tables

The input pairs the independent row parameters. No additional
choice of signed weights is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalDivision (subtract subst_subtract rationalEq_of_eq)
open RationalArgmin (subst_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def differenceTable (P Q : PTm 2) : PTm 2 :=
  subtract (inst2 P (var 0) (fstT (var 1))) (inst2 Q (var 0) (sndT (var 1)))

theorem differenceTable_at (P Q : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (differenceTable P Q) i (pairT x y) ≐ subtract (inst2 P i x) (inst2 Q i y) := by
  ipra_eval! [differenceTable,subst_subtract,subst_inst2]

theorem traceDifferenceWeights.canonical (P Q : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] traceDifferenceWeights (differenceTable P Q) P Q N (pairT x y) x y := by
  unfold traceDifferenceWeights
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2,subst_pairT,subst_subtract]
  exact rationalEq_of_eq (differenceTable_at P Q _ _ _)

#print axioms differenceTable_at
#print axioms traceDifferenceWeights.canonical

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
