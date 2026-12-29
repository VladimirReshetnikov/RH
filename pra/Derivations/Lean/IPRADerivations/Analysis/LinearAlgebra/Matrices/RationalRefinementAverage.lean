import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFixedColumnsSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanRetraction

/-! # Recovering a coarse space from a finite action

Suppose V embeds the coarse coordinates and S reads representatives.
Each operator in the family fixes V. On each row, reading the
representative agrees with some member of the family. Averaging
then gives the projector onto the embedded space, with no need to
count how often each representative occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra


open RationalGreedySubspaceSelection (matAvg subst_matAvg)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q : PTm 2} {N m d x y V S : PTm n}

def averageReader (U : PTm 2) (N x S m d : PTm n) :=
  matMul S (matAvg U N x m) d m m

ipra_subst averageReader [subst_matMul,subst_matAvg]

theorem averageReader_left (hn : Γ ⊢[PRAAx] le one N)
    (sv : Γ ⊢[PRAAx] matEq (matMul S V d m d) (identityMat d) d d)
    (h : Γ ⊢[PRAAx] fixesColumns U N x V m d) :
    Γ ⊢[PRAAx] matEq (matMul (averageReader U N x S m d) V d m d) (identityMat d) d d :=
  mean_retract hn sv (fixedColumns_sum h)

theorem averageReader_right (h : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (e : Γ ⊢[PRAAx] orbitRepresentatives U N x V S m d) :
    Γ ⊢[PRAAx] matEq (matMul V (averageReader U N x S m d) m d m) (matAvg U N x m) m m :=
  mean_project N (orbitRepresentatives_project h e)

#print axioms averageReader_left
#print axioms averageReader_right

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
