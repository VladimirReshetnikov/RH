import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRefinementAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageTraceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Coarse traces as finite averages on the refined space

The lifted action X must intertwine the inclusion V. For the other
operator O only its compression is used. Cyclicity then moves the
average inside the trace, giving one summand per refinement label. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra


open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra
open RationalMatrixAverages (test test_avg_eq testBody testData)
open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q : PTm 2} {N m d x y E V S L X Y O B : PTm n}

theorem compressed_action_trace
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) E m m)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V m m d) (matMul V Y m d d) m d)
    (lo : Γ ⊢[PRAAx] matEq (matMul L (matMul O V m m d) d m d) B d d) :
    Γ ⊢[PRAAx] test (matMul O X m m m) E m ≐ test Y B d := by
  have a : Γ ⊢[PRAAx] matEq (matMul (matMul O X m m m) E m m m)
      (matMul (matMul O V m m d) (matMul Y L d d m) m d m) m m := by
    ipra_mat_mul [matEq_symm vl,xv]
  exact ipra_chain [matTrace_congr_matEq a,matTrace_mul_cyclic _ _ _ _,
    matTrace_congr_matEq (matMul_replace_right Y d lo)]

theorem refinement_trace (h : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (e : Γ ⊢[PRAAx] orbitRepresentatives U N x V S m d)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V m m d) (matMul V Y m d d) m d)
    (lo : Γ ⊢[PRAAx] matEq (matMul (averageReader U N x S m d) (matMul O V m m d) d m d) B d d) :
    Γ ⊢[PRAAx] test Y B d ≐ multiply (reciprocal (natCode N))
      (sum (testBody U) N (testData (matMul O X m m m) m x)) :=
  (compressed_action_trace (averageReader_right h e) xv lo).eqSymm.eqTrans
    (test_avg_eq U _ m x N)

theorem refinement_trace_of_lifts (hn : Γ ⊢[PRAAx] le one N)
    (sv : Γ ⊢[PRAAx] matEq (matMul S V d m d) (identityMat d) d d)
    (fix : Γ ⊢[PRAAx] fixesColumns U N x V m d)
    (h : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (e : Γ ⊢[PRAAx] orbitRepresentatives U N x V S m d)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V m m d) (matMul V Y m d d) m d)
    (ov : Γ ⊢[PRAAx] matEq (matMul O V m m d) (matMul V B m d d) m d) :
    Γ ⊢[PRAAx] test Y B d ≐ multiply (reciprocal (natCode N))
      (sum (testBody U) N (testData (matMul O X m m m) m x)) := by
  refine refinement_trace h e xv ?_
  exact ipra_chain matEq_trans [matMul_congr_right _ d m d ov,
    matMul_inverse_pair_left B d (averageReader_left hn sv fix)]

#print axioms compressed_action_trace
#print axioms refinement_trace
#print axioms refinement_trace_of_lifts

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
