import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexReciprocal

/-! Dividing an integral matrix by a common scalar leaves exactly
that scalar as a local weight. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalGaussianEmbedding (scalarOne)
open TerminalWeightedScalar (matrix row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalMatrixScaling (dilateBody dilate subst_dilate dilate_entry)
export LeanProofs.IPRA.Analysis.RationalMatrixDilation
  (scaleMatrix subst_scaleMatrix dilate_lift commute_scale scaled_coordinates)

theorem dilate_weight (p c d U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne)
    (h : Γ ⊢[PRAAx] integralMatrix p U m) :
    Γ ⊢[PRAAx] matrix p c (dilate d U m) m := by
  unfold matrix row
  ipra_enter [hi,hj] with [hp,inv,h] using [Fermat.subst_prime,subst_multiply,
    subst_integralMatrix,subst_dilate,RationalGaussianEmbedding.subst_scalarOne]
  ipra_scope [i,j] sh Δ shifting [c,d,U,m]
  have e := (multiply_congr (.eqRefl c') (dilate_entry d' U' m' i j hi hj)).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr inv (.eqRefl _)))
  exact TerminalLocalCoefficient.transfer _ e
    (TerminalWeightedLocal.ordinary _ _ hp (TerminalIndexedLattice.at_cell _ _ _ _ _ h hi hj))

#print axioms dilate_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
