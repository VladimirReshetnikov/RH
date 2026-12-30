import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBasisProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleRate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftLengths
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssemblyRate

/-! # The real estimate in the ordinary comparison

Check the two column bounds in the ambient metric of the lift.
The logarithmic price for its compressed multiplier comes from
the list length, one bound on the maps in the list and two scalars.
The resulting bound uses the same assembly as the prime tests. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open OrdinaryInvolutionQueryRule (Request)
open RationalDivision (positive)
open RationalFullRankSolver (fullColumns)
open RationalGramBound (ratio)
open RationalIndependentColumns (columnCap)
open RationalLiftCompression (pairing multiplier completion_of_pairing)
open RationalLogarithmRate (under)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalRowProducts (assembly pieceBounds multiplier_of_pieces)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e : PTm 1)

theorem short_basis_of_assembly
    {G H V m s X R c N t x D : PTm 1} {h w E : PTm 2} {a b f g : ZT 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hc : Γ ⊢[PRAAx] positive c) (ht : Γ ⊢[PRAAx] positive t)
    (parts : Γ ⊢[PRAAx] pieceBounds h w E s m x N G H t)
    (nz : Γ ⊢[PRAAx] nonzero (determinant
      (pairing G V (assembly c G H h w E s m x) m (e*v)) (e*v)))
    (hx : Γ ⊢[PRAAx] fullColumns X (e*v) (e*r))
    (short : Γ ⊢[PRAAx] columnCap G (matMul V X m (e*v) (e*r)) m (e*r)
      (ratio (shortCapNum q) (shortCapDen q)))
    (aux : Γ ⊢[PRAAx] columnCap G V m (e*v) (ratio (auxiliaryNum q) (auxiliaryDen q)))
    (hd : Γ ⊢[PRAAx] le one D)
    (scalar : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) D a)
    (count : Γ ⊢[PRAAx] under N one D b)
    (piece : Γ ⊢[PRAAx] under (zabs (numeratorOf t)) (denominatorOf t) D f)
    (correction : Γ ⊢[PRAAx] under (zabs (numeratorOf R)) (denominatorOf R) D g)
    (fit : Γ ⊢[PRAAx] zle
      (ZT.ofNat (liftScale q)*(ZT.ofNat (e*v)*(a + (b+b+f) + g)) +
        ZT.ofNat D*(liftOrder q v e+ZT.ofNat one)) (ZT.ofNat zero)) :
    let k := e*v
    let U := assembly c G H h w E s m x
    Γ ⊢[PRAAx] shortBasisBounds q r v e (metricGram G V m k) X (multiplier G V U m k R) :=
  .andI (completion_of_pairing gs gp nz hx short aux)
    (multiplier_of_pieces gs gp hs hp hc ht parts nz hd (lift_scale_positive q guard)
      scalar count piece correction fit)

#print axioms short_basis_of_assembly

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
