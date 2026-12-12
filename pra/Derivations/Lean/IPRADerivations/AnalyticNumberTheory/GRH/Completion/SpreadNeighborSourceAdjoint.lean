import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPartMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceScale

/-! The forward map supplies all dual lifts for the coordinate
reader S G. Here S is the ordinary source trace form. If
X* T X = D S and X G = 1 then X* T = D S G. This reduces the
trace test on every row of S G to the fixed agreement of T with
the local basis, without inverting that basis. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceAdjoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same subst_same chain flip assoc post read)
open SpreadInducedAction (right_product)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborIntegral (integral subst_integral column subst_column)
open SpreadNeighborIntegralBasis (Basis shape subst_shape data subst_data traceRow)
open SpreadNeighborTraceProducts (agrees subst_agrees column_trace)
open SpreadNeighborPartMatrix (tests)
open SpreadNeighborClearing (clear subst_check)
open SpreadNeighborIntegralResidue (subst_holds)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B : Basis} {N S T U D X G i f y t j : PTm n}

theorem adjoint_product (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N) :
    Γ ⊢[PRAAx] same (rightMap (adjoint X N N) T N N N) (rightMap U G N N N) N N := by
  let Z := adjoint X N N
  let Y := rightMap Z T N N N
  exact chain (flip (right_product _ Z T N N N a))
    (chain (flip (assoc Y X G N N N N)) (post G N (chain (assoc Z T X N N N N) h)))

theorem at_entry (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed D zero) N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (adjoint X N N) T N N N) t j ≐
      clear (cell (rightMap S G N N N) t j) D :=
  (read (adjoint_product a h) ht hj).eqTrans
    ((SpreadNeighborTraceScale.entry (SpreadNeighborTraceScale.times G g) ht hj).eqTrans
      (qmul_commutative _ _))

theorem lifted (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] shape B N D y)
    (v : Γ ⊢[PRAAx] agrees B T N D i f y) (u : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed D zero) N) :
    Γ ⊢[PRAAx] tests B D i f N y (rightMap S G N N N) X := by
  ipra_enter [ht,hj] with [hd,hb,v,u,a,h,g] using [subst_shape,subst_agrees,subst_integral,
    subst_identityCells,subst_rightMap,subst_same,subst_pull,subst_scaled,subst_signed,
    subst_check,subst_cell,subst_data,subst_column]
  unfold SpreadNeighborClearing.check
  ipra_rw [(at_entry a h g ht hj).eqSymm] using [SpreadNeighborIntegral.subst_integer,
    SpreadNeighborScalar.subst_residue]
  exact column_trace hd hb v u ht hj

#print axioms lifted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceAdjoint
