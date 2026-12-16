import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLatticeForms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLatticeColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarTracePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitScalarBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLinearRegularBlock

/-! # Coordinates and trace coefficients for a scalar module -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open OrbitMap (restrictAction subst_restrictAction)
variable {U b p q J : PTm n}

open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalStarAlgebraTraceForm (isCommRatAlg isStarAlg basisTraceGram subst_basisTraceGram)
variable {a W : PTm n}

/-- Present a summand of a free module. The form has one coefficient vector per
block and the pairing has a single multiplier in the algebra. -/
structure Coordinates (n : ℕ) where
  rank : PTm n
  embedding : PTm n
  projection : PTm n
  coefficients : PTm n
  twist : PTm n

namespace Coordinates

def action (D : Coordinates n) (E b h : PTm n) :=
  restrictAction (evaluator E D.rank h) D.projection D.embedding (D.rank*h) b h

def form (D : Coordinates n) (E J b h : PTm n) :=
  let v := D.rank
  metricGram (pairedBlocks (basisTraceGram E J h) (linear E D.coefficients v v h) v h)
    D.embedding (v*h) b

open RationalStarAlgebraTraceForm (regRep inRegAlg_regRep)

def pairing (D : Coordinates n) (E J h : PTm n) :=
  matMul (basisTraceGram E J h) (regRep E h D.twist) h h h

variable {D : Coordinates n}

theorem balanced_form (alg : Γ ⊢[PRAAx] isStarAlg E a J h)
    (coord : Γ ⊢[PRAAx] regularRetract E a D.embedding D.projection D.rank b h)
    (eq : Γ ⊢[PRAAx] matEq A (D.form E J b h) b b) :
    Γ ⊢[PRAAx] balanced (D.action E b h) J A b h :=
  balanced_trace alg (scalar_of_regular alg.andE₁ coord)
    (linear_block _ _ _ alg.andE₁) eq

theorem regular_pairing (alg : Γ ⊢[PRAAx] isStarAlg E a J h)
    (eq : Γ ⊢[PRAAx] matEq L (D.pairing E J h) h h) :
    Γ ⊢[PRAAx] pairsRegular E J L h :=
  trace_pairing alg (inRegAlg_regRep _ _ _ _ alg.andE₁.andE₁) eq

#print axioms balanced_form
#print axioms regular_pairing

end Coordinates

end LeanProofs.IPRA.Analysis.RationalSplitColumn
