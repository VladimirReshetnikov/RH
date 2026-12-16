import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSection

/-! # A square isometry from a constrained lift

Choose a section of the source on the kernel of the constraints.
The metric identity produces both an isometry and its equation
modulo those constraints. The latter ensures independence of the
choice of section. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H G A B R L b d r X F V Y : PTm n}

def induced (B X V b d : PTm n) := matMul B (matMul X V d b b) b d b

def errorMap (G B L X V b d r : PTm n) :=
  let U := induced B X V b d
  let K := transpose (matMul L (matMul X V d b b) r d b) r b
  matMul (ratInv (forms G U b b) b) K b b r

def represents (G H U K A B R b d r : PTm n) :=
  matEq (metricGram G U b b) H b b ⋏
    matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d

theorem of_lift
    (bal : Γ ⊢[PRAAx] balance H G A B R L b d r)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H b))
    (ax : Γ ⊢[PRAAx] matEq (matMul A X b d b) F b b)
    (rx : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b)
    (inv : Γ ⊢[PRAAx] matEq (matMul V F b b b) (identityMat b) b b) :
    Γ ⊢[PRAAx] represents G H (induced B X V b d) (errorMap G B L X V b d r) A B R b d r := by
  have section' := graph_section ax rx inv
  have sec := section'.andE₁
  have ker := section'.andE₂
  have row := graph_rows bal sec ker
  exact .andI (isometry row sec ker) (correction row sec ker nz)

theorem independent {U K : PTm n}
    (map : Γ ⊢[PRAAx] represents G H U K A B R b d r)
    (ax : Γ ⊢[PRAAx] matEq (matMul A X b d b) F b b)
    (rx : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b)
    (inv : Γ ⊢[PRAAx] matEq (matMul V F b b b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq U (induced B X V b d) b b := by
  have sec := graph_section ax rx inv
  exact read_graph map.andE₂ sec.andE₁ sec.andE₂

#print axioms of_lift
#print axioms independent

end LeanProofs.IPRA.Analysis.RationalMetricGraph
