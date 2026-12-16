import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTarget
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReader
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastSummand

/-! # The frame equations from the graph of exchanged coordinates

Read the positive and constrained coordinates of an image frame.
The last rows of its product matrix carry the negative scale.
Applying the graph equation to the scaled columns gives the
factorization through this matrix and the final coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 980000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockTriangular (matAdd matNeg zeroMat)
open RationalBorderScale (border)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p h r d Y U K : PTm n}

def frame (z : Coordinates n) (Y p h r d : PTm n) :=
  matEq (matMul z.pos Y p d (r+h)) (zeroMat p (r+h)) p (r+h) ⋏
    matEq (matMul z.constraint Y r d (r+h)) (zeroMat r (r+h)) r (r+h) ⋏
    matEq (matMul z.negPart Y h d (r+h)) (subMat (identityMat (r+h)) r zero h (r+h)) h (r+h)

def products (x : Coordinates n) (Y N h r d : PTm n) :=
  let D := scaleMat (natCode N) (matMul x.negPart Y h d (r+h)) h (r+h)
  vcatMat (matMul x.constraint Y r d (r+h)) (matNeg D h (r+h)) r h (r+h)

def sourceColumns (x z : Coordinates n) (Y N p h r d : PTm n) :=
  matMul (x.exchangeWith z p h d) (scaleMat (natCode N) Y d (r+h)) (p+h) d (r+h)

def topFactor (K N p h r : PTm n) :=
  let Q := vcatMat (border N r) (zeroMat r r) r r r
  matAdd (zeroMat (p+h) r) (matMul K Q (p+h) (r+r) r) (p+h) r

theorem frame_columns (x z : Coordinates n) (N : PTm n)
    (image : Γ ⊢[PRAAx] z.frame Y p h r d)
    (graph : Γ ⊢[PRAAx] matEq (matMul U (x.exchangeWith z p h d) (p+h) (p+h) d)
      (matAdd (z.exchangeWith x p h d) (matMul K (x.system z r r d) (p+h) (r+r) d) (p+h) d)
      (p+h) d) :
    let b := p+h
    let q := r+h
    let S := x.sourceColumns z Y N p h r d
    let M := x.products Y N h r d
    let P := hcatMat (topFactor K N p h r) (matNeg (inclusion p h) b h) b r h
    Γ ⊢[PRAAx] matEq (matMul U S b b q) (matMul P M b q q) b q ⋏
      matEq (matMul (reader p h) S h b q)
        (scaleMat (natCode N) (subMat (identityMat q) r zero h q) h q) h q := by
  intro b q S M P
  have target := x.frame_target z N (matMul x.constraint Y r d q) image.andE₁
  have residual := x.frame_residual z N
    (matNeg (scaleMat (natCode N) (matMul x.negPart Y h d q) h q) h q) image.andE₂.andE₁
  exact .andI (graph_action_tail graph (matEq_refl S b q) target residual)
    (x.frame_reader z N p image.andE₂.andE₂)

#print axioms frame_columns

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
