import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkCharges

/-! # Three scalar tests on a family of link matrices

The diagonal and mixed contributions are evaluated on the same
selected portion. The cutoff error uses the difference between
the compressed orbit and the sum of all pieces. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixFamilies
open RationalClearedSums (weights params)
open RationalFiniteSum (denominator denominator_positive)
open RationalMatrixAverages (defectBody)
open RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Combinatorics.WeightedTests (portion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonal (X f h : PTm 2) (H N s K x z u : PTm n) :=
  portion (weights (diagonalBody X)) f h N (params (diagonalBody X) N (pieceData H s K x)) z u

def residualTests (U X f h : PTm 2) (G H A N m s K y x z u b I t : PTm n) :=
  let B := pieceSum X
  let r := sumData s K x
  let Z := errorBody (crossError B X)
  let e := pairT K (errorData H H s r x)
  let V := defectBody U B
  let w := gapData G H A m s y r
  le (pw b t*portion (weights Z) f h N (params Z N e) z u) (denominator Z N e*I) ⋏
    le (pw b (num 40)*portion squares f h N (squareData V H s N w) z u) (scaleOf V H s N w*I)

def pieceTests (U X f h : PTm 2) (G H A N m s K y x z u P b a c I t : PTm n) :=
  let Q := denominator (diagonalBody X) N (pieceData H s K x)
  le (a*(P*diagonal X f h H N s K x z u)) (c*(Q*(N*(s*s)))) ⋏
    residualTests U X f h G H A N m s K y x z u b I t

theorem moments_of_sums {U X f h : PTm 2} {G H A N m s K y x z u P b a c I t : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (tests : Γ ⊢[PRAAx] pieceTests U X f h G H A N m s K y x z u P b a c I t) :
    Γ ⊢[PRAAx] linkMoments U (pieceSum X) f h G H A N m s y (sumData s K x) z u P b a c
      (diagonal X f h H N s K x z u) (denominator (diagonalBody X) N (pieceData H s K x)) I t :=
  moments_of_pieces hs hp (denominator_positive _ _ _) (denominator_positive _ _ _)
    (computed_pieces X N K x hs hp) tests.andE₁ tests.andE₂.andE₁ tests.andE₂.andE₂

#print axioms moments_of_sums

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
