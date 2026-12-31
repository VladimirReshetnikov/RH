import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticPointColumns
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseTrace
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetGrid

/-! # Reading the cyclotomic action of a finite-support point

Use the same program for all primes and all pairs of block indices.
The input selects the point and the ascending change of coordinates.
All computations here are exact over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (tile fromColumns)
open CyclotomicPowerColumn (baseTransport)
open RationalDoubleCoset (isometricPoint)
open RationalIntegralBlocks (subst_integerRect)
open RationalKrylovMatrix (krylov)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalQuadratic (actionGrid pointBasisInput basisColumns basisBlock basis_block basis_columns_at
  basis_column_integer companion)
open RationalStarAlgebraTraceForm (colOfMat isCommRatAlg inRegAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {w : PTm 1}
  {E a H Q P T X D U t x p i j : PTm n}

def pointReader (F : PTm 2) (w : PTm 1) := fromColumns (basisColumns F w)

theorem point_reader_column {J m : PTm n} (F : PTm 2) (p : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (sel : Γ ⊢[PRAAx] inst1 w x ≐ pointBasisInput J U m D t)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (colOfMat (basisBlock F J U m D t p i j) zero (m*two))
      ((pointReader F w).rowVector m (pairT p x) (i*U+j)) (m*two) one := by
  have int := basis_column_integer F p hm sel hi hj
  ipra_rw [mul_comm m two] at int using [subst_integerRect]
  have read := QBody.from_columns_at (basisColumns F w) m (pairT p x) (i*U+j) int
  ipra_rw [mul_comm two m] at read using [subst_matEq]
  exact matEq_trans (matEq_of_eq (basis_columns_at F p i sel hj).eqSymm) (matEq_symm read)

theorem basis_target (V : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a (two*phi P))
    (reg : Γ ⊢[PRAAx] inRegAlg E a (two*phi P) (matKron T (identityMat two) (phi P) (phi P) two two))
    (q : Γ ⊢[PRAAx] inRegAlg E a (two*phi P) (blockMetric (companion Q) (phi P) two))
    (tr : Γ ⊢[PRAAx] baseTransport P T X)
    (f : Γ ⊢[PRAAx] isometricPoint F E a H U (two*phi P) D t)
    (sel : Γ ⊢[PRAAx] inst1 w x ≐ pointBasisInput (krylov T X (phi P)) U (phi P) D t)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let m := phi P
    let B := basisBlock F (krylov T X m) U m D t p i j
    Γ ⊢[PRAAx] actionGrid (tile (target (pointReader F w))) (-ZT.ofNat Q) (ZT.ofNat one)
      B (targetTileArgs P U V x p i j) m m := by
  have block := basis_block alg reg q tr.andE₁ tr.andE₂ f hp hi hj
  exact target_tile_grid _ U V x p i j hP block.andE₁ block.andE₂.andE₁
    (point_reader_column F p (AnalyticNumberTheory.Order.phi_positive hP) sel hi hj)

#print axioms point_reader_column
#print axioms basis_target

end LeanProofs.IPRA.Analysis.CyclotomicFrame
