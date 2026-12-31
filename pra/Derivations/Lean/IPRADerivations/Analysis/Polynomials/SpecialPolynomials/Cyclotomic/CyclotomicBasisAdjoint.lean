import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticBasisMatrix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticInverseBlocks
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjointColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisTarget

/-! # Identifying the inverse point with the cyclotomic adjoint

Use only the original coefficient reader. Its adjoint computes the blocks
of the inverse matrix with precisely the same clearing factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicPowerColumn (baseTransport)
open CyclotomicPowerMatrix (pairedConjugation)
open RationalDoubleCoset (point subst_point traceBasis isometricPoint isometric_at)
open RationalKrylovMatrix (krylov)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalQuadratic (actionTile action_grid_congr pointBasisInput basisScale subst_basisScale
  changedMatrix subst_changedMatrix outerChange companion changed_inverse changed_matrix_blk)
open RationalStarAlgebraTraceForm (basisTraceGram inRegAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F order size : PTm 2} {w : PTm 1}
  {E a C Q P T X D U t x p i j : PTm n}

def inverseMatrix (F : PTm 2) (J U m D t p : PTm n) :=
  let N := U*(two*m)
  changedMatrix J (basisScale F J U m D t) (ratInv (point F p D N t) N) U m

ipra_subst inverseMatrix [subst_changedMatrix,subst_basisScale,subst_ratInv,subst_point]

theorem basis_adjoint (V : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (b : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (reg : Γ ⊢[PRAAx] inRegAlg E a (two*phi P) (matKron T (identityMat two) (phi P) (phi P) two two))
    (q : Γ ⊢[PRAAx] inRegAlg E a (two*phi P) (blockMetric (companion Q) (phi P) two))
    (tr : Γ ⊢[PRAAx] baseTransport P T X)
    (star : let m := phi P; let J := krylov T X m
            Γ ⊢[PRAAx] matEq (outerChange (ratInv J m) C J m) (pairedConjugation P) (m*two) (m*two))
    (f : Γ ⊢[PRAAx] isometricPoint F E a (basisTraceGram E C (two*phi P)) U (two*phi P) D t)
    (sel : Γ ⊢[PRAAx] inst1 w x ≐ pointBasisInput (krylov T X (phi P)) U (phi P) D t)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let m := phi P
    let Y := inverseMatrix F (krylov T X m) U m D t p
    Γ ⊢[PRAAx] actionTile (target (adjoint (pointReader F w) order size)) (-ZT.ofNat Q) (ZT.ofNat one)
      Y m (pairT p (frameArgs P U V x)) i j := by
  let m := phi P
  let J := krylov T X m
  let c := basisScale F J U m D t
  have iso := isometric_at hp b.andE₂.andE₁.andE₁ f
  have inv := changed_inverse c b reg q tr.andE₁ tr.andE₂ star iso hi hj
  have col := point_reader_column F p (phi_positive hP) sel hj hi
  have grid := adjoint_tile_grid (pointReader F w) V p i hP ho hu hj inv.andE₁ inv.andE₂.andE₁
    inv.andE₂.andE₂ col
  exact action_grid_congr grid (matEq_symm (changed_matrix_blk J c _ m hi hj))

#print axioms subst_inverseMatrix
#print axioms basis_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicFrame
