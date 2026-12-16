import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScalarLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeAgreement

/-! # Programs for the complement lattice and its integral columns

The input supplies a constraint, a field element in the regular
representation, block dimensions, and ambient columns. Compute both
the lattice matrix and the coordinates used by the residue lists. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralSplitting (head coords nullity construct subst_head subst_coords subst_nullity)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K D E a u v h W p m b T X Y : PTm n}
open RationalIntegralAdjugate (weight subst_weight)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalPrimeValuation (nonzero)
open RationalBlockTriangular (zeroMat)
open RationalIntegralSplitting (integral_coordinates)
open RationalCosetCode (code subst_code congruent witness subst_witness)
open RationalCosetCode (Family subst_congruent)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

structure KernelFamily where
  fieldData : PTm 1
  unit : PTm 1
  constraint : PTm 1
  scalar : PTm 1
  rows : PTm 1
  cols : PTm 1
  degree : PTm 1
  ambient : PTm 2

namespace KernelFamily

variable {F : KernelFamily} {x y i N j Q : PTm n}

def family (F : KernelFamily) : Family where
  matrix := restrictScalar F.constraint F.scalar F.rows F.cols F.degree
  width := nullity F.constraint (F.rows*F.degree) (F.cols*F.degree)
  points := readColumn (inst1 F.constraint (var 1)) F.ambient
    (inst1 F.rows (var 1)*inst1 F.degree (var 1)) (inst1 F.cols (var 1)*inst1 F.degree (var 1))

def atInput (F : KernelFamily) (x P W u v h : PTm n) :=
  inst1 F.constraint x ≐ P ⋏ inst1 F.scalar x ≐ W ⋏ inst1 F.rows x ≐ u ⋏
    inst1 F.cols x ≐ v ⋏ inst1 F.degree x ≐ h

ipra_subst atInput [subst_inst1]

theorem matrix_at (hx : Γ ⊢[PRAAx] F.atInput x P W u v h) :
    Γ ⊢[PRAAx] inst1 F.family.matrix x ≐ restrictScalar P W u v h := by
  unfold atInput at hx
  ipra_rcases hx as ⟨a,b,c,d,e⟩
  ipra_congr (restrictScalar (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [a,b,c,d,e] using [family,inst1,subst_restrictScalar]

theorem width_at (hx : Γ ⊢[PRAAx] F.atInput x P W u v h) :
    Γ ⊢[PRAAx] inst1 F.family.width x ≐ nullity P (u*h) (v*h) := by
  unfold atInput at hx
  ipra_rcases hx as ⟨a,_,c,d,e⟩
  ipra_congr (nullity (var 0) (var 1 * var 3) (var 2 * var 3) : PTm 4)
    with [a,c,d,e] using [family,inst1,subst_nullity]

theorem point_at (i : PTm n) (hx : Γ ⊢[PRAAx] F.atInput x P W u v h) :
    Γ ⊢[PRAAx] inst2 F.family.points i x ≐ readColumn P (inst2 F.ambient i x) (u*h) (v*h) := by
  unfold atInput at hx
  ipra_rcases hx as ⟨a,_,c,d,e⟩
  ipra_congr (readColumn (var 0) (var 1) (var 2 * var 4) (var 3 * var 4) : PTm 5)
    with [a,.eqRefl (inst2 F.ambient i x),c,d,e] using [family,inst2,subst_inst1,subst_readColumn]

theorem aligned (hx : Γ ⊢[PRAAx] F.atInput x P W u v h)
    (hy : Γ ⊢[PRAAx] F.atInput y P W u v h) :
    Γ ⊢[PRAAx] F.family.aligned x y :=
  .andI ((matrix_at hx).eqTrans (matrix_at hy).eqSymm)
    ((width_at hx).eqTrans (width_at hy).eqSymm)

#print axioms aligned
#print axioms point_at

end KernelFamily
end LeanProofs.IPRA.Analysis.RationalBlockRank
