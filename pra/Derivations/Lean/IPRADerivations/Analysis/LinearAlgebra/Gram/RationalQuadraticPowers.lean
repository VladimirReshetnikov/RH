import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOuterTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Coefficients of a local isometry in a cyclic basis

Each block of the isometry commutes with both generators. In the
ascending basis the two commutations survive clearing denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat_at)
open RationalBlockRank (regular_comm)
open RationalBlockSchur (blk subst_blk)
open RationalCyclicAction (commutes subst_commutes commute_scale flip)
open RationalDoubleCoset (point subst_point isometricPoint isometric_at)
open RationalIntegralBlocks (integerRect)
open RationalKroneckerProduct (matKron commute_outer_generator)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {A h m i j p U D t H E a Q J T S k : PTm n} {F : PTm 2}

def basisScale (F : PTm 2) (J U m D t : PTm n) :=
  outerScale F (ratInv J m) J U m D t

ipra_subst basisScale [subst_outerScale,subst_ratInv]

def changedBlock (J c A m : PTm n) :=
  scaleMat (natCode c) (outerChange (ratInv J m) A J m) (m*two) (m*two)

ipra_subst changedBlock [subst_outerChange,subst_scaleMat,subst_natCode,subst_ratInv]

def basisBlock (F : PTm 2) (J U m D t p i j : PTm n) :=
  let A := blk (point F p D (U*(two*m)) t) i j (two*m)
  changedBlock J (basisScale F J U m D t) A m

ipra_subst basisBlock [subst_basisScale,subst_changedBlock,subst_blk,subst_point]

theorem basis_scale_positive (F : PTm 2) (J U m D t : PTm n) :
    Γ ⊢[PRAAx] le one (basisScale F J U m D t) :=
  outer_scale_positive _ _ _ _ _ _ _

private theorem commute_regular {B : PTm n} (sz : Γ ⊢[PRAAx] h ≐ k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] inRegAlg E a h A) (reg : Γ ⊢[PRAAx] inRegAlg E a h B) :
    Γ ⊢[PRAAx] commutes A B k := by
  ipra_rw [sz.eqSymm] using [subst_commutes]
  exact regular_comm alg f reg

theorem changed_regular (c : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a (two*m))
    (reg : Γ ⊢[PRAAx] inRegAlg E a (two*m) (matKron T (identityMat two) m m two two))
    (q : Γ ⊢[PRAAx] inRegAlg E a (two*m) (blockMetric (companion Q) m two))
    (nz : Γ ⊢[PRAAx] nonzero (determinant J m))
    (tr : Γ ⊢[PRAAx] matEq (matMul T J m m m) (matMul J S m m m) m m)
    (f : Γ ⊢[PRAAx] inRegAlg E a (two*m) A) :
    let B := changedBlock J c A m
    Γ ⊢[PRAAx] commutes B (matKron S (identityMat two) m m two two) (m*two) ⋏
      respectsCompanion B Q m m := by
  have s := commute_regular (mul_comm two m) alg f reg
  have w := commute_regular (mul_comm two m) alg f q
  refine .andI (flip (commute_scale _ (flip (commute_outer_generator two
    (ratInv_mul_left _ _ nz) (ratInv_mul_right _ _ nz) tr s)))) ?_
  exact companion_scale _ (companion_mul (RationalKroneckerProduct.outer_inner _ _ _ _ _)
    (companion_mul (flip w) (RationalKroneckerProduct.outer_inner _ _ _ _ _)))

theorem basis_block (alg : Γ ⊢[PRAAx] isCommRatAlg E a (two*m))
    (reg : Γ ⊢[PRAAx] inRegAlg E a (two*m) (matKron T (identityMat two) m m two two))
    (q : Γ ⊢[PRAAx] inRegAlg E a (two*m) (blockMetric (companion Q) m two))
    (nz : Γ ⊢[PRAAx] nonzero (determinant J m))
    (tr : Γ ⊢[PRAAx] matEq (matMul T J m m m) (matMul J S m m m) m m)
    (f : Γ ⊢[PRAAx] isometricPoint F E a H U (two*m) D t)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let B := basisBlock F J U m D t p i j
    Γ ⊢[PRAAx] commutes B (matKron S (identityMat two) m m two two) (m*two) ⋏
      respectsCompanion B Q m m ⋏ integerRect B (m*two) (m*two) := by
  have iso := isometric_at hp alg f
  have g := changed_regular (basisScale F J U m D t) alg reg q nz tr (isBlockAlgMat_at iso.andE₁.andE₁ hi hj)
  exact .andI g.andE₁ (.andI g.andE₂ (outer_cleared _ _ _ _ _ _ _ hi hj))

#print axioms subst_changedBlock
#print axioms changed_regular
#print axioms subst_basisScale
#print axioms subst_basisBlock
#print axioms basis_scale_positive
#print axioms basis_block

end LeanProofs.IPRA.Analysis.RationalQuadratic
