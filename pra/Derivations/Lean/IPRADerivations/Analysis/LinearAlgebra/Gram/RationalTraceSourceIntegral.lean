import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages

/-! # Integral frame products at a reindexed width

Only the scaled negative rows of the original chart are known
to be integral. Evaluate them on the pulled inclusions before
taking any minor. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalBlockMatrices (subst_vcatMat subst_hcatMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (subst_zeroMat subst_matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_neg integer_vcat integer_mul)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r s h g u N X Y : PTm n}

def planeMatrix (A Y N p h r d : PTm n) :=
  (rows A p h r).products Y N h r d

ipra_subst planeMatrix [RationalMetricGraph.Coordinates.products,rows,extend,subst_matMul,
  subst_hcatMat,subst_zeroMat,subst_lower,subst_upper,subst_vcatMat,subst_matNeg,
  subst_scaleMat,subst_natCode]

theorem plane_matrix_integral (P : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (hn : Γ ⊢[PRAAx] le one N) (width : Γ ⊢[PRAAx] r ≐ s*h)
    (cols : Γ ⊢[PRAAx] integerRect Y (u*h) (r+h)) :
    let A := middleChange P N (monus g one*h) h
    Γ ⊢[PRAAx] integerMatrix (planeMatrix A Y N (g*h) h r (u*h)) (r+h) := by
  intro A
  ipra_rw [width] at cols using [subst_integerRect]
  ipra_rw [width] using [subst_integerMatrix,subst_planeMatrix]
  ipra_rcases integral_products P pos dim hn cols as ⟨top,bot⟩
  exact integer_vcat top (integer_neg bot)

theorem source_product_integral (P : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (hn : Γ ⊢[PRAAx] le one N) (width : Γ ⊢[PRAAx] r ≐ s*h)
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*h)) (u*h)) :
    let p := g*h
    let x := rows (middleChange P N (monus g one*h) h) p h r
    let B := sourceColumns X p h r (u*h)
    Γ ⊢[PRAAx] integerMatrix (x.products B N h r (u*h)) (r+h) := by
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(r+r) := by ipra_rw [dim,width]; ipra_ring
  have cols : Γ ⊢[PRAAx] integerRect (inclusions (g*h) h r) (u*h) (r+h) := by
    ipra_rw [total] using [subst_integerRect]
    exact inclusions_integral _ _ _
  exact plane_matrix_integral P pos dim hn width (integer_mul inv cols)

#print axioms plane_matrix_integral
#print axioms source_product_integral

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
