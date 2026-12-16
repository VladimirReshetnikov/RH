import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLastCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowMinor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLastImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # An integral square minor on the exceptional columns

Start with integral values of the forms on the original lattice.
The two splittings produce integral coordinates for the exceptional
columns, and the section on the second image gives a left inverse.
Select independent rows of the actual pairing matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalExceptionalImage

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDualRetraction (integer_transpose)
open RationalIndependentColumns (columnSelector subst_columnSelector)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank row_minor)
open RationalIntegralSplitting.Adapted (choose extraCoords extra_contains last_image)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A L W G B T Y R e a m q : PTm n}

def selector (A e q : PTm n) :=
  columnSelector (identityMat q) (transpose A e q) q e q

ipra_subst selector [subst_columnSelector,subst_identityMat,subst_transpose]

def minor (A R e q : PTm n) := matMul (transpose (selector A e q) e q) R q e q

def certificate (A R e q : PTm n) :=
  let J := selector A e q
  rank (transpose A e q) q e ≐ q ⋏ integerMatrix (minor A R e q) q ⋏
  nonzero (determinant (minor A R e q) q) ⋏
  matEq (matMul (transpose J e q) A q e q) (minor A R e q) q q

theorem certify (left : Γ ⊢[PRAAx] matEq (matMul L A q e q) (identityMat q) q q)
    (ir : Γ ⊢[PRAAx] integerRect R e q) (eq : Γ ⊢[PRAAx] matEq A R e q) :
    Γ ⊢[PRAAx] certificate A R e q := by
  have sel := row_minor left
  have int := integer_mul (integer_transpose sel.andE₂.andE₁) ir
  have rows := matMul_congr_right (transpose (selector A e q) e q) q e q eq
  exact .andI sel.andE₁ (.andI int (.andI
    (nonzero_of_rationalEq sel.andE₂.andE₂ (determinant_congr_matEq _ _ _ (matEq_symm rows))) rows))

theorem from_coordinates
    (left : Γ ⊢[PRAAx] matEq (matMul L (matMul G Y e a q) q e q) (identityMat q) q q)
    (ib : Γ ⊢[PRAAx] integerRect B e m)
    (values : Γ ⊢[PRAAx] matEq (matMul G W e a m) B e m)
    (it : Γ ⊢[PRAAx] integerRect T m q)
    (columns : Γ ⊢[PRAAx] matEq (matMul W T a m q) Y a q) :
    Γ ⊢[PRAAx] certificate (matMul G Y e a q) (matMul B T e m q) e q := by
  refine certify left (integer_mul ib it) ?_
  exact matEq_trans (matMul_congr_right _ e a q (matEq_symm columns))
    (matEq_trans (matEq_symm (matMul_assoc G W T e a m q)) (matMul_congr_left T e m q values))

theorem exceptional (F b : PTm n) (ib : Γ ⊢[PRAAx] integerRect B e m)
    (values : Γ ⊢[PRAAx] matEq (matMul G W e a m) B e m) :
    let c := choose F W b a m
    let d := choose G c.first e a c.p
    Γ ⊢[PRAAx] certificate (matMul G d.last e a d.q)
      (matMul B (extraCoords F G b e W a m) e m d.q) e d.q := by
  intro c d
  have h := extra_contains (Γ := Γ) F G b e W a m
  exact from_coordinates (last_image G c.first e a c.p) ib values h.andE₁ h.andE₂

#print axioms exceptional

end LeanProofs.IPRA.Analysis.RationalExceptionalImage
