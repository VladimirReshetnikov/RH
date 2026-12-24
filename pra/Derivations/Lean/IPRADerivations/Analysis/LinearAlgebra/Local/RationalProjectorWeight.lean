import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorResidue
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePartProduct

/-! # Prime parts of the shifted determinants

In the pair and triple identities, a single q times an invertible
matrix modulo q has determinant with q-part exactly q^m. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part factors_of_split parts_of_pair parts_of_triple)
open RationalCosetCode (weight_mul)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A D V m : PTm n}

theorem pair_weight (hq : Γ ⊢[PRAAx] prime q)
    (iv : Γ ⊢[PRAAx] integerRect V m m) (proj : Γ ⊢[PRAAx] projects q V m) :
    let a := weight (shiftedSquare q V m) m
    let b := weight (shiftedSquare q (complement V m) m) m
    Γ ⊢[PRAAx] le one a ⋏ le one b ⋏ part q a * part q b ≐ pw q m := by
  have eq := weight_product (shiftedSquare_integer q iv)
    (factor_integer hq iv (integer_identity m) proj) (shiftedSquare_integer q (complement_integer iv))
    (shift_product V (identityMat m) m hq)
  have unit := pair_unit hq iv proj
  have pos := factors_of_split hq.andE₁ eq unit
  exact .andI pos.andE₁ (.andI pos.andE₂ (parts_of_pair hq eq unit))

theorem triple_product (hq : Γ ⊢[PRAAx] prime q)
    (comm : Γ ⊢[PRAAx] matEq (matMul D A m m m) (matMul A D m m m) m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A D m m m) V m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (shiftedSquare q A m) (shiftedSquare q D m) m m m)
      (shiftedSquare q (complement V m) m) m m m)
      (scaleMat (natCode q) (factor q V (combined q A D m) m) m m) m m :=
  matEq_trans (matMul_congr_left _ _ _ _ (combined_product q comm eq))
    (shift_product V (combined q A D m) m hq)

theorem triple_weight (hq : Γ ⊢[PRAAx] prime q)
    (ia : Γ ⊢[PRAAx] integerRect A m m) (id : Γ ⊢[PRAAx] integerRect D m m)
    (iv : Γ ⊢[PRAAx] integerRect V m m)
    (pa : Γ ⊢[PRAAx] projects q A m) (pd : Γ ⊢[PRAAx] projects q D m)
    (pv : Γ ⊢[PRAAx] projects q V m)
    (sep : Γ ⊢[PRAAx] orthogonal q (complement A m) (complement D m) m)
    (comm : Γ ⊢[PRAAx] matEq (matMul D A m m m) (matMul A D m m m) m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A D m m m) V m m) :
    Γ ⊢[PRAAx] part q (weight (shiftedSquare q A m) m) * part q (weight (shiftedSquare q D m) m) *
      part q (weight (shiftedSquare q (complement V m) m) m) ≐ pw q m := by
  have u := factor_unit hq iv (combined_integer q ia id) pv (combined_divisible hq iv pa pd pv sep eq)
  have ix := shiftedSquare_integer q ia
  have iy := shiftedSquare_integer q id
  have fac := weight_product (integer_mul ix iy) (factor_integer hq iv (combined_integer q ia id) pv)
    (shiftedSquare_integer q (complement_integer iv)) (triple_product hq comm eq)
  exact parts_of_triple hq ((congrMul (weight_mul ix iy) (.eqRefl _)).eqTrans fac) u

#print axioms pair_weight
#print axioms triple_product
#print axioms triple_weight

end LeanProofs.IPRA.Analysis.RationalResidueProjector
