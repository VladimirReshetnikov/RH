import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKrylovIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKrylovTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiTransportInverse

/-! # A field test from the final power relation and split rows

For an integral generator, transport of the normalized split rows
proves nonsingularity of the very Krylov matrix that intertwines
the two actions. Only the last column needs comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalIntegralBlocks (integerRect integer_identity integral_of_integer)
open RationalKrylovMatrix (krylov krylov_integral krylov_zero)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (integralRect matEq matMul)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMetricGraph (powerBasis)
open RationalRegularTransport (lastColumn krylov_intertwine field_of_generator)
open RationalStarAlgebraTraceForm (stdCol isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T E F a X m H : PTm n}

theorem krylov_of_split_rows (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (hd : Γ ⊢[PRAAx] lt one m)
    (basis : Γ ⊢[PRAAx] powerBasis E m)
    (ic : Γ ⊢[PRAAx] integerRect (entry E one) m m)
    (it : Γ ⊢[PRAAx] integralRect q T m m) (ix : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (last : Γ ⊢[PRAAx] lastColumn E T X m) :
    let J := krylov T X m
    Γ ⊢[PRAAx] nonzero (determinant J m) ⋏ matEq (matMul T J m m m)
      (matMul J (entry E one) m m m) m m := by
  have pos := le_trans (Common.one_le_succ one) hd
  have unit := integer_column (j := zero) (integer_identity m) pos
  have law := krylov_intertwine basis last
  have pj := transport_nonzero hq hh level size ic (integral_of_integer hq unit)
    (krylov_integral hq it ix) law (krylov_zero T X pos) rows norm
  exact .andI pj law

theorem field_of_split_rows (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (hd : Γ ⊢[PRAAx] lt one m)
    (src : Γ ⊢[PRAAx] isCommRatAlg E (stdCol m zero) m) (basis : Γ ⊢[PRAAx] powerBasis E m)
    (ic : Γ ⊢[PRAAx] integerRect (entry E one) m m)
    (fld : Γ ⊢[PRAAx] isRatField F a m) (reg : Γ ⊢[PRAAx] inRegAlg F a m T)
    (it : Γ ⊢[PRAAx] integralRect q T m m) (ix : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (last : Γ ⊢[PRAAx] lastColumn E T X m) :
    Γ ⊢[PRAAx] isRatField E (stdCol m zero) m := by
  have tr := krylov_of_split_rows hq hh level size hd basis ic it ix rows norm last
  exact field_of_generator src basis hd fld reg tr.andE₁ tr.andE₂

#print axioms krylov_of_split_rows
#print axioms field_of_split_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
