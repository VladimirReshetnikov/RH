import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiFinalRelation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiKrylovField

/-! # Testing the cyclotomic field law on split rows

The integral one-block table supplies the generator and its last
column. Agreement on the unit rows at one sufficiently large split
prime supplies the exact power relation and the invertible matrix
needed to transfer the field law. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalIntegralBlocks (integerRect integerBasis_at integral_of_integer integer_mul integer_identity)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (integralRect)
open RationalStarAlgebraTraceForm (stdCol inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h P T X H F a : PTm n}

theorem base_generator_integer (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P)) :
    Γ ⊢[PRAAx] integerRect (entry (baseTable P) one) (phi P) (phi P) :=
  integerBasis_at (integer_cyclotomic hP) hd

theorem lastPower_integer (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P)) :
    Γ ⊢[PRAAx] integerRect (lastPower P) (phi P) one := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ one) hd)
  have last : Γ ⊢[PRAAx] lt (pred (phi P)) (phi P) := Order.le_of_eq pos.eqSymm
  exact integer_mul (base_generator_integer hP hd) (integer_column (integer_identity _) last)

theorem base_field_of_split (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*P)
    (fld : Γ ⊢[PRAAx] isRatField F a (phi P)) (reg : Γ ⊢[PRAAx] inRegAlg F a (phi P) T)
    (it : Γ ⊢[PRAAx] integerRect T (phi P) (phi P)) (ix : Γ ⊢[PRAAx] integralRect q X (phi P) one)
    (rows : Γ ⊢[PRAAx] splitRows q h P T (phi P) H) (norm : Γ ⊢[PRAAx] normalized q P H X (phi P))
    (large : Γ ⊢[PRAAx] lt (relationHeight T X (lastPower P) (phi P)) q)
    (agree : Γ ⊢[PRAAx] relationRows q P H T X (lastPower P) (phi P)) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) := by
  have iw := integral_of_integer hq (lastPower_integer hP hd)
  have last := exact_relation hq hh level (le_refl _) it ix iw rows norm large agree
  exact field_of_split_rows hq hh level (le_refl _) hd (cyclotomic_algebra hP) (base_power hP)
    (base_generator_integer hP hd) fld reg (integral_of_integer hq it) ix rows norm last

#print axioms base_generator_integer
#print axioms lastPower_integer
#print axioms base_field_of_split

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
