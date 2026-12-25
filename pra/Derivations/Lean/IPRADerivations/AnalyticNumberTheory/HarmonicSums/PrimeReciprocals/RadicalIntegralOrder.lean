import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalIntegral
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RadicalOrderProgram

/-! # Verifying the arithmetic data of the computed orders

Given the field laws and positive parameters, integrality of the
radicand suffices for all the remaining order conditions. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicPowerColumn (integer_multiplication integer_empty)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalIntegralBlocks (integer_identity)
open RationalLatticeBox (integer_column)

variable {Γ : List (Fm PTm 1)} {N L A d : PTm 1}

theorem powerOrder_data (hL : Γ ⊢[PRAAx] le one L) (a : Γ ⊢[PRAAx] integerRows A (phi L) zero)
    (dim : Γ ⊢[PRAAx] d ≐ N * phi L) (hd : Γ ⊢[PRAAx] le one d)
    (fld : Γ ⊢[PRAAx] isRatField (powerOrder N L A d).E (powerOrder N L A d).e d) :
    Γ ⊢[PRAAx] orderData (powerOrder N L A d).E (powerOrder N L A d).e d (powerOrder N L A d).D :=
  ipra_and [fld,integer_multiplication hL a dim,integer_column (j := zero) (integer_identity d) hd,
    basis_bound _ d,hd]

theorem radicalOrder_data (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L)
    (a : Γ ⊢[PRAAx] integerRows A (phi L) zero)
    (fld : Γ ⊢[PRAAx] isRatField (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)) :
    Γ ⊢[PRAAx] orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D :=
  powerOrder_data hL a (.eqRefl _) (Common.one_le_mul _ _ hN (AnalyticNumberTheory.Order.phi_positive hL)) fld

theorem cyclotomicOrder_data (hL : Γ ⊢[PRAAx] le one L)
    (fld : Γ ⊢[PRAAx] isRatField (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)) :
    Γ ⊢[PRAAx] orderData (cyclotomicOrder L).E (cyclotomicOrder L).e (phi L)
      (cyclotomicOrder L).D :=
  powerOrder_data hL (integer_empty _) (one_mul _).eqSymm (AnalyticNumberTheory.Order.phi_positive hL) fld

#print axioms powerOrder_data
#print axioms radicalOrder_data
#print axioms cyclotomicOrder_data

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
