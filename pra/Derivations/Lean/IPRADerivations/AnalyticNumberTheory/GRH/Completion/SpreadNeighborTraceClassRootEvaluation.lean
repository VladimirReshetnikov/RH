import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiRange
import IPRADerivations.Algebra.FiniteSeries.MonicScalarPower

/-! # Evaluation at a separated root modulo a prime power

The exact trace identity supplies all the power readings. At an even
conductor the readings give multiplication for the actual integer rows.
For the packed model at any conductor above two, the first wrap column
alone gives a homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicRowsIntegerCompanion (integerRows)
open GaussianResidueDot (matrixResidueColumn)
open RationalMonicAction (readsPowers rowValue cyclotomic_product_value)
open RationalMonicSplitProduct (productRemainder)
open Totient (phi)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {p h D F R S W G H : PTm n}

theorem reads_reduced_powers (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] le one h) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (hD : Γ ⊢[PRAAx] le one D) (sep : Γ ⊢[PRAAx] separatedPowers (pw p h) F R S W D) :
    Γ ⊢[PRAAx] readsPowers (pw p h) F R S W D := by
  unfold readsPowers
  ipra_enter [hj] with [hp,hh,nd,hF,hR,hD,sep] using
    [Fermat.subst_prime,subst_separatedPowers,subst_reduction,phi,pw]
  exact reduced_power hp hh nd hF hR hD hj sep

theorem even_product_value (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] le one h) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (hD : Γ ⊢[PRAAx] le two D) (even : Γ ⊢[PRAAx] dvd two D)
    (sep : Γ ⊢[PRAAx] separatedPowers (pw p h) F R S W D)
    (hG : Γ ⊢[PRAAx] integerRows G (phi D) zero) (hH : Γ ⊢[PRAAx] integerRows H (phi D) zero) :
    Γ ⊢[PRAAx] rowValue (pw p h) F R S W (phi D)
      (productRemainder (cyclotomicRow D) G H (phi D)) ≐
      coeffMul (pw p h) F R S (rowValue (pw p h) F R S W (phi D) G)
        (rowValue (pw p h) F R S W (phi D) H) := by
  have pos := le_trans Common.one_le_two hD
  exact cyclotomic_product_value (le_trans hp.andE₁ (le_base_pw hh)) hF hR pos
    (Totient.phi_add_phi_le hD even) (reads_reduced_powers hp hh nd hF hR pos sep) hG hH

variable [CoordinateCoefficients] [MonicCoefficients]

theorem wrap_evaluation_hom (S₀ : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] le one h) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (hD : Γ ⊢[PRAAx] le (succ two) D) (sep : Γ ⊢[PRAAx] separatedPowers (pw p h) F R S W D) :
    let q := pw p h
    let m := phi D
    let B := sequence matrixResidueColumn m (pairT q (pairT (reduction D) m))
    Γ ⊢[PRAAx] coeffHom packedEvalBody q m (generatorRelation q m B) S₀
      q F R S (packedEvalData q F R S W m) := by
  intro q m B
  have h2 : Γ ⊢[PRAAx] le two D := le_of_lt hD
  exact MonicCoefficients.monic_eval_hom_of_scalar_power matrixResidueColumn q m _ S₀ F R S W
    (le_trans hp.andE₁ (le_base_pw hh)) (Totient.two_le_phi hD) hF hR
    (reduced_power hp hh nd hF hR (le_trans Common.one_le_two h2) (TotientCorollaries.phi_lt h2) sep)

#print axioms reads_reduced_powers
#print axioms even_product_value
#print axioms wrap_evaluation_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
