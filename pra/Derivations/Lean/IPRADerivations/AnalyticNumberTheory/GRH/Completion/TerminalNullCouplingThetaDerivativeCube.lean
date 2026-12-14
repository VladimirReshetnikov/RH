import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeProducts
import IPRADerivations.Algebra.FiniteSeries.BinomialProduct

/-! # Clear the product of three derivative tables

The binomial product of two copies of X forms the first table.
Convert that table at each index before clearing its product with X. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_Y_through (p k F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 readY (var 0) (Syn.shift H)) ≐
          inst2 readY (var 0) (Syn.shift (derivativeRows p k F N H))) := by
  ipra_enter [hi] with [hm] using [subst_derivativeRows]
  exact (readY_row (derivative_row_at _ _ _ _ _ _ (le_trans hi hm))).eqSymm

theorem derivative_XXX (p k F R S N H i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    let C := derivativeRows p k F N H
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i)
        (binomialConvolution (binomialProductBody readX readX) readX q F R S (FiniteSeries.productData q F R S H H) H i) ≐
      cauchy (FiniteSeries.productBody readX readX) readX q F R S (FiniteSeries.productData q F R S C C) C i := by
  intro q C
  refine derivative_convolution (binomialProductBody readX readX) readX (FiniteSeries.productBody readX readX) readX
    p k F R S (FiniteSeries.productData q F R S H H) H (FiniteSeries.productData q F R S C C) C i hp hF ?_
    (derivative_X_through p k F N H i hi)
  unfold C q
  ipra_enter [hj] with [hp,hF,hi] using [FiniteSeries.subst_productData,subst_derivativeRows,subst_prime,pw]
  ipra_scope j sh Δ shifting [p,k,F,R,S,N,H]
  let Q := pw p' k'
  let T := derivativeRows p' k' F' N' H'
  have xx := binomial_product_at (Γ := Δ) readX readX Q F' R' S' H' H' j
  have prod := FiniteSeries.product_at (Γ := Δ) readX readX Q F' R' S' T T j
  exact (scalar_right_congr Q F' (weight p' k' (j+j) j) xx).eqTrans
    ((derivative_XX p' k' F' R' S' N' H' j hp hF (le_trans hj hi)).eqTrans prod.eqSymm)

#print axioms derivative_Y_through
#print axioms derivative_XXX

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
