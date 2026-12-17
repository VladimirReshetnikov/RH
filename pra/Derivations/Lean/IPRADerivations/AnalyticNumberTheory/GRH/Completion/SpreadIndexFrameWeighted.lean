import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFrameAdjustment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFrameBounds

/-! # A volume correction with a specified local cost

Put the full volume on the first column of the right frame before
selection. Split the weight of that frame between the original
matrix and the diagonal change. Reduction preserves the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_commutative)
open RationalDivision (divide)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralColumns (weightedTail subst_weightedTail cancel_factor)
open RationalPolynomialDiagonal (weighted_columns weighted_resize_rows)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (weighted_compressed_tail)
open RationalWeightedDot (product_tail)
open RationalWeightedLocal (weighted coefficients)
open SpreadColumnBasis (Measurement)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjusted_bound (a : Data n) (d : PTm n) {p b w Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (modulus : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p a.modulus a.degree)
    (hw : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (vol : Γ ⊢[PRAAx] coefficients p w a.volume a.degree)
    (hq : Γ ⊢[PRAAx] weightedTail p (divide b w) Q a.rowCount zero a.columnCount d) :
    Γ ⊢[PRAAx] weightedTail p b (frameAdjusted a Q d) a.rowCount zero a.columnCount d := by
  have v := weighted_columns one a.columnCount hp unit (weighted_resize_rows d hp vol)
  have eq := product_tail hp hq v
  have swapped : Γ ⊢[PRAAx] weightedTail p (RationalArithmetic.multiply w (divide b w))
      (adjusted a Q d) a.rowCount zero a.columnCount (d+d) := by
    ipra_rw [multiply_commutative w (divide b w)] using [subst_weightedTail]
    exact eq
  exact weighted_compressed_tail d hp hm modulus (cancel_factor hw swapped)

namespace FrameWeights

variable (u : FrameWeights n) (f : FramePlan n) (a : Data n)

def corrected (d : PTm n) := u.place f.baseLeft (frameAdjusted a f.baseRight d)

theorem corrected_checks (B : PTm n) {t : Measurement n} {p q m k d w : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d))
    (width : Γ ⊢[PRAAx] a.entryDegree ≐ (d+d)+(d+d))
    (hl : Γ ⊢[PRAAx] le one a.columnCount)
    (modulus : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p a.modulus a.degree)
    (hs : Γ ⊢[PRAAx] u.scalars a p)
    (hw : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (vol : Γ ⊢[PRAAx] coefficients p w a.volume a.degree)
    (ht : Γ ⊢[PRAAx] weightedTail p u.left f.baseLeft a.rowCount zero a.columnCount d)
    (hv : Γ ⊢[PRAAx] weightedTail p (divide u.right w) f.baseRight a.rowCount zero a.columnCount d)
    (coord : Γ ⊢[PRAAx] u.coordinates f a t p q m k d) :
    Γ ⊢[PRAAx] f.localChecks (u.corrected f a d) a t p q B m k d :=
  .andI (frame_adjustment a f.baseLeft f.baseRight d hm hd width hl)
    (u.bounds f a B hp hs ht (adjusted_bound a d hp hm modulus hw unit vol hv) coord)

#print axioms adjusted_bound
#print axioms corrected_checks

end FrameWeights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
