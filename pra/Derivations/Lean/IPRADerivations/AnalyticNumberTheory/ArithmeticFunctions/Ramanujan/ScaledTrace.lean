import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalTrace
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedScaling

/-! # An absolute error independent of the scale and frequency -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (integerCode)
open RationalSignedInteger (natCode)
open RationalGaussianEmbedding (clear_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_trace (p P k Q : PTm n)
    (hP : Γ ⊢[PRAAx] le (succ two) P) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (realPrecision P Q) p) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q)
      (subtract (integerCode (signed P k)) (multiply (natCode two) (realSum p P k))))) one one :=
  clear_scale hQ (rational_trace p P k Q hP hQ hp)

#print axioms scaled_trace

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
