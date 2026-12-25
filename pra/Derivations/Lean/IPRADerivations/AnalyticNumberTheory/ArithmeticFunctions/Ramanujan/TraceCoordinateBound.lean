import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ScaledTrace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceCoordinate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledComparison

/-! # Transferring an observation bound to the arithmetic trace coordinate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed)
open RationalSignedInteger (natCode)
open RationalGaussianEmbedding (transfer_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_bound {p P k Q c Y B : PTm n}
    (hP : Γ ⊢[PRAAx] le (succ two) P) (hc : Γ ⊢[PRAAx] le one c)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le (realPrecision P Q) p)
    (obs : Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) (realSum p P k))
      (multiply (natCode c) Y))) B one) :
    Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) (coordinate P c k)) Y))
      (one + two*B) one :=
  transfer_error Common.one_le_two hc (clear_coordinate P k hc) (scaled_trace p P k Q hP hQ hp) obs

#print axioms coordinate_bound

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
