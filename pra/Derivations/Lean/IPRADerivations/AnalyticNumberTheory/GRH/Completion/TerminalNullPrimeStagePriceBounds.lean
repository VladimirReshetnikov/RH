import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleMultiple

/-! # Numerical hypotheses shared by all primes at a source stage -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open PrimeRemainderAdmissibleMultiple (weightBase)
open TerminalNullChoice.Stage (level columnOffset boxOffset)
open Totient (phi)

/-- These bounds are independent of the branch, the prime, the marks and the filling. -/
def stagePriceBounds (z : SourceData) (h j g : PTm 1) : Fm PTm 1 :=
  let B := columnOffset z.rank h j g
  let J := boxOffset z.rank h j g
  le one z.modulus ⋏ dvd z.modulus z.conductor ⋏ (phi z.conductor ≐ z.placeCount) ⋏
  le one z.lifts ⋏ le z.lifts z.far ⋏ le one z.baseLogDen ⋏
  le (num 4) z.far ⋏ le z.conductor z.far ⋏ le (level z.rank h j) z.far ⋏
  le (pw z.far (num 13)) z.base ⋏ (z.base ≐ weightBase z.conductor z.far) ⋏
  le (num 11*(z.baseLogDen*z.baseLogDen)) (z.baseLogNum*z.baseLogNum) ⋏
  le (z.lifts*(z.base+B)) (z.near*z.base) ⋏ le (z.far*z.lifts*(B+J)) (z.near*z.base)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
