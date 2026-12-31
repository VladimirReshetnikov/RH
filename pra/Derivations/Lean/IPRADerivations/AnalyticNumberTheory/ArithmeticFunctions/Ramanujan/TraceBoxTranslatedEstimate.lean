import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxOperatorCongruence
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocalComparison

/-! # Evaluating the translated Fourier mean on a different representative

Support equivalence lets the finite mean on the second representative
estimate the first support indicator at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis
open FiniteFourier (fractionMean)
open GaussianRationalMetric (indicatorDistance)
open GaussianCoefficientNameBounds (unit)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translatedMean (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x r y t : PTm n) (π : QT n) :=
  let D := M*M
  let S := P*(C*d*D)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let A := QBody.patch (translatedBlocks f g X Y W)
  let z := translatedOutputArgs T P U V a C d M x r y
  fractionMean (mixedRe A.re A.im) (mixedIm A.re A.im) η D (P*(C*d)) (U*V*phi P)
    (arrayArgs T P (C*d*D) (pairT S z)) t

theorem translated_estimate_of_iff (f g : PTm 2) (X Y W : QBody)
    (T P U V a C d M x r y t : PTm n) (π : QT n) {p : Fm PTm n}
    (v : Γ ⊢[PRAAx] Fm.iff p (translatedSupport f g X Y W T P U V a C d M x r y π))
    (h : Γ ⊢[PRAAx] commonInput f g X Y W T P U V a C d M x r y t π) :
    Γ ⊢[PRAAx] indicatorDistance p (translatedMean f g X Y W T P U V a C d M x r y t π)
      one (pw (M*M) (U*V*phi P) * unit t) := by
  refine Prf.iffMpr ?_ h.andE₁.andE₁
  exact .iffOr (.iffAnd v (.iffRefl _)) (.iffAnd (.iffImp v (.iffRefl _)) (.iffRefl _))

def representativeEstimate (f g : PTm 2) (X Y R S W : QBody)
    (T P U V a C d M x z r y t : PTm n) (π : QT n) :=
  let p := translatedSupport f g X Y W T P U V a C d M x r y π
  Fm.iff p (translatedSupport f g R S W T P U V a C d M z r y π) ⋏
    indicatorDistance p (translatedMean f g R S W T P U V a C d M z r y t π)
      one (pw (M*M) (U*V*phi P) * unit t)

theorem representative_estimate (f g : PTm 2) (X Y R S W : QBody)
    (T P U V a C d M k x z r y t : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d) (data : LevelData Γ T P M k π)
    (e : Γ ⊢[PRAAx] sameOperators f g X Y R S T P U V a (workingModulus P C d M) x z)
    (h : Γ ⊢[PRAAx] commonInput f g R S W T P U V a C d M z r y t π) :
    Γ ⊢[PRAAx] representativeEstimate f g X Y R S W T P U V a C d M x z r y t π := by
  have v := translated_support_congr f g f g X Y R S W T P U V a C d M k x z r y π hc hd data e
  exact .andI v (translated_estimate_of_iff f g R S W T P U V a C d M z r y t π v h)

#print axioms translated_estimate_of_iff
#print axioms representative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
