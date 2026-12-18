import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFinitePart
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactorRows

/-! # The archimedean cost of retaining only the primes below a cutoff

The exact change in the logarithm is log of the discarded denominator
divided by the discarded absolute numerator. Each enclosure has signed
width two at the common scale D. Both inequalities allow an arbitrary
nonnegative weight, including the full coefficient of a height row. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (Enclosure exponentBound product under_compare)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D : PTm n}

def logRatio (a b D : PTm n) := Enclosure.atPrecision a b D (exponentBound a b)

def logPrice (q D : PTm n) :=
  (logRatio (zabs (numeratorOf q)) (denominatorOf q) D).price

def adjustment (q N D : PTm n) :=
  (logRatio (discard N (denominatorOf q)) (discard N (zabs (numeratorOf q))) D).price

theorem weighted_change (N W : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] nonzero q) :
    let old := logPrice q D
    let next := logPrice (part N q) D
    let difference := ZT.ofNat W*(next-old)
    let change := adjustment q N D
    Γ ⊢[PRAAx] zle difference (ZT.ofNat W*(change+ZT.ofNat two)) ⋏
      zle (ZT.ofNat W*(change-ZT.ofNat (num 4))) difference := by
  intro old next difference change
  let A := zabs (numeratorOf q)
  let B := denominatorOf q
  let E := discard N A
  let F := discard N B
  let U := zabs (numeratorOf (part N q))
  let V := denominatorOf (part N q)
  have h := Enclosure.of_ratio hd hq (denominator_positive q) (le_refl _)
  have adj := Enclosure.of_ratio hd (discard_positive N (denominator_positive q))
    (discard_positive N hq) (le_refl _)
  have cut := Enclosure.of_ratio hd (live N q) (denominator_positive (part N q)) (le_refl _)
  have e : Γ ⊢[PRAAx] U*(B*E) ≐ A*F*V := cross N hq
  have rev : Γ ⊢[PRAAx] A*F*V ≐ U*(B*E) := e.eqSymm
  have up := under_compare hd (product hd h.andE₁ adj.andE₁) cut.andE₂
    (le_congr (.eqRefl _) e (le_refl _))
  have low := under_compare hd cut.andE₁ (product hd h.andE₂ adj.andE₂)
    (le_congr (.eqRefl _) rev (le_refl _))
  change Γ ⊢[PRAAx] zle (-(ZT.ofNat two - next)) (old+change) at up
  change Γ ⊢[PRAAx] zle (-((ZT.ofNat two - old)+(ZT.ofNat two - change))) next at low
  unfold difference
  ipra_split
  · ipra_zle 𝔞 W*zsl up
  · ipra_zle 𝔞 W*zsl low

#print axioms weighted_change

end LeanProofs.IPRA.Analysis.RationalFinitePart
