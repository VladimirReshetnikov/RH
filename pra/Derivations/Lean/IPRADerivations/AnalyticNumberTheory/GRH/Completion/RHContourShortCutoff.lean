import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget

/-! At real part at least two, the Mellin cutoff can be `2^L` with
`L = 2(bl(C) + m + 3)`. Here `C` is a polynomial in the mesh denominator
and the character count. One half of the exponent absorbs the logarithm
of the cutoff appearing in the quadrature error. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinTwistQuadrature (twistTailError)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open TwistScheduleSmall (twistTailLevel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q b : PTm n) :=
  succ (count q)*((two*(two+num 4))*(num 12*(b*b))+one)+twistTailError q b

def half (q b m : PTm n) := binaryLength (cost q b)+(succ m+two)

def bits (q b m : PTm n) := half q b m+half q b m

ipra_subst cost [twistTailError, MellinTwistTail.subst_residueCap, RawCharacterFractionalLogWeight.subst_stride]
ipra_subst half
ipra_subst bits

theorem tail (q b m : PTm n) :
    Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) (unit (bits q b m)) := by
  have e : Γ ⊢[PRAAx] le (twistTailError q b) (cost q b) := le_add_left _ _
  have h := binary_length_le_of_unit _ _ (le_trans e (binary_length_correct _).andE₁)
  exact unit_monotone (by ipra_le! with [h] using [bits,half,twistTailLevel])

theorem large (q b m : PTm n) :
    Γ ⊢[PRAAx] le ((succ (count q)*((two*(bits q b m+num 4))*(num 12*(b*b))+one))*unit (succ m+two))
      (unit (bits q b m)) := by
  let K := half q b m
  let A := num 12*(b*b)
  let c := succ (count q)
  let Y := (two*(two+num 4))*A+one
  let u := unit (succ m+two)
  have hK : Γ ⊢[PRAAx] le one K := by ipra_le! using [K, half]
  have hY : Γ ⊢[PRAAx] le ((two*(K+K+num 4))*A+one) (K*Y) := by
    ipra_le! with [mul_le_mul_right (num 8*A+one) hK] using [Y]
  have hC : Γ ⊢[PRAAx] le (c*Y) (unit (binaryLength (cost q b))) :=
    le_trans (le_add_right _ _) (binary_length_correct _).andE₁
  have hU : Γ ⊢[PRAAx] le ((c*Y)*u) (unit K) :=
    le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right u hC)
  refine le_trans (le_congr (.eqRefl _) ?_ (mul_le_mul_right u (mul_le_mul_left c hY)))
    (le_congr (.eqRefl _) (pw_add two K K).eqSymm
      (Common.mul_le_mul (DecayScheduleFeasible.le_unit_self K) hU))
  ipra_ring

#print axioms tail
#print axioms large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortCutoff
