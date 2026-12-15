import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorWeight

/-! # Sum the two factorial weights at fixed prime-power precision

The output represents p^d times the rational coefficient. The
precision k is independent of d. The calculation also covers
d = 0 and signed inputs with vanishing residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral integral_normalize integral_multiply)
open RationalQuadraticExponential (summand scale_summand)
open LogarithmExponentialCoefficients (value subst_value)
open FiniteExponential (power subst_power)
open RationalQuadraticExponential (coefficient body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def taylorBody : PTm 2 :=
  let v := sndT (var 1)
  let t := fstT v
  let z := sndT v
  taylorWeight (fstT t) (fstT (var 1)) (sndT t) (fstT z) (sndT z) (var 0)

def taylorSum (p k d A h : PTm n) :=
  ap2 (sumF taylorBody) (succ (quo d two)) (pairT k (pairT (pairT p d) (pairT A h)))
ipra_subst taylorSum [quo]

theorem taylor_body (p k d A h j : PTm n) :
    Γ ⊢[PRAAx] inst2 taylorBody j (pairT k (pairT (pairT p d) (pairT A h))) ≐
      taylorWeight p k d A h j := by
  ipra_eval [taylorBody,subst_taylorWeight]

theorem taylor_sum (p k d A h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode (pw p d)) (coefficient p d A h))
      (natCode (taylorSum p k d A h)) := by
  refine scaled_natural_sum _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [hj] with [hp] using [subst_prime,pw,quo]
  ipra_rw [body_at,taylor_body] using [subst_agreesAt,subst_multiply,subst_natCode]
  exact taylor_weight _ _ _ _ _ _ hp (Order.le_of_lt_succ hj)

#print axioms taylor_body
#print axioms taylor_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
