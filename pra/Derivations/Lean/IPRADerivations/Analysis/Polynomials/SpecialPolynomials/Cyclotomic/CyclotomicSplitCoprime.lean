import IPRADerivations.Algebra.QuadraticCoprimeScale
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitAction
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerConductor

/-! # The split test away from the cyclotomic conductor

If the modulus Q is coprime to P = k+1, the cofactor of the
different recovers the original column up to the unit P. Thus the
split test is the principal test on the unmodified column, even if
the quadratic generator is a nonunit at a prime dividing Q. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (principalBit principal_action column_test cancel_coprime_scale subst_principalBit liftZ liftQ)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
  (principal_power returnExponent subst_selectedArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_coprime (f g : ZB) (k T Q x : PTm n) (η : QT n)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd (succ k) Q ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T Q x η))
      (le one (principalBit f g (-ZT.ofNat T) (ZT.ofNat one) η Q (rank k) x)) := by
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hq,hc]
    refine (column_test f g _ _ η Q _ _ hq).iffMpr ?_
    ipra_enter [hi] with [hq,hc,h] using [↓Gcd.subst_gcd,splitBit,subst_principalBit,splitArgs,
      subst_selectedArgs,subst_rank,subst_differentMatrix,liftZ,liftQ,ZT.subst_neg,ZT.subst_ofNat]
    ipra_scope i sh Δ
    exact cancel_coprime_scale _ _ _ _ _ _ hq hc
      (split_test f g (sh k) (sh T) (sh Q) (sh x) i (liftQ η) hq hi h)
  · ipra_enter [h] with [hq]
    exact (split_iff f g k T Q x η hq).iffMpr (.andI
      (principal_power f g _ T Q (returnExponent T Q) x η hq h)
      (principal_action GaussianSignedAction.row f g _ _ η _ _ _ (differentMatrix k) _ hq h))

#print axioms split_coprime

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
