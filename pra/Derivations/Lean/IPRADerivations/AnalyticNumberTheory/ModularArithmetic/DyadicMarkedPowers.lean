import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfPeriodBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicOddPower
import IPRADerivations.Algebra.FiniteSeries.NegativePowerLabels
import IPRADerivations.Core.EvalTactics

/-! # Marking one endpoint of every negative odd power

At a modulus D divisible by 2^k, let U be the largest power of two
dividing p+1. If 2^k does not divide p+1, we can read a unit label
modulo 2U. Multiplication by −p to any odd power exchanges the
two halves of this period. The same table works for every exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open HalfPeriodBit (mark mark_flip mark_bit subst_mark odd_of_unit)
open OddPowerPeriod (width subst_width)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def markEntry : PTm 2 :=
  mark (fstT (var 1)) (label (sndT (var 1)) (var 0))

def dyadicMarks (p D : PTm n) :=
  sequence markEntry (phi D) (pairT (width p) D)
ipra_subst dyadicMarks [phi,subst_width,Foundations.MasterCertificate.subst_sequence]

theorem dyadic_mark_at (p D s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (dyadicMarks p D) s ≐ mark (width p) (label D s) := by
  unfold dyadicMarks
  refine (sequence_decode markEntry hs).eqTrans ?_
  ipra_eval [markEntry,subst_mark,subst_label]

theorem dyadic_mark_bit (p D s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] (entry (dyadicMarks p D) s ≐ zero) ⋎ (entry (dyadicMarks p D) s ≐ one) := by
  have read := dyadic_mark_at p D s hs
  ipra_rcases mark_bit (width p) (label D s) as off | onRow with [read]
  · exact .orI₁ (read.eqTrans off)
  · exact .orI₂ (read.eqTrans onRow)

theorem dyadic_pair (p D E r a s k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one)))
    (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (ha : Γ ⊢[PRAAx] lt a r) (hs : Γ ⊢[PRAAx] lt s (phi D))
    (odd : Γ ⊢[PRAAx] entry E a ≐ succ (two*a)) :
    let t := entry (entry (forwardTable p D E r) a) s
    Γ ⊢[PRAAx] entry (dyadicMarks p D) s + entry (dyadicMarks p D) t ≐ one := by
  intro t
  have div := OddPowerPeriod.divides p D k small large
  have even := dvd_trans_all (dvd_mul_all (width p) (dvd_refl two)) div
  have unit := odd_of_unit even (Gcd.coprime_symm (unit_label D s hD hs))
  have pair := forward_congruence p D E r a s hD cop ha hs
  have prop := OddPowerPeriod.at_odd_power p a (odd_of_unit even cop)
  refine (congrAdd (dyadic_mark_at p D s hs) (dyadic_mark_at p D t pair.andE₁)).eqTrans ?_
  refine mark_flip (width p) D (label D s) (pw p (succ (two*a))) (label D t)
    (OddPowerPeriod.positive p) div unit prop.andE₁ prop.andE₂ ?_
  exact dvd_congr (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
    (congrAp2 powF odd (.eqRefl _)))) pair.andE₂

#print axioms dyadic_mark_at
#print axioms dyadic_mark_bit
#print axioms dyadic_pair

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
