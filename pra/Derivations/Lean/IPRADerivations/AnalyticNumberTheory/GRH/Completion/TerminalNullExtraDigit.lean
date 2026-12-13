import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnEstimate

/-! For detection with one spare digit, temporarily multiply the
row by p. The distinguishing order increases by exactly one. A live
scaled residue then certifies survival of the original coordinate at
the desired precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_order_succ (p u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    Γ ⊢[PRAAx] rowOrder p (succ u) R i ≐ succ (rowOrder p u R i) := by
  let X := zabs (numeratorOf (entry R i))
  refine (val_p_factor p X (succ u) hp hq).eqTrans (Prf.eqTrans ?_
    (congrSucc (val_p_factor p X u hp hq)).eqSymm)
  ipra_ring

theorem shift_vanish (p H z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] rem z (pw p (succ H)) ≐ zero) :
    Γ ⊢[PRAAx] rem (p*z) (pw p (succ (succ H))) ≐ zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have eq := eq_of_dvd' (Common.pos_of_one_le (pw_one_le pos (succ H))) hz
  apply dvd_of_eq' (w := quo z (pw p (succ H))) (Common.pos_of_one_le (pw_one_le pos _))
  ipra_lc 𝔞 p*natEq eq - 𝔞 (quo z (pw p (succ H)))*natEq (pw_succ p (succ H))

theorem unshift_live (p H y z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (scale : Γ ⊢[PRAAx] rem y (pw p (succ (succ H))) ≐ rem (p*z) (pw p (succ (succ H))))
    (live : Γ ⊢[PRAAx] neg (rem y (pw p (succ (succ H))) ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem z (pw p (succ H)) ≐ zero) :=
  .impI (live.wk.impE (scale.wk.eqTrans (shift_vanish _ _ _ hp.wk Prf.hyp0)))

#print axioms row_order_succ
#print axioms shift_vanish
#print axioms unshift_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
