import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionDetection

/-! Remove the extra detecting power from a nonvanishing witness and
read a signed integer back at the original modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf rowDenominator)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalModelNumerals (Generated)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_neg zabs_ofNat zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem precision_unshift (p H u v z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (live : Γ ⊢[PRAAx] neg (dvd (pw p (succ (H+v))) (pw p (u+v)*z))) :
    Γ ⊢[PRAAx] neg (dvd (pw p (succ H)) (pw p u*z)) := by
  refine .impI (live.wk.impE ?_)
  have pos := le_trans Common.one_le_two hp.andE₁
  let t := quo (pw p u*z) (pw p (succ H))
  have eq := eq_of_dvd' (x := pw p u*z) (Common.pos_of_one_le (pw_one_le pos (succ H))).wk Prf.hyp0
  apply dvd_of_eq' (w := t) (Common.pos_of_one_le (pw_one_le pos.wk _))
  have e : Γ ⊢[PRAAx] succ (H+v) ≐ succ H+v := by ipra_ring
  have pq := (congrAp2 powF e (.eqRefl p)).eqTrans (pw_add p (succ H) v)
  ipra_lc 𝔞 z*natEq (pw_add p u v) + 𝔞 (pw p v)*natEq eq - 𝔞 t*natEq pq.wk

theorem precision_signed_live (q c z : PTm n) (a : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (diff : Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)))
    (live : Γ ⊢[PRAAx] neg (dvd q (c*zabs a))) :
    Γ ⊢[PRAAx] neg (dvd q z) := by
  refine .impI (live.wk.impE ?_)
  have e := dvd_zabs_add (Common.pos_of_one_le hq).wk
    (dvd_congr (zabs_ofNat z).eqSymm Prf.hyp0)
    (dvd_congr (zabs_neg _).eqSymm diff.wk)
  have cancel : ZT.toZ (dvd q z :: Γ) (ZT.ofNat z + -(ZT.ofNat z - ZT.ofNat c*a)) =
      ZT.toZ (dvd q z :: Γ) (ZT.ofNat c*a) := by
    rw [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_sub]
    ring
  exact dvd_congr ((zabs_congr cancel).eqTrans (zabs_scale c a)) e

#print axioms precision_unshift
#print axioms precision_signed_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
