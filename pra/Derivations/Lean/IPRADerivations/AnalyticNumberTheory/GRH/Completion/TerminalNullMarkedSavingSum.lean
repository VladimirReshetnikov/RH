import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedSaving
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredits
import IPRADerivations.Foundations.GcdSubstitution
import IPRADerivations.Algebra.FiniteSeries.GapProgression

/-! # The first partner column pays for all marked class-one sites -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight)
open ReducedResidues (label subst_label forwardTable subst_forwardTable)
open TerminalLocalPrimeGain (multiplicity)
open TerminalOriginalPrimeGainSum (subst_multiplicity)
open TerminalNullChoice (markedMask subst_markedMask)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def markedBody : PTm 2 :=
  let z := sndT (var 1)
  markedMask (fstT (var 1)) (label (fstT z) (var 0)) (entry (sndT z) (var 0))

def markedCount (q D M : PTm k) :=
  ap2 (sumF markedBody) (phi D) (pairT q (pairT D M))
ipra_subst markedCount [phi]

theorem marked_at (q D M s : PTm k) :
    Γ ⊢[PRAAx] inst2 markedBody s (pairT q (pairT D M)) ≐
      markedMask q (label D s) (entry M s) := by
  ipra_eval [markedBody,subst_markedMask,subst_label,subst_entry]

theorem total_saving_bound (d p q D places x N b M m B H E r a : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (cut : Γ ⊢[PRAAx] le p N)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (ha : Γ ⊢[PRAAx] lt a r)
    (he : Γ ⊢[PRAAx] entry E a ≐ one) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let R := forwardTable p D E r
    let y := creditParams d p N M A W m B H R E
    Γ ⊢[PRAAx] le (multiplicity d p one*fact N*offWeight x N b*markedCount q D M)
      (totalCredit false (phi D) r y) := by
  intro A W R y
  refine le_trans ?_ (term_le_sum (pB (creditMatrix false)) (x := pairT (phi D) y) ha)
  ipra_rw [pB_at]
  unfold markedCount
  ipra_sum_lin on (phi D) [hs] with [hp,cut,hD,hx,hN,hb,div,cop,ha,he]
    using [y,A,W,R,subst_creditParams,subst_residueOrders,subst_residueWeights,subst_forwardTable,
      subst_multiplicity,subst_offWeight,↓Gcd.subst_gcd,subst_entry,phi,fact,dvd,rem,subst_ap2]
  ipra_rw [marked_at,credit_matrix_at]
  ipra_rw* [he] using [subst_credit,subst_saving,subst_surcharge,pw,subst_ap2]
  exact saving_bound _ _ _ _ _ _ _ _ _ _ _ hp cut hD hx hN hb div hs
    (forward_partner (Syn.shift p) _ _ _ _ _ hD cop ha hs).andE₁

/-- Both positive strides start with exponent one.
Its full factorial credit is available up to and including p = N. -/
theorem positive_saving_bound (d p q D places x N b M m B H u t : PTm k)
    (hp : Γ ⊢[PRAAx] le one p)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    let E := positiveGaps u (succ t)
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let R := forwardTable p D E (succ t)
    let y := creditParams d p N M A W m B H R E
    Γ ⊢[PRAAx] le (sg (monus (succ N) p)*(multiplicity d p one*fact N*offWeight x N b*markedCount q D M))
      (totalCredit false (phi D) (succ t) y) := by
  intro E A W R y
  have first := Common.one_le_succ (Γ := Γ) t
  ipra_rcases lt_or_le p (succ N) as small | large with [hp,hD,hx,hN,hb,div,cop,first]
  · ipra_rw [Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ small),one_mul]
    exact total_saving_bound d p q D places x N b M m B H E (succ t) zero hp (Common.le_of_lt_succ small)
      hD hx hN hb div cop first ((positive_gap_at u _ zero first).eqTrans (congrSucc (mul_zero u)))
  · ipra_rw [(Common.congrSg large).eqTrans sg_zero,zero_mul]
    exact zero_le _

#print axioms subst_markedCount
#print axioms marked_at
#print axioms total_saving_bound
#print axioms positive_saving_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
