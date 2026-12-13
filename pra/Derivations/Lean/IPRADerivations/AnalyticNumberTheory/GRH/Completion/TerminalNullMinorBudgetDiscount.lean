import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetRows

/-! Rescale the actual row costs by I/(p^J D) and round each
down. The resulting integral powers fit the network frame bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def discountBody : PTm 2 :=
  let z := var 1
  quo (fstT z * entry (sndT (sndT z)) (var 0)) (fstT (sndT z))

def discount (L I R h : PTm n) := sequence discountBody h (pairT I (pairT L R))
ipra_subst discount

theorem discount_at (L I R h i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (discount L I R h) i ≐ quo (I * entry R i) L := by
  refine (sequence_decode discountBody hi).eqTrans ?_
  ipra_eval [discountBody,subst_entry]

theorem discount_bound (L I R h : PTm n) (hl : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (L * weight (discount L I R h) h) (I * weight R h) := by
  apply scaled_sum_le weightBody weightBody
  ipra_enter [hi] with [hl] using [subst_discount]
  rw [weight_at,weight_at]
  ipra_rw [discount_at _ _ _ _ _ hi]
  exact Division.mul_quo_le (Common.pos_of_one_le hl)

def rowCosts (p D S m J U M K A B E N r s h : PTm n) :=
  let v := siteAt U M K A B E r s
  commonCosts p D S (formTable (packet p D S) (v.tests p D S m h) h (r+r)) h (r+r)
    (v.fees p J N h)
ipra_subst rowCosts [siteAt,Site.tests,Site.columns,Site.fees,subst_commonCosts,subst_formTable,
  subst_packet,subst_matrix,subst_rightFactor,subst_edgePrices,subst_oppositeList,
  subst_incidentFlags,subst_incidentExponents]

variable (a : FamilyNetwork n)

def feesAt (s h : PTm n) :=
  rowCosts a.p a.degree a.S a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges
    a.N a.r s h

def discounts (D I s h : PTm n) :=
  discount (pw a.p a.J * D) I (feesAt a s h) h

theorem rate_at (D I s h : PTm n) (hp : Γ ⊢[PRAAx] prime a.p) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (pw a.p a.J * D * weight (discounts a D I s h) h) (I * frame a s h) :=
  discount_bound _ _ (feesAt a s h) h
    (Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) a.J) hd)

#print axioms discount_at
#print axioms discount_bound
#print axioms rate_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
