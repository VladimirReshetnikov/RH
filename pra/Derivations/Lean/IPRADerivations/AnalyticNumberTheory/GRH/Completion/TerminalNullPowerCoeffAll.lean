import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductOff

/-! The actual powered edge satisfies the graded equations at every requested output index. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open ReplayLinear (sum_grade_prf transfer_grade gradedSummands)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (gradesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open MinorSubst (degreeWord)
variable (a : FamilyNetwork n)

def coefficientCharge (b I d j : PTm n) :=
  let N := slotCount a.Q b
  TerminalJetChain.charge (gradesAt a b I) (degreeCounts (succ d) j N) N

theorem degree_word_index (d N j k : PTm n) (h : Γ ⊢[PRAAx] degreeWord d N j k) :
    Γ ⊢[PRAAx] lt j (pw (succ d) N) :=
  lt_congr h.andE₁ (.eqRefl _) (entry_exponent_lt _ _ _ (degree_digit_range _ _ _ (Common.one_le_succ _)))

theorem edge_coefficient_off (H b e s r d j l : PTm n)
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges e)) d)
    (miss : Γ ⊢[PRAAx] neg (degreeWord d (slotCount a.Q b) j (succ (pw a.p (entry a.edges e))))) :
    Γ ⊢[PRAAx] edgeCoefficient a H b e s r d j l ≐ zero :=
  (congrAp2 remF (product_total_off_degree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ room miss)
    (.eqRefl _)).eqTrans (rem_zero _)

/-- Both out-of-range labels and labels of a different degree contribute zero. -/
theorem edge_coefficient_grade (H b D I e s r d j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges e)) d)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I (coefficientCharge a b I d j)
      (edgeCoefficient a H b e s r d j l) := by
  ipra_by_cases h : degreeWord d (slotCount a.Q b) j (succ (pw a.p (entry a.edges e))) with *
  · exact edge_grade_at_degree a H b D I e s r d j l hp hI hb perm lim he hs hr room
      (degree_word_index _ _ _ _ h) hl h.andE₂
  ipra_rw [edge_coefficient_off a H b e s r d j l room h] using [subst_gradedEquations]
  exact graded_zero _ _ _ _ _ hI

#print axioms degree_word_index
#print axioms edge_coefficient_off
#print axioms edge_coefficient_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
