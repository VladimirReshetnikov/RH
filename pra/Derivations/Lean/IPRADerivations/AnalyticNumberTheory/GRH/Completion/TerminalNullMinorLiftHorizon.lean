import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLift

/-! Choose one grid for the entire right-hand family. It covers every
polynomial selected by any padded word and every projected coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorSite (polynomial subst_polynomial degree subst_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreesBody : PTm 2 := MinorSite.degree (fstT (var 1)) (sndT (var 1)) (var 0)

def degrees (D B s : PTm n) := ap2 (sumF degreesBody) B (pairT D s)
ipra_subst degrees

def boundBody : PTm 2 := degrees (fstT (var 1)) (sndT (var 1)) (var 0)

def bound (D B F Q : PTm n) := F + ap2 (sumF boundBody) Q (pairT D B)
ipra_subst bound

theorem degree_bound (D B F Q v s : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] le (MinorSite.degree D s (digit B v s)) (bound D B F Q) := by
  have a : Γ ⊢[PRAAx] inst2 degreesBody (digit B v s) (pairT D s) ≐
      MinorSite.degree D s (digit B v s) := by ipra_eval [degreesBody,subst_degree]
  have b : Γ ⊢[PRAAx] inst2 boundBody s (pairT D B) ≐ degrees D B s := by
    ipra_eval [boundBody,subst_degrees]
  have localBound := le_congr a (.eqRefl _) (sum_term_le _ (x := pairT D s)
    (tuple_digit_bound B v s hB))
  exact le_trans localBound (le_trans (le_congr b (.eqRefl _)
    (sum_term_le _ (x := pairT D B) hs)) (le_add_left _ _))

theorem quotient_bound (D B F Q w s W : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (quo (digit F w s) W) (bound D B F Q) := by
  have e := Division.mul_quo_le (x := digit F w s) (Common.pos_of_one_le hW)
  have a := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo (digit F w s) W) hW)) e
  exact le_trans a (le_trans (le_of_lt (tuple_digit_bound F w s hF)) (le_add_right _ _))

#print axioms degree_bound
#print axioms quotient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
