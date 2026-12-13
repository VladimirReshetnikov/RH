import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordSubtract

/-! Removing one occupied digit gives a degree-k word at the same radix. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_word (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] degreeWord d N (lower d a i) k := by
  let A := degreeCounts (succ d) a N
  refine MinorSubst.degree_word_of_counts (subtractAt A N i) _ _ _ _ ?_ ?_
    (le_trans (le_succ_self _) room)
  · exact add_right_cancel ((subtract_exponent _ _ _ _ hi pos).eqTrans
      (w.andE₁.eqTrans (lower_add _ _ _ _ _ w room hi pos).eqSymm))
  · exact add_right_cancel ((subtract_degree _ _ _ hi pos).eqTrans
      (w.andE₂.eqTrans (show Γ ⊢[PRAAx] succ k ≐ k + one by ipra_ring)))

theorem digit_lower_same (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] succ (digitAt d N (lower d a i) i) ≐ digitAt d N a i := by
  have inc := digit_of_add _ _ _ _ _ _ _ (lower_word _ _ _ _ _ w room hi pos) room hi
    (lower_add _ _ _ _ _ w room hi pos) hi
  refine Prf.eqTrans ?_ inc.eqSymm
  ipra_rw [eqb_of_eq (.eqRefl i)]
  ipra_ring

theorem digit_lower_other (d N a i k j : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) (hj : Γ ⊢[PRAAx] lt j N)
    (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] digitAt d N (lower d a i) j ≐ digitAt d N a j := by
  have inc := digit_of_add _ _ _ _ _ _ _ (lower_word _ _ _ _ _ w room hi pos) room hi
    (lower_add _ _ _ _ _ w room hi pos) hj
  exact (add_zero _).eqSymm.eqTrans ((congrAdd (.eqRefl _)
    (eqb_of_ne (.impI (ne.wk.impE Prf.hyp0.eqSymm))).eqSymm).eqTrans inc.eqSymm)

#print axioms lower_word
#print axioms digit_lower_same
#print axioms digit_lower_other

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
