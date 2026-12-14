import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumMask
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermOffset

/-! The natural sum selected by a label reads the corresponding coefficient after reduction at the original modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (coordinateBody)

def labelCell : PTm 2 := exponent (var 1) (var 0)

def maskedTotal (h : PTm 2) (P z j : PTm n) :=
  ap2 (sumF (maskedCell labelCell h)) (count P) (pairT j (pairT P z))
ipra_subst maskedTotal [subst_count]

theorem label_cell_at (t P : PTm n) :
    Γ ⊢[PRAAx] inst2 labelCell t P ≐ exponent P t := by
  ipra_eval [labelCell,subst_exponent]

theorem masked_coefficient (h : PTm 2) (P z j q F l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l F)
    (atTerm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (count (Syn.shift P)) ⟶
      rem (inst2 h (var 0) (Syn.shift z)) (Syn.shift q) ≐
        entry (vector (Syn.shift P) (var 0)) (Syn.shift l))) :
    Γ ⊢[PRAAx] rem (maskedTotal h P z j) q ≐ entry (coeff q F P j) l := by
  refine Prf.eqTrans ?_ (coeff_at q F P j l hl).eqSymm
  refine rem_sum_congr (maskedCell labelCell h) (coordinateBody selector vectors)
    (pairT j (pairT P z)) (pairT (pairT P j) l) (count P) (Common.pos_of_one_le hq) ?_
  ipra_enter [ht] with [hq] using [subst_count]
  have pos := Common.pos_of_one_le hq
  have value := atTerm.allOpen.wk.impE ht
  ipra_rw [masked_cell_at,label_cell_at,LiftDual.selector_coordinate] using [rem,subst_eqb]
  exact rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos value.eqSymm).eqSymm

#print axioms label_cell_at
#print axioms masked_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
