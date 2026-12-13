import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordSubtract

/-! Subtract a place value from a positive digit. An entrywise radix bound suffices even if the total degree exceeds the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LiftDual (subtractAt subst_subtractAt subtract_at subtract_digit subtract_exponent)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

theorem lower_encoded (b j N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v)) :
    Γ ⊢[PRAAx] substitutedExponent (subtractAt (degreeCounts b j N) N v) b N + pw b v ≐ j :=
  (subtract_exponent _ _ _ _ hv pos).eqTrans (reencode_degree _ _ _ hb hj)

theorem place_le_index (b j N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v)) :
    Γ ⊢[PRAAx] le (pw b v) j :=
  le_congr (.eqRefl _) (lower_encoded b j N v hb hj hv pos) (le_add_left _ _)

theorem subtract_range (A N b v : PTm n) (h : Γ ⊢[PRAAx] labelRange A N b) :
    Γ ⊢[PRAAx] labelRange (subtractAt A N v) N b := by
  unfold labelRange
  ipra_enter [ht] using [subst_subtractAt,subst_entry]
  have high := h.allOpen.wk.impE ht
  exact lt_congr (subtract_at _ _ _ _ ht).eqSymm (.eqRefl _)
    (lt_of_le_of_lt (Common.monus_le_self _ _) high)

theorem lower_digit (b j N v t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v))
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] entry (degreeCounts b (monus j (pw b v)) N) t + eqb v t ≐
      entry (degreeCounts b j N) t := by
  let A := degreeCounts b j N
  have bound := subtract_range A N b v (degree_digit_range b N j hb)
  have code := lower_encoded b j N v hb hj hv pos
  have eq := (congrMonus code.eqSymm (.eqRefl (pw b v))).eqTrans (add_monus _ _)
  refine Prf.eqTrans (congrAdd ?_ (.eqRefl _)) (subtract_digit _ _ _ _ pos ht)
  ipra_rw [eq] using [subst_entry,subst_degreeCounts]
  exact (degree_counts_at _ _ _ _ ht).eqTrans (entry_exponent_digit _ _ _ _ bound ht)

#print axioms lower_encoded
#print axioms place_le_index
#print axioms subtract_range
#print axioms lower_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
