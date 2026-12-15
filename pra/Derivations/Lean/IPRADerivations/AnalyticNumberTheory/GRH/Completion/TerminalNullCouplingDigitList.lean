import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! Encode a list of edge labels by a single radix word. The empty list
is allowed even when the network has no edges. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A live index forces the radix to be positive. -/
theorem list_labels (r L E : PTm n) (h : Γ ⊢[PRAAx] lt E (pw r L)) :
    Γ ⊢[PRAAx] labelRange (digitRows r L E) L r := by
  unfold labelRange
  ipra_enter [hi] with [h] using [subst_entry,subst_digitRows]
  ipra_scope i sh Δ shifting [r,L,E]
  have len := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  have split := (congrAp2 powF len (.eqRefl r')).eqTrans (pw_succ _ _)
  have bound := le_trans (Common.one_le_succ E') h
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) split bound)
  exact lt_congr (digit_rows_at r' E' hi).eqSymm (.eqRefl _) (dg_lt (Common.pos_of_one_le pos) i E')

theorem list_encoding_at (r L A i : PTm n) (h : Γ ⊢[PRAAx] labelRange A L r)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (digitRows r L (substitutedExponent A r L)) i ≐ entry A i :=
  (digit_rows_at _ _ hi).eqTrans (entry_exponent_digit A r L i h hi)

/-- The Kronecker exponent is a bounded code for the entire selected prefix. -/
theorem list_encoding (r L A : PTm n) (h : Γ ⊢[PRAAx] labelRange A L r) :
    let E := substitutedExponent A r L
    Γ ⊢[PRAAx] lt E (pw r L) ⋏ Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift (digitRows r L E)) (var 0) ≐ entry (Syn.shift A) (var 0)) := by
  refine .andI (entry_exponent_lt A r L h) ?_
  ipra_enter [hi] with [h] using [subst_labelRange,subst_digitRows,substitutedExponent]
  exact list_encoding_at _ _ _ _ h hi

#print axioms list_labels
#print axioms list_encoding_at
#print axioms list_encoding

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
