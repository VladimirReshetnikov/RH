import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotVector

/-! Read every coordinate of a weighted vector of spaced basis powers.
A coordinate beyond the last weight is zero, as is a coordinate strictly
between two multiples of the spacing. The empty sum is included. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinate_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientSlot (W L l : PTm n) := (rem l W ≐ zero) ⋏ lt (quo l W) L
ipra_subst coefficientSlot

theorem coefficient_slot (W L l i : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i L) (eq : Γ ⊢[PRAAx] l ≐ W*i) :
    Γ ⊢[PRAAx] coefficientSlot W L l := by
  have h := div_mod_unique_at (Common.pos_of_one_le hw) (eq.eqTrans (add_zero _).eqSymm) hw
  exact .andI h.andE₂ (lt_congr h.andE₁.eqSymm (.eqRefl _) hi)

theorem spaced_inside (w f : PTm 2) (q F W L x l : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) (slot : Γ ⊢[PRAAx] coefficientSlot W L l) :
    Γ ⊢[PRAAx] entry (weightedVector w f q F L x) l ≐ rem (inst2 w (quo l W) x) q := by
  have eq := (div_mod_at (x := l) (Common.pos_of_one_le hw)).andE₁.eqTrans
    ((congrAdd (.eqRefl _) slot.andE₁).eqTrans (add_zero _))
  exact (entry_congr (.eqRefl _) eq).eqTrans (spaced_read w f q F W L x _ hw fit hf slot.andE₂)

theorem spaced_outside (w f : PTm 2) (q F W L x l : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (hl : Γ ⊢[PRAAx] lt l F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) (miss : Γ ⊢[PRAAx] neg (coefficientSlot W L l)) :
    Γ ⊢[PRAAx] entry (weightedVector w f q F L x) l ≐ zero := by
  refine (weighted_vector_at w f q F L x l hl).eqTrans ?_
  refine (congrAp2 remF (sum_zero_of_bounded (coordinateBody w f) _ _ ?_) (.eqRefl q)).eqTrans
    (rem_zero _)
  ipra_enter [hi] with [hw,hl,hf,miss] using [subst_spaced,subst_coefficientSlot]
  ipra_scope i sh Δ shifting [x,W,L,l]
  refine (coordinate_body_at w f x' i l').eqTrans (mul_eq_zero_of_right ?_)
  refine (entry_congr (spaced_at f _ _ _ _ _ hf hi) (.eqRefl _)).eqTrans ?_
  exact (coordinate_vector_at _ _ _ hl).eqTrans (eqb_of_ne
    (.impI (miss.wk.impE (coefficient_slot W' L' l' i hw.wk hi.wk Prf.hyp0))))

#print axioms coefficient_slot
#print axioms spaced_inside
#print axioms spaced_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
