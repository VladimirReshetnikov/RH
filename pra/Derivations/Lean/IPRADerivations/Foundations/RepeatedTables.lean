import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.FiniteCoverAssignment

/-! # Repeating each entry of a finite table

The copies of an entry form a consecutive block of length `L`.
The ambient bound `B` on the original indices is explicit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RepeatedTables

open_ipra
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode entry_congr)
open FiniteCoverAssignment (property_inst property_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L B i j : PTm n}

private def repeatBody : PTm 2 :=
  entry (fstT (var 1)) (quo (var 0) (sndT (var 1)))

def repeatEach (F L B : PTm n) := sequence repeatBody (L*B) (pairT F L)

ipra_subst repeatEach [subst_sequence]

theorem repeat_at (F : PTm n) (hj : Γ ⊢[PRAAx] lt j (L*B)) :
    Γ ⊢[PRAAx] entry (repeatEach F L B) j ≐ entry F (quo j L) := by
  refine (sequence_decode repeatBody hj).eqTrans ?_
  ipra_eval [repeatBody,subst_entry]

theorem repeat_eq (F : PTm n) (hi : Γ ⊢[PRAAx] lt i (L*B)) (hj : Γ ⊢[PRAAx] lt j (L*B))
    (e : Γ ⊢[PRAAx] quo i L ≐ quo j L) :
    Γ ⊢[PRAAx] entry (repeatEach F L B) i ≐ entry (repeatEach F L B) j :=
  (repeat_at F hi).eqTrans ((entry_congr (.eqRefl F) e).eqTrans (repeat_at F hj).eqSymm)

/-- Pull back any formula in the entry and a fixed parameter along the block projection. -/
theorem repeat_property_at (φ : Fm PTm 2) (F x : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift B) ⟶
      φ.subst ![entry (Syn.shift F) (var 0),Syn.shift x]))
    (hj : Γ ⊢[PRAAx] lt j (L*B)) :
    Γ ⊢[PRAAx] φ.subst ![entry (repeatEach F L B) j,x] := by
  have rule : Γ ⊢[PRAAx] lt (quo j L) B ⟶ φ.subst ![entry F (quo j L),x] := by
    ipra_simpa_inst [Fm.subst_imp,property_inst,subst_lt] using h.allE (quo j L)
  exact property_congr φ _ _ x (repeat_at F hj).eqSymm
    (rule.impE (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hL) hj))

#print axioms repeat_eq
#print axioms repeat_property_at

end LeanProofs.IPRA.Foundations.RepeatedTables
