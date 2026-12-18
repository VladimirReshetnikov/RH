import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesAppend

/-! # Building an intertwiner with a block diagonal source -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l d N k T B C M V : PTm n}

def diagonal (p N l d C B : PTm n) := triangular p N l d C zero B
ipra_subst diagonal [subst_triangular]

theorem diagonal_mul (k C B X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) :
    Γ ⊢[PRAAx] mul p N N k (diagonal p N l d C B) (vertical p l d k X Y) ≐
      vertical p l d k (mul p l l k C X) (mul p d d k B Y) :=
  (triangular_mul _ _ _ _ _ _ hp hn).eqTrans (vertical_eq _ _ _ _
    ((add_eq _ _ _ (.eqRefl _) (zero_mul_matrix _ _ _ _ hp)).eqTrans
      (add_zero hp (mul_lt _ _ _ _ _ hp))) (.eqRefl _))

theorem horizontal_action (k X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (a : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (b : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    Γ ⊢[PRAAx] mul p t N k (mul p t t N T (horizontal p t l M V)) (vertical p l d k X Y) ≐
      mul p t N k (mul p t N N (horizontal p t l M V) (diagonal p N l d C B))
        (vertical p l d k X Y) := by
  refine (mul_assoc _ _ _ _ _ _ _ hp).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (mul_horizontal_vertical _ _ _ _ hp hn hm)).eqTrans ?_)
  refine (mul_add _ _ _ _ _ _ hp).eqTrans (Prf.eqTrans ?_ ((mul_assoc _ _ _ _ _ _ _ hp).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (diagonal_mul _ _ _ _ _ hp hn)).eqTrans
      (mul_horizontal_vertical _ _ _ _ hp hn hm))).eqSymm)
  exact add_eq _ _ _
    ((mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans
      ((mul_eq _ _ _ _ a (.eqRefl _)).eqTrans (mul_assoc _ _ _ _ _ _ _ hp)))
    ((mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans
      ((mul_eq _ _ _ _ b (.eqRefl _)).eqTrans (mul_assoc _ _ _ _ _ _ _ hp)))

theorem intertwines_horizontal (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (a : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (b : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    Γ ⊢[PRAAx] mul p t t N T (horizontal p t l M V) ≐
      mul p t N N (horizontal p t l M V) (diagonal p N l d C B) := by
  have h := le_trans Common.one_le_two hp
  have e := horizontal_action N (upperPart p l d N (unit p N)) (lowerPart p l d N (unit p N)) h hn hm a b
  ipra_rw [vertical_parts h hn (unit_lt _ h)] at e using [subst_mul]
  exact (mul_unit hp (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans
    (e.eqTrans (mul_unit hp (mul_lt _ _ _ _ _ h)))

theorem intertwines_append (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k)))
    (a : Γ ⊢[PRAAx] mul p t t (d*k) T M ≐ mul p t (d*k) (d*k) M (copies p d k B))
    (b : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    Γ ⊢[PRAAx] mul p t t (d*succ k) T (horizontal p t (d*k) M V) ≐
      mul p t (d*succ k) (d*succ k) (horizontal p t (d*k) M V) (copies p d (succ k) B) :=
  (intertwines_horizontal hp (mul_succ _ _) hm a b).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (copies_append _ _ (le_trans Common.one_le_two hp) hd).eqSymm)

#print axioms intertwines_append

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
