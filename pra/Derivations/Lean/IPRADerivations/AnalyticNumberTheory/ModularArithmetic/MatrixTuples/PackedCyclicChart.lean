import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCommutant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarRows

/-! # Scalar operations in the first-row chart of a cyclic matrix

Once a commuting matrix has been found for each first row, the
companion recurrence identifies it uniquely. This forces both
scalar laws without any separate computation of structure constants. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d B A a b z : PTm n} {T : PTm 2}

def representsRow (p d B a A : PTm n) :=
  lt A (size p d d) ⋏ commutes p d B A ⋏ row p d d A zero ≐ a

def rowChart (T : PTm 2) (p d B z : PTm n) :=
  companion p d B ⋏
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⟶
    representsRow (Syn.shift p) (Syn.shift d) (Syn.shift B) (var 0) (inst2 T (var 0) (Syn.shift z)))

ipra_subst representsRow [subst_size,subst_commutes,subst_row]
ipra_subst rowChart [Syn.shift_subst,Syn.subst_shift,subst_companion,subst_representsRow,subst_inst2]

theorem rowChart_at (h : Γ ⊢[PRAAx] rowChart T p d B z) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] representsRow p d B a (inst2 T a z) := by
  have e := h.andE₂
  ipra_elim e at a with [ha] using [subst_representsRow,subst_inst2]

theorem rowChart_decode (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] rowChart T p d B z)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (hc : Γ ⊢[PRAAx] commutes p d B A) :
    Γ ⊢[PRAAx] inst2 T (row p d d A zero) z ≐ A := by
  have a := rowChart_at h (row_lt d d A zero hp)
  exact companion_unique hp h.andE₁ a.andE₁ ha a.andE₂.andE₁ hc a.andE₂.andE₂

theorem rowChart_read (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] rowChart T p d B z)
    (e : Γ ⊢[PRAAx] representsRow p d B a A) :
    Γ ⊢[PRAAx] inst2 T a z ≐ A :=
  (congrInst2 _ e.andE₂.andE₂.eqSymm (.eqRefl _)).eqTrans
    (rowChart_decode hp h e.andE₁ e.andE₂.andE₁)

theorem rowChart_laws (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] scalarRow T p d z a b := by
  have f := (rowChart_at h ha).andE₂
  have g := (rowChart_at h hb).andE₂
  refine .andI (rowChart_read hp h (.andI (add_lt _ _ _ _ hp)
    (.andI (commutes_add hp f.andE₁ g.andE₁) ?_))) (rowChart_read hp h
      (.andI (mul_lt _ _ _ _ _ hp) (.andI (commutes_mul hp f.andE₁ g.andE₁) ?_)))
  · exact (row_add _ _ _ hp hd).eqTrans (add_eq _ _ _ f.andE₂ g.andE₂)
  exact (row_mul _ _ _ _ hp hd).eqTrans (mul_eq _ _ _ _ (.eqRefl _) f.andE₂)

theorem scalarRows_of_chart (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] scalarRows T p d z := by
  refine .andI (rowChart_read hp h (.andI (zero_lt _ _ hp)
    (.andI (commutes_zero _ _ hp) (row_zero _ hp hd)))) ?_
  unfold scalarRowAt
  ipra_enter [ha,hb] with [hp,hd,h] using [subst_rowChart,subst_scalarRow]
  exact rowChart_laws hp hd h ha hb

#print axioms rowChart_decode
#print axioms scalarRows_of_chart

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
