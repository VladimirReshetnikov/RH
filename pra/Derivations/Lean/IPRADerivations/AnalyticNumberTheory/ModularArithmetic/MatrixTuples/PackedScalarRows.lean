import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnRead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExtendedColumn

/-! # Scalar matrices indexed by a row

Each digit a stores a row of the scalar matrix T(a). Scaling this
row on the right by T(b) corresponds to multiplying T(a) by T(b).
The transpose appears because the digit is stored as a column. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d j k a b z : PTm n} {T : PTm 2}

def scalarRow (T : PTm 2) (p d z a b : PTm n) :=
  inst2 T (add p d one a b) z ≐ add p d d (inst2 T a z) (inst2 T b z) ⋏
  inst2 T (mul p d d one (transpose p d d (inst2 T b z)) a) z ≐
    mul p d d d (inst2 T a z) (inst2 T b z)

def scalarRowAt (T : PTm 2) (p d z a : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⟶
    scalarRow T (Syn.shift p) (Syn.shift d) (Syn.shift z) (Syn.shift a) (var 0))

def scalarRows (T : PTm 2) (p d z : PTm n) :=
  inst2 T zero z ≐ zero ⋏
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⟶
    scalarRowAt T (Syn.shift p) (Syn.shift d) (Syn.shift z) (var 0))

ipra_subst scalarRow [subst_inst2,subst_add,subst_mul,subst_transpose]
ipra_subst scalarRowAt [Syn.shift_subst,Syn.subst_shift,subst_scalarRow]
ipra_subst scalarRows [Syn.shift_subst,Syn.subst_shift,subst_scalarRowAt,subst_inst2]

theorem scalarRows_at (h : Γ ⊢[PRAAx] scalarRows T p d z)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] scalarRow T p d z a b := by
  have e : Γ ⊢[PRAAx] scalarRowAt T p d z a := by
    have s := h.andE₂
    ipra_elim s at a with [ha] using [subst_scalarRowAt]
  unfold scalarRowAt at e
  ipra_elim e at b with [hb] using [subst_scalarRow]

theorem scalar_column_add (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) (hk : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] inst2 T (column p d (add p d j A B) k) z ≐
      add p d d (inst2 T (column p d A k) z) (inst2 T (column p d B k) z) :=
  (congrInst2 _ (column_add d A B hp hk) (.eqRefl _)).eqTrans
    (scalarRows_at h (column_lt _ _ _ hp) (column_lt _ _ _ hp)).andE₁

theorem scalar_column_scaled (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] scalarRows T p d z) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hk : Γ ⊢[PRAAx] lt k (m+j)) :
    Γ ⊢[PRAAx] inst2 T (column p d (scaled p m d j (inst2 T a z) A) k) z ≐
      mul p d d d (inst2 T (column p d A k) z) (inst2 T a z) :=
  (congrInst2 _ (column_mul _ _ _ _ hp hk) (.eqRefl _)).eqTrans
    (scalarRows_at h (column_lt _ _ _ hp) ha).andE₂

#print axioms scalar_column_add
#print axioms scalar_column_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
