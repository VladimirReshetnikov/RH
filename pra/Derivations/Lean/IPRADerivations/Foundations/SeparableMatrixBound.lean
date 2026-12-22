import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.BinderTactics

/-! # Sum a pointwise inequality against a separable majorant

A product of a row weight and a column weight contributes just
the product of their sums. The two scales can be zero, and
neither side of the rectangle is required to be nonempty. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.Foundations.SeparableMatrixBound

open_ipra
variable {k : ℕ} {Γ : List (Fm PTm k)}

def byColumns (f : PTm 3) (Q r x : PTm k) :=
  ap2 (sumF (pB f)) r (pairT Q x)

ipra_subst byColumns

/-- The four matrices can have unrelated parameters. Only the
shape and the coefficients of the inequality are shared. -/
def columnBound (f g h i : PTm 3) (v w : PTm 2) (Q a b x y z t u l j : PTm k) : Fm PTm k :=
  let cell := fun (m : PTm 3) (e : PTm k) =>
    inst2 (colB m) (var 0) (pairT (Syn.shift j) (Syn.shift e))
  .all (lt (var 0) (Syn.shift Q) ⟶
    le (Syn.shift a*(cell f x + cell g y) + Syn.shift b*cell h z)
      (Syn.shift b*inst2 v (Syn.shift j) (Syn.shift u)*inst2 w (var 0) (Syn.shift l) +
        Syn.shift a*cell i t))

ipra_subst columnBound [Syn.subst_shift,Syn.shift_subst,subst_inst2]

theorem column_sum (f g h i : PTm 3) (v w : PTm 2) (Q a b x y z t u l j : PTm k)
    (hcell : Γ ⊢[PRAAx] columnBound f g h i v w Q a b x y z t u l j) :
    Γ ⊢[PRAAx] le
      (a*(inst2 (pB f) j (pairT Q x) + inst2 (pB g) j (pairT Q y)) + b*inst2 (pB h) j (pairT Q z))
      (b*inst2 v j u*ap2 (sumF w) Q l + a*inst2 (pB i) j (pairT Q t)) := by
  ipra_rw [pB_at,pB_at,pB_at,pB_at]
  ipra_sum_lin on Q [hs] using [subst_inst2]
  exact hcell.allOpen.wk.impE hs

theorem matrix_sum (f g h i : PTm 3) (v w : PTm 2) (Q r a b x y z t u l : PTm k)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      columnBound f g h i v w (Syn.shift Q) (Syn.shift a) (Syn.shift b) (Syn.shift x)
        (Syn.shift y) (Syn.shift z) (Syn.shift t) (Syn.shift u) (Syn.shift l) (var 0))) :
    Γ ⊢[PRAAx] le
      (a*(byColumns f Q r x + byColumns g Q r y) + b*byColumns h Q r z)
      (b*ap2 (sumF v) r u*ap2 (sumF w) Q l + a*byColumns i Q r t) := by
  unfold byColumns
  ipra_sum_lin on r [hj] using [subst_ap2]
  exact column_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rows.allOpen.wk.impE hj)

#print axioms column_sum
#print axioms matrix_sum

end LeanProofs.IPRA.Foundations.SeparableMatrixBound
