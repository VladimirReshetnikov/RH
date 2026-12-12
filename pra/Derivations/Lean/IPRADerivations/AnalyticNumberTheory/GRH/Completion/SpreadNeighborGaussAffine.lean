import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStationary

/-! Read the differences as cells indexed by (point,shift). A pair
F−G can model the scaled affine character in each such cell. Both
its mean and its agreement with the quadratic product may have an
error. This avoids requiring exact cancellation of rational roots. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def four (A B C D : PTm 3) :=
  addBody (addBody (colB A) (colB B)) (addBody (colB C) (colB D))

def positive (T : PTm 2) (Z : Panel) :=
  four (product T Z.P Z.P) (product T Z.M Z.M) (product T Z.R Z.R) (product T Z.S Z.S)

def negative (T : PTm 2) (Z : Panel) :=
  four (product T Z.P Z.M) (product T Z.M Z.P) (product T Z.R Z.S) (product T Z.S Z.R)

theorem four_sum (A B C D : PTm 3) (N h x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (four A B C D)) N (pairT h x) ≐
      inst2 (addBody (addBody (pB A) (pB B)) (addBody (pB C) (pB D))) h (pairT N x) := by
  rw [inst2_addBody,inst2_addBody,inst2_addBody]
  refine (sum_add _ _ _ _).eqTrans (congrAdd ?_ ?_)
  · exact (sum_add _ _ _ _).eqTrans (congrAdd (pB_at _ _ _ _).eqSymm (pB_at _ _ _ _).eqSymm)
  · exact (sum_add _ _ _ _).eqTrans (congrAdd (pB_at _ _ _ _).eqSymm (pB_at _ _ _ _).eqSymm)

def fit (P M F G : PTm 2) (N y b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 P (var 0) (Syn.shift y)+inst2 G (var 0) (Syn.shift y))
      (inst2 M (var 0) (Syn.shift y)+inst2 F (var 0) (Syn.shift y)+Syn.shift b))

ipra_subst fit [Syn.subst_shift,Syn.shift_subst]

theorem accumulate (P M F G : PTm 2) (N y b : PTm n)
    (h : Γ ⊢[PRAAx] fit P M F G N y b) :
    Γ ⊢[PRAAx] le (ap2 (sumF P) N y+ap2 (sumF G) N y)
      (ap2 (sumF M) N y+ap2 (sumF F) N y+N*b) := by
  ipra_sum_lin on N [hi]
  exact h.allOpen.wk.impE hi

def affine (T E F G : PTm 2) (Z : Panel) (N x W b e : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let y := pairT (var 0) (Syn.shift x)
    fit (positive T Z) (negative T Z) F G (Syn.shift N) y (Syn.shift b) ⋏
    le (ap2 (sumF F) (Syn.shift N) y) (ap2 (sumF G) (Syn.shift N) y+
      Syn.shift N*Syn.shift W*Syn.shift W*inst2 E (var 0) (Syn.shift x)+Syn.shift e))

ipra_subst affine [subst_fit,Syn.subst_shift,Syn.shift_subst]

theorem affine_row (T E F G : PTm 2) (Z : Panel) (N x h W b e : PTm n)
    (cells : Γ ⊢[PRAAx] fit (positive T Z) (negative T Z) F G N (pairT h x) b)
    (mean : Γ ⊢[PRAAx] le (ap2 (sumF F) N (pairT h x))
      (ap2 (sumF G) N (pairT h x)+N*W*W*inst2 E h x+e)) :
    Γ ⊢[PRAAx] le (inst2 (diagonal T Z) h (pairT N x))
      (inst2 (off T Z) h (pairT N x)+N*W*W*inst2 E h x+(N*b+e)) := by
  have u := accumulate _ _ _ _ _ _ _ cells
  refine le_congr (four_sum (product T Z.P Z.P) (product T Z.M Z.M)
    (product T Z.R Z.R) (product T Z.S Z.S) N h x)
    (congrAdd (congrAdd (four_sum (product T Z.P Z.M) (product T Z.M Z.P)
      (product T Z.R Z.S) (product T Z.S Z.R) N h x) (.eqRefl _)) (.eqRefl _)) ?_
  unfold positive negative at u
  ipra_le sl u+sl mean

theorem affine_bound (T E F G : PTm 2) (Z : Panel) (N x W b e : PTm n)
    (h : Γ ⊢[PRAAx] affine T E F G Z N x W b e) :
    Γ ⊢[PRAAx] derivative T E Z N x W (N*b+e) := by
  unfold derivative
  ipra_enter [hi]
  have u := h.allOpen.wk.impE hi
  exact affine_row T E F G Z _ _ _ _ _ _ u.andE₁ u.andE₂

#print axioms affine_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
