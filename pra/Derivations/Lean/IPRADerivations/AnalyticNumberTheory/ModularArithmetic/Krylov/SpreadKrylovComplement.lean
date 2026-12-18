import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovReadback

/-! Recover the complementary columns. Their middle and upper
chain entries vanish, while the two remaining parts were
stored at opposite ends of the extra panel. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroBlock (U : PTm 3) (p N L r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift L) (var 0) ⟶
    clearFrom (colB U) (Syn.shift p) (Syn.shift L) (Syn.shift r) (pairT (var 0) (Syn.shift x)))

ipra_subst zeroBlock [Syn.subst_shift,Syn.shift_subst]

theorem block_at (U : PTm 3) (p N L r x i j : PTm n)
    (z : Γ ⊢[PRAAx] zeroBlock U p N L r x)
    (lo : Γ ⊢[PRAAx] le r i) (hi : Γ ⊢[PRAAx] le i L)
    (hj : Γ ⊢[PRAAx] lt j N) (late : Γ ⊢[PRAAx] lt L j) :
    Γ ⊢[PRAAx] rem (inst3 U i j x) p ≐ zero := by
  have col : Γ ⊢[PRAAx] clearFrom (colB U) p L r (pairT j x) := by
    ipra_elim z at j with [hj,late] using [zeroBlock,subst_clearFrom]
  exact (congrAp2 remF (col_at _ _ _ _).eqSymm (.eqRefl _)).eqTrans (cleared _ _ _ _ _ _ col lo hi)

theorem complement_at (U : PTm 3) (b : PTm 2) (p r k x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ (r+r)+k))
    (hj : Γ ⊢[PRAAx] lt j (succ (r+r)+k)) (late : Γ ⊢[PRAAx] lt (r+r) j)
    (z : Γ ⊢[PRAAx] zeroBlock U p (succ (r+r)+k) (r+r) r x)
    (w : Γ ⊢[PRAAx] zeroBlock U p (succ (r+r)+k) (r+r) r y)
    (e : Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y) :
    Γ ⊢[PRAAx] rem (inst3 U i j x) p ≐ rem (inst3 U i j y) p := by
  have a := slot _ _ _ late hj
  ipra_cases (lt_or_le i r) as [low,mid] with [hp,hi,hj,late,z,w,e,a]
  · have u := low_cell _ _ _ _ _ _ _ _ _ hp a low e
    ipra_rw [← eq_add_of_le late] at u using [subst_inst3]
    exact u
  · ipra_cases (lt_or_le (r+r) i) as [high,chain] with [hp,hi,hj,late,z,w,e,a,mid]
    · have u := high_cell _ _ _ _ _ _ _ _ _ hp a high hi e
      ipra_rw [← eq_add_of_le late] at u using [subst_inst3]
      exact u
    · exact (block_at _ _ _ _ _ _ _ _ z mid chain hj late).eqTrans
        (block_at _ _ _ _ _ _ _ _ w mid chain hj late).eqSymm

theorem complement (U : PTm 3) (b : PTm 2) (p r k x y i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ (r+r)+k))
    (z : Γ ⊢[PRAAx] zeroBlock U p (succ (r+r)+k) (r+r) r x)
    (w : Γ ⊢[PRAAx] zeroBlock U p (succ (r+r)+k) (r+r) r y)
    (e : Γ ⊢[PRAAx] record U b p r k x ≐ record U b p r k y) :
    Γ ⊢[PRAAx] afterEq (rowB U) p (succ (r+r)+k) (r+r) (pairT i x) (pairT i y) := by
  unfold afterEq
  ipra_enter [hj,late] with [hp,hi,z,w,e] using [subst_zeroBlock,subst_record]
  ipra_rw [row_at,row_at] using [subst_inst3,subst_inst2]
  exact complement_at _ _ _ _ _ _ _ _ _ hp hi hj late z w (unpack _ _ _ _ _ _ _ hp e).andE₁

#print axioms complement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
