import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovCoordinates

/-! Reading the last dual covector of a basis. A common
product of chain entries suffices for the comparison, even
when the individual entries use different representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lastDual (W : PTm 2) (U : PTm 3) (N L x s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 W (var 0) (Syn.shift x) ≐ inst3 U (Syn.shift L) (var 0) (Syn.shift s))

def sameProduct (d : PTm 2) (p L s u : PTm n) :=
  rem (ap2 (prodF d) L s) p ≐ rem (ap2 (prodF d) L u) p

ipra_subst lastDual [Syn.subst_shift,Syn.shift_subst,subst_inst3]
ipra_subst sameProduct

theorem read_dual (W v : PTm 2) (U : PTm 3) (N L x s y : PTm n)
    (k : Γ ⊢[PRAAx] lastDual W U N L x s) :
    Γ ⊢[PRAAx] dot W v N x y ≐ dot (rowB U) v N (pairT L s) y := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  ipra_rw [mixed_at, mixed_at (rowB U), row_at] using [subst_inst2,subst_inst3]
  exact congrMul (k.allOpen.wk.impE hi) (.eqRefl _)

theorem same_value (d : PTm 2) (p L s u t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (e : Γ ⊢[PRAAx] sameProduct d p L s u)
    (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] rem (expected d L t s) p ≐ rem (expected d L t u) p := by
  ipra_cases (lt_or_eq_of_le ht) as [before,last] with [hp,e]
  · exact congrAp2 remF ((early _ _ _ _ before).eqTrans (early _ _ _ _ before).eqSymm) (.eqRefl _)
  · ipra_rw [last] using [subst_expected]
    exact rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) e

theorem measured (U X Y : PTm 3) (W v b h d : PTm 2) (p N L z s x t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] columns X v p N L z)
    (k : Γ ⊢[PRAAx] basisData U X Y v b h d p N L z s)
    (w : Γ ⊢[PRAAx] lastDual W U N L x s) (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] rem (dot W v N x (pairT t z)) p ≐ rem (expected d L t s) p :=
  (congrAp2 remF (read_dual _ _ _ _ _ _ _ _ w) (.eqRefl _)).eqTrans
    (last_row _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn a k ht)

#print axioms measured
#print axioms same_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
