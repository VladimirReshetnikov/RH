import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridPrecision

/-! Bounded search for the first coefficient at which the required precision fails. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (f g : PTm 2) (p k N x y i : PTm n) :=
  eqb (rem (inst2 f i x) (pw p (depth k N (succ i))))
    (rem (inst2 g i y) (pw p (depth k N (succ i))))
ipra_subst test [subst_depth,subst_eqb,subst_inst2]

def data (p k N x y : PTm n) := pairT (pairT p k) (pairT N (pairT x y))

def check (f g : PTm 2) : PTm 2 :=
  let z := var (n := 2) 1
  test f g (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z))
    (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (var 0)

def first (f g : PTm 2) (p k N x y : PTm n) :=
  Search.mu (check f g) N (data p k N x y)
ipra_subst first [Search.mu,data]

theorem check_at (f g : PTm 2) (p k N x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (check f g) i (data p k N x y) ≐ test f g p k N x y i := by
  ipra_eval [check,data,subst_test]

theorem earlier (f g : PTm 2) (p k N x y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (first f g p k N x y)) :
    Γ ⊢[PRAAx] rem (inst2 f i x) (pw p (depth k N (succ i))) ≐
      rem (inst2 g i y) (pw p (depth k N (succ i))) := by
  ipra_cases (eq_or_ne (rem (inst2 f i x) (pw p (depth k N (succ i))))
    (rem (inst2 g i y) (pw p (depth k N (succ i))))) as [ok,bad] with [hi]
  · exact ok
  · exact ((Search.search_minimal (f := check f g) hi).impE
      ((check_at f g p k N x y i).eqTrans (eqb_of_ne bad))).botE _

#print axioms check_at
#print axioms earlier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
