import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStrictCell

/-! One primitive recursive precision request for all quotient
contributions of a rectangular matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossStrictCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalCrossStrictCell (charge subst_charge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pack (P d F m R s : PTm n) := pairT (pairT P d) (pairT (pairT F m) (pairT R s))

def inner : PTm 2 :=
  let x := fstT (var 1)
  let t := sndT (var 1)
  charge (cell (fstT (fstT x)) t (var 0)) (sndT (fstT x))
    (fstT (fstT (sndT x))) (sndT (fstT (sndT x))) (fstT (sndT (sndT x))) (sndT (sndT (sndT x)))

def row (x k t : PTm n) := finiteMaximum inner k (pairT x t)
def outer : PTm 2 := row (fstT (var 1)) (sndT (var 1)) (var 0)
def cost (P d h F m R s k : PTm n) := finiteMaximum outer h (pairT (pack P d F m R s) k)
def allowance (P d h F m R N s k B D : PTm n) :=
  N*cost P d h F m R s k*(pw B s+pw D s)

ipra_subst pack
ipra_subst row [subst_finiteMaximum]
ipra_subst cost [subst_finiteMaximum,subst_pack]
ipra_subst allowance [subst_cost]

theorem below (P d h F m R s k i t : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] le (charge (cell P t i) d F m R s) (cost P d h F m R s k) := by
  let x := pack P d F m R s
  have a := fst_pair (Γ := Γ) (pairT (pairT P d) (pairT (pairT F m) (pairT R s))) t
  apply le_trans (b := row x k t)
  · refine le_congr ?_ (.eqRefl _) (finiteMaximum_at inner (x := pairT x t) hi)
    ipra_congr (charge (cell (var 0) (var 1) (var 2)) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [a.fstE.fstE,snd_pair x t,.eqRefl i,a.fstE.sndE,
        a.sndE.fstE.fstE,a.sndE.fstE.sndE,a.sndE.sndE.fstE,a.sndE.sndE.sndE]
      using [inst2,inner,subst_charge,subst_cell,x,pack]
  · refine le_congr ?_ (.eqRefl _) (finiteMaximum_at outer (x := pairT x k) ht)
    ipra_congr (row (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair x k,snd_pair x k,.eqRefl t] using [inst2,outer,subst_row]

theorem budget (P d h F m R N L s k i t B D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (ht : Γ ⊢[PRAAx] lt t h)
    (room : Γ ⊢[PRAAx] le (allowance P d h F m R N s k B D) L) :
    Γ ⊢[PRAAx] le (N*charge (cell P t i) d F m R s*pw B s) L ⋏
      le (N*charge (cell P t i) d F m R s*pw D s) L := by
  have priced := mul_le_mul_left N (below P d h F m R s k i t hi ht)
  have both := le_trans (mul_le_mul_right (pw B s+pw D s) priced) room
  exact .andI (le_trans (mul_le_mul_left _ (le_add_right _ _)) both)
    (le_trans (mul_le_mul_left _ (le_add_left _ _)) both)

#print axioms budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossStrictCost
