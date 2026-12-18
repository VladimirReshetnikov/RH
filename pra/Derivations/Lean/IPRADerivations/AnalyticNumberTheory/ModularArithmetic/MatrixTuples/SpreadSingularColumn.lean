import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularEnumeration

/-! Read each column of a tuple as one vector word. Its digits
already lie below the radix, even for unbounded tuple inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnBody : PTm 2 :=
  let a := fstT (var 1)
  cell (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (var 0) (sndT (var 1))

def column (p N w l j : PTm n) := word columnBody p N (rowData p N w l j)

ipra_subst column

theorem column_at (p N w l i j : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody i (rowData p N w l j) ≐ cell p N w l i j := by
  unfold rowData args
  ipra_eval [columnBody,subst_cell]

theorem column_lt (p N w l j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (column p N w l j) (pw p N) := below _ _ _ _ hp

theorem column_digit (p N w l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit p (column p N w l j) i ≐ cell p N w l i j := by
  refine (read_word _ _ _ _ _ hp hi).eqTrans
    ((congrAp2 remF (column_at _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂

theorem two_le_base (p N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx] le two (base p N) := by
  ipra_rw [Common.pos_of_one_le hn] using [subst_base]
  exact base_large _ _ hp

#print axioms column_digit
#print axioms two_le_base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
