import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenRounding

/-! Select the i-th good tuple, multiply its unit counts
and divide the group order by the staircase and that product.
The ceiling is exact whenever the character degree formula holds. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open SpreadSingular (size)
open Labels (accept)
open Labels.Tuples (base subst_base occurs good)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tuple (K : PTm 2) (s z i : PTm n) :=
  sel (occurs accept K) i (pw (base accept z) s) (pairT s z)

ipra_subst tuple [sel,wit,subst_base]

theorem tuple_at (K : PTm 2) (s z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (good accept K s z)) :
    let u := tuple K s z i
    Γ ⊢[PRAAx] lt u (pw (base accept z) s) ⋏
      neg (inst2 (occurs accept K) u (pairT s z) ≐ zero) ⋏
      size (occurs accept K) u (pairT s z) ≐ i :=
  sel_spec (occurs accept K) hi

def args (p N s z : PTm n) := pairT (parameters p N s) z
def degree (K : PTm 2) (p N s z i : PTm n) :=
  rounded (survivors p N s) (pw (staircase p N) s*denominator p N s z (tuple K s z i))
def table (K : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  degree K (fstT a) (fstT (sndT a)) (sndT (sndT a)) (sndT (var 1)) (var 0)

ipra_subst args
ipra_subst degree

theorem table_at (K : PTm 2) (p N s z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (table K) i (args p N s z) ≐ degree K p N s z i := by
  ipra_eval [table,args,parameters,subst_degree]

theorem degree_formula (K : PTm 2) (p N s z i t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] survivors p N s ≐
      pw (staircase p N) s*denominator p N s z (tuple K s z i)*t) :
    Γ ⊢[PRAAx] degree K p N s z i ≐ t :=
  rounded_exact _ _ _ (Common.one_le_mul _ _
    (pw_one_le (square p N (le_trans Common.one_le_two hp)).andE₁ s)
    (bounds p N s z _ hp hn).andE₁) h

theorem table_bound (K : PTm 2) (p N s z j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] degrees (table K) j (args p N s z) (survivors p N s)
      (pw (staircase p N) s) (pw (pw p N) s) := by
  unfold degrees
  ipra_enter [_hi] with [hp,hn] using [subst_args,subst_survivors,subst_staircase]
  ipra_rw [table_at] using [subst_degree]
  exact rounded_bound _ _ _ _ (pw_one_le (square _ _ (le_trans Common.one_le_two hp)).andE₁ _)
    (bounds _ _ _ _ _ hp hn)

#print axioms tuple_at
#print axioms table_at
#print axioms degree_formula
#print axioms table_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
