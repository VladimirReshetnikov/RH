import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathInner

/-! Record the unconditional product row at each choice index. A live
source pick has passed both the walk gate and the inner path gate, so
it identifies the row for every replacement table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def pathRows : PTm 3 :=
  let x := sndT (sndT (var 2))
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let R := sndT (fstT (var 2))
  let v := fstT (sndT (var 2))
  pathWeight (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (sndT x)
    (jumpSize R v (var 0)) (var 1)

theorem path_row_at (p N A J B m R v j t : PTm n) :
    Γ ⊢[PRAAx] inst3 pathRows j t (xiWalk p N A J B m R v) ≐
      pathWeight p N A J B (repeatedCount p J m) (jumpSize R v j) t := by
  ipra_eval [pathRows,xiWalk,walkData,xiRowsData,xiData,subst_pathWeight,subst_jumpSize]

theorem path_pick_at (p N A J B m R v i u X Y j : PTm n)
    (nz : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let t := digit (xiChoices p N J m) u j
    let x := xiWalk p N X J Y m R v
    Γ ⊢[PRAAx] inst3 (walkMatrix xiRows) j t x ≐ inst3 pathRows j t x := by
  intro t x
  have live := xi_pick_jump p N A J B m R v i u j nz hj
  refine (walk_matrix_at xiRows N R v j t (xiRowsData p N X J Y m)).eqTrans
    ((keep_jump _ _ _ _ _ live.andE₁).eqTrans ?_)
  refine (xi_rows_at p N X J Y m (jumpSize R v j) t).eqTrans ?_
  exact (path_weight_at _ _ _ _ _ _ _ _ X Y live.andE₂.andE₂).eqTrans
    (path_row_at _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms path_row_at
#print axioms path_pick_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
