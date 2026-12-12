import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorCode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyStack

/-! The actual projector programs at an arbitrary greedy history.
The two integer channels and their denominator are calculated from
the same stack used by the pivot-rank score. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadStackProjector

open_ipra
open SpreadGreedyStack (target domain subst_target subst_domain rankBody read_rank)
open SpreadTranslateStack (stack subst_stack width subst_width spanRank subst_spanRank shape_stack)
open SpreadProjectorGram (Projector size subst_size)
open SpreadProjectorCode (program cost subst_cost funded cleared size_at)
open SpreadProjectorSize (onto subst_onto clears subst_clears)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3)

def tableAt (h v s y : PTm n) :=
  onto (stack T h v s y) v (width h s)

ipra_subst tableAt

def body : PTm 2 :=
  tableAt T (fstT (var 1)) (var 0) (domain (sndT (var 1))) (sndT (var 1))

def coefficients : Projector := program (body T)

def scale : PTm 2 :=
  let y := var 1
  cost (tableAt T (var 0) (target y) (domain y) y) (target y)

theorem read (h v s y : PTm n) (hs : Γ ⊢[PRAAx] domain y ≐ s) :
    Γ ⊢[PRAAx] inst2 (body T) v (pairT h y) ≐ tableAt T h v s y := by
  simp only [inst2,body,subst_tableAt,subst_domain,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair h y,snd_pair h y,hs] using [subst_tableAt,subst_domain]

theorem scale_at (h v s y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s) :
    Γ ⊢[PRAAx] inst2 (scale T) h y ≐ cost (tableAt T h v s y) v := by
  simp only [inst2,scale,subst_cost,subst_tableAt,subst_domain,subst_target,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [hv,hs] using [subst_cost,subst_tableAt]

theorem projection (h v s N y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s) :
    Γ ⊢[PRAAx] clears (coefficients T) (tableAt T h v s y) v N (pairT h y) (inst2 (scale T) h y) := by
  ipra_rw [scale_at T h v s y hv hs] using [subst_clears]
  exact cleared (body T) _ _ N _ (read T h v s y hs)

theorem paid (h v s N y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s) (hV : Γ ⊢[PRAAx] le one v) :
    let D := inst2 (scale T) h y
    let r := inst2 (rankBody T) h y
    Γ ⊢[PRAAx] le one D ⋏ le (size (coefficients T) v N (pairT h y)) (D*D*r) := by
  dsimp only
  rw [read_rank]
  ipra_rw [scale_at T h v s y hv hs,hv,hs] using [subst_spanRank]
  exact .andI (funded _ _) (le_congr (.eqRefl _) (size_at (body T) _ _ _ N _ (read T h v s y hs)
    (shape_stack T h v s y) hV) (le_refl _))

#print axioms paid
#print axioms projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadStackProjector
