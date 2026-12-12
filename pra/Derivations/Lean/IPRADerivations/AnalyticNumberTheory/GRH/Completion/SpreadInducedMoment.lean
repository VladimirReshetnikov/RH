import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCompressedMoment

/-! Pay the compressed second moment using only the full action,
stability of the subspace, and the full reference correlations.
Denominators of the full and retained tables are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction

open_ipra
open SpreadGreedyStack (target)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedUnitary (action)
open SpreadTranslatedTable (reference)
open SpreadTranslatedArray (coordinates cost)
open SpreadTranslatedMoment (budget limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s r : PTm 1) (S : PTm 3) (p inv U : PTm 2) (R G L M d x y : PTm n)
  (e : Γ ⊢[PRAAx] layout s r R L M d x y)
  (hG : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hG' : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
  (hy : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hd : Γ ⊢[PRAAx] le one d)
  (hr : Γ ⊢[PRAAx] coisometry R L M)
  (hc : Γ ⊢[PRAAx] stable U (gram R L M) G M y)
  (a : Γ ⊢[PRAAx] action S p inv U G M d y)

include e hG hG' hy hd hr hc a

theorem budget_at (A H D : PTm n) (bound : Γ ⊢[PRAAx] budget S G M d y A H D) :
    Γ ⊢[PRAAx] budget (compressed s r S) G L d x A H D :=
  SpreadCompressedMoment.inherit_budget _ S _ _ _ p inv U R G L M d x y A H D
    hG e.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂ hG' e.andE₂.andE₂.andE₂.andE₁ hy hd
    (projection R L M hr) (projected s r S R G L M d x y e)
    (on_image s r S p inv U R G L M d x y e hr hc a) a bound

theorem paid (A H : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (bound : Γ ⊢[PRAAx] budget S G M d y A H L) :
    let T := compressed s r S
    let D := cost T G L d x
    Γ ⊢[PRAAx] le (L*ap2 (sumF (reference (coordinates T))) (d*(G*d)) x) (limit G d A (D*D*H)) :=
  SpreadTranslatedMoment.unscaled _ G L d x A H hG e.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₂ hd hL
    (budget_at s r S p inv U R G L M d x y e hG hG' hy hd hr hc a A H L bound)

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction
