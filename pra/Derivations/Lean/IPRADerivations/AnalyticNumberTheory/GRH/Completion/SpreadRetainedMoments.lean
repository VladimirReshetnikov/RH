import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPythagoras
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramIsometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedRequest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadActionTests

/-! Certify the retained action using data solely on the original
translates. Only the identity translate enters the first moment.
The full reference budget uses the retained row count L. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same)
open SpreadMatrixCompression (energy subst_energy)
open SpreadGramError (error subst_error lost subst_lost pythagoras near)
open SpreadInducedAction (layout coisometry stable index operator compressed projected on_image budget_at)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslateBundle (image)
open SpreadAmbientPreimage (first subst_first)
open SpreadTranslatedUnitary (action subst_action)
open SpreadTranslatedMoment (budget subst_budget)
open SpreadActionTests (moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def losses (R Y D L M d A H h w : PTm n) :=
  (H ≐ h+h+w) ⋏ error (gram Y M d) D d (A*H) h ⋏
    positive (qsub (naturalPoint (d*w)) (energy (lost R Y L M d) M d))

ipra_subst losses

theorem first_of_losses (T S : PTm 3) (R D G L M d x y A H h w : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] coisometry R L M)
    (proj : Γ ⊢[PRAAx] image T S R G L M d x y)
    (e : Γ ⊢[PRAAx] losses R (translate S M d zero y) D L M d A H h w) :
    Γ ⊢[PRAAx] first T L d x A H := by
  change Γ ⊢[PRAAx] lt zero G at hg
  have hx : Γ ⊢[PRAAx] same (translate T L d zero x)
      (rightMap R (translate S M d zero y) L M d) L d := by
    ipra_elim proj at zero with [hg] using [image,subst_same,subst_translate,subst_rightMap]
  unfold losses at e
  ipra_rcases e as ⟨total,defect,bad⟩
  exact near _ _ _ _ _ _ _ _ _ _ (.andI total (.andI defect (.andI (pythagoras _ _ _ _ _ _ hr hx) bad)))

private theorem at_size (T : PTm 3) (p inv U : PTm 2) (G L d x A H : PTm n)
    (hg : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (a : Γ ⊢[PRAAx] action T p inv U G L d x)
    (e : Γ ⊢[PRAAx] first T L d x A H) (b : Γ ⊢[PRAAx] budget T G L d x A H L) :
    Γ ⊢[PRAAx] moments T p inv U L d x A H := by
  dsimp only [moments]
  ipra_rw [hg] using [subst_action,subst_budget,subst_first]
  exact .andI a (.andI e b)

theorem transfer (s r : PTm 1) (S : PTm 3) (p inv U : PTm 2) (R D G L M d x y A H h w : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y)
    (hx : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hy : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
    (hw : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (hs : Γ ⊢[PRAAx] stable U (gram R L M) G M y)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (loss : Γ ⊢[PRAAx] losses R (translate S M d zero y) D L M d A H h w)
    (ref : Γ ⊢[PRAAx] budget S G M d y A H L) :
    Γ ⊢[PRAAx] moments (compressed s r S) (index s p) (index s inv) (operator s r U) L d x A H := by
  have hg := le_congr (.eqRefl _) hx (Common.one_le_succ _)
  exact at_size _ _ _ _ _ _ _ _ _ _ hx
    (on_image s r S p inv U R G L M d x y e hr hs act)
    (first_of_losses _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hr (projected s r S R G L M d x y e) loss)
    (budget_at s r S p inv U R G L M d x y e hx hy hw hd hr hs act A H L ref)

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest
