import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramDeviation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRetainedMoments

/-! Three scalar estimates on the original translates. The scale
is computed from the two loss allowances. Both the normalized
error and the discarded table are computed from the identity
translate, so no auxiliary matrix witnesses are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive subst_positive)
open SpreadRestrictedTranslate (input)
open SpreadMatrixCompression (energy subst_energy)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadGramError (lost subst_lost deviation subst_deviation error_of_energy)
open SpreadTranslatedTable (translate subst_translate)
open SpreadInducedAction (coisometry subst_coisometry stable subst_stable index operator)
open SpreadTranslatedUnitary (action subst_action)
open SpreadTranslatedMoment (budget subst_budget)
open SpreadActionTests (moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def estimates (S : PTm 3) (R G L M d y A h w : PTm n) :=
  let Y := translate S M d zero y
  let H := h+h+w
  let D := deviation (gram Y M d) d (A*H) (h+h)
  positive (qsub (naturalPoint d) (energy D d d)) ⋏
    positive (qsub (naturalPoint (d*w)) (energy (lost R Y L M d) M d)) ⋏
    budget S G M d y A H L

ipra_subst estimates

def tests (S : PTm 3) (p inv U : PTm 2) (R G L M d y A h w : PTm n) :=
  le one h ⋏ coisometry R L M ⋏ stable U (gram R L M) G M y ⋏
    action S p inv U G M d y ⋏ estimates S R G L M d y A h w

ipra_subst tests

theorem verify (S : PTm 3) (p inv U : PTm 2) (R a L M c z f u A h w : PTm n)
    (hc : Γ ⊢[PRAAx] le one c)
    (e : Γ ⊢[PRAAx] tests S p inv U R (succ a) L M (c*pw (succ z) f) (input a M c z f u) A h w) :
    Γ ⊢[PRAAx] moments (retained S) (index original p) (index original inv) (operator original rows U)
      L (c*pw (succ z) f) (request R a L M c z f u) A (h+h+w) := by
  unfold tests at e
  ipra_rcases e as ⟨hh,hr,hs,act,obs⟩
  dsimp only [estimates] at obs
  ipra_rcases obs as ⟨small,bad,ref⟩
  ipra_rcases keys (Γ := Γ) R a L M c z f u as ⟨layout,hx,hy,hw⟩
  have hd : Γ ⊢[PRAAx] le one (c*pw (succ z) f) := by ipra_pos with [hc]
  have ht : Γ ⊢[PRAAx] le one (h+h) := by ipra_pos with [hh]
  have defect := error_of_energy _ _ _ _ _ ht small
  exact transfer original rows S p inv U R _ (succ a) L M _ _ _ A _ h w
    layout hx hy hw hd hr hs act (.andI (.eqRefl _) (.andI defect bad)) ref

#print axioms verify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest
