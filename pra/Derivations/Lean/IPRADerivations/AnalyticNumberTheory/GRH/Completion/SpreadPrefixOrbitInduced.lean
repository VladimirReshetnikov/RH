import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitRequirements
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadOriginalMoments

/-! The original translate tests imply the prefix moments for arbitrary readers of the projection and the embedded datum. No special packing of tensor parameters is required. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadActionTests (moments)
open SpreadGramError (error_of_energy)
open SpreadInducedAction (layout compressed index operator)
open SpreadInducedRequest (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained (s r : PTm 1) (S : PTm 3) (p inv U : PTm 2)
    (R G L M d x y A h w : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y)
    (hx : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hy : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
    (hw : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hd : Γ ⊢[PRAAx] le one d)
    (a : Γ ⊢[PRAAx] SpreadInducedRequest.tests S p inv U R G L M d y A h w) :
    Γ ⊢[PRAAx] moments (compressed s r S) (index s p) (index s inv) (operator s r U)
      L d x A (h+h+w) := by
  unfold SpreadInducedRequest.tests at a
  ipra_rcases a as ⟨hh,hr,hs,act,obs⟩
  dsimp only [SpreadInducedRequest.estimates] at obs
  ipra_rcases obs as ⟨small,bad,ref⟩
  have ht : Γ ⊢[PRAAx] le one (h+h) := le_trans hh (le_add_right _ _)
  have defect := error_of_energy _ _ _ _ _ ht small
  exact transfer s r S p inv U R _ G L M d x y A _ h w
    e hx hy hw hd hr hs act (.andI (.eqRefl _) (.andI defect bad)) ref

#print axioms retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
