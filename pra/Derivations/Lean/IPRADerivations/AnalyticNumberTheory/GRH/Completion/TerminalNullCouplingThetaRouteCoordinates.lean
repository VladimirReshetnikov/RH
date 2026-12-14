import IPRADerivations.Foundations.QuotientCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGramRoute

/-! Recover the site and local coordinates of a routed variable.
The source bound gives positive block width even when no positivity
assumptions on the dimensions are supplied. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem route_source_coordinates (Q b m u : PTm n) (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    Γ ⊢[PRAAx] lt (quo u (b*m)) Q ⋏ lt (rem u (b*m)) (b*m) :=
  bounds _ _ _ (lt_congr (.eqRefl _) (mul_assoc Q b m) hu)

theorem route_target_coordinates (Q b m T u : PTm n) (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    let w := b*m
    Γ ⊢[PRAAx] (quo (routedIndex w T u) w ≐ entry T (quo u w)) ⋏
      (rem (routedIndex w T u) w ≐ rem u w) := by
  have small := (route_source_coordinates _ _ _ _ hu).andE₂
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) small)
  exact div_mod_unique_at pos (congrAdd (mul_comm _ _) (.eqRefl _)) small

theorem route_site_lt (Q b m T B u : PTm n) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    Γ ⊢[PRAAx] lt (entry T (quo u (b*m))) Q :=
  (site_map_at _ _ _ _ perm (route_source_coordinates _ _ _ _ hu).andE₁).andE₁

#print axioms route_source_coordinates
#print axioms route_target_coordinates
#print axioms route_site_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
