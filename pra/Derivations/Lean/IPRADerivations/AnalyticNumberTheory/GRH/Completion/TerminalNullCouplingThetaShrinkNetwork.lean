import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkAtom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkResolution

/-! Read the projected network at any smaller positive width.

First resolve in the auxiliary algebra. The resulting routed sum
has a presentation in the truncated polynomial algebra, where
the restriction to the first I coordinates is multiplicative. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shrink_row (p d Q b m E T B Λ F I r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] projectJet p I (wordLength d (volume Q b m)) (projectedRow p d Q b m E T Λ F r j) ≐
      projectedRow p d Q b m E T Λ I r j := by
  refine jet_map_sum projectBody projectedEdgeBody projectedEdgeBody p F zero zero p I zero zero
    (pairT p I) _ _ _ _ (shrink_hom p F I hp hi hF) ?_
  ipra_enter [hx] with [hp,perm,hi,hF] using [subst_prime,subst_routes,subst_wordLength,
    subst_volume,subst_xiWordData]
  ipra_rw [projected_edge_at,projected_edge_at] using [subst_jetMap]
  exact shrink_atom _ _ _ _ _ _ _ _ _ _ _ _ hp (route_at _ _ _ _ _ perm hx).andE₁ hi hF

theorem shrink_coupling (p d Q b m E T B Λ F I r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le I F) :
    Γ ⊢[PRAAx] projectJet p I (wordLength d (volume Q b m)) (projectedCoupling p d Q b m E T Λ F r) ≐
      projectedCoupling p d Q b m E T Λ I r := by
  refine jet_map_sum projectBody projectedPowerBody projectedPowerBody p F zero zero p I zero zero
    (pairT p I) _ _ _ _ (shrink_hom p F I hp hi hF) ?_
  ipra_enter [_hj] with [hp,perm,hi,hF] using [subst_prime,subst_routes,subst_wordLength,
    subst_volume,subst_xiWordData]
  ipra_rw [projected_power_at,projected_power_at] using [subst_jetMap]
  exact shrink_row _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm hi hF

theorem shrink_resolution (p F I R S d Q b m E T B Λ r M W H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le I F)
    (hR : Γ ⊢[PRAAx] lt R (pw p F)) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (res : Γ ⊢[PRAAx] gramRoutes p F R S Q b m E T r M W H) :
    let L := volume Q b m
    let N := wordLength d L
    Γ ⊢[PRAAx] projectJet p I N (gapFamily p F R S N L M (variableTable p F d L) E Λ r d W H) ≐
      projectedCoupling p d Q b m E T Λ I r := by
  intro L N
  have eq := network_resolution p F R S d Q b m E T B Λ r M W H hp (le_trans hi hF) hR perm res
  exact (jet_map_congr projectBody N (pairT p I) eq).eqTrans
    (shrink_coupling _ _ _ _ _ _ _ _ _ _ _ _ hp perm hi hF)

#print axioms shrink_row
#print axioms shrink_coupling
#print axioms shrink_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
