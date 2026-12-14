import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearAtom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkResolution

/-! # Return the routed sum through a linear map

The coefficient test is indexed only by the edges and powers.
There is no scalar observation of an individual Fourier row. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearEdges (f : PTm 2) (p F I x A Λ r j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    inst2 f (scalarVector (Syn.shift p) (Syn.shift F) one
      (entry (entry (Syn.shift A) (var 0)) (Syn.shift j))) (Syn.shift x) ≐
    scalarVector (Syn.shift p) (Syn.shift I) one (entry (entry (Syn.shift Λ) (var 0)) (Syn.shift j)))
ipra_subst linearEdges [subst_inst2,subst_scalarVector,subst_entry,Syn.subst_shift,Syn.shift_subst]

def linearTable (f : PTm 2) (p F I x A Λ r d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ linearEdges f (Syn.shift p) (Syn.shift F) (Syn.shift I)
    (Syn.shift x) (Syn.shift A) (Syn.shift Λ) (Syn.shift r) (var 0))
ipra_subst linearTable [subst_linearEdges,Syn.subst_shift,Syn.shift_subst]

theorem linear_row (f : PTm 2) (p d Q b m E T B A Λ F I x r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F)
    (lin : Γ ⊢[PRAAx] linearReduction f p F p I x)
    (vals : Γ ⊢[PRAAx] linearEdges f p F I x A Λ r j) :
    Γ ⊢[PRAAx] jetMap f (wordLength d (volume Q b m)) x (projectedRow p d Q b m E T A F r j) ≐
      projectedRow p d Q b m E T Λ I r j := by
  unfold linearEdges at vals
  refine additive_map_sum f projectedEdgeBody projectedEdgeBody p F p I x _ _ _ _ lin.andE₁ ?_
  ipra_enter [hx] with [hp,perm,hi,hF,lin] using [subst_prime,subst_routes,subst_wordLength,
    subst_volume,subst_xiWordData,subst_linearReduction]
  ipra_rw [projected_edge_at,projected_edge_at] using [subst_jetMap]
  exact linear_atom f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (route_at _ _ _ _ _ perm hx).andE₁ hi hF lin
    (vals.allOpen.wk.impE hx)

theorem linear_coupling (f : PTm 2) (p d Q b m E T B A Λ F I x r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F)
    (lin : Γ ⊢[PRAAx] linearReduction f p F p I x)
    (vals : Γ ⊢[PRAAx] linearTable f p F I x A Λ r d) :
    Γ ⊢[PRAAx] jetMap f (wordLength d (volume Q b m)) x (projectedCoupling p d Q b m E T A F r) ≐
      projectedCoupling p d Q b m E T Λ I r := by
  unfold linearTable at vals
  refine additive_map_sum f projectedPowerBody projectedPowerBody p F p I x _ _ _ _ lin.andE₁ ?_
  ipra_enter [hj] with [hp,perm,hi,hF,lin] using [subst_prime,subst_routes,subst_wordLength,
    subst_volume,subst_xiWordData,subst_linearReduction]
  ipra_rw [projected_power_at,projected_power_at] using [subst_jetMap]
  exact linear_row f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm hi hF lin (vals.allOpen.wk.impE hj)

theorem linear_resolution (f : PTm 2) (p F I R S d Q b m E T B A Λ r M W H x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw p F)) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (res : Γ ⊢[PRAAx] gramRoutes p F R S Q b m E T r M W H)
    (lin : Γ ⊢[PRAAx] linearReduction f p F p I x)
    (vals : Γ ⊢[PRAAx] linearTable f p F I x A Λ r d) :
    let L := volume Q b m
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMap f N x (gapFamily p F R S N L M (variableTable p F d L) E A r d W H) ≐
      projectedCoupling p d Q b m E T Λ I r := by
  intro L N
  have eq := network_resolution p F R S d Q b m E T B A r M W H hp hF hR perm res
  exact (jet_map_congr f N x eq).eqTrans (linear_coupling f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm hi hF lin vals)

#print axioms linear_row
#print axioms linear_coupling
#print axioms linear_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
