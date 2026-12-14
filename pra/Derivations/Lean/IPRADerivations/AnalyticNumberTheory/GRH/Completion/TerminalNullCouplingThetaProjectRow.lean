import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectAtom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingExponent
import IPRADerivations.Algebra.FiniteSeries.JetMapWords

/-! Reduce the entire sum of edges at one Frobenius index. -/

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

theorem packet_hom (p q D I R S U V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] coeffHom projectBody q D R S p I zero zero (pairT p I) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,hd,hi,hD,_,hR,low,_,_⟩
  exact projection_hom p q D I R S zero hp hq hd hi hD hR low

def projectedEdgeBody : PTm 2 :=
  let j := fstT (var 1)
  let data := sndT (var 1)
  let a := fstT (fstT data)
  let u := sndT (fstT data)
  let g := fstT (sndT data)
  let c := sndT (sndT data)
  let i := var 0
  projectedAtom (fstT a) (sndT a) (fstT u) (fstT (sndT u)) (sndT (sndT u))
    (entry (sndT g) i) (entry (fstT g) i) j (sndT (sndT c)) (entry (entry (fstT (fstT c)) i) j)

theorem projected_edge_at (p d Q b m E T Λ I r j i : PTm n) :
    Γ ⊢[PRAAx] inst2 projectedEdgeBody i (pairT j (xiWordData p d Q b m E T Λ p I r)) ≐
      projectedAtom p d Q b m (entry T i) (entry E i) j I (entry (entry Λ i) j) := by
  ipra_eval [projectedEdgeBody,xiWordData,subst_projectedAtom,subst_entry]

def projectedRow (p d Q b m E T Λ I r j : PTm n) :=
  jetSum projectedEdgeBody p I (wordLength d (volume Q b m)) r
    (pairT j (xiWordData p d Q b m E T Λ p I r))
ipra_subst projectedRow [subst_jetSum,subst_wordLength,subst_volume,subst_xiWordData]

theorem project_row (p d Q b m E T B Λ q D I R S U V r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    let L := volume Q b m
    Γ ⊢[PRAAx] projectJet p I (wordLength d L)
      (wordTable d L q D (xiWordRow p d Q b m E T Λ q D r j)) ≐
        projectedRow p d Q b m E T Λ I r j := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  refine jet_map_words projectBody xiEdgeBody projectedEdgeBody q D R S p I zero zero
    (pairT p I) d (volume Q b m) r _ _ hom ?_
  ipra_enter [hi] with [hp,perm,packet] using
    [subst_prime,subst_routes,subst_parameterPacket,subst_volume,subst_xiWordData]
  ipra_rw [xi_edge_at,projected_edge_at] using [subst_jetMap,subst_wordTable]
  exact project_atom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (route_at _ _ _ _ _ perm hi).andE₁ packet

#print axioms packet_hom
#print axioms projected_edge_at
#print axioms project_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
