import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedJet

/-! A concrete residue-algebra target for the network calculation.

The projected source exponent must agree with the double sum of
weighted powers of routed pairs. This does not yet show that the
curve data satisfy that identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

def projectedPowerBody : PTm 2 :=
  let data := var 1
  let a := fstT (fstT data)
  let u := sndT (fstT data)
  let c := sndT (sndT data)
  jetSum projectedEdgeBody (fstT a) (sndT (sndT c))
    (wordLength (sndT a) (volume (fstT u) (fstT (sndT u)) (sndT (sndT u))))
    (sndT (fstT c)) (pairT (var 0) data)

theorem projected_power_at (p d Q b m E T Λ I r j : PTm n) :
    Γ ⊢[PRAAx] inst2 projectedPowerBody j (xiWordData p d Q b m E T Λ p I r) ≐
      projectedRow p d Q b m E T Λ I r j := by
  unfold projectedRow
  ipra_eval [projectedPowerBody,xiWordData,subst_jetSum,subst_wordLength,subst_volume]

def projectedCoupling (p d Q b m E T Λ I r : PTm n) :=
  jetSum projectedPowerBody p I (wordLength d (volume Q b m)) d
    (xiWordData p d Q b m E T Λ p I r)
ipra_subst projectedCoupling [subst_jetSum,subst_wordLength,subst_volume,subst_xiWordData]

theorem project_xi_words (p d Q b m E T B Λ q D I R S U V r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    let L := volume Q b m
    Γ ⊢[PRAAx] projectJet p I (wordLength d L)
      (wordTable d L q D (xiWords p d Q b m E T Λ q D r)) ≐
        projectedCoupling p d Q b m E T Λ I r := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  refine jet_map_words projectBody xiPowerBody projectedPowerBody q D R S p I zero zero
    (pairT p I) d (volume Q b m) d _ _ hom ?_
  ipra_enter [_hj] with [hp,perm,packet] using
    [subst_prime,subst_routes,subst_parameterPacket,subst_volume,subst_xiWordData]
  ipra_rw [xi_power_at,projected_power_at] using [subst_jetMap,subst_wordTable]
  exact project_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm packet

theorem projection_of_routed_sum (a : FamilyNetwork n) (b D I d R S U V Λ A : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw a.p (d+d)) a.p D I R S U V) :
    let q := pw a.p (d+d)
    let L := volume a.Q b a.m
    let N := wordLength d L
    (Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D N A) →
    (Γ ⊢[PRAAx] jetVanish q D N A (FiniteSeries.wordBlock d L * two)) →
    (Γ ⊢[PRAAx] jetAdd q D N (jetZero q D N) A ≐ A) →
    (Γ ⊢[PRAAx] projectJet a.p I N A ≐
      projectedCoupling a.p d a.Q b a.m a.edges a.forward Λ I a.r) →
    (Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A) := by
  intro q L N supp low norm eq
  have rhs := project_xi_words a.p d a.Q b a.m a.edges a.forward a.inverse Λ q D I R S U V a.r hp perm packet
  exact .andI packet (.andI supp (.andI low (.andI norm (eq.eqTrans rhs.eqSymm))))

#print axioms projected_power_at
#print axioms project_xi_words
#print axioms projection_of_routed_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
