import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaAuxiliary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAlgebraic

/-! # Local tests on the polynomial addresses

Test the entries of the original list at the addresses used by each
part of the packet. Normalization and padding in the algebraic table
preserve those weights. Auxiliary support has unit weight. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralColumns (subst_weightedTail)
open RationalWeightedDot (tail_column)
open TerminalThetaPolynomial (packetBounds actionBounds support group response subst_support subst_group subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b g L m U N G X : PTm n}

def primaryAction (p a g L m U N G X : PTm n) :=
  tableBounds p g L m (group U) G one ⋏
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    tableBounds (Syn.shift p) (Syn.shift a) (Syn.shift L) (Syn.shift m)
      (response (Syn.shift U) (var 0)) (Syn.shift X) (Syn.shift N))

def primaryBounds (p a b g L m U N G X : PTm n) :=
  tableBounds p b L m (support U) X one ⋏ primaryAction p a g L m U N G X

def auxiliaryBounds (p a g L m U N G : PTm n) :=
  tableBounds p a L m (fstT U) G N ⋏ tableBounds p g L m (sndT U) G one

ipra_subst primaryAction [subst_tableBounds,subst_group,subst_response,
  Syn.subst_shift,Syn.shift_subst]
ipra_subst primaryBounds [subst_tableBounds,subst_support,subst_primaryAction]
ipra_subst auxiliaryBounds [subst_tableBounds]

theorem primary_action (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] primaryAction p a g L m U N G X) :
    Γ ⊢[PRAAx] actionBounds p a g (primary L m U N G X) (pred m) N G X := by
  refine .andI ?_ ?_
  · ipra_rw [primary_group L m U N G X] using [RationalWeightedDot.subst_column]
    exact padded_bound hp hm src.andE₁
  · ipra_enter [ht] with [hp,hm] using [subst_prime,subst_weightedTail,subst_response,subst_primary]
    ipra_rw [primary_response _ _ _ _ _ _ _ ht] using [subst_weightedTail]
    exact table_bound hp hm (src.andE₂.allOpen.wk.impE ht)

theorem primary_packet (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] primaryBounds p a b g L m U N G X) :
    Γ ⊢[PRAAx] packetBounds p a b g (primary L m U N G X) (pred m) N G X := by
  refine .andI ?_ (primary_action hp hm src.andE₂)
  ipra_rw [primary_support L m U N G X] using [RationalWeightedDot.subst_column]
  exact tail_column (table_bound hp hm src.andE₁) (le_refl one) (zero_le _)

theorem auxiliary_packet (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] auxiliaryBounds p a g L m U N G) :
    Γ ⊢[PRAAx] packetBounds p a scalarOne g (auxiliary L m U N G X) (pred m) N G X :=
  TerminalThetaAuxiliary.packet_bound X hp (table_bound hp hm src.andE₁)
    (padded_bound hp hm src.andE₂)

#print axioms primary_action
#print axioms primary_packet
#print axioms auxiliary_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
