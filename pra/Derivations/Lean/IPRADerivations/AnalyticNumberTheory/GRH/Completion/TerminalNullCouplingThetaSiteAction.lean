import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSiteRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidencePair

/-! Multiplication by a unit permutes the enumerated cyclotomic sites.

The site index is the rank of a reduced residue, and its label
is the residue itself. Both directions use the same enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Totient (phi)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label unit_label below)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (unit_image undo_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteActionBody : PTm 2 :=
  let H := fstT (var 1)
  siteRank H (rem (sndT (var 1) * label H (var 0)) H)

def siteAction (H a : PTm n) :=
  sequence siteActionBody (phi H) (pairT H a)
ipra_subst siteAction [subst_sequence,phi,subst_ap2]

theorem site_action_at (H a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] entry (siteAction H a) i ≐ siteRank H (rem (a * label H i) H) := by
  refine (sequence_decode siteActionBody hi).eqTrans ?_
  ipra_eval [siteActionBody,subst_siteRank,rem,subst_label]

theorem site_action_label (H a b i : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] lt (entry (siteAction H a) i) (phi H) ⋏
      label H (entry (siteAction H a) i) ≐ rem (a * label H i) H := by
  have cop := unit_image _ _ _ _ hH inv (unit_label H i hH hi)
  have small := (div_mod_at (x := a * label H i) (Common.pos_of_one_le hH)).andE₂
  have rank := site_rank _ _ hH small cop
  ipra_rw [site_action_at _ _ _ hi] using [subst_label]
  exact rank

theorem site_action_map (H a b : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) :
    Γ ⊢[PRAAx] siteMap (siteAction H a) (siteAction H b) (phi H) := by
  unfold siteMap
  ipra_enter [hi] with [hH,inv] using [subst_siteAction,phi,subst_ap2,rem]
  ipra_scope i sh Δ shifting [H,a,b]
  have image := site_action_label H' a' b' i hH inv hi
  refine .andI image.andE₁ ((site_action_at H' b' _ image.andE₁).eqTrans ?_)
  ipra_rw [image.andE₂,undo_unit _ _ _ _ hH inv (below _ _ hi)] using [subst_siteRank,rem]
  exact rank_label _ _ hH hi

theorem site_action_permutation (H a b : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) :
    Γ ⊢[PRAAx] sitePermutation (siteAction H a) (siteAction H b) (phi H) :=
  .andI (site_action_map _ _ _ hH inv)
    (site_action_map _ _ _ hH ((congrAp2 remF (mul_comm b a) (.eqRefl H)).eqTrans inv))

#print axioms site_action_at
#print axioms site_action_label
#print axioms site_action_map
#print axioms site_action_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
