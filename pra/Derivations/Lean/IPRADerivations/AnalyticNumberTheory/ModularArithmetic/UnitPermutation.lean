import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! Multiplication by a unit permutes the ordered reduced residues.

The index is the rank of a reduced residue, and its label
is the residue itself. Both directions use the same enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.PermutationTables
open Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (unit_image undo_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitActionBody : PTm 2 :=
  let H := fstT (var 1)
  unitRank H (rem (sndT (var 1) * label H (var 0)) H)

def unitAction (H a : PTm n) :=
  sequence unitActionBody (phi H) (pairT H a)
ipra_subst unitAction [subst_sequence,phi,subst_ap2]

theorem unit_action_at (H a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] entry (unitAction H a) i ≐ unitRank H (rem (a * label H i) H) := by
  refine (sequence_decode unitActionBody hi).eqTrans ?_
  ipra_eval [unitActionBody,subst_unitRank,rem,subst_label]

theorem unit_action_label (H a b i : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) (hi : Γ ⊢[PRAAx] lt i (phi H)) :
    Γ ⊢[PRAAx] lt (entry (unitAction H a) i) (phi H) ⋏
      label H (entry (unitAction H a) i) ≐ rem (a * label H i) H := by
  have cop := unit_image _ _ _ _ hH inv (unit_label H i hH hi)
  have small := (div_mod_at (x := a * label H i) (Common.pos_of_one_le hH)).andE₂
  have rank := unit_rank _ _ hH small cop
  ipra_rw [unit_action_at _ _ _ hi] using [subst_label]
  exact rank

theorem unit_action_map (H a b : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) :
    Γ ⊢[PRAAx] siteMap (unitAction H a) (unitAction H b) (phi H) := by
  unfold siteMap
  ipra_enter [hi] with [hH,inv] using [subst_unitAction,phi,subst_ap2,rem]
  ipra_scope i sh Δ shifting [H,a,b]
  have image := unit_action_label H' a' b' i hH inv hi
  refine .andI image.andE₁ ((unit_action_at H' b' _ image.andE₁).eqTrans ?_)
  ipra_rw [image.andE₂,undo_unit _ _ _ _ hH inv (below _ _ hi)] using [subst_unitRank,rem]
  exact rank_label _ _ hH hi

theorem unit_action_permutation (H a b : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (inv : Γ ⊢[PRAAx] rem (a*b) H ≐ rem one H) :
    Γ ⊢[PRAAx] sitePermutation (unitAction H a) (unitAction H b) (phi H) :=
  .andI (unit_action_map _ _ _ hH inv)
    (unit_action_map _ _ _ hH ((congrAp2 remF (mul_comm b a) (.eqRefl H)).eqTrans inv))

#print axioms unit_action_at
#print axioms unit_action_label
#print axioms unit_action_map
#print axioms unit_action_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
