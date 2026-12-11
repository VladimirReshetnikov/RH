import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLocalRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacters
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual

/-! At every marked rectangle of admissible height, each crossed
character root avoids the right side. Thus the full untwisted list
is off the marked sides whenever the second list is. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCharacterMarks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open ContourCountRoots (offSides)
open FarRightSums (ownRoots subst_ownRoots untwistedRoots rootsF levelData subst_levelData
  ordinals untwisted_block)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (count subst_count)
open MarginFamilyCharacters (subst_ordinals)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RHContourListsAppend (off_sides_of_append)
open RHContourListsMarks (markS markL markU)
open RHContourLocalRight (rightRow clear clearBlocks subst_clear clear_append clear_fold
  of_off_sides marked_off_sides)

open private roots_canonical from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem own_clear (q o J k S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*(J+num 8))) :
    Γ ⊢[PRAAx] clear J S X U (ownRoots q o J k) := by
  unfold clear rightRow
  ipra_enter [hi,hit] with [hq,ho,hk,hS,hU] using [subst_ownRoots,subst_count]
  have can := canonical_coefficient_at _ (var 0) (roots_canonical _ _ _ _ hq ho hk) hi
  exact RetainedRightCrossingSeparation.crossed_root_right_ne _ _ _ _ _ _ _ _ (var 0)
    hq ho (le_refl _) hk hS hU (split_success _ _ _ _ hq ho hk) hi can hit

private theorem principal_clear (q J L S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*(J+num 8))) :
    Γ ⊢[PRAAx] clear J S X U (principalRoots q J L) := by
  unfold clear rightRow
  ipra_enter [hi,hit] with [hq,hL,hS,hU] using [subst_principalRoots]
  have can := canonical_coefficient_at _ (var 0) (principal_roots_canonical _ _ _ hq hL) hi
  exact PrincipalRightCrossingSeparation.crossed_root_right_ne _ _ _ _ _ _ _ (var 0)
    hq hL (le_refl _) hS hU hi can hit

/-- The nonprincipal fold in the order of the actual transform. -/
theorem untwisted_clear (q J k S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*(J+num 8))) :
    Γ ⊢[PRAAx] clear J S X U (untwistedRoots q J k) := by
  refine clear_fold rootsF (ordinals (count q)) (levelData q J k) (count q) J S X U ?_
  unfold clearBlocks
  ipra_enter [ho] with [hq,hk,hS,hU] using [subst_ordinals,subst_levelData,subst_count]
  have h := own_clear _ _ _ _ _ (Syn.shift X) _ hq ho hk hS hU
  have e := untwisted_block _ (Syn.shift J) (Syn.shift k) (var 0) ho
  ipra_transport h with [e.eqSymm] using [subst_clear]

/-- The side marks are selected on the combined list. The principal
split may be at any prescribed length, independently of the other stage. -/
theorem off_marked (q J k L S₀ X₀ U₀ Rt : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let Ru := append (untwistedRoots q J k) (principalRoots q J L)
    let R := append Ru Rt
    let S := markS S₀ R
    let X := markL J S₀ X₀ R
    let U := markU S₀ U₀ R
    (Γ ⊢[PRAAx] le one S) → (Γ ⊢[PRAAx] le U (S*(J+num 8))) →
    (Γ ⊢[PRAAx] offSides J S X U Rt) → (Γ ⊢[PRAAx] offSides J S X U Ru) := by
  intro Ru R S X U hS hU offT
  have h := clear_append J S X U _ _ (untwisted_clear q J k S X U hq hk hS hU)
    (principal_clear q J L S X U hq hL hS hU)
  have both := marked_off_sides J S₀ X₀ U₀ R
    (clear_append J S X U Ru Rt h (of_off_sides J S X U Rt offT))
  exact (off_sides_of_append J S X U Ru Rt both).andE₁

#print axioms untwisted_clear
#print axioms off_marked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCharacterMarks
