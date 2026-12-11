import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourProjection

/-! The fixed right-side guard for the actual untwisted root list.
Apply the margin separately to each canonical split and fold the
pointwise implication over the original character enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightLists

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length append_left
  append_right_at offset_lt fold subst_fold fold_zero fold_succ block empty_length)
open FarRightSums (ownRoots subst_ownRoots untwistedRoots rootsF levelData subst_levelData
  ordinals untwisted_block)
open GaussianRationalL1 (raw_den_positive)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (count subst_count)
open MarginFamilyCharacters (subst_ordinals)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RHContourCompact (right)
open RHContourListsAppend (row_append)
open RHContourProjection (guard position)
open RHContourRightMargin (scale positive retained principal)
open RHContourTubeZone (zone)
open TubeMarksNodes (factor_at)
open TubeMarksSearch (rightTube)

open private roots_canonical from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonprincipal (q o J k S : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (cost : Γ ⊢[PRAAx] lt (scale q J) S) :
    Γ ⊢[PRAAx] right J S (ownRoots q o J k) := by
  unfold right
  ipra_enter [hi,hz] with [hq,ho,hk,cost] using [subst_ownRoots,subst_count]
  have can := canonical_coefficient_at _ (var 0) (roots_canonical _ _ _ _ hq ho hk) hi
  have row := (position _ _ hz).andE₂.andE₂
  exact guard _ _ _ _ can hz (positive _ _) cost (factor_at _ _ _ _ _ (retained _ _ _ _ _ _
    hq ho hk (raw_den_positive _) row) hi)

theorem regularized (q J L S : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (cost : Γ ⊢[PRAAx] lt (scale q J) S) :
    Γ ⊢[PRAAx] right J S (principalRoots q J L) := by
  unfold right
  ipra_enter [hi,hz] with [hq,hL,cost] using [subst_principalRoots]
  have can := canonical_coefficient_at _ (var 0) (principal_roots_canonical _ _ _ hq hL) hi
  have row := (position _ _ hz).andE₂.andE₂
  exact guard _ _ _ _ can hz (positive _ _) cost (factor_at _ _ _ _ _ (principal _ _ _ _ _
    hq hL (raw_den_positive _) row) hi)

def row (J S r : PTm n) : Fm PTm n := zone J r ⟶ rightTube J S one r
ipra_subst row

theorem right_at (J S R i : PTm n) (h : Γ ⊢[PRAAx] right J S R) :
    Γ ⊢[PRAAx] lt i (length R) ⟶ row J S (entry R i) := by
  ipra_elim h at i using [right,row]

private theorem row_congr (J S : PTm n) (Δ : List (Fm PTm n)) (r r' : PTm n)
    (e : Δ ⊢[PRAAx] r ≐ r') (h : Δ ⊢[PRAAx] row J S r) :
    Δ ⊢[PRAAx] row J S r' := by
  ipra_transport h with [e]

theorem right_append (J S A B : PTm n)
    (ha : Γ ⊢[PRAAx] right J S A) (hb : Γ ⊢[PRAAx] right J S B) :
    Γ ⊢[PRAAx] right J S (append A B) := by
  ipra_enter [hi] with [ha,hb]
  exact row_append _ (row_congr _ _) _ _ _ (fun j => right_at _ _ _ j ha)
    (fun j => right_at _ _ _ j hb) hi

def blocks (inner : PR 2) (outer x N J S : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ right (Syn.shift J) (Syn.shift S)
    (block inner (Syn.shift outer) (Syn.shift x) (var 0)))
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst]

private theorem fold_row (inner : PR 2) (outer x N J S i : PTm n)
    (h : Γ ⊢[PRAAx] blocks inner outer x N J S)
    (hi : Γ ⊢[PRAAx] lt i (length (fold inner outer x N))) :
    Γ ⊢[PRAAx] row J S (entry (fold inner outer x N) i) := by
  refine Prf.impE ?_ hi
  ipra_induct_upto N
  · ipra_enter [hi0]
    ipra_rw [fold_zero inner outer x,empty_length] at hi0
    exact lt_zero_absurd _ hi0
  · ipra_step [ih,hlt]
    ipra_enter [hi1] with [ih,hlt]
    ipra_rw [fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0)] at hi1
    ipra_rw [fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0)] using [subst_row]
    have live := lt_congr (.eqRefl _) (append_length _ _) hi1
    have hb := h.allOpen.wk.wk.wk.impE hlt
    ipra_cases lt_or_le (Syn.shift i)
      (length (fold inner (Syn.shift outer) (Syn.shift x) (var 0))) as [hl,hr] with [ih,live,hb]
    · exact row_congr _ _ _ _ _ (append_left hl).eqSymm (ih.impE hl)
    · exact row_congr _ _ _ _ _ (append_right_at hr live).eqSymm ((right_at _ _ _ _ hb).impE (offset_lt hr live))

theorem right_fold (inner : PR 2) (outer x N J S : PTm n)
    (h : Γ ⊢[PRAAx] blocks inner outer x N J S) :
    Γ ⊢[PRAAx] right J S (fold inner outer x N) := by
  ipra_enter [hi] with [h] using [subst_fold]
  exact fold_row inner _ _ _ _ _ (var 0) h hi

theorem all_roots (q J k L S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (cost : Γ ⊢[PRAAx] lt (scale q J) S) :
    Γ ⊢[PRAAx] right J S (append (untwistedRoots q J k) (principalRoots q J L)) := by
  refine right_append _ _ _ _ ?_ (regularized _ _ _ _ hq hL cost)
  refine right_fold rootsF (ordinals (count q)) (levelData q J k) (count q) J S ?_
  unfold blocks
  ipra_enter [ho] with [hq,hk,cost] using [subst_ordinals,subst_levelData,subst_count]
  have h := nonprincipal _ _ _ _ _ hq ho hk cost
  have e := untwisted_block _ (Syn.shift J) (Syn.shift k) (var 0) ho
  ipra_transport h with [e.eqSymm]

#print axioms nonprincipal
#print axioms regularized
#print axioms right_fold
#print axioms all_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightLists
