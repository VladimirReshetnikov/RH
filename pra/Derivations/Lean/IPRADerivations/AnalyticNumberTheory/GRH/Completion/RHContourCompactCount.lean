import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourDiskSum

/-! A bound on the compact part of the untwisted root list,
independent of the principal length and of the retained split stage.
Each block is charged its own circle budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCompactCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append fold subst_fold fold_zero
  fold_succ block empty_length)
open CountedGridResolutionTerm (majorantT)
open FarRightSums (ownRoots subst_ownRoots untwistedRoots rootsF levelData subst_levelData
  ordinals untwisted_block)
open GeneratedExponentTables (count subst_count)
open MarginFamilyCharacters (subst_ordinals)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedVertexCapPoint (vertexBudget)
open RHContourCompact (size)
open RHContourDiskCount (rate)
open RHContourDiskSum (rows size_append total)

open private roots_canonical from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retained (q J : PTm n) := rows J * rate (one+vertexBudget q (J+num 8))
def principal (q J : PTm n) := rows J * rate (majorantT q (J+num 8))
def bound (q J : PTm n) := count q * retained q J + principal q J

ipra_subst retained
ipra_subst principal
ipra_subst bound [subst_count]

theorem nonprincipal (q b J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] lt b (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] le (size J (ownRoots q b J k)) (retained q J) := by
  refine total _ _ _ (roots_canonical _ _ _ _ hq hb hk) ?_
  ipra_enter [hj] with [hq,hb,hk] using [subst_ownRoots,subst_count]
  exact RHContourDiskCount.nonprincipal _ _ _ _ _ hq hb hk (Common.le_of_lt_succ hj)

theorem regularized (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] le (size J (principalRoots q J L)) (principal q J) := by
  refine total _ _ _ (principal_roots_canonical _ _ _ hq hL) ?_
  ipra_enter [hj] with [hq,hL] using [subst_principalRoots]
  exact RHContourDiskCount.regularized _ _ _ _ hq hL (Common.le_of_lt_succ hj)

theorem fold_count (inner : PR 2) (outer x N J M : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (size (Syn.shift J) (block inner (Syn.shift outer) (Syn.shift x) (var 0))) (Syn.shift M))) :
    Γ ⊢[PRAAx] le (size J (fold inner outer x N)) (N*M) := by
  ipra_induct_upto N
  · ipra_rw [fold_zero inner outer x,zero_mul M]
    unfold size
    ipra_rw [empty_length]
    exact le_congr (Foundations.FilteredEnumeration.rank_zero _ _).eqSymm (.eqRefl _) (le_refl zero)
  · ipra_step [ih,hlt]
    ipra_rw [fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0)]
    exact le_congr (size_append _ _ _).eqSymm (succ_mul _ _).eqSymm
      (add_le_add₂ ih (h.allOpen.wk.wk.impE hlt))

theorem all_roots (q J k L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] le (size J (append (untwistedRoots q J k) (principalRoots q J L))) (bound q J) := by
  refine le_congr (size_append _ _ _).eqSymm (.eqRefl _) (add_le_add₂ ?_ (regularized _ _ _ hq hL))
  refine fold_count rootsF (ordinals (count q)) (levelData q J k) (count q) J (retained q J) ?_
  ipra_enter [ho] with [hq,hk] using [subst_ordinals,subst_levelData,subst_count]
  have e := untwisted_block _ (Syn.shift J) (Syn.shift k) (var 0) ho
  have h := nonprincipal _ _ (Syn.shift J) _ hq ho hk
  ipra_transport h with [e.eqSymm]

#print axioms nonprincipal
#print axioms regularized
#print axioms fold_count
#print axioms all_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCompactCount
