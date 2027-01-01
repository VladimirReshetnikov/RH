import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagMinimal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPuncturedColumns

/-! # Inserting a common row preserves the span of the flag vectors

An arbitrary sample goes to a signed sample at the extended group
matrices. The power curve recovers the whole coefficient table. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingAction
open GaussianFillingOccupancy (assigned_at)
open GaussianPowerColumn (powerColumn subst_powerColumn fixesAway fixesAway_product)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (rightMap_scale_right matScale_congr)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same subst_same chain pre flip)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E F M y : PTm n} {g : PTm 2}

theorem frontInputs_byGroup (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    Γ ⊢[PRAAx] frontInputs A (byGroup g W d y) d ≐ byGroup g (frontInputs E W M) d y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_covers,subst_assignedDimensions,subst_entry,
    subst_frontInputs,subst_byGroup]
  ipra_scope k sh Δ shifting [W]
  have hx := assigned_at (assigned_byGroup W' c) hk
  refine (frontInputs_at _ _ hk).eqTrans (Prf.eqTrans ?_
    ((byGroup_at g _ _ hk).eqTrans (frontInputs_at _ _ hx.andE₁)).eqSymm)
  ipra_rw [hx.andE₂,assigned_dimension_at h hk] using [subst_front]

theorem front_fixed (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g D F d M y) d
    let V := rightMap (embedding A D d) (vector A (byGroup g W d y) d) m k one
    Γ ⊢[PRAAx] same (rightMap P V m m one) V m one := by
  intro m k P V
  let s := frontSign A D d
  have e := front_lift (byGroup g W d y) ha hd b r drop ia id
  ipra_rw [frontInputs_byGroup W c h] at e using
    [subst_vector,SpreadCodedMatrixAlgebra.subst_matScale,subst_same]
  have fix := orbit_fixed (frontInputs E W M) hd c u
  exact ipra_chain chain [pre P m e,rightMap_scale_right _ _ _ _ _ _,
    matScale_congr (.eqRefl s) fix,flip e]

theorem front_power (z : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g D F d M y) d
    let L := labelled g A E d M y
    let N := succ (flagDegree L d)
    let V := rightMap (embedding A D d) (rightMap (flagTable L d) (powerColumn z N) k N one) m k one
    Γ ⊢[PRAAx] same (rightMap P V m m one) V m one := by
  intro m k P L N V
  have e := labelled_power z ha c h
  ipra_rw [labelled_count g A E d M y] at e using [subst_same,subst_rightMap]
  have push := pre (embedding A D d) m (chain e (labelled_group_values _ c h))
  exact ipra_chain chain [pre P m push,front_fixed _ ha hd b r drop ia id c h u,flip push]

theorem front_span (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g D F d M y) d
    let L := labelled g A E d M y
    let N := succ (flagDegree L d)
    let X := rightMap (embedding A D d) (flagTable L d) m k N
    Γ ⊢[PRAAx] same (rightMap P X m m N) X m N := by
  dsimp only
  apply fixesAway_product
  ipra_enter [_hc,_hz] with [ha,hd,b,r,drop,ia,id,c,h,u] using [fixesAway,
    GaussianRationalHorner.subst_canonical,GaussianRationalHorner.subst_qzero,
    subst_fillingValid,subst_branches,subst_room,subst_dropped,subst_columns,subst_initialFilling,
    subst_covers,subst_assignedDimensions,subst_same,subst_rightMap,subst_powerColumn,
    subst_retainedFillingCount,subst_labelled,subst_flagProjection,subst_flagTable,
    subst_flagDegree,subst_embedding]
  exact front_power (var 0) ha hd b r drop ia id c h u

#print axioms frontInputs_byGroup
#print axioms front_fixed
#print axioms front_power
#print axioms front_span

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
