import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTable
import IPRADerivations.Foundations.BoundedClassQuotient

/-! # The principal classes represented by a finite point table

Ranking the least representatives gives contiguous indices
detecting principal equivalence exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Foundations
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L V : PTm 2} {N E a C U h D K w x i j k : PTm n}

private theorem common_point (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N)
    (l : Γ ⊢[PRAAx] inst3 (relation L V) i k (listArgs E a C U h D K w x) ≐ zero)
    (r : Γ ⊢[PRAAx] inst3 (relation L V) j k (listArgs E a C U h D K w x) ≐ zero) :
    Γ ⊢[PRAAx] inst3 (relation L V) i j (listArgs E a C U h D K w x) ≐ zero := by
  have mid := point_list_at p hk
  exact (related_iff K b tr p hi hj).iffMpr (equivalent_trans b.andE₂.andE₁.andE₁
    (valid_point mid) ((related_iff K b tr p hi hk).iffMp l)
    (equivalent_symm b (point_list_at p hj) mid ((related_iff K b tr p hj hk).iffMp r)))

theorem point_laws (K : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x) :
    Γ ⊢[PRAAx] BoundedClasses.laws (relation L V) N (listArgs E a C U h D K w x) := by
  unfold BoundedClasses.laws
  ipra_enter [hi] with [b,tr,p] using [subst_traceBasis,subst_matTrace,subst_basisTraceGram,
    subst_natCode,subst_pointList,subst_listArgs,subst_inst3,BoundedClasses.subst_row]
  ipra_scope i _ _ shifting [K]
  refine .andI ((related_iff K' b tr p hi hi).iffMpr (equivalent_refl _ _ b.andE₂.andE₁.andE₁
    (valid_point (point_list_at p hi)))) ?_
  unfold BoundedClasses.row BoundedClasses.common
  ipra_enter [hj,hk,l,r] with [b,tr,p,hi] using [subst_traceBasis,subst_matTrace,subst_basisTraceGram,
    subst_natCode,subst_pointList,subst_listArgs,subst_inst3]
  exact common_point b tr p hi hj hk l r

def pointCount (L V : PTm 2) (N E a C U h D K w x : PTm n) :=
  BoundedClasses.size (relation L V) N (listArgs E a C U h D K w x)

def pointIndex (L V : PTm 2) (N E a C U h D K w x i : PTm n) :=
  BoundedClasses.index (relation L V) N (listArgs E a C U h D K w x) i

def pointRow (L V : PTm 2) (N E a C U h D K w x i : PTm n) :=
  BoundedClasses.rep (relation L V) N (listArgs E a C U h D K w x) i

ipra_subst pointCount [BoundedClasses.subst_size,subst_listArgs]
ipra_subst pointIndex [BoundedClasses.subst_index,subst_listArgs]
ipra_subst pointRow [BoundedClasses.subst_rep,subst_listArgs]

theorem point_count (L V : PTm 2) (N E a C U h D K w x : PTm n) :
    Γ ⊢[PRAAx] le (pointCount L V N E a C U h D K w x) N :=
  BoundedClasses.size_le _ _ _

theorem point_row (hi : Γ ⊢[PRAAx] lt i (pointCount L V N E a C U h D K w x)) :
    let j := pointRow L V N E a C U h D K w x i
    Γ ⊢[PRAAx] lt j N ⋏ pointIndex L V N E a C U h D K w x j ≐ i :=
  BoundedClasses.rep_spec hi

theorem point_index (K : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (pointIndex L V N E a C U h D K w x i) (pointCount L V N E a C U h D K w x) :=
  (BoundedClasses.index_spec (point_laws K b tr p) hi).andE₂

theorem point_index_iff (K : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let idx := pointIndex L V N E a C U h D K w x
    Γ ⊢[PRAAx] Fm.iff (idx i ≐ idx j)
      (equivalentAt L E a (basisTraceGram E C h) U h D K (inst2 V i x) (inst2 V j x)) :=
  (BoundedClasses.index_iff (point_laws K b tr p) hi hj).iffTrans (related_iff K b tr p hi hj)

theorem point_row_iff (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x)
    (hi : Γ ⊢[PRAAx] lt i (pointCount L V N E a C U h D K w x))
    (hj : Γ ⊢[PRAAx] lt j (pointCount L V N E a C U h D K w x)) :
    let r := pointRow L V N E a C U h D K w x
    Γ ⊢[PRAAx] Fm.iff (equivalentAt L E a (basisTraceGram E C h) U h D K
      (inst2 V (r i) x) (inst2 V (r j) x)) (i ≐ j) :=
  (related_iff K b tr p (point_row hi).andE₁ (point_row hj).andE₁).iffSymm.iffTrans
    (BoundedClasses.rep_iff (point_laws K b tr p) hi hj)

#print axioms point_laws
#print axioms point_count
#print axioms point_row
#print axioms point_index
#print axioms point_index_iff
#print axioms point_row_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
