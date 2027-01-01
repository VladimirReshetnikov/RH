import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingShiftedFactor
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.GaussianProductShift

/-! # Product of the copied minors

Replacing all prepended factors by one leaves the old product.
The proof shifts the entire list once. Alignment ensures that every
crossing of a block boundary discards only an empty minor. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions factor subst_factor
  factor_at byGroup subst_byGroup initialFilling subst_initialFilling value)
open GaussianFillingBlocks (tag groups subst_groups)
open GaussianRationalFiniteProduct (qprod shifted_product)
open GaussianRationalSyntheticDivision (qone subst_qone)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E P X Y M W B r s i t : PTm n}

def copiedBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let j := fstT v
  let k := sndT v
  below (rem (var 0) (fstT k)) (sndT k) qone
    (factor (fstT u) (sndT u) (fstT j) (sndT j) (var 0))

def copyData (E Y P Q W B : PTm n) := pairT (pairT E Y) (pairT (pairT P Q) (pairT W B))

ipra_subst copyData

theorem copied_at (E Y P Q W B t : PTm n) :
    Γ ⊢[PRAAx] inst2 copiedBody t (copyData E Y P Q W B) ≐
      below (rem t W) B qone (factor E Y P Q t) := by
  ipra_eval [copiedBody,copyData,subst_below,rem,subst_ap2,subst_factor,subst_qone]

private theorem first_copy (E Y P Q : PTm n) (ht : Γ ⊢[PRAAx] lt t B) :
    Γ ⊢[PRAAx] below t (M*W) (inst2 copiedBody t (copyData E Y P Q W B)) qone ≐ qone := by
  ipra_cases (lt_or_le t (M*W)) as [bound,out] with [ht]
  · exact ipra_chain [of_lt _ _ bound,copied_at _ _ _ _ _ _ _,of_lt _ _ (first_slots bound ht)]
  · exact of_le _ _ out

variable (valid : Γ ⊢[PRAAx] diagramRowValid D P (M*W))
    (fit : Γ ⊢[PRAAx] fits D (M*W)) (a : Γ ⊢[PRAAx] aligned D E M W B)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (tgt : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s) (data : Γ ⊢[PRAAx] corners Y X r M W)

include valid fit a src tgt h data

private theorem copied_shift (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    let d := M*W
    let v := copyData E Y (extend E P d W B) (initialFilling E d) W B
    Γ ⊢[PRAAx] below (i+B) d (inst2 copiedBody (i+B) v) qone ≐
      factor D (byGroup tag X d W) P (initialFilling D d) i := by
  dsimp only
  ipra_cases (lt_or_le (i+B) (M*W)) as [ht,out] with [valid,fit,a,src,tgt,h,data,hi]
  · refine ipra_chain [of_lt _ _ ht,copied_at _ _ _ _ _ _ _,?_]
    ipra_cases (lt_or_le (rem (i+B) W) B) as [front,copy] with [valid,fit,a,src,tgt,h,data,hi,ht]
    · have z := missed a hi (.impI (.impI
        (lt_irrefl _ _ (lt_of_lt_of_le front.wk.wk Prf.hyp0))))
      exact (of_lt _ _ front).eqTrans (factor_empty _ _ _ z).eqSymm
    · refine ipra_chain [of_le _ _ copy,copied_factor valid fit a src tgt h data ht copy,?_]
      ipra_rw [add_monus i B] using [subst_factor]
  · have z := missed a hi (.impI (.impI
      (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 out.wk.wk))))
    exact (of_le _ _ out).eqTrans (factor_empty _ _ _ z).eqSymm

theorem copied_product :
    let d := M*W
    let v := copyData E Y (extend E P d W B) (initialFilling E d) W B
    Γ ⊢[PRAAx] qprod copiedBody d v ≐
      value D (byGroup tag X d W) P (initialFilling D d) d := by
  dsimp only [value]
  refine shifted_product _ _ _ B _ _ ?_ ?_
  · ipra_enter [ht] using [subst_below,subst_qone,subst_inst2,subst_copyData,
      subst_extend,subst_initialFilling]
    exact first_copy _ _ _ _ ht
  · ipra_enter [hi] with [valid,fit,a,src,tgt,h,data] using [subst_below,subst_qone,
      subst_inst2,subst_copyData,subst_extend,subst_initialFilling,subst_byGroup,
      subst_diagramRowValid,subst_fits,subst_aligned,subst_assignedDimensions,
      subst_groups,subst_corners]
    exact (copied_shift valid fit a src tgt h data hi).eqTrans (factor_at _ _ _ _ _).eqSymm

#print axioms subst_copyData
#print axioms copied_at
#print axioms first_copy
#print axioms copied_shift
#print axioms copied_product

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
