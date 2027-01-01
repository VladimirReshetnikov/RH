import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCopiedProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionWeight

/-! # Determinant factor for a rectangular block insertion

For any valid row of the source diagram, compare its extended row on
the target with the initial column selectors. Only the newly inserted
columns contribute to the scalar, so it is independent of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (of_lt of_le)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions factor factor_at
  byGroup initialFilling subst_initialFilling value)
open GaussianFillingBlocks (tag groups subst_groups)
open GaussianRationalFiniteProduct (product_decompose)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open TerminalFillingDiagramRows (diagramRowValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E P X Y M W B r s t : PTm n}

private theorem split_factor (P : PTm n) (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (dim : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s) (data : Γ ⊢[PRAAx] corners Y X r M W)
    (ht : Γ ⊢[PRAAx] lt t (M*W)) :
    let U := extend E P (M*W) W B
    let V := initialFilling E (M*W)
    Γ ⊢[PRAAx] qmul (factor E Y U V t) qone ≐
      qmul (inst2 weightBody t (pairT X (pairT r (pairT W B))))
        (inst2 copiedBody t (copyData E Y U V W B)) := by
  intro U V
  refine Prf.eqTrans ?_ (qmul_congr (weight_at X r W B t) (copied_at E Y U V W B t)).eqSymm
  ipra_cases (lt_or_le (rem t W) B) as [front,copy] with [full,dim,h,data,ht]
  · exact qmul_congr ((new_factor P full dim h data ht front).eqTrans (of_lt _ _ front).eqSymm)
      (of_lt _ _ front).eqSymm
  · exact (qmul_commutative _ _).eqTrans (qmul_congr (of_le _ _ copy).eqSymm (of_le _ _ copy).eqSymm)

theorem shifted_value (valid : Γ ⊢[PRAAx] diagramRowValid D P (M*W))
    (fit : Γ ⊢[PRAAx] fits D (M*W)) (a : Γ ⊢[PRAAx] aligned D E M W B)
    (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (tgt : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s) (data : Γ ⊢[PRAAx] corners Y X r M W) :
    let d := M*W
    Γ ⊢[PRAAx] value E Y (extend E P d W B) (initialFilling E d) d ≐
      qmul (weight X r M W B) (value D (byGroup tag X d W) P (initialFilling D d) d) := by
  intro d
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (copied_product valid fit a src tgt h data))
  unfold value weight
  refine product_decompose _ _ _ _ _ _ _ ?_
  dsimp only [d]
  ipra_enter [ht] with [full,tgt,h,data] using [subst_qmul,subst_inst2,subst_qone,
    subst_frontFull,subst_assignedDimensions,subst_groups,subst_corners,
    subst_copyData,subst_extend,subst_initialFilling]
  ipra_scope _ _ _ shifting [P]
  exact (qmul_congr (factor_at _ _ _ _ _) (.eqRefl _)).eqTrans
    (split_factor P' full tgt h data ht)

#print axioms split_factor
#print axioms shifted_value

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
