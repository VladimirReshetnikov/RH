import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchFactor
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianPairedProducts

/-! # Clearing the branching substitution simultaneously for all columns

Both scalar products depend only on the two diagrams and the input
matrices. They are therefore common to every row of the adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (value initialFilling subst_initialFilling factor_at)
open GaussianRationalFiniteProduct (qprod subst_qprod paired_products)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d P : PTm n}

private def clearingBody : PTm 2 :=
  let k := var 0
  let a := fstT (var 1)
  let x := sndT (var 1)
  clearing (entry (sndT x) k) (dimension (entry a k)) (height (entry (fstT x) k))

private def multiplierBody : PTm 2 :=
  let k := var 0
  let a := entry (fstT (var 1)) k
  let x := sndT (var 1)
  multiplier (entry (sndT x) k) (dimension a) (height a) (height (entry (fstT x) k))

def clearingProduct (A D W d : PTm n) := qprod clearingBody d (pairT A (pairT D W))

def multiplierProduct (A D W d : PTm n) := qprod multiplierBody d (pairT A (pairT D W))

ipra_subst [clearingProduct,multiplierProduct]

theorem clearing_at (A D W k : PTm n) :
    Γ ⊢[PRAAx] inst2 clearingBody k (pairT A (pairT D W)) ≐
      clearing (entry W k) (dimension (entry A k)) (height (entry D k)) := by
  ipra_eval [clearingBody,subst_clearing,subst_entry,subst_dimension,subst_height]

theorem multiplier_at (A D W k : PTm n) :
    Γ ⊢[PRAAx] inst2 multiplierBody k (pairT A (pairT D W)) ≐
      multiplier (entry W k) (dimension (entry A k)) (height (entry A k)) (height (entry D k)) := by
  ipra_eval [multiplierBody,subst_multiplier,subst_entry,subst_dimension,subst_height]

theorem branch_product (W : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (hp : Γ ⊢[PRAAx] diagramRowValid A P d) :
    Γ ⊢[PRAAx] qmul (clearingProduct A D W d)
        (value D W (extend A D P d) (initialFilling D d) d) ≐
      qmul (multiplierProduct A D W d)
        (value A (transformed A W d) P (newColumns A D d) d) := by
  unfold clearingProduct multiplierProduct value
  refine paired_products _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [b,r,hp] using [subst_branches,subst_room,subst_diagramRowValid,
    subst_extend,subst_initialFilling,subst_transformed,subst_newColumns]
  ipra_scope k sh Δ shifting [W]
  exact ipra_chain [qmul_congr (clearing_at _ _ _ _) (factor_at _ _ _ _ _),
    branch_factor W' b r hp hk, qmul_congr (multiplier_at _ _ _ _).eqSymm (factor_at _ _ _ _ _).eqSymm]

#print axioms subst_clearingProduct
#print axioms subst_multiplierProduct
#print axioms clearing_at
#print axioms multiplier_at
#print axioms branch_product

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
