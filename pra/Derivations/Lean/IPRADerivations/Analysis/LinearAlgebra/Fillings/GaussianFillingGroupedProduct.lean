import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPrefixProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianGroupedProduct

/-! # Group filling columns that use a common diagonal

Every column has a group index and uses the diagonal list of that group.
Restricting the height to zero outside a group gives exactly the row
multiplicities for that group. Its contribution is the corresponding
monomial, even if the group is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianFillingOccupancy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (diagonalProduct selectedProduct subst_selectedProduct selectedColumn
  selectedColumn_at)
open GaussianGroupedProduct (product_groups groups_at factor_at)
open GaussianMonomial (monomial)
open GaussianRationalFiniteProduct (qprod product_zero product_canonical product_congr_bounded)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (power powerF subst_power power_zero)
open TerminalFillingDiagramRows (diagramRowValid)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)
open TerminalRowRanks (selectedRowB)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D d N P L W M y j : PTm n} {g : PTm 2}

/-- The list L indexed by column is obtained from the list W indexed by group. -/
def assigned (g : PTm 2) (d M y L W : PTm n) := Fm.all
  (lt (var 0) (Syn.shift d) ⟶
    let i := inst2 g (var 0) (Syn.shift y)
    lt i (Syn.shift M) ⋏ entry (Syn.shift L) (var 0) ≐ entry (Syn.shift W) i)

ipra_subst assigned

theorem assigned_at (a : Γ ⊢[PRAAx] assigned g d M y L W) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] lt (inst2 g j y) M ⋏ entry L j ≐ entry W (inst2 g j y) := by
  ipra_elim a at j with [hj] using [assigned,subst_entry,subst_inst2]

def groupHeight (g : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let z := sndT (var 1)
  eqb (inst2 g (var 0) (sndT z)) i * height (entry (fstT z) (var 0))

theorem groupHeight_at (g : PTm 2) (i j D y : PTm n) :
    Γ ⊢[PRAAx] inst2 (groupHeight g) j (pairT i (pairT D y)) ≐
      eqb (inst2 g j y) i * height (entry D j) := by
  ipra_eval! [groupHeight,subst_entry,subst_inst2,subst_eqb,subst_height]

theorem fits_group (g : PTm 2) (i y : PTm n)
    (schedule : Γ ⊢[PRAAx] fits D d N fullHeight D) :
    Γ ⊢[PRAAx] fits D d N (groupHeight g) (pairT i (pairT D y)) := by
  unfold fits
  ipra_enter [hj] with [schedule] using [subst_fits,subst_entry,subst_inst2,subst_dimension,subst_height]
  ipra_scope j sh Δ
  ipra_specialize schedule at j as sizes with [hj] using [fits]
  exact .andI (le_congr (groupHeight_at _ _ _ _ _).eqSymm (one_mul _)
    (mul_le_mul_right _ (Common.eqb_le_one _ _))) sizes.andE₂

private theorem selected_group (i P D : PTm n)
    (same : Γ ⊢[PRAAx] entry L j ≐ entry W (inst2 g j y)) :
    Γ ⊢[PRAAx] power (selectedProduct (entry L j) (entry P j) (height (entry D j)))
        (eqb (inst2 g j y) i) ≐
      selectedProduct (entry W i) (entry P j) (inst2 (groupHeight g) j (pairT i (pairT D y))) := by
  ipra_rw [groupHeight_at _ _ _ _ _] using [subst_selectedProduct]
  refine .orE (eq_or_ne (inst2 g j y) i) ?_ ?_
  · ipra_branch e with [same]
    ipra_rw [eqb_of_eq e,one_mul _,same,e] using [subst_power,subst_selectedProduct,subst_entry]
    exact power_one _ (product_canonical _ _ _)
  · ipra_branch ne
    ipra_rw [eqb_of_ne ne,zero_mul _] using [subst_power,subst_selectedProduct]
    exact (power_zero _).eqTrans (product_zero _ _).eqSymm

def groupData (D W P d y : PTm n) := pairT (pairT D W) (pairT (pairT P d) y)

ipra_subst groupData

def groupBody (g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  prefixProduct (groupHeight g) (sndT c) (entry (sndT a) (var 0))
    (pairT (var 0) (pairT (fstT a) (sndT b))) (fstT c)

theorem groupBody_at (g : PTm 2) (i D W P d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (groupBody g) i (groupData D W P d y) ≐
      prefixProduct (groupHeight g) d (entry W i) (pairT i (pairT D y)) P := by
  unfold groupData
  ipra_eval [groupBody,subst_prefixProduct,subst_entry]

theorem diagonal_by_group (P D : PTm n) (a : Γ ⊢[PRAAx] assigned g d M y L W) :
    Γ ⊢[PRAAx] diagonalProduct D L P d ≐ qprod (groupBody g) M (groupData D W P d y) := by
  refine (product_groups selectedColumn g d M (pairT (pairT D L) P) y ?_).eqSymm.eqTrans
    (product_congr_bounded _ _ _ _ _ ?_)
  · ipra_enter [hj] with [a] using [subst_assigned,subst_inst2]
    exact (assigned_at a hj).andE₁
  · ipra_enter [_hi] with [a] using [subst_assigned,subst_groupData]
    refine (groups_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (groupBody_at _ _ _ _ _ _ _).eqSymm)
    refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] with [a] using [subst_assigned,subst_entry]
    exact ipra_chain [factor_at _ _ _ _ _ _,congrAp2 powerF (.eqRefl _) (selectedColumn_at _ _ _ _),
      selected_group _ _ _ (assigned_at a hj).andE₂,← prefixBody_at _ _ _ _ _]

theorem group_monomial_at (g : PTm 2) (i W y : PTm n)
    (valid : Γ ⊢[PRAAx] diagramRowValid D P d)
    (schedule : Γ ⊢[PRAAx] fits D d N fullHeight D) :
    Γ ⊢[PRAAx] inst2 (groupBody g) i (groupData D W P d y) ≐
      monomial selectedRowB (oB (incidence (groupHeight g))) N (entry W i)
        (pairT d (pairT (pairT i (pairT D y)) P)) :=
  (groupBody_at _ _ _ _ _ _ _).eqTrans (prefix_monomial _ valid (fits_group g i y schedule))

#print axioms subst_assigned
#print axioms assigned_at
#print axioms groupHeight_at
#print axioms fits_group
#print axioms subst_groupData
#print axioms groupBody_at
#print axioms diagonal_by_group
#print axioms group_monomial_at

end LeanProofs.IPRA.Analysis.GaussianFillingOccupancy
