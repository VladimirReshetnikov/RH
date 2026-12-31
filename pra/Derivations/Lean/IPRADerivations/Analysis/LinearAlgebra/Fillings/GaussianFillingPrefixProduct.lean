import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingOccupancy
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianMonomial

/-! # Regroup selected diagonal entries by row occupancy

Use the same list of scalars in every column but take any prescribed
prefix of each column. Counting each row among those choices gives
its exponent in the resulting monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianFillingOccupancy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.FamilyComposition (map_family_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.NaturalHistogram (hits)
open GaussianFillingAction (selectedProduct subst_selectedProduct selectedEntry_at
  diagonalProduct selectedColumn_at)
open GaussianMonomial (monomial product_histogram product_columns exponent_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at)
open TerminalFillingMinorAction (selectionIn selection_in_at subst_selectionIn)
open TerminalFillingProductAction (height subst_height)
open TerminalRowRanks (selectedRowB)
open private selected_row_at from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowRanks

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D d N P m j x : PTm n} {h : PTm 2}

theorem selected_monomial (L : PTm n) (range : Γ ⊢[PRAAx] selectionIn P m N) :
    Γ ⊢[PRAAx] selectedProduct L P m ≐
      monomial selectedRowB (oB (hits selectedRowB)) N L (pairT m P) := by
  refine Prf.eqTrans ?_ (product_histogram _ _ _ _ _ _ ?_)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hi]
    refine (selectedEntry_at _ _ _).eqTrans (Prf.eqTrans ?_ (map_family_at _ _ _ _ _).eqSymm)
    rw [selected_row_at,selected_row_at]
    exact .eqRefl _
  · ipra_enter [hi] with [range] using [subst_selectionIn]
    rw [selected_row_at]
    exact selection_in_at range hi

def prefixBody (h : PTm 2) : PTm 2 :=
  let y := sndT (var 1)
  selectedProduct (fstT (var 1)) (entry (sndT y) (var 0)) (inst2 h (var 0) (fstT y))

def prefixProduct (h : PTm 2) (d L x P : PTm n) :=
  qprod (prefixBody h) d (pairT L (pairT x P))

ipra_subst prefixProduct

theorem prefixBody_at (h : PTm 2) (L x P j : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixBody h) j (pairT L (pairT x P)) ≐
      selectedProduct L (entry P j) (inst2 h j x) := by
  ipra_eval! [prefixBody,subst_selectedProduct,subst_entry,subst_inst2]

theorem prefix_selection (valid : Γ ⊢[PRAAx] diagramRowValid D P d)
    (schedule : Γ ⊢[PRAAx] fits D d N h x) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] selectionIn (entry P j) (inst2 h j x) N := by
  have range := diagram_row_at _ _ _ _ valid hj
  ipra_specialize schedule at j as sizes with [hj] using [fits]
  unfold selectionIn
  ipra_enter [hi] with [range,sizes] using [subst_selectionIn]
  exact lt_of_lt_of_le (selection_in_at range (lt_of_lt_of_le hi sizes.andE₁)) sizes.andE₂

theorem prefix_monomial (L : PTm n) (valid : Γ ⊢[PRAAx] diagramRowValid D P d)
    (schedule : Γ ⊢[PRAAx] fits D d N h x) :
    Γ ⊢[PRAAx] prefixProduct h d L x P ≐
      monomial selectedRowB (oB (incidence h)) N L (pairT d (pairT x P)) := by
  refine product_columns _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [valid,schedule] using [subst_diagramRowValid,subst_fits]
  refine (prefixBody_at _ _ _ _ _).eqTrans
    ((selected_monomial _ (prefix_selection valid schedule hj)).eqTrans (exponent_congr _ _ _ _ _ _ _ ?_))
  ipra_enter [_hi] using [subst_inst2,subst_entry]
  exact ((Fubini.col_pt _ _ _ _).eqTrans (incidence_at _ _ _ _ _)).eqSymm

/-- The complete column heights, for a common list of diagonal entries. -/
def fullHeight : PTm 2 := height (entry (var 1) (var 0))

theorem fullHeight_at (D j : PTm n) :
    inst2 fullHeight j D = height (entry D j) := by
  simp only [fullHeight,inst2,subst_height,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem diagonal_monomial {L W : PTm n} (valid : Γ ⊢[PRAAx] diagramRowValid D P d)
    (schedule : Γ ⊢[PRAAx] fits D d N fullHeight D)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift W) (var 0) ≐ Syn.shift L)) :
    Γ ⊢[PRAAx] diagonalProduct D W P d ≐
      monomial selectedRowB (oB (incidence fullHeight)) N L (pairT d (pairT D P)) := by
  refine Prf.eqTrans ?_ (prefix_monomial L valid schedule)
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj]
  refine (selectedColumn_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (prefixBody_at _ _ _ _ _).eqSymm)
  rw [fullHeight_at]
  ipra_rw [same.allOpen.wk.impE hj] using [subst_selectedProduct]

#print axioms selected_monomial
#print axioms subst_prefixProduct
#print axioms prefixBody_at
#print axioms prefix_selection
#print axioms prefix_monomial
#print axioms fullHeight_at
#print axioms diagonal_monomial

end LeanProofs.IPRA.Analysis.GaussianFillingOccupancy
