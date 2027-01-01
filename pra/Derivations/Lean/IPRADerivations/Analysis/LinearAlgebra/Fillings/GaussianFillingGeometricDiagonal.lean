import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingJacobi
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSelectorSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNaturalDiagonal
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerPowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianConstantProduct
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.Foundations.ExponentOrder
import IPRADerivations.Foundations.SequenceEntries

/-! # A diagonal action that distinguishes selector sums

Give row i of each input group the weight 2^i. Each selected minor
contributes a power of two, and multiplying over the diagram gives
the power whose exponent is the sum of all selected labels. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le_of_unit_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianConstantProduct (natural_power)
open GaussianFillingOccupancy (assigned_at)
open GaussianKroneckerPowers (product_of_powers)
open GaussianNaturalDiagonal (weights subst_weights weight_at)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_injective)
open GaussianRationalReciprocal (power powerF)
open GaussianScalarListedDiagonal (diagonal subst_diagonal)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (decodedFilling decoded_valid diagramRowValid subst_diagramRowValid
  diagram_row_at)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y i j P m h k : PTm n} {g : PTm 2}

def geometricBody : PTm 2 := pw (var 1) (var 0)

private def listBody : PTm 2 :=
  weights geometricBody (dimension (entry (var 1) (var 0))) (num 2)

def geometricLists (D d : PTm n) := sequence listBody d D
def geometricInputs (D d : PTm n) := diagonals D (geometricLists D d) d
def geometricWeights (D d : PTm n) := diagonalWeights D (geometricLists D d) d

ipra_subst [geometricLists,geometricInputs,geometricWeights]

theorem geometricLists_at (D : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (geometricLists D d) k ≐
      weights geometricBody (dimension (entry D k)) (num 2) := by
  ipra_seq hk [listBody,subst_weights,subst_dimension,subst_entry,PTm.subst_num]

theorem geometricInputs_at (D : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (geometricInputs D d) k ≐
      GaussianNaturalDiagonal.matrix geometricBody (dimension (entry D k)) (num 2) := by
  refine (diagonals_at _ _ hk).eqTrans ?_
  unfold GaussianNaturalDiagonal.matrix
  ipra_rw [geometricLists_at D hk] using [subst_diagonal]

theorem geometricInputs_byGroup (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] byGroup g (geometricInputs E M) d y ≐ geometricInputs D d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,a] using [subst_assignedDimensions,subst_covers,subst_geometricInputs,
    subst_byGroup,subst_entry]
  ipra_scope k sh Δ shifting [E,M]
  have hx := assigned_at (assigned_byGroup (geometricInputs E' M') c) hk
  refine ipra_chain [hx.andE₂,geometricInputs_at _ hx.andE₁, ?_, ← geometricInputs_at _ hk]
  ipra_rw [assigned_dimension_at a hk] using [GaussianNaturalDiagonal.subst_matrix]

theorem grouped_geometric_operator (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (a : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] operator D (byGroup g (geometricInputs E M) d y) d ≐
      diagonal (geometricWeights D d) (retainedFillingCount D d) := by
  ipra_rw [geometricInputs_byGroup c a] using [subst_operator]
  exact operator_diagonal (geometricLists D d) hd

private theorem geometric_entry (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (weights geometricBody m (num 2)) i ≐ power (naturalPoint (num 2)) i := by
  refine Prf.eqTrans ?_ (natural_power _ _).eqSymm
  simpa only [geometricBody,inst2,pw,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one] using weight_at geometricBody (num 2) hi

theorem geometric_selection (p : Γ ⊢[PRAAx] selectionIn P h m) :
    Γ ⊢[PRAAx] selectedProduct (weights geometricBody m (num 2)) P h ≐
      power (naturalPoint (num 2)) (selectionSum P h) := by
  refine product_of_powers selectedEntry selectionBody _ _ _ _ ?_
  ipra_enter [hi] with [p] using [subst_selectionIn,subst_naturalPoint,subst_weights,PTm.subst_num]
  exact ipra_chain [selectedEntry_at _ _ _,geometric_entry (selection_in_at p hi),
    ← congrAp2 powerF (selectionBody_at _ _) (.eqRefl _)]

theorem geometric_product (p : Γ ⊢[PRAAx] diagramRowValid D P d) :
    Γ ⊢[PRAAx] diagonalProduct D (geometricLists D d) P d ≐
      naturalPoint (pw (num 2) (selectorSum D P d)) := by
  refine Prf.eqTrans ?_ (natural_power _ _)
  refine product_of_powers selectedColumn selectorBody _ _ _ _ ?_
  ipra_enter [hk] with [p] using [subst_diagramRowValid,subst_geometricLists,subst_naturalPoint,
    PTm.subst_num]
  ipra_scope k sh Δ shifting [D]
  refine ipra_chain [selectedColumn_at _ _ _ _, ?_, ← congrAp2 powerF (selectorBody_at _ _ _) (.eqRefl _)]
  ipra_rw [geometricLists_at D' hk] using [subst_selectedProduct]
  exact geometric_selection (diagram_row_at _ _ _ _ p hk)

theorem geometricWeight_at (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] entry (geometricWeights D d) i ≐
      naturalPoint (pw (num 2) (selectorSum D (decodedFilling D d i) d)) :=
  (diagonalWeights_at _ _ _ hi).eqTrans (geometric_product (decoded_valid _ _ _ hd))

theorem power_two_injective
    (h : Γ ⊢[PRAAx] naturalPoint (pw (num 2) i) ≐ naturalPoint (pw (num 2) j)) :
    Γ ⊢[PRAAx] i ≐ j := by
  have e := natural_point_injective h
  exact le_antisymm (exponent_le_of_unit_le (le_congr (.eqRefl _) e (le_refl _)))
    (exponent_le_of_unit_le (le_congr e (.eqRefl _) (le_refl _)))

theorem geometricWeight_ne (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d))
    (hne : Γ ⊢[PRAAx] neg (selectorSum D (decodedFilling D d i) d ≐
      selectorSum D (decodedFilling D d j) d)) :
    Γ ⊢[PRAAx] neg (entry (geometricWeights D d) i ≐ entry (geometricWeights D d) j) :=
  .impI (hne.wk.impE (power_two_injective
    (ipra_chain [← (geometricWeight_at hd hi).wk,Prf.hyp0,(geometricWeight_at hd hj).wk])))

#print axioms geometricLists_at
#print axioms geometricInputs_at
#print axioms geometricInputs_byGroup
#print axioms grouped_geometric_operator
#print axioms geometric_selection
#print axioms geometric_product
#print axioms geometricWeight_at
#print axioms power_two_injective
#print axioms geometricWeight_ne

end LeanProofs.IPRA.Analysis.GaussianFillingAction
