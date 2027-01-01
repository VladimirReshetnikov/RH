import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchWeight
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAppendScalar
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-! # Restriction along the inclusion W ↦ diag(W, 1)

Appending a scalar to every group gives an explicit family of block
inputs. For the unit scalar, the branching weight disappears even
when different slots in the same group gain different numbers of boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.IntervalBranch (below of_lt of_le)
open GaussianFillingAction (byGroup subst_byGroup assigned_byGroup)
open GaussianFillingOccupancy (assigned_at)
open GaussianFinalBlock (appendScalar subst_appendScalar append_block subst_finalBlock)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone subst_qone)
open SpreadCodedMatrixAlgebra (matScale subst_matScale rightMap_scale_left rightMap_canonical matScale_one)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (right_map_code chain)
open TerminalFillingProductAction (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {M d y p : PTm n}

private def appendBody : PTm 2 :=
  let k := var 0
  let x := sndT (var 1)
  appendScalar (entry (fstT x) k) (entry (sndT x) k) (dimension (entry (fstT (var 1)) k))

def appendInputs (E W S M : PTm n) := sequence appendBody M (pairT E (pairT W S))

def unitPivots (M : PTm n) := sequence (qone : PTm 2) M zero

def unitExtension (E W M : PTm n) := appendInputs E W (unitPivots M) M

ipra_subst [appendInputs,unitPivots,unitExtension]

theorem appendInputs_at (E W S : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (appendInputs E W S M) p ≐
      appendScalar (entry W p) (entry S p) (dimension (entry E p)) := by
  ipra_seq hp [appendBody,subst_appendScalar,subst_dimension,subst_entry]

theorem append_finalBlocks (E W S M : PTm n) :
    Γ ⊢[PRAAx] finalBlocks E (appendInputs E W S M) W S M := by
  dsimp only [finalBlocks]
  ipra_enter [hp] using [subst_finalBlock,subst_appendInputs,subst_entry,subst_dimension]
  ipra_rw [appendInputs_at _ _ _ hp] using [subst_finalBlock]
  exact append_block _ _ _

theorem unitPivots_at (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (unitPivots M) p ≐ qone := by
  ipra_seq hp [subst_qone]

theorem unit_finalBlocks (E W M : PTm n) :
    Γ ⊢[PRAAx] finalBlocks E (unitExtension E W M) W (unitPivots M) M :=
  append_finalBlocks _ _ _ _

private theorem weight_one (h H : PTm n) {s : PTm n} (e : Γ ⊢[PRAAx] s ≐ qone) :
    Γ ⊢[PRAAx] below h H s qone ≐ qone := by
  ipra_cases lt_or_le h H as [drop,keep] with [e]
  · exact (of_lt _ _ drop).eqTrans e
  · exact of_le _ _ keep

theorem blockWeight_unit (A D : PTm n) (c : Γ ⊢[PRAAx] covers g d M y) :
    Γ ⊢[PRAAx] blockWeight A D (byGroup g (unitPivots M) d y) d ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  ipra_enter [hk] with [c] using [subst_covers,subst_byGroup,subst_unitPivots]
  ipra_scope k sh Δ shifting [M]
  have p := assigned_at (assigned_byGroup (unitPivots M') c) hk
  exact (weight_at _ _ _ _).eqTrans (weight_one _ _ (p.andE₂.eqTrans (unitPivots_at p.andE₁)))

/-- Move the unit scalar onto the product, whose cells are canonical
regardless of how the factors are represented. -/
theorem unit_weight_product (A D Y R k m : PTm n) (c : Γ ⊢[PRAAx] covers g d M y) :
    let χ := blockWeight A D (byGroup g (unitPivots M) d y) d
    Γ ⊢[PRAAx] rightMap (matScale χ Y k k) R k k m ≐ rightMap Y R k k m := by
  dsimp only
  ipra_rw [blockWeight_unit A D c] using [subst_matScale,subst_rightMap]
  exact right_map_code (chain (rightMap_scale_left _ _ _ _ _ _)
    (matScale_one _ _ _ (rightMap_canonical _ _ _ _ _)))

#print axioms subst_appendInputs
#print axioms subst_unitPivots
#print axioms subst_unitExtension
#print axioms appendInputs_at
#print axioms append_finalBlocks
#print axioms unitPivots_at
#print axioms unit_finalBlocks
#print axioms weight_one
#print axioms blockWeight_unit
#print axioms unit_weight_product

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
