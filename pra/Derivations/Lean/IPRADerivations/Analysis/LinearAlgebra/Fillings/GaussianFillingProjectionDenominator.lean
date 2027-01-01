import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFockBound
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFockLattice

/-! # A common denominator for the flag projection

There is a positive integer a depending only on the labelled
diagram for which a P X has integral coordinates in the original
coefficient table for every integral X. The formula computes the
coordinates by applying the weighted adjoint and then removing
the extra columns of the interpolation buffer. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingExtension (fits)
open GaussianIntegerCell (isIntCell_congr)
open GaussianIntegerCells (integerRect integerRow integerRect_rightMap integerRect_of_same isIntCell_delta)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same chain post assoc)
open TerminalDiagramRadix (diagramDegree)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem GaussianRectangularIdentity.integer (m k : PTm n) :
    Γ ⊢[PRAAx] integerRect (GaussianRectangularIdentity.inclusion m k) m k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [GaussianRectangularIdentity.subst_inclusion,subst_cell]
  exact isIntCell_congr (GaussianRectangularIdentity.lookup hi hj).eqSymm (isIntCell_delta _ _)

namespace GaussianFillingAction

variable {D E d M y X k : PTm n} {g : PTm 2}

def flagCoordinates (g : PTm 2) (D E d M y X k : PTm n) :=
  let L := labelled g D E d M y
  let N := coordinateCount E M
  let H := fockHorizon L d N
  let r := retainedFillingCount D d
  let m := succ (flagDegree L d)
  let Z := GaussianIntegerProjection.coordinates (flagBuffer L d H) (weightTable L d N H) X r (succ H) k
  rightMap (GaussianRectangularIdentity.inclusion m (succ H)) Z m (succ H) k

ipra_subst flagCoordinates [GaussianIntegerProjection.subst_coordinates,
  GaussianRectangularIdentity.subst_inclusion]

theorem projection_denominator (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hx : Γ ⊢[PRAAx] integerRect X (retainedFillingCount D d) k) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let m := succ (flagDegree L d)
    let t := diagramDegree L d
    let a := fockMultiplier g D E d M y
    let Y := flagCoordinates g D E d M y X k
    Γ ⊢[PRAAx] le one a ⋏ le a (pw (pw t t) (num 3)) ⋏ integerRect Y m k ⋏
      same (matScale (naturalPoint a) (rightMap (flagProjection L d) X r r k) r k)
        (rightMap (flagTable L d) Y r m k) r k := by
  intro L r m t a Y
  let N := coordinateCount E M
  let H := fockHorizon L d N
  let J := GaussianRectangularIdentity.inclusion m (succ H)
  let Z := GaussianIntegerProjection.coordinates (flagBuffer L d H) (weightTable L d N H) X r (succ H) k
  have coords := fock_lattice hd fit c h init hx
  have hz := integerRect_rightMap (GaussianRectangularIdentity.integer m (succ H)) coords.andE₁
  refine .andI (fockMultiplier_positive hd fit c h init)
    (.andI (fockMultiplier_bound g E M y hd fit) (.andI hz ?_))
  have factored := flag_buffer_factor (Γ := Γ) (labelled g D E d M y) d H
  ipra_rw [labelled_count g D E d M y] at factored using [subst_rightMap,subst_same]
  unfold a
  ipra_rw [← fockScalar_eq g E M y hd fit] using [subst_same,subst_matScale]
  exact ipra_chain chain [coords.andE₂,post Z k factored,assoc (flagTable L d) J Z r m (succ H) k]

theorem scaled_projection_integer (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hx : Γ ⊢[PRAAx] integerRect X (retainedFillingCount D d) k) :
    let P := flagProjection (labelled g D E d M y) d
    let r := retainedFillingCount D d
    let a := fockMultiplier g D E d M y
    Γ ⊢[PRAAx] integerRect (matScale (naturalPoint a) (rightMap P X r r k) r k) r k := by
  have coords := (projection_denominator hd fit c h init hx).andE₂.andE₂
  exact integerRect_of_same coords.andE₂ (integerRect_rightMap (labelled_integer g D E d M y) coords.andE₁)

#print axioms subst_flagCoordinates
#print axioms projection_denominator
#print axioms scaled_projection_integer

end GaussianFillingAction

#print axioms GaussianRectangularIdentity.integer

end LeanProofs.IPRA.Analysis
