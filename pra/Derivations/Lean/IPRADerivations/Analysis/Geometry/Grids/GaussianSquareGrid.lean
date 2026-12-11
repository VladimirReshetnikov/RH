import IPRADerivations.Analysis.Geometry.Grids.RectangularGridIndex
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialAxialMean
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! The row-major rectangle embedded in a Gaussian rational square
lattice of spacing 1/b. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSquareGrid

open_ipra
open ComplexLogarithmRemainder (code)
open GaussianArctangentCayleyValues (imaginaryPoint imaginaryCode)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianPolynomialAxialMean (rotate)
open GaussianRationalHorner (ofGaussian qadd)
open GaussianRationalMetric (qnegative)
open RectangularGridIndex (at_index column row index last edge interior rightIndex leftIndex upIndex downIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (z b x y : PTm n) : PTm n := qadd z (ofGaussian (code (ZT.ofNat x) (ZT.ofNat y)) b)

def node (z b W i : PTm n) : PTm n := coordinate z b (column W i) (row W i)

ipra_subst coordinate [ZT.subst, ZT.ofNat]
ipra_subst node

theorem coordinate_congr (z b : PTm n) {x x' y y' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] coordinate z b x y ≐ coordinate z b x' y' := by
  ipra_congr (coordinate (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl z, .eqRefl b, hx, hy]

theorem node_at_index (z b W H x y : PTm n) (hx : Γ ⊢[PRAAx] le x W) (hy : Γ ⊢[PRAAx] le y H) :
    Γ ⊢[PRAAx] le (index W x y) (last W H) ⋏ (node z b W (index W x y) ≐ coordinate z b x y) := by
  have read := at_index W H x y hx hy
  exact .andI read.andE₁ (coordinate_congr z b read.andE₂.andE₁ read.andE₂.andE₂)

private theorem step_right (z b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] coordinate z b (succ x) y ≐ qadd (coordinate z b x y) (radiusPoint one b) := by
  ipra_gauss_eq using [coordinate, radiusPoint, radiusNumerator]

private theorem step_up (z b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] coordinate z b x (succ y) ≐ qadd (coordinate z b x y) (rotate (radiusPoint one b)) := by
  ipra_gauss_eq using [coordinate, rotate, radiusPoint, radiusNumerator, imaginaryPoint, imaginaryCode]

private theorem step_left (z b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] coordinate z b (pred x) y ≐ qadd (coordinate z b x y) (qnegative (radiusPoint one b)) := by
  have read := (coordinate_congr z b (Common.pos_of_one_le hx) (.eqRefl y)).eqTrans
    (step_right z b (pred x) y hb)
  ipra_gauss_eq with [read] using [coordinate]

private theorem step_down (z b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] coordinate z b x (pred y) ≐
      qadd (coordinate z b x y) (qnegative (rotate (radiusPoint one b))) := by
  have read := (coordinate_congr z b (.eqRefl x) (Common.pos_of_one_le hy)).eqTrans
    (step_up z b x (pred y) hb)
  ipra_gauss_eq with [read] using [coordinate]

/-- All four literal neighbors of an interior node remain in the
rectangle, with their positions read at the original axial steps. -/
theorem axial_neighbors (z b W H i : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last W H)) (off : Γ ⊢[PRAAx] neg (edge W H i ≐ one)) :
    let a := node z b W i
    let w := radiusPoint one b
    let t := rotate w
    Γ ⊢[PRAAx] (le (rightIndex W i) (last W H) ⋏ (node z b W (rightIndex W i) ≐ qadd a w)) ⋏
      ((le (leftIndex W i) (last W H) ⋏ (node z b W (leftIndex W i) ≐ qadd a (qnegative w))) ⋏
      ((le (upIndex W i) (last W H) ⋏ (node z b W (upIndex W i) ≐ qadd a t)) ⋏
        (le (downIndex W i) (last W H) ⋏ (node z b W (downIndex W i) ≐ qadd a (qnegative t))))) := by
  intro a w t
  let x := column W i
  let y := row W i
  have strict := interior W H i hi off
  have hx := strict.andE₂.andE₁
  have hy := strict.andE₂.andE₂.andE₂
  have leftEdge := strict.andE₁
  have bottomEdge := strict.andE₂.andE₂.andE₁
  have left := node_at_index z b W H (pred x) y
    (le_trans (le_of_lt (Common.pred_lt (Common.pos_of_one_le leftEdge))) (le_of_lt hx)) (le_of_lt hy)
  have right := node_at_index z b W H (succ x) y hx (le_of_lt hy)
  have down := node_at_index z b W H x (pred y) (le_of_lt hx)
    (le_trans (le_of_lt (Common.pred_lt (Common.pos_of_one_le bottomEdge))) (le_of_lt hy))
  have up := node_at_index z b W H x (succ y) (le_of_lt hx) hy
  exact .andI (.andI right.andE₁ (right.andE₂.eqTrans (step_right z b x y hb)))
    (.andI (.andI left.andE₁ (left.andE₂.eqTrans (step_left z b x y hb leftEdge)))
      (.andI (.andI up.andE₁ (up.andE₂.eqTrans (step_up z b x y hb)))
        (.andI down.andE₁ (down.andE₂.eqTrans (step_down z b x y hb bottomEdge)))))

#print axioms axial_neighbors

end LeanProofs.IPRA.Analysis.GaussianSquareGrid
