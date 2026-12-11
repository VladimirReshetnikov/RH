import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues

/-! Cancel the centered cubic terms of the four axial polynomial samples.
Keeping the sum unscaled leaves one integer denominator for the residuals. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialAxialMean

open_ipra
open GaussianArctangentCayleyValues (imaginaryPoint imaginaryCode)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalDistanceOrder (distance_congr)
open QSumTactics (qsum_distance_add_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cubic (a b c d w : PTm n) : PTm n :=
  qadd a (qmul w (qadd b (qmul w (qadd c (qmul w d)))))

def rotate (w : PTm n) : PTm n := qmul imaginaryPoint w

def axialSum (r l u v : PTm n) : PTm n := qadd (qadd r l) (qadd u v)

/-- Opposite samples cancel both odd powers. -/
private theorem opposite_cubic (a b c d w : PTm n) :
    Γ ⊢[PRAAx] qadd (cubic a b c d w) (cubic a b c d (qnegative w)) ≐
      natScale two (qadd a (qmul c (qmul w w))) := by
  ipra_gauss_eq using [cubic]

/-- Rotating a step by a quarter turn changes the sign of its square. -/
theorem rotate_square (w : PTm n) :
    Γ ⊢[PRAAx] qmul (rotate w) (rotate w) ≐ qnegative (qmul w w) := by
  ipra_gauss_eq using [rotate, imaginaryPoint, imaginaryCode]

/-- The four axial samples of a cubic sum to four times its center. -/
theorem cubic_axial (a b c d w : PTm n) :
    Γ ⊢[PRAAx] axialSum (cubic a b c d w) (cubic a b c d (qnegative w))
      (cubic a b c d (rotate w)) (cubic a b c d (qnegative (rotate w))) ≐ natScale (num 4) a := by
  have horizontal := opposite_cubic (Γ := Γ) a b c d w
  have vertical := opposite_cubic (Γ := Γ) a b c d (rotate w)
  have sign := rotate_square (Γ := Γ) w
  ipra_gauss_eq with [horizontal, vertical, sign] using [axialSum]

/-- Four approximants to the same centered cubic have total axial
defect at most four times the common sample error. -/
theorem axial_defect (a b c d w r l u v E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] distanceBounded r (cubic a b c d w) E D)
    (hl : Γ ⊢[PRAAx] distanceBounded l (cubic a b c d (qnegative w)) E D)
    (hu : Γ ⊢[PRAAx] distanceBounded u (cubic a b c d (rotate w)) E D)
    (hv : Γ ⊢[PRAAx] distanceBounded v (cubic a b c d (qnegative (rotate w))) E D) :
    Γ ⊢[PRAAx] distanceBounded (axialSum r l u v) (natScale (num 4) a) (num 4*E) D :=
  distance_congr (.eqRefl _) (cubic_axial a b c d w) (by ipra_ring) (.eqRefl _)
    (qsum_distance_add_same hD (qsum_distance_add_same hD hr hl) (qsum_distance_add_same hD hu hv))

#print axioms cubic_axial
#print axioms axial_defect

end LeanProofs.IPRA.Analysis.GaussianPolynomialAxialMean
