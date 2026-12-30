import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedKernel
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialMassRecovery

/-! # Recover the central value from the original rotated sums

The size of the grid uses the total weight bound G. The programs
for the individual weights may have much smaller rational bounds.
On the original sums the circle character occurs only in the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open GaussianMinorProjection (profile familyCoefficients fits)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianFiniteSumSquaredNorm (timesCount)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalOrbitMoments (reference stable tag input gridSize initialOrder
  gridHeight fine massPrecision weightBounds mass_tracking sample)
open GaussianRationalRelativeNormAlgebra (kernelSum)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftProfile (d : Data) := profile d.left d.size d.count

def rightProfile (d : Data) := profile d.right d.size d.count

def turns (d : Data) (N M x G Q : PTm n) :=
  gridSize (familyCode d) (degreeSum d x) (width d x) N M x (massPrecision G Q)

def setup (d : Data) (N M x G Q t : PTm n) :=
  input (familyCode d) (degreeSum d x) (width d x) N M x (massPrecision G Q) t

def averageTotal (d : Data) (W : PTm 2) (N M x G Q t : PTm n) :=
  point (kernelSum (rawSample d) (weights d W) tag (turns d N M x G Q) M (setup d N M x G Q t))

ipra_subst turns
ipra_subst setup
ipra_subst averageTotal

theorem average_identity (d : Data) (W : PTm 2) (N M x G Q t : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x) :
    Γ ⊢[PRAAx] kernelSum (sample (familyCode d)) W tag (turns d N M x G Q) M
      (setup d N M x G Q t) ≐ averageTotal d W N M x G Q t := by
  let f := familyCode d
  let m := degreeSum d x
  let r := width d x
  let q := massPrecision G Q
  exact rotated_kernel d W M x (initialOrder f m r N M x q+t) N
    (gridHeight f m r N M x q) (fine f m r N M x q) h

theorem average_tracking (d : Data) {w g : PTm 2} {M x R G Q y F : PTm n} (N t : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x)
    (hr : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] weightBounds w g M x R)
    (mass : Γ ⊢[PRAAx] le (ap2 (sumF g) M x) (G*R))
    (hn : Γ ⊢[PRAAx] sum (qmul (point (rightProfile d)) w) M x ≐ qone)
    (near : Γ ⊢[PRAAx] distanceBounded y (reference (leftProfile d) N x) F Q) :
    let L := turns d N M x G Q
    Γ ⊢[PRAAx] distanceBounded (timesCount L y)
      (averageTotal d (stable w) N M x G Q t) (L*succ F) Q := by
  exact distance_congr (.eqRefl _) (average_identity d (stable w) N M x G Q t h)
    (.eqRefl _) (.eqRefl _)
    (mass_tracking (leftProfile d) (familyCoefficients d.left d.right d.ambient d.size d.count)
      (quadratic d.X d.P d.U d.C d.A d.B) (degreeSum d x) (width d x) N t y F hr hq cap mass hn near)

#print axioms average_identity
#print axioms average_tracking

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
