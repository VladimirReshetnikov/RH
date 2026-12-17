import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFrameMaps

/-! # Local changes computed from a common pair of frames

Fix the coordinate tables before choosing the prime. The two local
frames determine the stacks and both coefficient maps. A split of
the gamma coefficient weights controls the auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowIndependence (transpose)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalConstantMatrix (buffer)
open RationalDivision (reciprocal)
open RationalIntegralColumns (weightedTail auxiliary_buffer auxiliary_split)
open RationalMatrixAlgebra (matMul)
open RationalPolynomialMatrix (selection)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (scaledBuffer)
open SpreadColumnBasis (Measurement)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Original frames, coordinate maps before selection and auxiliary columns. -/
structure FramePlan (n : ℕ) where
  baseLeft : PTm n
  baseRight : PTm n
  D : PTm n
  E : PTm n
  Y : PTm n
  Z : PTm n

/-- Local frames and three weights. -/
structure PlacePlan (n : ℕ) where
  T : PTm n
  V : PTm n
  c : PTm n
  b : PTm n
  g : PTm n

namespace FramePlan

variable (f : FramePlan n) (v : PlacePlan n) (a : Data n)

def coordsLeft (B m k d : PTm n) :=
  let l := a.columnCount
  transpose (selection f.D B f.Y l m k d) l l

def coordsRight (B m k d : PTm n) :=
  selection f.E B f.Z a.columnCount m k d

def original (B m k d : PTm n) :=
  coordinates a f.baseLeft f.baseRight (f.coordsLeft a B m k d) (f.coordsRight a B m k d) d

def compile (t : Measurement n) (p B L m k d : PTm n) : MixedData n :=
  let h := a.rowCount
  let l := a.columnCount
  ⟨d+d, left v.T (f.coordsLeft a B m k d) d h l, right v.V (f.coordsRight a B m k d) d h l,
    buffer v.c (d+d), scaledBuffer a.gamma a.degree (reciprocal v.c) (d+d),
    coefficientMaps t p v.T f.D h l m L d, coefficientMaps t p v.V f.E h l m L d⟩

def bounds (t : Measurement n) (p q B m k d : PTm n) :=
  let h := a.rowCount
  let l := a.columnCount
  nonzero v.c ⋏ multiply v.b v.g ≐ reciprocal v.c ⋏
  RationalWeightedLocal.coefficients p v.g a.gamma a.degree ⋏
  inFrame p q v.T f.D (t.frame p) h l m d ⋏ inFrame p q v.V f.E (t.frame p) h l m d ⋏
  weightedTail p v.c (left v.T (f.coordsLeft a B m k d) d h l) h k l (d+d) ⋏
  weightedTail p v.b (right v.V (f.coordsRight a B m k d) d h l) h k l (d+d)

def localChecks (t : Measurement n) (p q B m k d : PTm n) :=
  TerminalIndexSplit.paired a.F (frameGram a v.T v.V d).D
    (frameGram a f.baseLeft f.baseRight d).D a.Z a.degree ⋏
  f.bounds v a t p q B m k d

theorem of_quotient {t : Measurement n} {p q B m k d W w : PTm n}
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (eq : Γ ⊢[PRAAx] comparison a f.baseLeft f.baseRight v.T v.V d W)
    (h : Γ ⊢[PRAAx] f.bounds v a t p q B m k d) :
    Γ ⊢[PRAAx] f.localChecks v a t p q B m k d :=
  .andI (frame_ratio a f.baseLeft f.baseRight v.T v.V d W w hm hw eq) h

theorem checked {t : Measurement n} {U : PTm 2} {p q B R L m N y k d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ (d+d)+(d+d))
    (fit : Γ ⊢[PRAAx] le a.degree (succ (d+d)))
    (target : Γ ⊢[PRAAx] t.checks U p R L m N y)
    (modulus : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p a.modulus a.degree)
    (orig : Γ ⊢[PRAAx] f.original a B m k d)
    (checks : Γ ⊢[PRAAx] f.localChecks v a t p q B m k d) :
    Γ ⊢[PRAAx] (f.compile v a t p B L m k d).checks a p q (matMul R B L m k) L k := by
  dsimp only [localChecks,bounds] at checks
  ipra_rcases checks as ⟨ratio,hc,inv,hg,wl,wr,yl,zr⟩
  have vol := volume a f.baseLeft f.baseRight v.T v.V (f.coordsLeft a B m k d)
    (f.coordsRight a B m k d) d hm hw ratio orig
  exact .andI hw (.andI (.andI vol (gamma_split a (d+d) v.c hm fit hc))
    (measured_columns a v.T v.V f.D f.E f.Y f.Z B (buffer v.c (d+d))
      (scaledBuffer a.gamma a.degree (reciprocal v.c) (d+d)) hp hk target modulus wl wr
      (auxiliary_buffer hp hc yl) (auxiliary_split hp hc inv zr hg)))

#print axioms of_quotient
#print axioms checked

end FramePlan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
