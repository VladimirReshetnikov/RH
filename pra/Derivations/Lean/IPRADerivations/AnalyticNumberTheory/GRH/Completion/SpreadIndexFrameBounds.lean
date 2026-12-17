import IPRADerivations.Analysis.Polynomials.Products.RationalFrameQuotient
import IPRADerivations.Analysis.Polynomials.Products.RationalSelectionWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFrameProgram

/-! # Estimate the six tables before selection

Each frame has a local multiplier. Divide the prescribed weights by
these two multipliers before testing the coordinates. The same
estimates apply to every matrix selecting the first k columns. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDivision (divide reciprocal reciprocal_guard multiply_divide_cancel)
open RationalGraphColumns (onFrame onFrame_quotient)
open RationalIntegralColumns (weightedTail cancel_factor)
open RationalNormalForm (normalize_fixed_point)
open RationalPolynomialMatrix (selection_left selection_right)
open RationalPrimeValuation (nonzero)
open SpreadColumnBasis (Measurement)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure FrameWeights (n : ℕ) where
  left : PTm n
  right : PTm n
  split : PTm n
  gamma : PTm n

namespace FrameWeights

variable (u : FrameWeights n) (f : FramePlan n) (a : Data n)

def remaining := divide (reciprocal u.split) u.gamma

def place (T V : PTm n) : PlacePlan n := ⟨T,V,u.split,u.remaining,u.gamma⟩

def scalars (p : PTm n) :=
  nonzero u.left ⋏ nonzero u.right ⋏ nonzero u.split ⋏ nonzero u.gamma ⋏
    RationalWeightedLocal.coefficients p u.gamma a.gamma a.degree

def coordinates (t : Measurement n) (p q m k d : PTm n) :=
  let l := a.columnCount
  onFrame p (divide q u.left) f.D (t.frame p) l m d ⋏
  onFrame p (divide q u.right) f.E (t.frame p) l m d ⋏
  weightedTail p (divide u.split u.left) f.Y l zero (monus l k) d ⋏
  weightedTail p (divide u.remaining u.right) f.Z l zero (monus l k) d

theorem bounds (B : PTm n) {t : Measurement n} {p q m k d T V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] u.scalars a p)
    (ht : Γ ⊢[PRAAx] weightedTail p u.left T a.rowCount zero a.columnCount d)
    (hv : Γ ⊢[PRAAx] weightedTail p u.right V a.rowCount zero a.columnCount d)
    (coord : Γ ⊢[PRAAx] u.coordinates f a t p q m k d) :
    Γ ⊢[PRAAx] f.bounds (u.place T V) a t p q B m k d := by
  unfold scalars at hs
  dsimp only [coordinates] at coord
  ipra_rcases hs as ⟨hl,hr,hc,hg,gamma⟩
  ipra_rcases coord as ⟨x,y,s,z⟩
  have inv := (multiply_divide_cancel (reciprocal u.split) u.gamma hg).eqTrans
    (normalize_fixed_point _ (reciprocal_guard _))
  exact .andI hc (.andI inv (.andI gamma
    (.andI (onFrame_quotient hp hl ht x) (.andI (onFrame_quotient hp hr hv y)
      (.andI (cancel_factor hl (selection_left f.D B m hp ht s))
        (cancel_factor hr (selection_right f.E B m hp hv z)))))))

#print axioms bounds

end FrameWeights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
