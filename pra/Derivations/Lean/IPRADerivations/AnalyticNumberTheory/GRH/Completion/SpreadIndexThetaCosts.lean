import IPRADerivations.Analysis.Polynomials.Products.RationalWeightComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonicalGraph
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaFixed

/-! # A direct local test on the stored theta data

Each side has a weight for the filling, three for the selected packets
and two for the auxiliary packets. The auxiliary weights determine
the scalar split. Reserve a factor for the volume on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal divide)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralColumns (weaken_tail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (weighted coefficients weightLe split_reciprocal)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (fixed polynomial primaryBand auxiliaryBand selected_fixed
  auxiliary_fixed fixed_gamma fixed_volume)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

structure ThetaWeights (n : ℕ) where
  filling : PTm n
  response : PTm n
  support : PTm n
  group : PTm n
  extraResponse : PTm n
  extraGroup : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ThetaWeights

variable (v : ThetaWeights n)

def selected := multiply v.filling (multiply (multiply v.response v.support) v.group)
def extra := multiply v.filling (multiply (multiply v.extraResponse scalarOne) v.extraGroup)

def bounds (a : Data 1) (cut r P : PTm 1) (p x : PTm n) :=
  let m := scalarAt a.degree x
  let h := scalarAt a.rows x
  let N := scalarAt a.coordinates x
  let G := scalarAt a.group x
  integralRect p (scaleMat v.filling (scalarAt a.filling x) h N) h N ⋏
  primaryBand p v.response v.support v.group (scalarAt cut x) m (scalarAt P x)
    (scalarAt a.classes x) N G (scalarAt a.support x) (scalarAt r x) ⋏
  auxiliaryBand p v.extraResponse v.extraGroup (scalarAt cut x) m (scalarAt P x)
    (scalarAt a.classes x) N (scalarAt a.columns x) G (scalarAt r x)

end ThetaWeights

structure ThetaCosts (n : ℕ) where
  left : ThetaWeights n
  right : ThetaWeights n
  volume : PTm n

namespace ThetaCosts

variable (u : ThetaCosts n) (a : Data 1) (cut r : PTm 1)

def gamma := divide (reciprocal u.left.extra) u.right.extra

def tests (p q x : PTm n) :=
  let L := scalarAt cut x
  let m := scalarAt a.degree x
  u.left.bounds a cut r a.conjugate p x ⋏ u.right.bounds a cut r a.original p x ⋏
  nonzero u.left.extra ⋏ nonzero u.right.extra ⋏
  coefficients p u.gamma (polynomial L (scalarAt a.gamma x)) m ⋏
  nonzero u.volume ⋏ weighted p u.volume scalarOne ⋏
  coefficients p u.volume (polynomial L (scalarAt a.volume x)) m ⋏
  weightLe p u.left.selected q ⋏ weightLe p u.right.selected (divide q u.volume)

theorem clears (p q W L x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (fixed a cut r).modulus x) (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] u.tests a cut r p q x) :
    Γ ⊢[PRAAx] (fixedCanonical a cut r p x u.left.extra zero zero).clears
      (atInput (fixed a cut r) x) p q W L (scalarAt r x) := by
  dsimp only [tests] at src
  ipra_rcases src as ⟨left,right,hc,hb,hg,hn,unit,vol,ql,qr⟩
  have sl := selected_fixed a cut r a.conjugate x hp hm hh left.andE₁ hr left.andE₂.andE₁
  have sr := selected_fixed a cut r a.original x hp hm hh right.andE₁ hr right.andE₂.andE₁
  have tl := auxiliary_fixed a cut r a.conjugate x hp hm hh left.andE₁ left.andE₂.andE₂
  have tr := auxiliary_fixed a cut r a.original x hp hm hh right.andE₁ right.andE₂.andE₂
  exact canonical_direct (atInput (fixed a cut r) x) _ W L hp hm hf (Frames.fits a p x hm)
    (Frames.fixed_width a cut r p x) hk hr hc (split_reciprocal _ hb) tl tr
    (fixed_gamma a cut r x hg) hn unit (fixed_volume a cut r x vol)
    (weaken_tail hp ql sl) (weaken_tail hp qr sr)

#print axioms clears

end ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
