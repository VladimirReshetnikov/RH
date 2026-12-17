import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedPair

/-! # Computed determinant comparisons for the local graph test

The left stack is reduced directly. The right stack is reduced,
scaled in its first column by the volume, then reduced again.
The scalar splitting parameter can vary with the prime. Local
integrality of these specific columns is a separate requirement. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open RationalConstantMatrix (buffer)
open RationalDivision (reciprocal)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (scaledBuffer)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalLatticeSample (fixed)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def canonicalData (a : Data n) (d c E F : PTm n) : MixedData n where
  d := d
  left := shortened a a.left d
  right := adjustedRight a d
  gammaLeft := buffer c d
  gammaRight := scaledBuffer a.gamma a.degree (reciprocal c) d
  mapLeft := E
  mapRight := F

theorem canonical_pair (a : Data n) (d c : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hd : Γ ⊢[PRAAx] le a.degree (succ d))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (hl : Γ ⊢[PRAAx] le one a.columnCount)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] comparisons a d (shortened a a.left d) (adjustedRight a d)
      (buffer c d) (scaledBuffer a.gamma a.degree (reciprocal c) d) :=
  .andI (prescribed_volume a d hm hd hw hl) (gamma_split a d c hm hd hc)

def MixedData.columns (b : MixedData n) (a : Data n) (p q W L k : PTm n) :=
  columnTests a p q W L k b.d b.left b.right b.gammaLeft b.gammaRight b.mapLeft b.mapRight

theorem canonical_checks (a : Data n) (p q W L k d c E F : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hd : Γ ⊢[PRAAx] le a.degree (succ d))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (hl : Γ ⊢[PRAAx] le one a.columnCount)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (cols : Γ ⊢[PRAAx] (canonicalData a d c E F).columns a p q W L k) :
    Γ ⊢[PRAAx] (canonicalData a d c E F).checks a p q W L k :=
  .andI hw (.andI (canonical_pair a d c hm hd hw hl hc) cols)

variable (a : TerminalTraceGram.Data 1) (cut r : PTm 1)

def fixedCanonical (p x c E F : PTm n) :=
  canonicalData (atInput (fixed a cut r) x) (inst2 (Changes.degree a) p x) c E F

theorem fixed_canonical_checks (p x q W L c E F : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hl : Γ ⊢[PRAAx] le one (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] nonzero c)
    (cols : Γ ⊢[PRAAx] (fixedCanonical a cut r p x c E F).columns (atInput (fixed a cut r) x)
      p q W L (scalarAt r x)) :
    Γ ⊢[PRAAx] (fixedCanonical a cut r p x c E F).checks (atInput (fixed a cut r) x)
      p q W L (scalarAt r x) :=
  canonical_checks (atInput (fixed a cut r) x) p q W L (scalarAt r x) (inst2 (Changes.degree a) p x) c E F
    hm (Frames.fits a p x hm) (Frames.fixed_width a cut r p x) hl hc cols

#print axioms canonical_pair
#print axioms fixed_canonical_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
