import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaired
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFixed

/-! # Frame comparisons on the fixed algebraic input

The frame equations use the algebraic coefficients themselves. They do
not depend on the root mesh or the precision of sample reconstruction.
Only the dimensions enter the polynomial programs for the twisted pair. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalConstantMatrix (buffer)
open RationalDivision (reciprocal)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (scaledBuffer)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexSplit (paired)
open TerminalLatticeSample (fixed)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (f : Frames) (a : Data 1) (cut r : PTm 1)

def fixedOriginal (x : PTm n) :=
  coordinates (atInput (fixed a cut r) x) (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
    (scalarAt f.coordsLeft x) (scalarAt f.coordsRight x) (width a x)

def fixedEquation (p x W : PTm n) :=
  comparison (atInput (fixed a cut r) x) (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
    (inst2 f.twistLeft p x) (inst2 f.twistRight p x) (width a x) W

theorem fixed_width (p x : PTm n) :
    Γ ⊢[PRAAx] (atInput (fixed a cut r) x).entryDegree ≐
      inst2 (Changes.degree a) p x + inst2 (Changes.degree a) p x := by
  change Γ ⊢[PRAAx] scalarAt (TerminalThetaRows.width (pred a.degree)) x ≐ _
  simp only [Changes.degree,inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  simp only [TerminalThetaRows.width,scalarAt,PTm.subst_add]
  exact .eqRefl _

private theorem doubled (x : PTm n) :
    Γ ⊢[PRAAx] (atInput (fixed a cut r) x).entryDegree ≐
      (width a x+width a x)+(width a x+width a x) := by
  have e := fixed_width (Γ := Γ) a cut r zero x
  rw [degree_at] at e
  exact e

theorem fixed_volume (p x W w : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (orig : Γ ⊢[PRAAx] f.fixedOriginal a cut r x)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (vol : Γ ⊢[PRAAx] f.fixedEquation a cut r p x W) :
    let b := atInput (fixed a cut r) x
    Γ ⊢[PRAAx] paired b.F (twisted b (inst2 (f.changes a).twistLeft p x)
      (inst2 (f.changes a).twistRight p x) (inst2 (Changes.degree a) p x)).D b.D b.Z b.degree := by
  intro b
  rw [left_at,right_at,degree_at]
  exact volume b (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
    (inst2 f.twistLeft p x) (inst2 f.twistRight p x)
    (scalarAt f.coordsLeft x) (scalarAt f.coordsRight x) (width a x)
    hm (doubled a cut r x) (frame_ratio b (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
      (inst2 f.twistLeft p x) (inst2 f.twistRight p x) (width a x) W w hm hw vol) orig

theorem fixed_pair (p x W w H u X Y : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (orig : Γ ⊢[PRAAx] f.fixedOriginal a cut r x)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (vol : Γ ⊢[PRAAx] f.fixedEquation a cut r p x W)
    (hu : Γ ⊢[PRAAx] length H ≐ succ u)
    (g : Γ ⊢[PRAAx] gammaModulo (atInput (fixed a cut r) x) X Y (inst2 (Changes.degree a) p x) H) :
    Γ ⊢[PRAAx] comparisons (atInput (fixed a cut r) x) (inst2 (Changes.degree a) p x)
      (inst2 (f.changes a).twistLeft p x) (inst2 (f.changes a).twistRight p x) X Y :=
  .andI (f.fixed_volume a cut r p x W w hm orig hw vol) (gamma_modulo (atInput (fixed a cut r) x) X Y (inst2 (Changes.degree a) p x) H u hm hu g)

theorem fixed_checks (p x q W w H u X Y E F Z L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (orig : Γ ⊢[PRAAx] f.fixedOriginal a cut r x)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (vol : Γ ⊢[PRAAx] f.fixedEquation a cut r p x W)
    (hu : Γ ⊢[PRAAx] length H ≐ succ u)
    (g : Γ ⊢[PRAAx] gammaModulo (atInput (fixed a cut r) x) X Y (inst2 (Changes.degree a) p x) H)
    (cols : let b := f.mixedData a p x X Y E F
      Γ ⊢[PRAAx] columnTests (atInput (fixed a cut r) x) p q Z L (scalarAt r x)
        b.d b.left b.right X Y E F) :
    Γ ⊢[PRAAx] (f.mixedData a p x X Y E F).checks (atInput (fixed a cut r) x) p q Z L (scalarAt r x) :=
  .andI (fixed_width a cut r p x)
    (.andI (f.fixed_pair a cut r p x W w H u X Y hm orig hw vol hu g) cols)

def fixedSplit (p x c E F : PTm n) :=
  let b := atInput (fixed a cut r) x
  let d := inst2 (Changes.degree a) p x
  f.mixedData a p x (buffer c d) (scaledBuffer b.gamma b.degree (reciprocal c) d) E F

theorem fixed_split_checks (p x q W w c E F Z L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (orig : Γ ⊢[PRAAx] f.fixedOriginal a cut r x)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (vol : Γ ⊢[PRAAx] f.fixedEquation a cut r p x W)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (cols : let b := f.fixedSplit a cut r p x c E F
      Γ ⊢[PRAAx] columnTests (atInput (fixed a cut r) x) p q Z L (scalarAt r x)
        b.d b.left b.right b.gammaLeft b.gammaRight E F) :
    Γ ⊢[PRAAx] (f.fixedSplit a cut r p x c E F).checks (atInput (fixed a cut r) x)
      p q Z L (scalarAt r x) :=
  .andI (fixed_width a cut r p x) (.andI
    (.andI (f.fixed_volume a cut r p x W w hm orig hw vol)
      (gamma_split (atInput (fixed a cut r) x) (inst2 (Changes.degree a) p x) c hm (fits a p x hm) hc)) cols)

#print axioms fixed_checks
#print axioms fixed_split_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
