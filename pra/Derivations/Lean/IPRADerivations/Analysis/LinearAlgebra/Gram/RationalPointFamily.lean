import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedPoints
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvenPointFrame

/-! # A common cutoff for a family of rational points

Take a maximum over the original row supports and both code bounds
required for each frame. Invalid rows may contribute to the maximum.
Only the active rows require any hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx le_maxT_l)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalDeterminantOrder (dualWitness)
open RationalIntegralBlocks (integerRect)
open RationalProjectedEnergy (blockNorm subst_blockNorm)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C U h K X r M R : PTm n}

/-- The global frame reader receives i and the family arguments directly. -/
def shortRows (L V : PTm 2) : PTm 2 :=
  let row := inst2 V (var 0) (fstT (var 1))
  let sizes := fstT (sndT (var 1))
  let scale := sndT (sndT (var 1))
  let base := sndT scale
  shortPointFrame L (fstT base) (sndT base) (fstT sizes) (sndT sizes) (fstT row) (sndT row) (fstT scale)

theorem short_row (L V : PTm 2) (E C U h K z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (shortRows L V) i (familyArgs E C U h K z) ≐
      shortPointFrame L E C U h (fstT (inst2 V i z)) (sndT (inst2 V i z)) K := by
  ipra_eval! [shortRows,familyArgs,subst_shortPointFrame,subst_inst2]

private def cutoffBody (Y V : PTm 2) : PTm 2 :=
  let sizes := fstT (sndT (var 1))
  let row := inst2 V (var 0) (fstT (var 1))
  frameCutoff (fstT row) (inst2 Y (var 0) (var 1)) (fstT sizes * sndT sizes)

private theorem cutoffBody_at (Y V : PTm 2) (E C U h K z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (cutoffBody Y V) i (familyArgs E C U h K z) ≐
      frameCutoff (fstT (inst2 V i z)) (inst2 Y i (familyArgs E C U h K z)) (U*h) := by
  ipra_eval! [cutoffBody,familyArgs,subst_frameCutoff,subst_inst2]

def familyCutoff (L V : PTm 2) (N E C U h K z : PTm n) :=
  mx (cutoffBody (shortRows L V) V) N (familyArgs E C U h K z)

ipra_subst familyCutoff [subst_mx,subst_familyArgs]

theorem family_bound (L V : PTm 2) (E C U h K z : PTm n) {N i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) :
    let row := inst2 V i z
    let Y := shortPointFrame L E C U h (fstT row) (sndT row) K
    Γ ⊢[PRAAx] le (frameCutoff (fstT row) Y (U*h)) (familyCutoff L V N E C U h K z) := by
  have size := le_mx (cutoffBody (shortRows L V) V) (x := familyArgs E C U h K z) hi
  ipra_rw [cutoffBody_at, short_row] at size using [subst_frameCutoff]
  exact size

theorem family_point (L V : PTm 2) (p E C U h K z : PTm n) {N i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) :
    let D := familyCutoff L V N E C U h K z
    Γ ⊢[PRAAx] point (paddedRows L V) p D (U*h) (pairT i (payload U h D (familyArgs E C U h K z))) ≐
      point L p (fstT (inst2 V i z)) (U*h) (sndT (inst2 V i z)) := by
  have size := family_bound L V E C U h K z hi
  dsimp only [frameCutoff] at size
  exact padded_point L V p E C U h K z _ i (le_trans (le_maxT_l _ _) size)

theorem family_class_of_bound (L V : PTm 2) (z : PTm n) {N i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h
      (fstT (inst2 V i z)) (sndT (inst2 V i z)))
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C h) X h r K)
    (ix : Γ ⊢[PRAAx] integerRect X r h)
    (ok : let Y := shortPointFrame L E C U h (fstT (inst2 V i z)) (sndT (inst2 V i z)) K
      Γ ⊢[PRAAx] regularGL E a U h Y ⋏ rationalLE (blockNorm (basisTraceGram E C h) Y U h) (natCode R)) :
    Γ ⊢[PRAAx] classFrame (shortRows L V) (paddedRows L V) E a C U h
      (familyCutoff L V N E C U h K z) R (familyArgs E C U h K z) i := by
  dsimp only [classFrame]
  ipra_rw [short_row L V E C U h K z i] using [subst_regularGL,subst_frameTests,
    subst_rationalLE,subst_blockNorm]
  exact ipra_and [ok.andE₁, padded_tests L V z _ i b f w ix (family_bound L V E C U h K z hi), ok.andE₂]

theorem family_class_even (L V : PTm 2) (f z : PTm n) {N i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hu : Γ ⊢[PRAAx] le one U)
    (big : Γ ⊢[PRAAx] le (num 5) K) (cap : Γ ⊢[PRAAx] le K M)
    (b : Γ ⊢[PRAAx] traceBasis E a C (two*f))
    (row : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C (two*f)) U (two*f)
      (fstT (inst2 V i z)) (sndT (inst2 V i z)))
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C (two*f)) X (two*f) r K)
    (ix : Γ ⊢[PRAAx] integerRect X r (two*f)) :
    let h := two*f
    let B := num 6*M*(f*U*(f*U))
    Γ ⊢[PRAAx] classFrame (shortRows L V) (paddedRows L V) E a C U h
      (familyCutoff L V N E C U h K z) (U*(two*(B*B))) (familyArgs E C U h K z) i := by
  have y := short_point_even f hu big cap b row w ix
  exact family_class_of_bound L V z hi b row w ix (.andI y.andE₁ y.andE₂.andE₁)

/-- The mask and V see the same original argument, independently of N. -/
def isometricRows (L V mask : PTm 2) (N E a C U h z : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  let row := inst2 V (var 0) (s z)
  Fm.all (lt (var 0) (s N) ⟶ neg (inst2 mask (var 0) (s z) ≐ zero) ⟶
    isometricPoint L (s E) (s a) (basisTraceGram (s E) (s C) (s h)) (s U) (s h) (fstT row) (sndT row))

ipra_subst isometricRows [subst_inst2,subst_isometricPoint,subst_basisTraceGram]

theorem isometric_row {L V mask : PTm 2} {N z i : PTm n}
    (valid : Γ ⊢[PRAAx] isometricRows L V mask N E a C U h z)
    (hi : Γ ⊢[PRAAx] lt i N) (onRow : Γ ⊢[PRAAx] neg (inst2 mask i z ≐ zero)) :
    Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h
      (fstT (inst2 V i z)) (sndT (inst2 V i z)) := by
  ipra_elim valid at i with [hi,onRow] using [isometricRows,subst_inst2,subst_isometricPoint,subst_basisTraceGram]

#print axioms short_row
#print axioms subst_familyCutoff
#print axioms family_bound
#print axioms family_point
#print axioms family_class_of_bound
#print axioms family_class_even
#print axioms subst_isometricRows
#print axioms isometric_row

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
