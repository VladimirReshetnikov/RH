import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPointTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointFamily
import IPRADerivations.Core.Descent

/-! # Filtering a family of rational points by local isometry

The multiplication table, unit, conjugation, rank and degree depend
only on the original input z. Each row has its own support and payload.
The mask is independent of the prefix length and the padded cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isometricMask (L V : PTm 2) (E a C U h : PTm 1) : PTm 2 :=
  let z : PTm 2 := var 1
  let row := inst2 V (var 0) z
  let H := basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z)
  isometricPointBit L (inst1 E z) (inst1 a z) H (inst1 U z) (inst1 h z) (fstT row) (sndT row)

theorem isometricMask_at (L V : PTm 2) (E a C U h : PTm 1) (i z : PTm n) :
    let row := inst2 V i z
    let H := basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z)
    inst2 (isometricMask L V E a C U h) i z =
      isometricPointBit L (inst1 E z) (inst1 a z) H (inst1 U z) (inst1 h z) (fstT row) (sndT row) := by
  change Syn.subst ![i,z] (isometricMask L V E a C U h) = _
  simp only [isometricMask,subst_isometricPointBit,subst_inst1,subst_basisTraceGram,
    subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem isometricMask_iff (L V : PTm 2) (E a C U h : PTm 1) (i z : PTm n) :
    let row := inst2 V i z
    let H := basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z)
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (isometricMask L V E a C U h) i z ≐ zero))
      (isometricPoint L (inst1 E z) (inst1 a z) H (inst1 U z) (inst1 h z) (fstT row) (sndT row)) := by
  dsimp only
  rw [isometricMask_at]
  exact isometricPointBit_iff _ _ _ _ _ _ _ _

theorem isometricRows_mask (L V : PTm 2) (E a C U h : PTm 1) (N z : PTm n) :
    Γ ⊢[PRAAx] isometricRows L V (isometricMask L V E a C U h) N (inst1 E z)
      (inst1 a z) (inst1 C z) (inst1 U z) (inst1 h z) z := by
  unfold isometricRows
  ipra_enter [_hi,onRow] using [subst_inst2,subst_isometricPoint,subst_basisTraceGram,subst_inst1]
  exact (isometricMask_iff L V E a C U h (var 0) (Syn.shift z)).iffMp onRow

#print axioms isometricMask_at
#print axioms isometricMask_iff
#print axioms isometricRows_mask

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
