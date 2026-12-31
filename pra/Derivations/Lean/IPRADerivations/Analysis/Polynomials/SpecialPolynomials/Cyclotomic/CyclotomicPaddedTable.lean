import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointFamily
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMaximalTable

/-! # A common table of frames from points of different supports

The original mask and point decoder take the same argument z. The adapter
recovers z from the class arguments, so enlarging the support leaves the
selected rows unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open RationalDeterminantOrder (dualWitness subst_dualWitness)
open RationalDoubleCoset
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def familyMask (mask : PTm 2) : PTm 2 :=
  let u := sndT (sndT (sndT (var 1)))
  let x := sndT (sndT (sndT u))
  inst2 mask (var 0) (fstT x)

theorem family_mask (mask : PTm 2) (E C P U D K z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (familyMask mask) i (classArgs E C P U D (familyArgs E C U (two*phi P) K z)) ≐
      inst2 mask i z := by
  let w := classArgs E C P U D (familyArgs E C U (two*phi P) K z)
  have e : inst2 (familyMask mask) i w =
      inst2 mask i (fstT (sndT (sndT (sndT (sndT (sndT (sndT w))))))) := by
    change Syn.subst ![i,w] (familyMask mask) = _
    simp only [familyMask,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [e]
  refine congrInst2 mask (.eqRefl i) ?_
  unfold w classArgs gramArgs RationalProjectedEnergy.frameArgs payload familyArgs
  ipra_eval!

variable {L V mask : PTm 2} {N E a C U K M z X r : PTm n}

theorem family_table (P : PTm n) (hu : Γ ⊢[PRAAx] le one U)
    (big : Γ ⊢[PRAAx] le (num 5) K) (cap : Γ ⊢[PRAAx] le K M)
    (b : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C (two*phi P)) X (two*phi P) r K)
    (ix : Γ ⊢[PRAAx] integerRect X r (two*phi P))
    (valid : Γ ⊢[PRAAx] isometricRows L V mask N E a C U (two*phi P) z) :
    let h := two*phi P
    let B := num 6*M*(phi P*U*(phi P*U))
    let D := familyCutoff L V N E C U h K z
    Γ ⊢[PRAAx] frameTable (shortRows L V) (paddedRows L V) (familyMask mask)
      N E a C P U D (U*(two*(B*B))) (familyArgs E C U h K z) := by
  dsimp only [frameTable,onRows]
  ipra_enter [hi,active] with [hu,big,cap,b,w,ix,valid] using [subst_inst2,subst_classArgs,
    subst_familyCutoff,subst_familyArgs,subst_traceBasis,subst_dualWitness,subst_basisTraceGram,
    subst_integerRect,subst_isometricRows,phi]
  ipra_scope i _ _ shifting [P,z]
  ipra_rw [family_mask] at active
  exact family_class_even L V (phi P') z' hi hu big cap b (isometric_row valid hi active) w ix

#print axioms family_mask
#print axioms family_table

end LeanProofs.IPRA.Analysis.CyclotomicFrame
