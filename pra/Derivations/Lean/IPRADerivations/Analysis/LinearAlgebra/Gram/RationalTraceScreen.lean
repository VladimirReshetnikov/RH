import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCharacterTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagProbeSearch
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScreen

/-! # Restrict a trace amplitude to terms with agreeing flag characters

Read the dimensions from the term payload, after the common index.
The motion is evaluated on the original output and term number.
No test of the amplitude or the other term in a pair enters the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalIntegralPlane (inclusions subst_inclusions flagCharacters)
open RationalMatrixAlgebra
open RationalMatrixFamilies (byOutput groupData retain omitAt retained_value widths screen_output)
open RationalTailSystem (failedProbe subst_failedProbe tested_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F tag : PTm 2} {i k a m g t f y : PTm n}

def position (X g t f : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let B := inclusions (g*h) h (t*h)
  failedProbe (matMul X B (u*h) (u*h) (t*h+h)) B u t h

ipra_subst position [subst_failedProbe,subst_matMul,subst_inclusions]

def header (m g t f y : PTm n) := pairT m (pairT g (pairT t (pairT f y)))
def input (a m g t f y : PTm n) := pairT a (header m g t f y)

ipra_subst header
ipra_subst input [subst_header]

def width : PTm 2 := fstT (sndT (sndT (var 1)))
def blocks : PTm 2 := fstT (sndT (sndT (sndT (sndT (var 1)))))

def check (X : PTm 2) :=
  let z := sndT (sndT (sndT (var 1)))
  position X (fstT z) blocks (fstT (sndT (sndT z)))

def screened (X F : PTm 2) := retain (check X) blocks width F
def discarded (X F : PTm 2) := omitAt (check X) blocks width F

theorem width_at (i k a m g t f y : PTm n) :
    Γ ⊢[PRAAx] inst2 width k (pairT i (input a m g t f y)) ≐ m := by
  ipra_eval [width,input,header]

theorem blocks_at (i k a m g t f y : PTm n) :
    Γ ⊢[PRAAx] inst2 blocks k (pairT i (input a m g t f y)) ≐ t := by
  ipra_eval [blocks,input,header]

theorem check_at (X : PTm 2) (i k a m g t f y : PTm n) :
    let w := pairT i (input a m g t f y)
    Γ ⊢[PRAAx] inst2 (check X) k w ≐ position (inst2 X k w) g t f := by
  dsimp only
  ipra_eval [check,blocks,input,header,subst_position]

theorem surviving (nz : Γ ⊢[PRAAx] neg (matEq
    (inst2 (screened X F) k (pairT i (input a m g t f y))) (zeroMat m m) m m)) :
    let w := pairT i (input a m g t f y)
    Γ ⊢[PRAAx] flagCharacters (inst2 X k w) g (g+one+(t+t)) t (two*f) ⋏
      (inst2 (screened X F) k w ≐ inst2 F k w) := by
  intro w
  simp only [screened,inst2,RationalMatrixFamilies.subst_retain] at nz ⊢
  have law := retained_value (width_at _ _ _ _ _ _ _ _) nz
  have e := (check_at X i k a m g t f y).eqSymm.eqTrans
    (law.andE₁.eqTrans (blocks_at _ _ _ _ _ _ _ _))
  exact .andI ((tested_all _ _ _ _ _).iffMp e) law.andE₂

theorem output_eq {N j z : PTm n}
    (cancel : Γ ⊢[PRAAx] matEq (inst2 (byOutput tag (discarded X F)) j
      (pairT i (groupData N m z (input a m g t f y)))) (zeroMat m m) m m) :
    let w := pairT i (groupData N m z (input a m g t f y))
    Γ ⊢[PRAAx] inst2 (byOutput tag F) j w ≐ inst2 (byOutput tag (screened X F)) j w := by
  have size : Γ ⊢[PRAAx] widths width N (pairT i (input a m g t f y)) m := by
    unfold widths
    ipra_enter [_hk] using [subst_inst2,subst_pairT,subst_input]
    exact width_at _ _ _ _ _ _ _ _
  exact screen_output size cancel

#print axioms check_at
#print axioms surviving
#print axioms output_eq

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
