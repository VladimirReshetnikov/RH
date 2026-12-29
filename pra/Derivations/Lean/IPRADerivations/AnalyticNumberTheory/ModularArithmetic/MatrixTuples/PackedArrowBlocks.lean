import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowMove

/-! # The multipliers for reversal depend only on the arrows

The shear fixes the initial columns on the right and the
quotient rows on the left. Consequently the blocks that transport
the parameters can be read before the change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e m b c r t A P B C D U X Y Z V S T K L R z : PTm n}

open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalRadicalConjugacy (compress embed)

def arrowBlock (p a C X S m b c : PTm n) :=
  packedBlock p (a+one) C X (undoPower p a S m) m b c

ipra_subst arrowBlock [subst_packedBlock,subst_ap2,subst_undoPower]

theorem arrow_blocks (p a c t Y Z S T z : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := liftedMove p a m b r B U z
    let G := readForward p a m M S
    let F := readBackward p a m M T
    Γ ⊢[PRAAx] arrowBlock p a Y B T m c b ≐ packedBlock p (a+one) Y B F m c b ⋏
      arrowBlock p a U Z S m r t ≐ packedBlock p (a+one) U Z G m r t := by
  intro M G F
  have l : Γ ⊢[PRAAx] compress Y B (undoPower p a T m) m c b ≐ compress Y B F m c b := by
    unfold F M readBackward liftedMove fractionalMove complement compress embed
    apply product_code
    ipra_mat_expr [ub]
  have q : Γ ⊢[PRAAx] compress U Z (undoPower p a S m) m r t ≐ compress U Z G m r t := by
    unfold G M readForward liftedMove fractionalMove RationalRadicalConjugacy.shear compress embed
    apply product_code
    ipra_mat_expr [ub]
  unfold arrowBlock packedBlock
  ipra_rw [l,q] using [subst_localPack]
  exact .andI (.eqRefl _) (.eqRefl _)

#print axioms arrow_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
