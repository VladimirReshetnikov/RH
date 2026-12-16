import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalExceptionalCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedSide

/-! # Integral test entries of a computed side

Only the original lift, the level and the test equation are needed.
The rank estimate and the metric bounds play no role in the evaluation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (matAdd)
open RationalExceptionalImage (exceptional_coordinates)
open RationalImageLattice (solve)
open RationalIntegralBlocks (integerRect)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms values)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D F X Z R K a b m k M e : PTm n}

theorem side_entries (z : CutData n) (H U V L E W G Y j : PTm n)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b)
    (ir : Γ ⊢[PRAAx] integerRect R e (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul (forms H E b e) (hcatMat C D b m k) e b (m+k))
      (matAdd R (matMul K (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k)) :
    let s := z.computeSide H U V A C X Z L F R E W G Y a b m k M e j
    Γ ⊢[PRAAx] integerRect s.entries e s.cut.q ⋏
      matEq (values H E s.cut.extra b e s.cut.q) s.entries e s.cut.q := by
  have is := (solve ix hm (le_refl (RationalIntegralProjection.rank (vcatMat A C a b m) (a+b) m))).andE₁
  have init := RationalPairingValues.values src ix iz ir eq
  have val := RationalPairingValues.values_mul init.andE₁ init.andE₂ is
  exact exceptional_coordinates (matSub U V b b) b val.andE₁ val.andE₂

#print axioms side_entries

end LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData
