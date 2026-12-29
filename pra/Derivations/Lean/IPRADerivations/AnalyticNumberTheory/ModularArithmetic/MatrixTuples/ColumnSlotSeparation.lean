import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRegularSlot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotDuality

/-! # Transporting an intertwiner past the other coordinates

Once the marked action is known, the map for the complementary
coordinates is obtained by composing the first map with their
regular action. This step uses right orthogonality. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t l i a h m y E R : PTm n}

theorem fixedAction_strip (l : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] matEq (matMul (fixedAction q p d f j r t l zero)
      (transpose (fixedAction q p d f j r t l i) k k) k k k)
      (transpose (fixedAction q p d f j zero zero l i) k k) k k := by
  have e := matEq_trans (transpose_congr_matEq (fixedAction_product l hq hp hj hr ht hi))
    (transpose_matMul _ _ _ _ _)
  have orth := fixedAction_orthogonal l hq hp hj hr ht (Tuple.total_pos d one hq)
  dsimp only at orth ⊢
  ipra_mat_mul [e,orth]

theorem slotDualRow.insert (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (link : Γ ⊢[PRAAx] slotDualRow A q p d f j zero zero a h m y l E R i) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] slotDualRow A q p d f j r t a h m y l E
      (matMul R (fixedAction q p d f j r t l zero) m k k) i := by
  have strip := fixedAction_strip l hq hp hj hr ht hi
  dsimp only [slotDualRow] at link ⊢
  exact matEq_trans link (matEq_symm (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matMul_congr_right R _ _ _ strip)))

theorem slotLinks.insert (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (links : Γ ⊢[PRAAx] slotLinks A q p d f j zero zero a h m y l E R) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] slotLinks A q p d f j r t a h m y l E
      (matMul R (fixedAction q p d f j r t l zero) m k k) := by
  dsimp only [slotLinks]
  ipra_enter [hi] with [hq,hp,hj,hr,ht,links] using [subst_slotLinks,Tuple.subst_total,subst_ap2,PTm.subst_monus,
    subst_slotDualRow,subst_matMul,subst_fixedAction,Simultaneous.subst_total]
  ipra_scope i _ _
  ipra_specialize links at i as row with [hi] using [slotLinks,subst_slotDualRow]
  exact slotDualRow.insert hq hp hj hr ht hi row

#print axioms fixedAction_strip
#print axioms slotDualRow.insert
#print axioms slotLinks.insert

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
