import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotAxis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraceProduct

/-! # Testing the action on a selected subspace

The tested identity sum can factor through a smaller space
than the untested sum. The complementary indices enter through
one restriction, independent of the marked index. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 29300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest
  subst_signatureDepth subst_multiplicativeAction subst_commutingTest
  coarseIntegral)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalInvariantSubspace (restrict subst_restrict extension subst_extension test_restrict_product)
open RationalMatrixAverages (test_factor_dual)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t a h c U m y l v B L T X S R i : PTm n}

def slotRestriction (q p d f j r t l v B L i : PTm n) :=
  restrict B L (fixedAction q p d f j r t l i) (l*Simultaneous.total q p d f) v

def restrictedSlotRow (A : PTm 2) (q p d f j a h m y l v B L S i : PTm n) :=
  matEq (matMul (inst2 A (slotLift q d a h i) y) S m m v)
    (matMul S (transpose (slotRestriction q p d f j zero zero l v B L i) v v) m v v) m v

def restrictedSlotLinks (A : PTm 2) (q p d f j a h m y l v B L S : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    restrictedSlotRow A (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift j) (Syn.shift a) (Syn.shift h) (Syn.shift m) (Syn.shift y)
      (Syn.shift l) (Syn.shift v) (Syn.shift B) (Syn.shift L) (Syn.shift S) (var 0))

ipra_subst slotRestriction [subst_restrict,subst_fixedAction,Simultaneous.subst_total]
ipra_subst restrictedSlotRow [subst_matEq,subst_matMul,subst_inst2,subst_slotLift,subst_transpose,
  subst_slotRestriction]
ipra_subst restrictedSlotLinks [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_restrictedSlotRow]

theorem restrictedSlotLinks.exactTrace (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (base : let k := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq (matMul B (slotRestriction q p d f j r t l v B L zero) k v v)
        (matMul (fixedAction q p d f j r t l zero) B k k v) k v)
    (ext : let k := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq (extension B L T k v) X k k)
    (src : Γ ⊢[PRAAx] matEq (testedIdentity A q d a h c U m y) (matMul S R m v m) m m)
    (low : Γ ⊢[PRAAx] matEq (matMul R S v m v)
      (transpose (matMul (slotRestriction q p d f j r t l v B L zero) T v v v) v v) v v)
    (links : Γ ⊢[PRAAx] restrictedSlotLinks A q p d f j a h m y l v B L S) :
    Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X := by
  dsimp only at base ext
  unfold exactSlotTrace
  ipra_enter [hi] with [hf,hp,hj,act,comm,hr,ht,base,ext,src,low,links] using [subst_field,
    subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,subst_ap2,subst_slotTraceAt,
    subst_matEq,subst_matMul,subst_slotRestriction,subst_fixedAction,subst_extension,subst_transpose,
    subst_testedIdentity,Tuple.subst_total,Simultaneous.subst_total,PTm.subst_monus,subst_restrictedSlotLinks]
  ipra_scope i _ _ shifting [l,c]
  ipra_specialize links at i as row with [hi] using [restrictedSlotLinks,subst_restrictedSlotRow]
  have prod := fixedAction_product l' hf.andE₁ hp hj hr ht hi
  have e := matTrace_congr_matEq (slotOperator.tested c' hf act comm hi)
  have pull := test_factor_dual src low row
  exact (coarseIntegral.trace _ _ _ _ _ _ _ _ _ _ _).eqTrans (e.eqTrans
    (pull.eqTrans (test_restrict_product prod base ext)))

#print axioms restrictedSlotLinks.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
