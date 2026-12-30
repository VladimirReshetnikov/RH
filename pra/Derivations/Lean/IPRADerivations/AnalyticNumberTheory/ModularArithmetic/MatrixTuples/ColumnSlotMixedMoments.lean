import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCommonWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPairedExpansions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotIndex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedCharacterMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # One pair of multiplication tables for all powers of a marked product

The second exponent is positive. Its base supplies the initial
common expansion, and commutation with the slot action allows
the final factor to be moved cyclically. -/

set_option autoImplicit false
set_option maxHeartbeats 2220000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalFiberSum (columnWeight)
open RationalMatrixAlgebra (matEq subst_matEq subst_matMul)
open RationalMatrixAverages (transition weighted mixed_moments)
open RationalProjectedEnergy (preserves preserves_at subst_preserves commute_weighted)
open RationalProjectedEnergy.Regular (Span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G c D E : PTm 2}
  {q p d f l s j r t K x y z u w A B T S : PTm n}

theorem slotActions_preserves (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (op : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] preserves Span.columnActions T N (l*N)
        (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f))) :
    Γ ⊢[PRAAx] preserves slotActions T (Tuple.total q d one) (l*Simultaneous.total q p d f)
      (slotArgs q p d f j r t l zero) := by
  dsimp only at op
  unfold preserves
  ipra_enter [hv] with [hq,hp,hj,hr,ht,op] using [subst_matEq,subst_matMul,subst_inst2,
    subst_slotArgs,subst_preserves,Tuple.subst_total,Simultaneous.subst_total,Simultaneous.subst_args,
    RationalProjectedEnergy.Regular.subst_data,subst_ap2,PTm.subst_monus]
  ipra_rw* [slotActions_at] using [subst_matEq,subst_matMul]
  exact preserves_at op (fixedIndex_lt hq hp hj hr ht hv)

theorem slotComparison_of_transitions (i k : PTm n)
    (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (h : Γ ⊢[PRAAx] comparesGenerators F G q p d f l s j r t K x y)
    (a : Γ ⊢[PRAAx] transition F D A K (l*Simultaneous.total q p d f) x w)
    (b : Γ ⊢[PRAAx] transition G D B K (s*Simultaneous.total q p d f) y w)
    (e : Γ ⊢[PRAAx] transition F E T K (l*Simultaneous.total q p d f) x u)
    (e' : Γ ⊢[PRAAx] transition G E S K (s*Simultaneous.total q p d f) y u)
    (left : let m := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq T (weighted c F K z x m) m m)
    (right : let m := s*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq S (weighted c G K z y m) m m)
    (pt : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] preserves Span.columnActions T N (l*N)
        (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f)))
    (ps : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] preserves Span.columnActions S N (s*N)
        (RationalProjectedEnergy.Regular.data s N (Simultaneous.args q p d f))) :
    Γ ⊢[PRAAx] slotComparison q p d f l s
      (testProduct q p d f l A T i k) (testProduct q p d f s B S i k) j r t := by
  let X := testProduct q p d f l A T i k
  let Y := testProduct q p d f s B S i k
  let H := slotTraceGap q p d f l s X Y j r t
  let W := radicalTest q d H
  have eq := comparesGenerators_at h (radicalTest.cancels H hf)
  exact mixed_moments i k eq a b e e' left right
    (commute_weighted columnWeight W (slotActions_preserves hf.andE₁ hp hj hr ht pt))
    (commute_weighted columnWeight W (slotActions_preserves hf.andE₁ hp hj hr ht ps))

#print axioms slotActions_preserves
#print axioms slotComparison_of_transitions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
