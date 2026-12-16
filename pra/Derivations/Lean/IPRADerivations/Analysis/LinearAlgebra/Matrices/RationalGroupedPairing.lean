import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPiecePairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixPartition

/-! # Pairing estimates for pieces computed by grouping terms

Use the original input range for both factors of every pairing.
A label mask keeps the terms of one piece. The other mask keeps
the complement, or everything when the label is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalClearedSums (rectangle)
open RationalMatrixAlgebra (matEq matEq_of_eq matEq_refl matEq_trans)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalGreedySubspaceSelection (matSum)
open RationalMetricTraceInequalities (hsNormSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X L R W : PTm 2}
variable {G H s N K J a b z x y r j : PTm n}

def kept (tag X : PTm 2) := GaussianRationalFubini.rowBody (masked tag X)

theorem grouped_square
    (h : Γ ⊢[PRAAx] rectangle L R W (crossBody (kept tag X) (kept tag X)) J N N a b y r
      (crossData G H s (arguments j s z x) (arguments j s z x))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (hsNormSq G H (inst2 (grouped tag X) j (groups N s z x)) s s)) (natCode (ap2 (sumF W) J y)) :=
  square_of_pairs (matEq_of_eq (grouped_at _ _ _ _ _ _ _)) h

theorem grouped_signed (cover : Γ ⊢[PRAAx] covers tag N K z)
    (h : Γ ⊢[PRAAx] rectangle L R W (crossBody (others tag X) (kept tag X)) J N N a b y r
      (crossData G H s (arguments j s z x) (arguments j s z x))) :
    let F := grouped tag X
    let u := groups N s z x
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (crossValue G H (matSum F K u s) (inst2 F j u) s j)) (natCode (ap2 (sumF W) J y)) := by
  intro F u
  have total := partition_sum X s x cover
  refine signed_of_pairs (matEq_of_eq (grouped_at _ _ _ _ _ _ _)) ?_ ?_ h
  · ipra_enter [e] with [total]
    exact matEq_trans total (all_others tag X _ _ _ _ e)
  · ipra_enter [ne] with [total]
    exact matEq_trans (matSub_congr_matEq total (matEq_refl _ _ _)) (rest_others tag X _ _ _ _ ne)

#print axioms grouped_square
#print axioms grouped_signed

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
