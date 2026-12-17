import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScreen
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignPermutation

/-! # Screening before a partition into labelled matrix sums

For the sum over all labels, discarded terms may cancel across labels.
The result is equality of the matrix codes consumed by later programs. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matEq)
open RationalGreedySubspaceSelection (matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D X tag p q : PTm 2} {N K s i x z w : PTm n}

theorem output_total (X : PTm 2) (s x : PTm n)
    (cover : Γ ⊢[PRAAx] covers tag N K (pairT i z)) :
    Γ ⊢[PRAAx] inst2 (pieceSum (byOutput tag X)) i (sumData s K (groupData N s z x)) ≐
      matSum X N (pairT i x) s :=
  (total_at tag X i K N s z x).eqTrans (sum_code_of_matEq (partition_sum X _ _ cover))

theorem total_of_cancellation (cover : Γ ⊢[PRAAx] covers tag N K (pairT i z))
    (size : Γ ⊢[PRAAx] widths D N (pairT i x) s)
    (cancel : Γ ⊢[PRAAx] matEq (matSum (omitAt A B D X) N (pairT i x) s) (zeroMat s s) s s) :
    Γ ⊢[PRAAx] inst2 (pieceSum (byOutput tag (retain A B D X))) i
      (sumData s K (groupData N s z x)) ≐ matSum X N (pairT i x) s :=
  (output_total _ _ _ cover).eqTrans
    (sum_code_of_cancellation (split_screen A B X size) cancel).eqSymm

theorem total_of_reversal (cover : Γ ⊢[PRAAx] covers tag N K (pairT i z))
    (size : Γ ⊢[PRAAx] widths D N (pairT i x) s)
    (flip : Γ ⊢[PRAAx] reverses (omitAt A B D X) p q N (pairT i x) s w) :
    Γ ⊢[PRAAx] inst2 (pieceSum (byOutput tag (retain A B D X))) i
      (sumData s K (groupData N s z x)) ≐ matSum X N (pairT i x) s :=
  total_of_cancellation cover size (sum_zero_of_reversal flip)

#print axioms output_total
#print axioms total_of_cancellation
#print axioms total_of_reversal

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
