import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedReconstruction

/-! # Integer matrices between marked flag bases

The source certificate expresses each basis element in the full
coefficient table. On the target, the identity minors recover integer
coordinates and the certificate reconstructs columns fixed by projection. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (identityMatrix subst_identityMatrix markedRowsValid)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)
open TerminalReferenceGram (literal subst_literal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d e Q P N K U Z V T R : PTm n}

def markedColumns (D d N Z : PTm n) :=
  let m := retainedFillingCount D d
  RationalRowSpanGaussianEmbedding.matrix (literal Z m N) m N

def markedMap (R A e Q K D d N Z : PTm n) :=
  let k := retainedFillingCount A e
  let m := retainedFillingCount D d
  let X := rightMap R (markedColumns D d N Z) k m N
  rightMap (identityMatrix A Q e K) X K k N

ipra_subst markedColumns
  [RationalRowSpanGaussianEmbedding.subst_matrix,subst_literal,subst_retainedFillingCount]
ipra_subst markedMap [subst_identityMatrix,subst_markedColumns,subst_retainedFillingCount,subst_rightMap]

theorem markedMap_integer (A e Q K : PTm n)
    (src : Γ ⊢[PRAAx] diagramCertificateBit D P (diagramRadix D d) d N U Z ≐ one)
    (image : Γ ⊢[PRAAx] integerRect (rightMap R (flagTable D d) (retainedFillingCount A e)
      (retainedFillingCount D d) (succ (flagDegree D d))) (retainedFillingCount A e)
        (succ (flagDegree D d))) :
    Γ ⊢[PRAAx] integerRect (markedMap R A e Q K D d N Z) K N :=
  extracted_integer _ _ _ _ (marked_image_integer src image)

theorem markedMap_exact (Z : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A e)
    (hq : Γ ⊢[PRAAx] markedRowsValid A Q e K)
    (tgt : Γ ⊢[PRAAx] diagramCertificateBit A Q (diagramRadix A e) e K V T ≐ one)
    (fixed : let k := retainedFillingCount A e
      let X := rightMap R (markedColumns D d N Z) k (retainedFillingCount D d) N
      Γ ⊢[PRAAx] same (rightMap (flagProjection A e) X k k N) X k N) :
    let k := retainedFillingCount A e
    Γ ⊢[PRAAx] same
      (rightMap (markedColumns A e K T) (markedMap R A e Q K D d N Z) k K N)
      (rightMap R (markedColumns D d N Z) k (retainedFillingCount D d) N) k N :=
  marked_reconstruction ha hq tgt fixed

#print axioms subst_markedColumns
#print axioms subst_markedMap
#print axioms markedMap_integer
#print axioms markedMap_exact

end LeanProofs.IPRA.Analysis.GaussianFillingAction
