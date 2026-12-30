import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorScheduleBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepresentativePairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealifiedTuple

/-! # Tensor data for a weighted comparison

One list of representatives, isometries and tensor maps determines
the input of both tests. The scalar normalization concerns only the
sum of the first tables. The full tensor evaluations are checked
before choosing the first vectors, and the norm estimates after. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorSchedule

open_ipra

open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalClassMetric (blocks)
open RationalClassSchedule (atTerm data matrices representative_bound representative_separated validList)
open RationalGaussianEmbedding (scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalRealification (realify repeatRows scalarAction)
open RationalRowProducts (count units slices schedule separated pieceBounds realify_tuple_pieces)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalTensorColumn (tuple)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o T A X J I D U S : PTm 2}
  {N M s m c b r p d z y G V k u L g a f P R Y Z : PTm n}

theorem comparison_tables
    (width : Γ ⊢[PRAAx] le (s*m) M) (hp : Γ ⊢[PRAAx] le p M) (hd : Γ ⊢[PRAAx] le d M)
    (ok : Γ ⊢[PRAAx] validList o T J I N s m c z y G)
    (pair : Γ ⊢[PRAAx] tests T A J I D U (repeatRows S) N s m c (b*two) r y G V k p d u L)
    (norm : Γ ⊢[PRAAx] matEq (matMul (scalarAction a f (c*b))
      (matSum (leftTable X D I) N (input m r (b*two) c p d u y) ((c*b)*two+p))
      ((c*b)*two) ((c*b)*two) p) P ((c*b)*two) p)
    (sym : Γ ⊢[PRAAx] symmetric (realify Y Z b b) (b*two))
    (pos : Γ ⊢[PRAAx] positivePivots (realify Y Z b b) (b*two))
    (price : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (bound : Γ ⊢[PRAAx] sizes o J A X N m r (b*two) z y G (realify Y Z b b) g R) :
    let h := input m r (b*two) c p d u y
    let v := schedule N M (data s m c (b*two) z h)
    let E := slices (matrices o (raw T) (fixedMap A X) (raw J) (raw I))
    let Q := slices (atTerm (leftTable X D I))
    let F := slices (atTerm (rightTable X D I (repeatRows S)))
    let H := realify (tuple Y c b) (tuple Z c b) (c*b) (c*b)
    Γ ⊢[PRAAx] separated count units E Q F S (c*b) (s*m) v (blocks o G s m z) V k p d u L a f P ⋏
      pieceBounds count units E ((c*b)*two) (s*m) v N (blocks o G s m z) H (multiply (natCode g) R) := by
  intro h v E Q F H
  have good := valid_input (b*two) r p d u ok
  exact .andI
    (representative_separated width hp hd good (values_input X pair)
      (actions X D I (repeatRows S) N m r (b*two) c p d u y) norm)
    (realify_tuple_pieces (representative_bound width sym pos price good (caps_input c p d u bound)))

#print axioms comparison_tables

end LeanProofs.IPRA.Analysis.RationalTensorSchedule
