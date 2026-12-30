import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepresentativeValues
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScheduledSum

/-! # Separating a comparison map assembled from representatives

For complex coordinates the two real rows of a coordinate use
one right factor. Agreement of first factors is tested on the sum
of the original matrices, with no reference to the transports,
the class metric or the choice of a common width. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalClassSchedule

open_ipra

open RationalClassMetric (blocks)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra
open RationalRealification (scalarAction repeatRows)
open RationalRowProducts (count units slices schedule separated termActions scheduled_sum
  subst_factors subst_splitTables)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o T B J I U F Q S : PTm 2}
  {s m c b z y G V k d L r N M u a f P : PTm n}

theorem first_sum (Q : PTm 2) (s m c b z y N : PTm n)
    (hr : Γ ⊢[PRAAx] le r M) :
    Γ ⊢[PRAAx] matEq
      (RationalRowProducts.combine count units (slices (atTerm Q)) ((c*b)*two) r
        (schedule N M (data s m c (b*two) z y)))
      (matSum Q N y ((c*b)*two+r)) ((c*b)*two) r := by
  apply scheduled_sum _ _ _ _ _ _ hr
  unfold RationalRowProducts.sameTerms
  ipra_enter [_ht] using [subst_inst2,subst_data]
  exact atTerm_at Q _ _ _ _ _ _ _

theorem representative_separated
    (width : Γ ⊢[PRAAx] le (s*m) M) (hr : Γ ⊢[PRAAx] le r M) (hd : Γ ⊢[PRAAx] le d M)
    (ok : Γ ⊢[PRAAx] validList o T J I N s m c z y G)
    (v : Γ ⊢[PRAAx] valueList T B J I U F N s m c (b*two) y G V k d L)
    (split : Γ ⊢[PRAAx] termActions Q (repeatRows S) F N (c*(b*two)) r d y u)
    (first : Γ ⊢[PRAAx] matEq (matMul (scalarAction a f (c*b)) (matSum Q N y ((c*b)*two+r))
      ((c*b)*two) ((c*b)*two) r) P ((c*b)*two) r) :
    Γ ⊢[PRAAx] separated count units (slices (matrices o T B J I)) (slices (atTerm Q))
      (slices (atTerm F)) S (c*b) (s*m) (schedule N M (data s m c (b*two) z y))
      (blocks o G s m z) V k r d u L a f P := by
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_rw [mul_assoc c b two] using [subst_factors]
    exact representative_factors width hd ok v
  · ipra_rw [mul_assoc c b two] using [subst_splitTables]
    exact representative_split s m z hr hd split
  · exact matEq_trans (matMul_congr_right _ _ _ _ (first_sum Q s m c b z y N hr)) first

#print axioms first_sum
#print axioms representative_separated

end LeanProofs.IPRA.Analysis.RationalClassSchedule
