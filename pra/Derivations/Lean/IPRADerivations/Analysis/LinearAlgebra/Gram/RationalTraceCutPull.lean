import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagSupport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixTransport

/-! # The computed cut on the inverse image of the frame

The product matrix uses the inverse action. Below the cut its
columns cannot represent a nontrivial combination in the original
frame. After the cut the entire remaining list can be matched by
correcting the first columns, including for the last block. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (tailBlock)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (zero_of_independent solvable steps solve_interval steps_of_first comparisons_from)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X F B d w j k h t : PTm n}

namespace RationalTailSystem

theorem pull_interval
    (nx : Γ ⊢[PRAAx] nonzero (determinant X d))
    (map : Γ ⊢[PRAAx] matEq (matMul X B d d w) F d w)
    (rows : Γ ⊢[PRAAx] steps (matMul X F d d w) F d j h t)
    (width : Γ ⊢[PRAAx] k ≐ t*h) (size : Γ ⊢[PRAAx] j+k ≐ w) :
    Γ ⊢[PRAAx] solvable F B d j k w := by
  have ok := solve_interval rows width size
  let G := matMul X F d d w
  let U := prefixRows G F d j k w
  let V := coefficients G F d j k w
  have eq : Γ ⊢[PRAAx] matEq (matMul G (tailBlock U j k) d (j+k) k)
      (matMul F V d w k) d k := solve ok
  apply necessary (A := F) (B := B) (d := d) (j := j) (k := k) (r := w) (U := U) (X := V)
  ipra_rw [size] at eq using [subst_matEq,subst_matMul]
  ipra_rw [size] using [subst_matEq,subst_matMul]
  exact cancel_left nx (matEq_trans (matEq_symm (matMul_assoc X F _ d d w k))
    (matEq_trans eq (matEq_trans (matMul_congr_left V d w k (matEq_symm map))
      (matMul_assoc X B V d d w k))))

#print axioms pull_interval

end RationalTailSystem

namespace PairedDiscriminants.TraceProgram

open RationalIntegralPlane

variable {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f J i U V m : PTm n}

theorem CellSource.pull_disjoint (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let F := inclusions (p.g*h) h r
    let B := sourceColumns X (p.g*h) h r d
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] matEq (matMul F U d (r+h) m) (matMul B V d (x.rank*h) m) d m) →
    (Γ ⊢[PRAAx] matEq V (zeroMat (x.rank*h) m) (x.rank*h) m) := by
  intro h d r F B rank tests eq
  have fit : Γ ⊢[PRAAx] le (x.rank*h) (r+h) := le_trans (mul_le_mul_right h small) (le_add_right r h)
  exact a.disjoint_at_cut small rank tests (transport_prefix fit (inverse_image F (r+h) a.nx) eq)

theorem CellSource.pull_full_disjoint (a : p.CellSource Γ l x z s P A u N f X J i)
    (large : Γ ⊢[PRAAx] lt z.blocks x.rank) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let F := inclusions (p.g*h) h r
    let B := sourceColumns X (p.g*h) h r d
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] matEq (matMul F U d (r+h) m) (matMul B V d (r+h) m) d m) →
    (Γ ⊢[PRAAx] matEq V (zeroMat (r+h) m) (r+h) m) := by
  intro h d r F B rank eq
  have same := transport_prefix (le_refl _) (inverse_image F (r+h) a.nx) eq
  exact (zero_of_independent (cut_full rank large).andE₂ same).andE₂

theorem CellSource.pull_tail (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let j := x.rank*h
    let F := inclusions (p.g*h) h r
    let B := sourceColumns X (p.g*h) h r d
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] firstBlock X (p.g*h) d z.blocks x.rank h) →
    (Γ ⊢[PRAAx] solvable F B d j (monus r j+h) (r+h)) := by
  intro h d r j F B tests first
  have size : Γ ⊢[PRAAx] j+(monus r j+h) ≐ r+h :=
    (add_assoc _ _ _).eqSymm.eqTrans (congrAdd (eq_add_of_le (mul_le_mul_right h small)).eqSymm (.eqRefl h))
  have width : Γ ⊢[PRAAx] monus r j+h ≐ succ (monus z.blocks x.rank)*h := by
    apply add_left_cancel (a := j)
    have total := congrMul (eq_add_of_le small) (Prf.eqRefl h)
    unfold j
    exact size.eqTrans ((congrAdd total (.eqRefl h)).eqTrans (by ipra_ring))
  exact RationalTailSystem.pull_interval a.nx (inverse_image F (r+h) a.nx)
    (steps_of_first (comparisons_from tests small) first) width size

#print axioms CellSource.pull_disjoint
#print axioms CellSource.pull_full_disjoint
#print axioms CellSource.pull_tail

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
