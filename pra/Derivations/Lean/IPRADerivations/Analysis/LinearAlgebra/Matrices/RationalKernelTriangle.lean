import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingTriangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection

/-! # Lift triangles on the regular representation of the paired residue group

Every coefficient program is evaluated at the pair (lift index, parameter).
Centrality gives the two commutations with earlier kernels and their
transposes, without requiring inversion symmetry or projector equations.

These are finite convolution lifts. Identifying a specified terminal Gram
matrix with their iterated product, or realizing a varying-space theta
lift by such a family, is not a consequence of centrality alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalCommutingTriangle

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args)
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes commute_congr)
open RationalLiftChainExchange (LiftTriangleValid)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalProjectedEnergy.Regular (centralKernel subst_centralKernel central subst_central
  kernel_commutes transpose_kernel inverted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {q p d f : PTm 1} {m x : PTm n}

def kernels (c : PTm 2) (N u : PTm 1) :=
  centralKernel c (readAt N (var 1 : PTm 2)) (readAt u (var 1)) (pairT (var 0) (var 1))

def kernelTriangle (c : PTm 2) (q p d f : PTm 1) :=
  euclidean (kernels c (total q p d f) (args q p d f)) (total q p d f)

def classes (c : PTm 2) (N u m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    central c (Syn.shift N) (Syn.shift u) (pairT (var 0) (Syn.shift x)))

ipra_subst classes [Syn.shift_subst,Syn.subst_shift,subst_central,subst_pairT]

theorem kernels_at (c : PTm 2) (N u : PTm 1) (i x : PTm n) :
    inst2 (kernels c N u) i x = centralKernel c (readAt N x) (readAt u x) (pairT i x) := by
  simp only [kernels,inst2,subst_centralKernel,subst_pairT,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem kernel_pair {q p d f w : PTm n} (e : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w) :
    let N := total q p d f
    let u := args q p d f
    let A := centralKernel c N u w
    let B := centralKernel e N u z
    Γ ⊢[PRAAx] commutes A (transpose B N N) N ⋏
      commutes (transpose B N N) (transpose A N N) N := by
  intro N u A B
  exact .andI (commute_congr (transpose_kernel e d f z hq hp)
    (kernel_commutes (inverted e) (pairT u z) hq hp hc))
    (commute_transpose (kernel_commutes e z hq hp hc))

theorem classes_at {N u i : PTm n} (h : Γ ⊢[PRAAx] classes c N u m x)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] central c N u (pairT i x) := by
  ipra_elim h at i with [hi] using [classes,subst_central,subst_pairT]

theorem kernel_valid (hq : Γ ⊢[PRAAx] le two (readAt q x)) (hp : Γ ⊢[PRAAx] le two (readAt p x))
    (h : Γ ⊢[PRAAx] classes c (readAt (total q p d f) x) (readAt (args q p d f) x) m x) :
    Γ ⊢[PRAAx] LiftTriangleValid (kernelTriangle c q p d f) m x := by
  apply valid_euclidean
  unfold swaps
  ipra_enter [_hi,_hij,hj] with [hq,hp,h] using [subst_readAt,subst_classes,two]
  simp only [transposed_at,kernels_at,readAt,subst_total,subst_args] at h hq hp ⊢
  exact kernel_pair c _ hq hp (classes_at h hj)

#print axioms kernels_at
#print axioms kernel_pair
#print axioms classes_at
#print axioms kernel_valid

end LeanProofs.IPRA.Analysis.RationalCommutingTriangle
