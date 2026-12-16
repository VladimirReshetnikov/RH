import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceRecovery
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceLine

/-! # The common kernel of all grid incidence rows

Check the line equations directly on a rectangular rational
matrix. Each column of any common numerator array then satisfies
the integral constraints required by the prefix inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matMul_zero_left)
open RationalColumnDenominator (column subst_column zero_numerator)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalIntegerNormalization (normalize_preserves_value)
open SpreadTensorMatrix (rational subst_rational)
open private represents_of_rationalEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

def killed (Y m k Z N p b : PTm n) :=
  matEq (matMul (incidence Z N p b m) Y one m k) (zeroMat one k) one k

def blockKernel (Y m k Z N p : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ killed (Syn.shift Y) (Syn.shift m) (Syn.shift k)
    (Syn.shift Z) (Syn.shift N) (Syn.shift p) (var 0))

def axisKernel (Y m k Z N R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ blockKernel (Syn.shift Y) (Syn.shift m) (Syn.shift k)
    (Syn.shift Z) (Syn.shift N) (var 0))

def axisTest (c z f Y k a : PTm n) := axisKernel Y (c*pw (succ z) f) k (succ z)
  (c*pw (succ z) a) (pw (succ z) (monus f (succ a)))

def kernel (c z f Y k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ axisTest (Syn.shift c) (Syn.shift z)
    (Syn.shift f) (Syn.shift Y) (Syn.shift k) (var 0))

ipra_subst killed
ipra_subst blockKernel [Syn.shift_subst,Syn.subst_shift]
ipra_subst axisKernel [Syn.shift_subst,Syn.subst_shift]
ipra_subst axisTest
ipra_subst kernel [Syn.shift_subst,Syn.subst_shift]

theorem killed_line (Y m k Z N R p b j x D : PTm n)
    (dim : Γ ⊢[PRAAx] R*Z*N ≐ m) (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N)
    (hj : Γ ⊢[PRAAx] lt j k) (hd : Γ ⊢[PRAAx] le one D)
    (col : Γ ⊢[PRAAx] column Y m j x D) (kill : Γ ⊢[PRAAx] killed Y m k Z N p b) :
    Γ ⊢[PRAAx] zeroLine Z N p b x := by
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  have sum := incidence_entry Y m k Z N R p b zero j x D dim hp hb hi hj hd col
  have eq := rationalEq_trans (matEq_at kill hi hj) (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj))
  exact zero_numerator eq (represents_of_rationalEq sum (normalize_preserves_value _ _ hd))

theorem axis_at {Y m k Z N R p b : PTm n} (h : Γ ⊢[PRAAx] axisKernel Y m k Z N R)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] killed Y m k Z N p b := by
  have block : Γ ⊢[PRAAx] blockKernel Y m k Z N p := by
    ipra_elim h at p with [hp] using [axisKernel,subst_blockKernel]
  ipra_elim block at b with [hb] using [blockKernel,subst_killed]

theorem kernel_at {c z f Y k a : PTm n}
    (h : Γ ⊢[PRAAx] kernel c z f Y k) (ha : Γ ⊢[PRAAx] lt a f) :
    Γ ⊢[PRAAx] axisTest c z f Y k a := by
  ipra_elim h at a with [ha] using [kernel,subst_axisTest]

theorem numerator_axis (Y m k Z N R j x D : PTm n)
    (dim : Γ ⊢[PRAAx] R*Z*N ≐ m)
    (hj : Γ ⊢[PRAAx] lt j k) (hd : Γ ⊢[PRAAx] le one D)
    (col : Γ ⊢[PRAAx] column Y m j x D) (h : Γ ⊢[PRAAx] axisKernel Y m k Z N R) :
    Γ ⊢[PRAAx] vanishes Z N R x := by
  unfold vanishes zeroBlock
  ipra_enter [hp,hb] with [dim,hj,hd,col,h] using [subst_zeroLine,subst_column,subst_axisKernel]
  exact killed_line _ _ _ _ _ _ _ _ _ _ _ dim hp hb hj hd col (axis_at h hp hb)

theorem numerator_constraints (c z f Y k j x D : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hd : Γ ⊢[PRAAx] le one D)
    (col : Γ ⊢[PRAAx] column Y (c*pw (succ z) f) j x D) (h : Γ ⊢[PRAAx] kernel c z f Y k) :
    Γ ⊢[PRAAx] constraints c z f f x := by
  unfold constraints
  ipra_enter [ha] with [hj,hd,col,h] using [subst_constraint,subst_column,subst_kernel]
  unfold constraint stride
  ipra_rw [monus_self,pw_zero,Common.mul_one_right] using [subst_vanishes]
  exact numerator_axis _ _ _ _ _ _ _ _ _ (axis_size _ _ _ _ ha) hj hd col (kernel_at h ha)

#print axioms numerator_constraints

private theorem image_line (c z f Y k W a p b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (eq : Γ ⊢[PRAAx] matEq (matMul (rational c z f) W (c*pw (succ z) f) (c*pw z f) k)
      Y (c*pw (succ z) f) k)
    (ha : Γ ⊢[PRAAx] lt a f) (hp : Γ ⊢[PRAAx] lt p (pw (succ z) (monus f (succ a))))
    (hb : Γ ⊢[PRAAx] lt b (c*pw (succ z) a)) :
    Γ ⊢[PRAAx] killed Y (c*pw (succ z) f) k (succ z) (c*pw (succ z) a) p b := by
  let m := c*pw (succ z) f
  let s := c*pw z f
  let B := incidence (succ z) (c*pw (succ z) a) p b m
  exact matEq_trans (matMul_congr_right B one m k (matEq_symm eq))
    (matEq_trans (matEq_symm (matMul_assoc B (rational c z f) W one m s k))
      (matEq_trans (matMul_congr_left W one s k (incidence_zero _ _ _ _ _ _ hc hz ha hp hb))
        (matMul_zero_left one s k W)))

theorem image_in_kernel (c z f Y k W : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (eq : Γ ⊢[PRAAx] matEq (matMul (rational c z f) W (c*pw (succ z) f) (c*pw z f) k)
      Y (c*pw (succ z) f) k) :
    Γ ⊢[PRAAx] kernel c z f Y k := by
  unfold kernel axisTest axisKernel blockKernel
  ipra_enter [ha,hp,hb] with [hc,hz,eq] using [subst_killed,subst_matEq,subst_matMul,subst_rational]
  exact image_line _ _ _ _ _ _ _ _ _ hc hz eq ha hp hb

#print axioms image_in_kernel

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
