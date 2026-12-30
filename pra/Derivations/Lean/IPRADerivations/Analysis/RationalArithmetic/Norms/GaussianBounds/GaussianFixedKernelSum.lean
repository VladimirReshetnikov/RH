import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianKernelComparison
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Summing rotations against a fixed kernel

At each inner index the kernel has the same value in every
rotation. Sum the translated values at that index first, then
multiply by the common kernel value. Both ranges may be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 1790000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowFirst column columnBody columnSumBody column_entry column_sum_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A a t : PTm 2} {N M i x : PTm n}

def rotationMatrix (P t : PTm 2) : PTm 3 :=
  inst2 P (var 1) (inst2 t (var 0) (var 2))

def rotationBody (P t : PTm 2) := columnBody (rotationMatrix P t)
def rotationTotal (P t : PTm 2) := columnSumBody (rotationMatrix P t)

private theorem rotation_entry (P t : PTm 2) (j i x : PTm n) :
    inst3 (rotationMatrix P t) j i x = inst2 P i (inst2 t j x) := by
  simp [rotationMatrix,inst3]

theorem rotationBody_at (P t : PTm 2) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rotationBody P t) j (pairT i x) ≐ inst2 P i (inst2 t j x) := by
  rw [← rotation_entry P t j i x]
  exact column_entry _ _ _ _

theorem rotationTotal_at (P t : PTm 2) (i N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rotationTotal P t) i (pairT N x) ≐ sum (rotationBody P t) N (pairT i x) :=
  column_sum_at (rotationMatrix P t) i N x

def fixedAt (A a t : PTm 2) (N i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 A (Syn.shift i) (inst2 t (var 0) (Syn.shift x)) ≐
      inst2 a (Syn.shift i) (pairT (Syn.shift N) (Syn.shift x))))

def fixedKernel (A a t : PTm 2) (N M x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ fixedAt A a t (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst fixedAt [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_pairT]
ipra_subst fixedKernel [Syn.shift_subst,Syn.subst_shift,subst_fixedAt]

private theorem kernel_as_rows (P A t : PTm 2) (N M x : PTm n) :
    Γ ⊢[PRAAx] kernelSum P A t N M x ≐ rowFirst (rotationMatrix (qmul P A) t) N M x := by
  ipra_qsum_congr [_hj] using [kernelSum]
  refine (kernelBody_at P A t (Syn.shift M) (var 0) (Syn.shift x)).eqTrans ?_
  ipra_qsum_congr [_hi] using [subst_inst2]
  rw [rotation_entry]
  exact .eqRefl _

private theorem fixed_column (P : PTm 2) (h : Γ ⊢[PRAAx] fixedAt A a t N i x) :
    Γ ⊢[PRAAx] column (rotationMatrix (qmul P A) t) i N x ≐
      qmul (column (rotationMatrix P t) i N x) (inst2 a i (pairT N x)) := by
  ipra_qsum_congr [hj] using [subst_inst2,subst_pairT]
  rw [rotation_entry,rotation_entry]
  simp only [inst2,subst_qmul]
  exact qmul_congr (.eqRefl _) (h.allOpen.wk.impE hj)

theorem kernelSum_fixed (P : PTm 2) (fixed : Γ ⊢[PRAAx] fixedKernel A a t N M x) :
    Γ ⊢[PRAAx] kernelSum P A t N M x ≐ sum (qmul (rotationTotal P t) a) M (pairT N x) := by
  refine (kernel_as_rows P A t N M x).eqTrans ?_
  ipra_qsum_fubini
  ipra_qsum_congr [hi]
  simp only [inst2,subst_qmul]
  exact (fixed_column P (fixed.allOpen.wk.impE hi)).eqTrans
    (qmul_congr (rotationTotal_at P t _ _ _).eqSymm (.eqRefl _))

#print axioms rotationBody_at
#print axioms rotationTotal_at
#print axioms kernelSum_fixed

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
