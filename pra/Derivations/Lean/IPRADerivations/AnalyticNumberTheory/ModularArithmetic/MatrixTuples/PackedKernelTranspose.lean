import IPRADerivations.Combinatorics.WeightedTests.ResidueIncidence
import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixKernel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrobeniusAdjoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslations

/-! # Counting matrices killed by a rectangular matrix and by its transpose

The tests ⟨Y, AX⟩ = 0 and ⟨X, AᵀY⟩ = 0 define the same incidence table.
The domain and codomain sizes appear separately when counting its rows and columns.
In particular, each extra row of A contributes one factor of p per test column
to the kernel count of its transpose. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
  (coincidenceTests coincidence_count exactTests kernel_balance)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m l d A X : PTm n}

def kernelTest : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  eqb (mul (fstT a) (sndT a) (fstT b) (sndT b) (sndT (var 1)) (var 0)) zero

def kernelCount (p m l d A : PTm n) := ap2 (sumF kernelTest) (size p l d) (dims p m l d A)

ipra_subst kernelCount [subst_size,subst_dims]

theorem kernelTest_at (p m l d A X : PTm n) :
    Γ ⊢[PRAAx] inst2 kernelTest X (dims p m l d A) ≐ eqb (mul p m l d A X) zero := by
  unfold dims
  ipra_eval [kernelTest,subst_eqb,subst_mul]

def kernelPair : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let p := fstT a
  let m := sndT a
  let d := sndT b
  eqb (frobenius p m d (var 1) (mul p m (fstT b) d (sndT (var 2)) (var 0))) zero

theorem frobenius_zero (p m d X : PTm n) :
    Γ ⊢[PRAAx] frobenius p m d X zero ≐ zero :=
  (congrAp2 remF (Combinatorics.WeightedTests.ResiduePivot.dot_zero _ _ _) (.eqRefl _)).eqTrans
    (rem_zero _)

theorem kernelPair_at (p m l d A X Y : PTm n) :
    Γ ⊢[PRAAx] inst3 kernelPair X Y (dims p m l d A) ≐
      eqb (frobenius p m d Y (mul p m l d A X)) (frobenius p m d Y zero) := by
  refine Prf.eqTrans ?_ (Common.congrEqb (.eqRefl _) (frobenius_zero _ _ _ _).eqSymm)
  unfold dims
  ipra_eval [kernelPair,subst_frobenius,subst_eqb,subst_mul]

theorem kernelPair_adjoint (m l d A X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] inst3 kernelPair X Y (dims p m l d A) ≐
      eqb (frobenius p l d X (mul p l m d (transpose p m l A) Y)) (frobenius p l d X zero) :=
  (kernelPair_at _ _ _ _ _ _ _).eqTrans (Common.congrEqb
    ((frobenius_symm _ _ _ _ _).eqTrans (frobenius_left _ _ _ _ _ _ hp))
    ((frobenius_zero _ _ _ _).eqTrans (frobenius_zero _ _ _ _).eqSymm))

private theorem kernelPair_count {F : PTm 2} {z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] coincidenceTests F (size p m d) p (d*m) (mul p m l d A X) zero z) :
    let L := size p m d
    Γ ⊢[PRAAx] p * ap2 (sumF F) L z ≐ L + pred p * L * inst2 kernelTest X (dims p m l d A) := by
  have u := le_trans Common.one_le_two hp.andE₁
  exact (coincidence_count hp (size_eq _ _ _) (mul_lt _ _ _ _ _ u) (zero_lt _ _ u) e).eqTrans
    (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (kernelTest_at _ _ _ _ _ _).eqSymm))

theorem kernelPair_rows (m l d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let z := dims p m l d A
    Γ ⊢[PRAAx] exactTests (oB kernelPair) kernelTest p (size p l d) (size p m d) z z := by
  unfold exactTests
  ipra_enter [_hx] with [hp] using [subst_size,subst_dims,subst_inst2]
  refine (congrMul (.eqRefl _) (oB_at _ _ _ _)).eqTrans (kernelPair_count hp ?_)
  unfold coincidenceTests
  ipra_enter [_hy] using [subst_dims,subst_size,subst_mul]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact kernelPair_at _ _ _ _ _ _ _

theorem kernelPair_columns (m l d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] exactTests (pB kernelPair) kernelTest p (size p m d) (size p l d)
      (dims p m l d A) (dims p l m d (transpose p m l A)) := by
  have u := le_trans Common.one_le_two hp.andE₁
  unfold exactTests
  ipra_enter [_hy] with [hp,u] using [subst_size,subst_dims,subst_inst2,subst_transpose]
  refine (congrMul (.eqRefl _) (pB_at _ _ _ _)).eqTrans (kernelPair_count hp ?_)
  unfold coincidenceTests
  ipra_enter [_hx] with [u] using [subst_dims,subst_size,subst_mul,subst_transpose]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact kernelPair_adjoint _ _ _ _ _ _ u

theorem kernelCount_balance (m l d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] size p m d * kernelCount p m l d A ≐
      size p l d * kernelCount p l m d (transpose p m l A) :=
  kernel_balance hp.andE₁ (kernelPair_rows _ _ _ _ hp) (kernelPair_columns _ _ _ _ hp)

theorem size_add_rows (p l h d : PTm n) :
    Γ ⊢[PRAAx] size p (l+h) d ≐ size p l d * size p h d :=
  (size_eq _ _ _).eqTrans ((congrAp2 powF (IPRA.mul_add _ _ _) (.eqRefl _)).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (size_eq _ _ _).eqSymm (size_eq _ _ _).eqSymm)))

theorem kernelCount_transpose (l h d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] kernelCount p l (l+h) d (transpose p (l+h) l A) ≐
      size p h d * kernelCount p (l+h) l d A :=
  Common.mul_cancel_eq (Common.pos_of_one_le (zero_lt l d (le_trans Common.one_le_two hp.andE₁)))
    ((kernelCount_balance _ _ _ _ hp).eqSymm.eqTrans
      ((congrMul (size_add_rows _ _ _ _) (.eqRefl _)).eqTrans (IPRA.mul_assoc _ _ _)))

#print axioms kernelCount_balance
#print axioms kernelCount_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
