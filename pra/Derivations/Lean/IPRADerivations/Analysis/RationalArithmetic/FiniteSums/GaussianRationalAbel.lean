import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSumAlgebra
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalReconstruction
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# Finite Abel summation for Gaussian rational folds

Summation by parts for arbitrary finite Gaussian rational folds `sum (productBody c g) N x`:
the weighted sum equals the boundary product `sum c N x · g(N, x)` plus the sum of
cumulative prefixes against successive weight drops.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalAbel

open_ipra
open GaussianRationalHorner (qzero qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open GaussianRationalFiniteSum (sum)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {k : Nat} {Γ : List (Fm PTm k)}

def productBody (c g : PTm 2) : PTm 2 := qmul c g

def dropBody (c g : PTm 2) : PTm 2 :=
  qmul (sum c (succ (var 0)) (var 1)) (qsub g (inst2 g (succ (var 0)) (var 1)))

@[simp] theorem product_at (c g : PTm 2) (i x : PTm k) :
    inst2 (productBody c g) i x = qmul (inst2 c i x) (inst2 g i x) := by simp [productBody, inst2]

@[simp] theorem drop_at (c g : PTm 2) (i x : PTm k) : inst2 (dropBody c g) i x =
    qmul (sum c (succ i) x) (qsub (inst2 g i x) (inst2 g (succ i) x)) := by
  change Syn.subst ![i,x] (dropBody c g) = _
  simp only [dropBody, GaussianRationalHorner.subst_qmul, GaussianRationalFiniteSum.subst_sum,
    GaussianRationalMetric.subst_qsub, subst_inst2, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private def identity (c g : PTm 2) (x N : PTm k) : Fm PTm k :=
  sum (productBody c g) N x ≐ qadd (qmul (sum c N x) (inst2 g N x)) (sum (dropBody c g) N x)

ipra_subst identity [subst_inst2, GaussianRationalFiniteSum.subst_sum]

private theorem interchange (a b c : PTm k) : Γ ⊢[PRAAx] qadd (qadd a b) c ≐ qadd (qadd a c) b :=
  (qadd_associative _ _ _).eqTrans
    ((qadd_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans (qadd_associative _ _ _).eqSymm)

private theorem difference_recover (a b c : PTm k) : Γ ⊢[PRAAx]
    qadd (qmul a c) (qmul a (qsub b c)) ≐ qmul a b := by
  let v := qmul a c
  let w := qmul a b
  have product : Γ ⊢[PRAAx] qmul a (qsub b c) ≐ qsub w v :=
    (GaussianRationalRoundedPower.multiplication_difference a b c).eqSymm
  have vz : Γ ⊢[PRAAx] qsub v qzero ≐ v := GaussianRationalReconstruction.qsub_zero_right _ (qmul_canonical _ _)
  have wz : Γ ⊢[PRAAx] qsub w qzero ≐ w := GaussianRationalReconstruction.qsub_zero_right _ (qmul_canonical _ _)
  exact (qadd_congr vz.eqSymm product).eqTrans ((qadd_commutative _ _).eqTrans
    ((GaussianReconstructionRoots.difference_chain w v qzero).eqTrans wz))

private theorem right_distribute (a b c : PTm k) : Γ ⊢[PRAAx]
    qmul (qadd a b) c ≐ qadd (qmul a c) (qmul b c) :=
  (qmul_commutative _ _).eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
    (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem identity_zero (c g : PTm 2) (x : PTm k) : Γ ⊢[PRAAx] identity c g x zero := by
  unfold identity
  refine (GaussianRationalFiniteSum.sum_zero (productBody c g) x).eqTrans ?_
  exact ((qadd_congr ((qmul_congr (GaussianRationalFiniteSum.sum_zero _ _) (.eqRefl _)).eqTrans (qmul_zero_left _)) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans
    (qzero_add _ GaussianRationalSyntheticDivision.qzero_canonical)).eqSymm

private theorem identity_step (c g : PTm 2) (x N : PTm k) (ih : Γ ⊢[PRAAx] identity c g x N) :
    Γ ⊢[PRAAx] identity c g x (succ N) := by
  unfold identity at ih ⊢
  let A := sum c N x
  let B := sum c (succ N) x
  let v := inst2 g N x
  let w := inst2 g (succ N) x
  let C := sum (dropBody c g) N x
  have next : Γ ⊢[PRAAx] qadd (qmul A v) (qmul (inst2 c N x) v) ≐ qmul B v :=
    (right_distribute _ _ _).eqSymm.eqTrans (qmul_congr (GaussianRationalFiniteSum.sum_succ c N x).eqSymm (.eqRefl _))
  have dropped : Γ ⊢[PRAAx] qadd C (qmul B (qsub v w)) ≐ sum (dropBody c g) (succ N) x :=
    by simpa only [drop_at] using (GaussianRationalFiniteSum.sum_succ (Γ := Γ) (dropBody c g) N x).eqSymm
  exact (GaussianRationalFiniteSum.sum_succ (productBody c g) N x).eqTrans ((qadd_congr ih (by rw [product_at]; exact .eqRefl _)).eqTrans
    ((interchange _ _ _).eqTrans ((qadd_congr next (.eqRefl _)).eqTrans
      ((qadd_congr (difference_recover B v w).eqSymm (.eqRefl _)).eqTrans
        ((interchange _ _ _).eqTrans ((qadd_associative _ _ _).eqTrans (qadd_congr (.eqRefl _) dropped)))))))

private theorem finite_abel (c g : PTm 2) (x N : PTm k) : Γ ⊢[PRAAx] identity c g x N := by
  have all : Γ ⊢[PRAAx] .all (identity c g (Syn.shift x) (var 0)) := by
    ipra_qfind [subst_identity]
    · exact identity_zero c g x
    · exact identity_step c g _ _ Prf.hyp0
  simpa only [subst_identity,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

/-- Finite summation by parts of the actual Gaussian rational folds. -/
theorem finite_abel_eq (c g : PTm 2) (x N : PTm k) : Γ ⊢[PRAAx]
    sum (productBody c g) N x ≐
      qadd (qmul (sum c N x) (inst2 g N x)) (sum (dropBody c g) N x) :=
  finite_abel c g x N

end LeanProofs.IPRA.Analysis.GaussianRationalAbel
