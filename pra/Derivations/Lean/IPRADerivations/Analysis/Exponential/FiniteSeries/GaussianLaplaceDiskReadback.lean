import IPRADerivations.Analysis.Exponential.FiniteSeries.GaussianLaplaceDisk

/-! The finite disk polynomial evaluates the original quadrature
directly with the same complex displacement multiplied into each node. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.GaussianLaplaceDiskReadback

open_ipra
open GaussianRationalFubini (column)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (commute_nested power_product)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarExponentialDiagonal (coefficient coefficient_congr)
open GaussianLaplaceDisk (diskPrefix disk_body_at)
open GaussianFiniteLaplaceMoments (matrix entry matrix_entry shiftedPrefix shifted_prefix_as_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedWeight (weight : PTm 2) : PTm 2 := inst2 weight (var 0) (sndT (var 1))
def displacedArgument (argument : PTm 2) : PTm 2 :=
  qmul (fstT (var 1)) (inst2 argument (var 0) (sndT (var 1)))

theorem relative_weight_at (weight : PTm 2) (z i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftedWeight weight) i (pairT z x) ≐ inst2 weight i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (inst2 weight (var 0) (sndT (var 1))) ≐ inst2 weight i x
  simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 weight (.eqRefl _) (snd_pair _ _)

theorem relative_argument_at (argument : PTm 2) (z i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (displacedArgument argument) i (pairT z x) ≐ qmul z (inst2 argument i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (qmul (fstT (var 1)) (inst2 argument (var 0) (sndT (var 1)))) ≐
    qmul z (inst2 argument i x)
  simp only [subst_qmul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (fst_pair _ _) (congrInst2 argument (.eqRefl _) (snd_pair _ _))

private theorem coefficient_relative (z w r j : PTm n) :
    Γ ⊢[PRAAx] qmul w (coefficient (qmul z r) j) ≐ qmul (power z j) (qmul w (coefficient r j)) := by
  let c := GaussianRationalPolynomialExponential.inverseFactorial j
  let U := power z j
  let R := power r j
  change Γ ⊢[PRAAx] qmul w (qmul c (power (qmul z r) j)) ≐ qmul U (qmul w (qmul c R))
  exact (qmul_congr (.eqRefl _)
    ((qmul_congr (.eqRefl _) (power_product z r j)).eqTrans (commute_nested c U R))).eqTrans
    (commute_nested w U _)

private theorem relative_entry (weight argument : PTm 2) (z i j x : PTm n) :
    Γ ⊢[PRAAx] entry (liftedWeight weight) (displacedArgument argument) i j (pairT z x) ≐
      qmul (power z j) (entry weight argument i j x) := by
  exact (qmul_congr (relative_weight_at weight z i x)
    (coefficient_congr (relative_argument_at argument z i x) (.eqRefl j))).eqTrans
    (coefficient_relative z (inst2 weight i x) (inst2 argument i x) j)

private theorem relative_column (weight argument : PTm 2) (z j N x : PTm n) :
    Γ ⊢[PRAAx] column (matrix (liftedWeight weight) (displacedArgument argument)) j N (pairT z x) ≐
      qmul (power z j) (column (matrix weight argument) j N x) := by
  ipra_qsum_congr [hi]
  rw [matrix_entry, matrix_entry]
  exact relative_entry weight argument _ (var 0) _ _

/-- The actual node-first exponential polynomials and the disk
evaluation of their complete moment buffer have identical codes. -/
theorem exact_complex_quadrature (weight argument : PTm 2) (N J x z : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix (liftedWeight weight) (displacedArgument argument) N J (pairT z x) ≐
      diskPrefix weight argument N J x z := by
  refine (shifted_prefix_as_moments (liftedWeight weight) (displacedArgument argument) N J (pairT z x)).eqTrans ?_
  ipra_qsum_congr [hj] using [diskPrefix]
  exact (relative_column weight argument _ (var 0) _ _).eqTrans
    (disk_body_at weight argument (var 0) _ _ _).eqSymm

#print axioms exact_complex_quadrature

end LeanProofs.IPRA.Analysis.GaussianLaplaceDiskReadback
