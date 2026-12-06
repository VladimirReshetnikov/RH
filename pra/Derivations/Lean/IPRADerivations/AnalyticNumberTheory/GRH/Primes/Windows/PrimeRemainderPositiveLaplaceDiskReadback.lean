import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDisk

/-! The finite disk polynomial evaluates the original quadrature
directly with the same complex displacement multiplied into each node. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceDiskReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum sum_congr_bounded multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (column columnBody columnFirst columnSumBody column_sum_at column_entry)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialDiagonal (coefficient)
open PrimeRemainderPositiveLaplaceDisk (diskPrefix diskData diskBody disk_body_at subst_diskData)
open PrimeRemainderPositiveLaplaceMoments (matrix entry subst_entry shiftedPrefix shifted_prefix_as_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedWeight (weight : PTm 2) : PTm 2 := inst2 weight (var 0) (sndT (var 1))
def displacedArgument (argument : PTm 2) : PTm 2 :=
  qmul (fstT (var 1)) (inst2 argument (var 0) (sndT (var 1)))

private theorem relative_weight_at (weight : PTm 2) (z i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftedWeight weight) i (pairT z x) ≐ inst2 weight i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (inst2 weight (var 0) (sndT (var 1))) ≐ inst2 weight i x
  simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 weight (.eqRefl _) (snd_pair _ _)

private theorem relative_argument_at (argument : PTm 2) (z i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (displacedArgument argument) i (pairT z x) ≐ qmul z (inst2 argument i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (qmul (fstT (var 1)) (inst2 argument (var 0) (sndT (var 1)))) ≐
    qmul z (inst2 argument i x)
  simp only [subst_qmul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (fst_pair _ _) (congrInst2 argument (.eqRefl _) (snd_pair _ _))

private theorem matrix_entry (weight argument : PTm 2) (i j x : PTm n) :
    inst3 (matrix weight argument) i j x = entry weight argument i j x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

private theorem coefficient_relative (z w r j : PTm n) :
    Γ ⊢[PRAAx] qmul w (coefficient (qmul z r) j) ≐ qmul (power z j) (qmul w (coefficient r j)) := by
  let c := GaussianRationalPolynomialExponential.inverseFactorial j
  let U := power z j
  let R := power r j
  change Γ ⊢[PRAAx] qmul w (qmul c (power (qmul z r) j)) ≐ qmul U (qmul w (qmul c R))
  have e : Γ ⊢[PRAAx] qmul c (qmul U R) ≐ qmul U (qmul c R) :=
    (qmul_associative c U R).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative c U) (.eqRefl _)).eqTrans (qmul_associative U c R))
  have swap : Γ ⊢[PRAAx] qmul w (qmul U (qmul c R)) ≐ qmul U (qmul w (qmul c R)) :=
    (qmul_associative w U _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative w U) (.eqRefl _)).eqTrans (qmul_associative U w _))
  exact (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (power_product z r j)).eqTrans e)).eqTrans swap

private theorem relative_entry (weight argument : PTm 2) (z i j x : PTm n) :
    Γ ⊢[PRAAx] entry (liftedWeight weight) (displacedArgument argument) i j (pairT z x) ≐
      qmul (power z j) (entry weight argument i j x) := by
  have a := relative_argument_at (Γ := Γ) argument z i x
  have ca : Γ ⊢[PRAAx] coefficient (inst2 (displacedArgument argument) i (pairT z x)) j ≐
      coefficient (qmul z (inst2 argument i x)) j := by
    ipra_congr (coefficient (var 0) (var 1) : PTm 2) with [a,.eqRefl j]
  exact (qmul_congr (relative_weight_at weight z i x) ca).eqTrans
    (coefficient_relative z (inst2 weight i x) (inst2 argument i x) j)

private theorem relative_column (weight argument : PTm 2) (z j N x : PTm n) :
    Γ ⊢[PRAAx] column (matrix (liftedWeight weight) (displacedArgument argument)) j N (pairT z x) ≐
      qmul (power z j) (column (matrix weight argument) j N x) := by
  let m := matrix weight argument
  let A := matrix (liftedWeight weight) (displacedArgument argument)
  let r := pairT j x
  let f := columnBody m
  have byRows : Γ ⊢[PRAAx] column A j N (pairT z x) ≐ sum (multiplyBody f) N (pairT (power z j) r) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody A) (multiplyBody f) N
      (pairT j (pairT z x)) (pairT (power z j) r) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let Z := Syn.shift z
    let J := Syn.shift j
    let X := Syn.shift x
    let i : PTm (n+1) := var 0
    have l := column_entry (Γ := Δ) A i J (pairT Z X)
    have v := column_entry (Γ := Δ) m i J X
    rw [matrix_entry] at l v
    have lhs := l.eqTrans (relative_entry weight argument Z i J X)
    have rhs := (multiply_body_at (Γ := Δ) f (power Z J) i (pairT J X)).eqTrans
      (qmul_congr (.eqRefl _) v)
    simpa only [Δ,Z,J,X,i,r,Syn.shift,subst_pairT,subst_power] using lhs.eqTrans rhs.eqSymm
  exact byRows.eqTrans (sum_multiply f (power z j) N r)

/-- The actual node-first exponential polynomials and the disk
evaluation of their complete moment buffer have identical codes. -/
theorem exact_complex_quadrature (weight argument : PTm 2) (N J x z : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix (liftedWeight weight) (displacedArgument argument) N J (pairT z x) ≐
      diskPrefix weight argument N J x z := by
  refine (shifted_prefix_as_moments (liftedWeight weight) (displacedArgument argument) N J (pairT z x)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded
    (columnSumBody (matrix (liftedWeight weight) (displacedArgument argument))) (diskBody weight argument) J
    (pairT N (pairT z x)) (diskData z N x) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
  let j : PTm (n+1) := var 0
  let Z := Syn.shift z
  let X := Syn.shift x
  let M := Syn.shift N
  have lhs := (column_sum_at (Γ := Δ) (matrix (liftedWeight weight) (displacedArgument argument)) j M (pairT Z X)).eqTrans
    (relative_column weight argument Z j M X)
  have rhs := disk_body_at (Γ := Δ) weight argument j M X Z
  simpa only [Δ,j,Z,X,M,Syn.shift,subst_pairT,subst_diskData] using lhs.eqTrans rhs.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceDiskReadback
