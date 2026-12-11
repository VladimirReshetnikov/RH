import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Exponential.FiniteSeries.ScalarSeries.GaussianScalarExponentialEvenTaylor
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! Interchanging a discrete Gaussian Fourier Taylor sum with its finite
quadrature. The same node and weight programs are used on both sides. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierMomentFubini

open_ipra
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row column rowFirst columnFirst row_entry column_entry fubini)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPolynomialExponential (inverseFactorial subst_inverseFactorial)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialEvenTaylor (evenBody evenSum even_body_at)
open GaussianScalarExponentialOddTaylor (scalarTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common two-dimensional summand, packed with the phase parameter
and the input data shared by the node and quadrature-weight bodies. -/
def weightedBody (nodes weights : PTm 2) : PTm 3 :=
  let i := var 0
  let j := var 1
  let x := var 2
  let z := qmul (fstT x) (inst2 nodes i (sndT x))
  qmul (inst2 weights i (sndT x)) (scalarTerm z (two*j))

private theorem weighted_at (nodes weights : PTm 2) (i j z x : PTm n) :
    Γ ⊢[PRAAx] inst3 (weightedBody nodes weights) i j (pairT z x) ≐
      qmul (inst2 weights i x) (scalarTerm (qmul z (inst2 nodes i x)) (two*j)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, j, pairT z x] (weightedBody nodes weights) ≐ _
  simp only [weightedBody, scalarTerm, subst_qmul, subst_inst2, subst_inverseFactorial, subst_power,
    subst_fstT, subst_sndT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one, two]
  exact qmul_congr (congrInst2 weights (.eqRefl i) (snd_pair z x)) (qmul_congr (.eqRefl _) (by
    ipra_congr (power (var 0) (var 1) : PTm 2)
      with [qmul_congr (fst_pair z x) (congrInst2 nodes (.eqRefl i) (snd_pair z x)), .eqRefl _]))

/-- The row is the actual finite even exponential series at this node,
multiplied by the original quadrature weight. -/
theorem row_even_taylor (nodes weights : PTm 2) (i K z x : PTm n) :
    Γ ⊢[PRAAx] row (weightedBody nodes weights) i (succ K) (pairT z x) ≐
      qmul (inst2 weights i x) (evenSum (qmul z (inst2 nodes i x)) K) := by
  refine Prf.eqTrans ?_ (sum_multiply evenBody (inst2 weights i x) (succ K) (qmul z (inst2 nodes i x)))
  unfold row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [subst_pairT, subst_qmul, subst_inst2]
  simp only [← GaussianRationalFubini.row_body_at]
  let sh (p : PTm n) := Syn.shift p
  have read := multiply_body_at (Γ := lt (var 0) (succ (sh K)) :: Γ.map Fm.shift)
    evenBody (inst2 weights (sh i) (sh x)) (var 0) (qmul (sh z) (inst2 nodes (sh i) (sh x)))
  rw [even_body_at] at read
  exact (row_entry (weightedBody nodes weights) (sh i) (var 0) (pairT (sh z) (sh x))).eqTrans
    ((weighted_at nodes weights (sh i) (var 0) (sh z) (sh x)).eqTrans read.eqSymm)

/-- At a fixed even degree, use the same grid to sum the Gaussian moment. -/
def momentBody (nodes weights : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  let j := fstT (var 1)
  qmul (inst2 weights (var 0) x) (power (inst2 nodes (var 0) x) (two*j))

def moment (nodes weights : PTm 2) (j N x : PTm n) : PTm n :=
  sum (momentBody nodes weights) N (pairT j x)

theorem moment_at (nodes weights : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (momentBody nodes weights) i (pairT j x) ≐
      qmul (inst2 weights i x) (power (inst2 nodes i x) (two*j)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT j x] (momentBody nodes weights) ≐ _
  simp only [momentBody, subst_qmul, subst_power, subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, two, one]
  exact qmul_congr (congrInst2 weights (.eqRefl i) (snd_pair j x)) (by
    ipra_congr (power (var 0) (var 1) : PTm 2)
      with [congrInst2 nodes (.eqRefl i) (snd_pair j x), congrMul (.eqRefl _) (fst_pair j x)])

private theorem scalar_even_factor (z t j : PTm n) :
    Γ ⊢[PRAAx] scalarTerm (qmul z t) (two*j) ≐ qmul (scalarTerm z (two*j)) (power t (two*j)) :=
  (qmul_congr (.eqRefl _) (power_product z t (two*j))).eqTrans
    (qmul_associative (inverseFactorial (two*j)) (power z (two*j)) (power t (two*j))).eqSymm

/-- The column factors out the matching Taylor coefficient at the same
phase parameter, leaving the literal even moment on the original grid. -/
theorem column_even_moment (nodes weights : PTm 2) (j N z x : PTm n) :
    Γ ⊢[PRAAx] column (weightedBody nodes weights) j N (pairT z x) ≐
      qmul (scalarTerm z (two*j)) (moment nodes weights j N x) := by
  refine Prf.eqTrans ?_ (sum_multiply (momentBody nodes weights) (scalarTerm z (two*j)) N (pairT j x))
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [subst_pairT, scalarTerm, subst_qmul, subst_inverseFactorial, subst_power]
  simp only [← GaussianRationalFubini.column_body_at]
  let sh (p : PTm n) := Syn.shift p
  let a := inst2 weights (var 0) (sh x)
  let b := scalarTerm (sh z) (two*sh j)
  let c := power (inst2 nodes (var 0) (sh x)) (two*sh j)
  exact (column_entry (weightedBody nodes weights) (var 0) (sh j) (pairT (sh z) (sh x))).eqTrans
    ((weighted_at nodes weights (var 0) (sh j) (sh z) (sh x)).eqTrans
      ((qmul_congr (.eqRefl a) (scalar_even_factor (sh z) (inst2 nodes (var 0) (sh x)) (sh j))).eqTrans
        (((qmul_associative a b c).eqSymm.eqTrans
          ((qmul_congr (qmul_commutative a b) (.eqRefl c)).eqTrans (qmul_associative b a c))).eqTrans
          ((multiply_body_at (momentBody nodes weights) b (var 0) (pairT (sh j) (sh x))).eqTrans
            (qmul_congr (.eqRefl b) (moment_at nodes weights (var 0) (sh j) (sh x)))).eqSymm)))

/-- The row-first Taylor quadrature equals the column-first weighted
moment sum for independently chosen finite grid and Taylor lengths. -/
theorem even_taylor_quadrature (nodes weights : PTm 2) (N K z x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (weightedBody nodes weights) N (succ K) (pairT z x) ≐
      columnFirst (weightedBody nodes weights) N (succ K) (pairT z x) :=
  GaussianRationalFubini.fubini (weightedBody nodes weights) N (succ K) (pairT z x)

#print axioms row_even_taylor
#print axioms column_even_moment
#print axioms even_taylor_quadrature

end LeanProofs.IPRA.Analysis.GaussianFourierMomentFubini
