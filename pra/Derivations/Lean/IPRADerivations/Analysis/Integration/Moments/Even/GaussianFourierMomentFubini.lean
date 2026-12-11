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
  let t := pairT z x
  have read : inst3 (weightedBody nodes weights) i j t =
      qmul (inst2 weights i (sndT t)) (scalarTerm (qmul (fstT t) (inst2 nodes i (sndT t))) (two*j)) := by
    change Syn.subst ![i,j,t] (weightedBody nodes weights) = _
    simp only [weightedBody, scalarTerm, subst_qmul, subst_inst2, subst_inverseFactorial, subst_power,
      subst_fstT, subst_sndT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one, two]
  change Γ ⊢[PRAAx] inst3 (weightedBody nodes weights) i j t ≐ _
  rw [read]
  have hz := qmul_congr (fst_pair (Γ := Γ) z x) (congrInst2 nodes (.eqRefl i) (snd_pair z x))
  have hterm : Γ ⊢[PRAAx] scalarTerm (qmul (fstT t) (inst2 nodes i (sndT t))) (two*j) ≐
      scalarTerm (qmul z (inst2 nodes i x)) (two*j) :=
    qmul_congr (.eqRefl _) (by ipra_congr (power (var 0) (var 1) : PTm 2) with [hz, .eqRefl _])
  exact qmul_congr (congrInst2 weights (.eqRefl i) (snd_pair z x)) hterm

/-- The row is the actual finite even exponential series at this node,
multiplied by the original quadrature weight. -/
theorem row_even_taylor (nodes weights : PTm 2) (i K z x : PTm n) :
    Γ ⊢[PRAAx] row (weightedBody nodes weights) i (succ K) (pairT z x) ≐
      qmul (inst2 weights i x) (evenSum (qmul z (inst2 nodes i x)) K) := by
  let V := weightedBody nodes weights
  let w := inst2 weights i x
  let t := qmul z (inst2 nodes i x)
  refine Prf.eqTrans ?_ (sum_multiply evenBody w (succ K) t)
  unfold row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [w, t, subst_pairT, subst_qmul, subst_inst2]
  simp only [← GaussianRationalFubini.row_body_at]
  let sh (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let u := qmul (sh z) (inst2 nodes (sh i) (sh x))
  let Δ := lt (var 0) (succ (sh K)) :: Γ.map Fm.shift
  have read := multiply_body_at (Γ := Δ) evenBody (inst2 weights (sh i) (sh x)) j u
  rw [even_body_at] at read
  exact (row_entry V (sh i) j (pairT (sh z) (sh x))).eqTrans
    ((weighted_at nodes weights (sh i) j (sh z) (sh x)).eqTrans read.eqSymm)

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
  let t := pairT j x
  change Γ ⊢[PRAAx] Syn.subst ![i,t] (momentBody nodes weights) ≐ _
  simp only [momentBody, subst_qmul, subst_power, subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, two, one]
  have read := congrInst2 (Γ := Γ) nodes (.eqRefl i) (snd_pair j x)
  refine qmul_congr (congrInst2 weights (.eqRefl i) (snd_pair j x)) ?_
  ipra_congr (power (var 0) (var 1) : PTm 2) with [read, congrMul (.eqRefl _) (fst_pair j x)]

private theorem scalar_even_factor (z t j : PTm n) :
    Γ ⊢[PRAAx] scalarTerm (qmul z t) (two*j) ≐ qmul (scalarTerm z (two*j)) (power t (two*j)) :=
  (qmul_congr (.eqRefl _) (power_product z t (two*j))).eqTrans
    (qmul_associative (inverseFactorial (two*j)) (power z (two*j)) (power t (two*j))).eqSymm

/-- The column factors out the matching Taylor coefficient at the same
phase parameter, leaving the literal even moment on the original grid. -/
theorem column_even_moment (nodes weights : PTm 2) (j N z x : PTm n) :
    Γ ⊢[PRAAx] column (weightedBody nodes weights) j N (pairT z x) ≐
      qmul (scalarTerm z (two*j)) (moment nodes weights j N x) := by
  let V := weightedBody nodes weights
  let w := scalarTerm z (two*j)
  refine Prf.eqTrans ?_ (sum_multiply (momentBody nodes weights) w N (pairT j x))
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [w, subst_pairT, scalarTerm, subst_qmul, subst_inverseFactorial, subst_power]
  simp only [← GaussianRationalFubini.column_body_at]
  let sh (p : PTm n) := Syn.shift p
  let i : PTm (n+1) := var 0
  let a := inst2 weights i (sh x)
  let b := scalarTerm (sh z) (two*sh j)
  let c := power (inst2 nodes i (sh x)) (two*sh j)
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  have swap := (qmul_associative (Γ := Δ) a b c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a b) (.eqRefl c)).eqTrans (qmul_associative b a c))
  have m := (multiply_body_at (Γ := Δ) (momentBody nodes weights) b i (pairT (sh j) (sh x))).eqTrans
    (qmul_congr (.eqRefl b) (moment_at nodes weights i (sh j) (sh x)))
  exact (column_entry V i (sh j) (pairT (sh z) (sh x))).eqTrans
    ((weighted_at nodes weights i (sh j) (sh z) (sh x)).eqTrans
      ((qmul_congr (.eqRefl a) (scalar_even_factor (sh z) (inst2 nodes i (sh x)) (sh j))).eqTrans
        (swap.eqTrans m.eqSymm)))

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
