import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCutoff
import IPRADerivations.Core.BinderTactics

/-! Regroup the sampled Euler cutoff by divisor and numerical logarithm
order while keeping the original positive factor indices. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogOrderSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg_zero)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb)
open GaussianRationalHorner (qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product subst_naturalPoint subst_natScale)
open GaussianRationalFiniteSum (sum termsEqual sum_index_congr subst_sum multiplyBody multiply_body_at
  sum_multiply sum_canonical sum_shift_first)
open GaussianRationalFubini (row rowBody column columnBody rowFirst columnFirst row_entry column_entry
  row_sum_at column_sum_at rowSumBody subst_column)
open RetainedVaryingEulerLogCutoff (binomialBody binomialCell binomial_body_at subst_binomialCell
  binomial_cell_sum binomial_cell_at binomial_cell_zero cutoffData subst_cutoffData orderData subst_orderData
  readOrder subst_readOrder orderInput subst_orderInput order_input_at eulerOrderBody dirichletOrderBody)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open RetainedGaussianDirichletHyperbola (cellBody cell_body_at factorBody finite_hyperbola)
open RetainedVaryingEulerCoefficient (convRow higherBody higher_body_at higherConvolution)
open RetainedPrimePowerConvolution (divisor_log_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Divisor and logarithm order, at a fixed dividend and sample data. -/
def divisorOrderMatrix : PTm 3 :=
  binomialCell (fstT (var 2)) (var 0) (var 1) (sndT (var 2))

theorem divisor_order_at (i j r z : PTm n) :
    Γ ⊢[PRAAx] inst3 divisorOrderMatrix j r (pairT i z) ≐ binomialCell i j r z := by
  simp only [divisorOrderMatrix,inst3,subst_binomialCell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (binomialCell (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair i z,.eqRefl j,.eqRefl r,snd_pair i z] using [subst_binomialCell]

theorem divisor_order_row (i j R z : PTm n) :
    Γ ⊢[PRAAx] row divisorOrderMatrix j R (pairT i z) ≐ sum binomialBody R (pairT i (pairT j z)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ R _ _ ?_
  ipra_enter [_hr]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry divisorOrderMatrix _ (var 0) _).eqTrans
    ((divisor_order_at _ _ (var 0) _).eqTrans (binomial_body_at _ _ (var 0) _).eqSymm)

/-- Dividend and order after summing over a common divisor cutoff. -/
def dividendOrderMatrix : PTm 3 :=
  column divisorOrderMatrix (var 1) (fstT (var 2)) (pairT (var 0) (sndT (var 2)))

theorem dividend_order_at (i r D z : PTm n) :
    Γ ⊢[PRAAx] inst3 dividendOrderMatrix i r (pairT D z) ≐ column divisorOrderMatrix r D (pairT i z) := by
  simp only [dividendOrderMatrix,inst3,subst_column,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (column divisorOrderMatrix (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl r,fst_pair D z,congrPairT (.eqRefl i) (snd_pair D z)] using [subst_column]

/-- The two sums at each fixed dividend are interchangeable on the
literal stored samples. -/
theorem dividend_order_row (i D R z : PTm n) :
    Γ ⊢[PRAAx] row dividendOrderMatrix i R (pairT D z) ≐ rowFirst divisorOrderMatrix D R (pairT i z) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ R _ _ ?_).eqTrans
    (GaussianRationalFubini.fubini divisorOrderMatrix D R (pairT i z)).eqSymm
  ipra_enter [_hr]
  rw [← GaussianRationalFubini.row_body_at, ← GaussianRationalFubini.column_sum_body_at]
  exact (row_entry dividendOrderMatrix _ (var 0) _).eqTrans
    ((dividend_order_at _ (var 0) _ _).eqTrans (column_sum_at divisorOrderMatrix (var 0) _ _).eqSymm)

private theorem zero_past_dividend (i j R z : PTm n) (h : Γ ⊢[PRAAx] le (succ i) j) :
    Γ ⊢[PRAAx] row divisorOrderMatrix j R (pairT i z) ≐ qzero := by
  refine (divisor_order_row i j R z).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
      (GaussianRationalFubini.zero_body_sum R z))
  ipra_enter [_hr] with [h] using [inst2]
  exact (binomial_body_at _ _ (var 0) _).eqTrans (binomial_cell_zero _ _ (var 0) _ h)

theorem trim_divisors (i X R z : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] rowFirst divisorOrderMatrix X R (pairT i z) ≐
      rowFirst divisorOrderMatrix (succ i) R (pairT i z) := by
  refine sum_without_zero_tail _ _ _ _ hi ?_
  ipra_enter [_hj, hle]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at divisorOrderMatrix (var 0) _ _).eqTrans (zero_past_dividend _ (var 0) _ _ hle)

/-- At each dividend below the common cutoff, the two finite inner sums
recover its original sampled Euler convolution. -/
theorem higher_dividend_row (q o c l K p a b u v den i X k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) :
    let x := cutoffData l k (RetainedVaryingEulerCutoff.data q o c l K p a b u v den)
    Γ ⊢[PRAAx] row dividendOrderMatrix i (succ k) (pairT X x) ≐
      higherConvolution q o c l K p a b u v den (succ i) k := by
  intro x
  let m := succ i
  let y := pairT k (RetainedVaryingEulerCoefficient.data q o c l K p a b u v den m)
  have vanish : Γ ⊢[PRAAx] inst2 higherBody zero y ≐ qzero := by
    have base := higher_body_at (Γ := Γ) q o c l K p a b u v den m zero k
    have mask := divisor_log_zero (Γ := Γ) l m zero (mul_eq_zero_of_left sg_zero)
    have row : Γ ⊢[PRAAx] convRow q o c l K p a b u v den m zero ≐ qzero :=
      (qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact base.eqTrans ((qmul_congr (.eqRefl _) row).eqTrans (qmul_zero_right _))
  have matched : Γ ⊢[PRAAx] termsEqual (rowSumBody divisorOrderMatrix) (shiftBody higherBody) m
      (pairT (succ k) (pairT i x)) y := by
    ipra_enter [_hj] using [m, x, y]
    rw [← GaussianRationalFubini.row_sum_body_at, inst2_shiftBody]
    exact ((row_sum_at divisorOrderMatrix (var 0) _ _).eqTrans (divisor_order_row _ (var 0) _ _)).eqTrans
      ((binomial_cell_sum _ _ _ _ _ _ _ _ _ _ _ _ (var 0) _).eqTrans
        (higher_body_at _ _ _ _ _ _ _ _ _ _ _ _ (succ (var 0)) _).eqSymm)
  have rest := GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ matched
  have original : Γ ⊢[PRAAx] higherConvolution q o c l K p a b u v den m k ≐ sum (shiftBody higherBody) m y :=
    (sum_shift_first higherBody m y).eqTrans
      ((qadd_congr vanish (.eqRefl _)).eqTrans (qzero_add _ (sum_canonical _ _ _)))
  exact (dividend_order_row i X (succ k) x).eqTrans
    ((trim_divisors i X (succ k) x hi).eqTrans (rest.eqTrans original.eqSymm))

private theorem substGb {m : ℕ} (σ : Fin n → PTm m) (k r : PTm n) :
    Syn.subst σ (gb k r) = gb (Syn.subst σ k) (Syn.subst σ r) := by
  simp only [gb,LeanProofs.IPRA.Combinatorics.Stirling.gle,LeanProofs.IPRA.Combinatorics.Binomial.binom,
    LeanProofs.IPRA.Combinatorics.Binomial.bden,Products.fact,one,subst_ap2,PTm.subst_monus,
    PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem fixed_order_divisor_row (l k x i X r : PTm n) :
    let z := cutoffData l k x
    let y := orderData l r (monus k r) x
    let C := naturalPoint (gb k r)
    Γ ⊢[PRAAx] column divisorOrderMatrix r X (pairT i z) ≐
      qmul C (row (cellBody eulerOrderBody dirichletOrderBody) i X y) := by
  intro z y C
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (sum_multiply _ _ _ _)
  ipra_enter [_hj] using [z, y, C]
  rw [← GaussianRationalFubini.column_body_at]
  refine ((column_entry divisorOrderMatrix (var 0) _ _).eqTrans
    ((divisor_order_at _ (var 0) _ _).eqTrans (binomial_cell_at _ _ _ _ (var 0) _))).eqTrans
    ((natScale_as_product _ _).eqTrans ((multiply_body_at _ _ (var 0) _).eqTrans (qmul_congr (.eqRefl _) ?_)).eqSymm)
  rw [← cell_body_at]
  exact row_entry _ _ (var 0) _

/-- At a single numerical order, the whole original doubly truncated
divisor fold is exactly a weighted hyperbolic cutoff of the two samples. -/
theorem fixed_order_hyperbola (l k x X r : PTm n) :
    let z := cutoffData l k x
    let y := orderData l r (monus k r) x
    Γ ⊢[PRAAx] column dividendOrderMatrix r X (pairT X z) ≐
      natScale (gb k r) (sum (factorBody eulerOrderBody dirichletOrderBody) X (pairT X y)) := by
  intro z y
  have sumScaled : Γ ⊢[PRAAx] column dividendOrderMatrix r X (pairT X z) ≐
      qmul (naturalPoint (gb k r)) (sum (rowSumBody (cellBody eulerOrderBody dirichletOrderBody)) X (pairT X y)) := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (sum_multiply _ _ _ _)
    ipra_enter [_hi] using [z, y]
    rw [← GaussianRationalFubini.column_body_at]
    exact ((column_entry dividendOrderMatrix (var 0) _ _).eqTrans
      ((dividend_order_at (var 0) _ _ _).eqTrans (fixed_order_divisor_row _ _ _ (var 0) _ _))).eqTrans
      ((multiply_body_at _ _ (var 0) _).eqTrans (qmul_congr (.eqRefl _) (row_sum_at _ (var 0) _ _))).eqSymm
  exact sumScaled.eqTrans ((qmul_congr (.eqRefl _) (finite_hyperbola eulerOrderBody dirichletOrderBody X y)).eqTrans
    (natScale_as_product _ _).eqSymm)

/-- The actual Euler moment cutoff, with dividend as its outer index. -/
def higherPrefix (l k x X : PTm n) : PTm n :=
  rowFirst dividendOrderMatrix X (succ k) (pairT X (cutoffData l k x))

/-- At the data (X,l,k,x), sum the hyperbolic pair products of one order. -/
def hyperbolaOrder (r X z : PTm n) : PTm n :=
  natScale (gb (readOrder z) r)
    (sum (factorBody eulerOrderBody dirichletOrderBody) X (pairT X (orderInput r z)))

ipra_subst hyperbolaOrder [subst_natScale,subst_readOrder,subst_sum,subst_pairT,subst_orderInput]

def hyperbolaOrderBody : PTm 2 := hyperbolaOrder (var 0) (fstT (var 1)) (sndT (var 1))

theorem hyperbola_order_at (r X z : PTm n) :
    Γ ⊢[PRAAx] inst2 hyperbolaOrderBody r (pairT X z) ≐ hyperbolaOrder r X z := by
  simp only [hyperbolaOrderBody,inst2,subst_hyperbolaOrder,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (hyperbolaOrder (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl r,fst_pair X z,snd_pair X z] using [subst_hyperbolaOrder]

theorem hyperbola_order_value (l k x X r : PTm n) :
    Γ ⊢[PRAAx] hyperbolaOrder r X (cutoffData l k x) ≐
      natScale (gb k r) (sum (factorBody eulerOrderBody dirichletOrderBody) X
        (pairT X (orderData l r (monus k r) x))) := by
  have hk : Γ ⊢[PRAAx] readOrder (cutoffData l k x) ≐ k :=
    (congrSnd (fst_pair (pairT l k) x)).eqTrans (snd_pair l k)
  have rows := sum_index_congr (Γ := Γ) (factorBody eulerOrderBody dirichletOrderBody)
    (.eqRefl X) (congrPairT (.eqRefl X) (order_input_at l k x r))
  unfold hyperbolaOrder
  ipra_congr (natScale (var 0) (var 1) : PTm 2) with [congrGb hk (.eqRefl r),rows] using [subst_natScale]

/-- The original finite sampled Euler moment is the sum of the
hyperbolic products for the two complementary internal log orders. -/
theorem higher_prefix_as_hyperbolas (l k x X : PTm n) :
    Γ ⊢[PRAAx] higherPrefix l k x X ≐
      sum hyperbolaOrderBody (succ k) (pairT X (cutoffData l k x)) := by
  refine (GaussianRationalFubini.fubini dividendOrderMatrix X (succ k) (pairT X (cutoffData l k x))).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hr]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact ((column_sum_at dividendOrderMatrix (var 0) _ _).eqTrans (fixed_order_hyperbola _ _ _ _ (var 0))).eqTrans
    ((hyperbola_order_at (var 0) _ _).eqTrans (hyperbola_order_value _ _ _ _ (var 0))).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogOrderSum
