import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCutoff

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
open GaussianRationalFubini (row rowBody column columnBody rowFirst columnFirst
  row_entry column_entry row_sum_at column_sum_at rowSumBody columnSumBody subst_column)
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
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ R _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_pairT]
  let sh (u : PTm n) := Syn.shift u
  let r : PTm (n+1) := var 0
  let Δ := lt r (sh R) :: Γ.map Fm.shift
  exact (row_entry (Γ := Δ) divisorOrderMatrix (sh j) r (pairT (sh i) (sh z))).eqTrans
    ((divisor_order_at (sh i) (sh j) r (sh z)).eqTrans (binomial_body_at (sh i) (sh j) r (sh z)).eqSymm)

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
  have align : Γ ⊢[PRAAx] row dividendOrderMatrix i R (pairT D z) ≐
      columnFirst divisorOrderMatrix D R (pairT i z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ R _ _ (.allI (.impI ?_))
    simp only [Syn.shift,subst_pairT]
    let sh (u : PTm n) := Syn.shift u
    let r : PTm (n+1) := var 0
    let Δ := lt r (sh R) :: Γ.map Fm.shift
    exact (row_entry (Γ := Δ) dividendOrderMatrix (sh i) r (pairT (sh D) (sh z))).eqTrans
      ((dividend_order_at (sh i) r (sh D) (sh z)).eqTrans
        (column_sum_at divisorOrderMatrix r (sh D) (pairT (sh i) (sh z))).eqSymm)
  exact align.eqTrans (GaussianRationalFubini.fubini divisorOrderMatrix D R (pairT i z)).eqSymm

private theorem zero_past_dividend (i j R z : PTm n) (h : Γ ⊢[PRAAx] le (succ i) j) :
    Γ ⊢[PRAAx] row divisorOrderMatrix j R (pairT i z) ≐ qzero := by
  have entries : Γ ⊢[PRAAx] termsEqual binomialBody qzero R (pairT i (pairT j z)) z := by
    refine .allI (.impI ?_)
    simp only [Syn.shift,subst_pairT,inst2,subst_qzero]
    let sh (u : PTm n) := Syn.shift u
    let r : PTm (n+1) := var 0
    let Δ := lt r (sh R) :: Γ.map Fm.shift
    have limit : Γ.map Fm.shift ⊢[PRAAx] le (succ (sh i)) (sh j) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_le,PTm.subst_succ] using h.shift
    exact (binomial_body_at (Γ := Δ) (sh i) (sh j) r (sh z)).eqTrans
      (binomial_cell_zero (sh i) (sh j) r (sh z) limit.wk)
  exact (divisor_order_row i j R z).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries).eqTrans
      (GaussianRationalFubini.zero_body_sum R z))

theorem trim_divisors (i X R z : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] rowFirst divisorOrderMatrix X R (pairT i z) ≐
      rowFirst divisorOrderMatrix (succ i) R (pairT i z) := by
  have padding : Γ ⊢[PRAAx] zeroTail (rowSumBody divisorOrderMatrix) (succ i) X (pairT R (pairT i z)) := by
    refine .allI (.impI (.impI ?_))
    simp only [Syn.shift,subst_pairT,PTm.subst_succ]
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := le (succ (sh i)) j :: lt j (sh X) :: Γ.map Fm.shift
    exact (row_sum_at (Γ := Δ) divisorOrderMatrix j (sh R) (pairT (sh i) (sh z))).eqTrans
      (zero_past_dividend (sh i) j (sh R) (sh z) Prf.hyp0)
  exact sum_without_zero_tail _ _ _ _ hi padding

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
    refine .allI (.impI ?_)
    simp only [m,x,y,Syn.shift,subst_pairT,subst_cutoffData,RetainedVaryingEulerCutoff.subst_data,
      RetainedVaryingEulerCoefficient.subst_data,PTm.subst_succ]
    rw [inst2_shiftBody]
    let sh (w : PTm n) := Syn.shift w
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (sh i)) :: Γ.map Fm.shift
    let x' := cutoffData (sh l) (sh k)
      (RetainedVaryingEulerCutoff.data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den))
    have four := (row_sum_at (Γ := Δ) divisorOrderMatrix j (succ (sh k)) (pairT (sh i) x')).eqTrans
      (divisor_order_row (sh i) j (succ (sh k)) x')
    have coefficient := binomial_cell_sum (Γ := Δ) (sh q) (sh o) (sh c) (sh l) (sh K) (sh p)
      (sh a) (sh b) (sh u) (sh v) (sh den) (sh i) j (sh k)
    have original := higher_body_at (Γ := Δ) (sh q) (sh o) (sh c) (sh l) (sh K) (sh p)
      (sh a) (sh b) (sh u) (sh v) (sh den) (succ (sh i)) (succ j) (sh k)
    exact four.eqTrans (coefficient.eqTrans original.eqSymm)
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
  let f := rowBody (cellBody eulerOrderBody dirichletOrderBody)
  have matched : Γ ⊢[PRAAx] termsEqual (columnBody divisorOrderMatrix) (multiplyBody f) X
      (pairT r (pairT i z)) (pairT C (pairT i y)) := by
    refine .allI (.impI ?_)
    simp only [z,y,C,Syn.shift,subst_pairT,subst_cutoffData,subst_orderData,subst_naturalPoint,
      substGb,PTm.subst_monus]
    let sh (w : PTm n) := Syn.shift w
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh X) :: Γ.map Fm.shift
    let z' := cutoffData (sh l) (sh k) (sh x)
    let y' := orderData (sh l) (sh r) (monus (sh k) (sh r)) (sh x)
    let C' := naturalPoint (gb (sh k) (sh r))
    have left := (column_entry (Γ := Δ) divisorOrderMatrix j (sh r) (pairT (sh i) z')).eqTrans
      ((divisor_order_at (sh i) j (sh r) z').eqTrans (binomial_cell_at (sh l) (sh k) (sh x) (sh i) j (sh r)))
    have entry := row_entry (Γ := Δ) (cellBody eulerOrderBody dirichletOrderBody) (sh i) j y'
    rw [cell_body_at] at entry
    have right := (multiply_body_at (Γ := Δ) f C' j (pairT (sh i) y')).eqTrans
      (qmul_congr (.eqRefl C') entry)
    exact left.eqTrans ((natScale_as_product _ _).eqTrans right.eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ matched).eqTrans (sum_multiply _ _ _ _)

/-- At a single numerical order, the whole original doubly truncated
divisor fold is exactly a weighted hyperbolic cutoff of the two samples. -/
theorem fixed_order_hyperbola (l k x X r : PTm n) :
    let z := cutoffData l k x
    let y := orderData l r (monus k r) x
    Γ ⊢[PRAAx] column dividendOrderMatrix r X (pairT X z) ≐
      natScale (gb k r) (sum (factorBody eulerOrderBody dirichletOrderBody) X (pairT X y)) := by
  intro z y
  let C := naturalPoint (gb k r)
  let f := rowSumBody (cellBody eulerOrderBody dirichletOrderBody)
  have matched : Γ ⊢[PRAAx] termsEqual (columnBody dividendOrderMatrix) (multiplyBody f) X
      (pairT r (pairT X z)) (pairT C (pairT X y)) := by
    refine .allI (.impI ?_)
    simp only [z,y,C,Syn.shift,subst_pairT,subst_cutoffData,subst_orderData,subst_naturalPoint,
      substGb,PTm.subst_monus]
    let sh (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh X) :: Γ.map Fm.shift
    let z' := cutoffData (sh l) (sh k) (sh x)
    let y' := orderData (sh l) (sh r) (monus (sh k) (sh r)) (sh x)
    let C' := naturalPoint (gb (sh k) (sh r))
    have left := (column_entry (Γ := Δ) dividendOrderMatrix i (sh r) (pairT (sh X) z')).eqTrans
      ((dividend_order_at i (sh r) (sh X) z').eqTrans (fixed_order_divisor_row (sh l) (sh k) (sh x) i (sh X) (sh r)))
    have right := (multiply_body_at (Γ := Δ) f C' i (pairT (sh X) y')).eqTrans
      (qmul_congr (.eqRefl C') (row_sum_at _ i (sh X) y'))
    exact left.eqTrans right.eqSymm
  have sumScaled := (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ matched).eqTrans (sum_multiply f C X (pairT X y))
  exact sumScaled.eqTrans ((qmul_congr (.eqRefl C) (finite_hyperbola eulerOrderBody dirichletOrderBody X y)).eqTrans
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
  let z := cutoffData l k x
  have aligned : Γ ⊢[PRAAx] columnFirst dividendOrderMatrix X (succ k) (pairT X z) ≐
      sum hyperbolaOrderBody (succ k) (pairT X z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [z,Syn.shift,subst_pairT,subst_cutoffData,PTm.subst_succ]
    let sh (w : PTm n) := Syn.shift w
    let r : PTm (n+1) := var 0
    let Δ := lt r (succ (sh k)) :: Γ.map Fm.shift
    let z' := cutoffData (sh l) (sh k) (sh x)
    have left := (column_sum_at (Γ := Δ) dividendOrderMatrix r (sh X) (pairT (sh X) z')).eqTrans
      (fixed_order_hyperbola (sh l) (sh k) (sh x) (sh X) r)
    have right := (hyperbola_order_at (Γ := Δ) r (sh X) z').eqTrans
      (hyperbola_order_value (sh l) (sh k) (sh x) (sh X) r)
    exact left.eqTrans right.eqSymm
  exact (GaussianRationalFubini.fubini dividendOrderMatrix X (succ k) (pairT X z)).eqTrans aligned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogOrderSum
