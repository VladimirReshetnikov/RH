import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.Reindex
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareInterval
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! Reciprocal-square bounds on a bounded set of original Gaussian rows.
Delegates `squareRows`, `square_row_at`, and `window_bound` directly to
`GaussianReciprocalSquareInterval.scaledRowsBoundedOn` / `scaled_tail_bound_on`. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedBoundedSquareSummation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr sum_shift_first)
open GaussianRationalFiniteProduct (offset_at)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn subst_scaledRowsBoundedOn
  scaled_row_bound_on_at scaled_tail_bound_on)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev squareRows (t : PTm 2) (N L C D x : PTm n) : Fm PTm n :=
  scaledRowsBoundedOn t N L C D x

@[simp] theorem subst_squareRows {m : ℕ} (σ : Fin n → PTm m) (t : PTm 2) (N L C D x : PTm n) :
    (squareRows t N L C D x).subst σ =
      squareRows t (Syn.subst σ N) (Syn.subst σ L) (Syn.subst σ C) (Syn.subst σ D) (Syn.subst σ x) :=
  subst_scaledRowsBoundedOn σ t N L C D x

theorem square_row_at (t : PTm 2) (N L C D x i : PTm n)
    (h : Γ ⊢[PRAAx] squareRows t N L C D x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] bounded (inst2 t i x) C (D*(succ (N+i)*succ (N+i))) :=
  scaled_row_bound_on_at t N L C D x i h hi

/-- The finite suffix after N has bound C/(D*N) using only its L rows. -/
theorem window_bound (t : PTm 2) (N L C D x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] squareRows t N L C D x) :
    Γ ⊢[PRAAx] bounded (sum t L x) C (D*N) :=
  scaled_tail_bound_on t N L C D x hN hD hrows

/-- The finite head including the first positive row has bound 2*C/D. -/
theorem prefix_bound (t : PTm 2) (L C D x : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hD : Γ ⊢[PRAAx] le one D) (hrows : Γ ⊢[PRAAx] squareRows t zero L C D x) :
    Γ ⊢[PRAAx] bounded (sum t L x) (two*C) D := by
  have hpos : Γ ⊢[PRAAx] L ≐ succ (pred L) := Common.pos_of_one_le hL
  have shifted : Γ ⊢[PRAAx] squareRows (shiftBody t) one (pred L) C D x := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Κ := lt i (pred (sh L)) :: Δ
    have h : Δ ⊢[PRAAx] squareRows t zero (sh L) (sh C) (sh D) (sh x) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using hrows.shift
    have hp : Δ ⊢[PRAAx] sh L ≐ succ (pred (sh L)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_succ,PTm.subst_pred] using hpos.shift
    have hi : Κ ⊢[PRAAx] lt (succ i) (sh L) :=
      le_congr (by ipra_ring) ((by ipra_ring : Κ ⊢[PRAAx] pred (sh L)+one ≐ succ (pred (sh L))).eqTrans hp.wk.eqSymm)
        (add_le_add_right one (Prf.hyp0 : Κ ⊢[PRAAx] lt i (pred (sh L))))
    have idx : Κ ⊢[PRAAx] succ (zero+succ i) ≐ succ (one+i) := by ipra_ring
    simpa only [Κ,Δ,sh,i,inst2_shiftBody,Syn.shift,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero,PTm.subst_pred] using
      bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (congrMul idx idx))
        (square_row_at t zero (sh L) (sh C) (sh D) (sh x) (succ i) h.wk hi)
  have head : Γ ⊢[PRAAx] bounded (inst2 t zero x) C D :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (square_row_at t zero L C D x zero hrows hL)
  have tail : Γ ⊢[PRAAx] bounded (sum (shiftBody t) (pred L) x) C D :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (window_bound (shiftBody t) one (pred L) C D x (le_refl one) hD shifted)
  exact bound_congr ((sum_index_congr t hpos (.eqRefl x)).eqTrans (sum_shift_first t (pred L) x)).eqSymm
    (by ipra_ring) (.eqRefl _) (bounded_sum_same _ _ C C D hD head tail)

/-- A finite prefix difference has the original reciprocal-square
bound using only the row certificate through the larger cutoff. -/
theorem prefix_gap (t : PTm 2) (A X C D x : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hAX : Γ ⊢[PRAAx] le A X) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] squareRows t zero X C D x) :
    Γ ⊢[PRAAx] distanceBounded (sum t X x) (sum t A x) C (D*A) := by
  let R := monus X A
  let y := pairT A x
  have shape : Γ ⊢[PRAAx] squareRows (offB t) A R C D y := by
    refine .allI (.impI ?_)
    simp only [R,y,Syn.shift,subst_pairT,LeanProofs.IPRA.PTm.subst_monus]
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Κ := lt i (monus (sh X) (sh A)) :: Δ
    have hb : Κ ⊢[PRAAx] lt i (monus (sh X) (sh A)) := Prf.hyp0
    have live : Κ ⊢[PRAAx] lt (sh A+i) (sh X) :=
      le_congr (add_succ (sh A) i) (eq_add_of_le (Order.shift_le hAX).wk).eqSymm (add_le_add_left _ hb)
    have h : Δ ⊢[PRAAx] squareRows t zero (sh X) (sh C) (sh D) (sh x) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using hrows.shift
    have read := offset_at (Γ := Κ) t (sh A) i (sh x)
    have index := congrSucc (zero_add (Γ := Κ) (sh A+i))
    exact bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) (congrMul index index))
      (square_row_at t zero (sh X) (sh C) (sh D) (sh x) (sh A+i) h.wk live)
  have tail := window_bound (offB t) A R C D y hA hD shape
  have split := (sum_index_congr t (eq_add_of_le hAX) (.eqRefl x)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split t A R x)
  exact bound_congr ((qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB t) R y))).eqSymm (.eqRefl _) (.eqRefl _) tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedBoundedSquareSummation
