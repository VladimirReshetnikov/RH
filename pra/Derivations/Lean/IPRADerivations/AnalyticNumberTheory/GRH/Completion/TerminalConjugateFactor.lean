import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion

/-! One step of the matrix polynomial product with a monic linear
factor tI−R. The coefficient matrices use increasing powers of t.
No commutation between the distinct root matrices is required. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalConjugateFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open Primes (prime)
open RationalArithmetic (add negative select select_one select_zero)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow integral_add
  integral_negative subst_integralMatrix)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixProductDeterminant (product)
open TerminalIndexedCompanion (unit integral_unit)
open TerminalIndexedLattice (at_cell compose)
open TerminalLocalCoefficient (transfer integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nullMatrix (K : PTm n) := TerminalLocalDiagonal.diagonal scalarZero K

private def differenceBody : PTm 3 := add (cell (fstT (var 2)) (var 0) (var 1))
  (negative (cell (sndT (var 2)) (var 0) (var 1)))
def difference (A B K : PTm n) := table differenceBody K K (pairT A B)

def shifted (W K j : PTm n) := select (eqb j zero) (entry W (pred j)) (nullMatrix K)
def next (R W K j : PTm n) := difference (shifted W K j) (product R (entry W j) K) K
def body : PTm 2 := next (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def step (R W K m : PTm n) := sequence body m (pairT R (pairT W K))

def initial (K j : PTm n) := select (eqb j zero) (nullMatrix K) (unit K)
def initialBody : PTm 2 := initial (var 1) (var 0)
def start (K m : PTm n) := sequence initialBody m K

ipra_subst nullMatrix
ipra_subst difference
ipra_subst shifted
ipra_subst next
ipra_subst step
ipra_subst initial
ipra_subst start

theorem null (p K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralMatrix p (nullMatrix K) K := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime]
  ipra_scope [i,j] sh Δ shifting [p,K]
  have eq : Δ ⊢[PRAAx] cell (nullMatrix K') i j ≐ TerminalLocalDiagonal.entry scalarZero i j := by
    simpa only [nullMatrix,TerminalLocalDiagonal.diagonal,TerminalLocalDiagonal.body,inst3,
      TerminalLocalDiagonal.subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      table_lookup TerminalLocalDiagonal.body K' K' scalarZero i j hi hj
  refine transfer _ eq ?_
  ipra_by_cases h : i ≐ j with *
  · exact transfer _ (select_one _ _ _ (eqb_of_eq h)) (integer _ _ hp)
  · exact transfer _ (select_zero _ _ _ (eqb_of_ne h)) (integer _ _ hp)

theorem lookup (A B K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i K) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (difference A B K) i j ≐ add (cell A i j) (negative (cell B i j)) := by
  refine (table_lookup differenceBody K K (pairT A B) i j hi hj).eqTrans ?_
  ipra_eval [differenceBody]

theorem subtract (p A B K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralMatrix p A K) (hb : Γ ⊢[PRAAx] integralMatrix p B K) :
    Γ ⊢[PRAAx] integralMatrix p (difference A B K) K := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,ha,hb] using [Fermat.subst_prime,subst_integralMatrix]
  exact transfer _ (lookup _ _ _ _ _ hi hj) (integral_add _ _ _ hp (at_cell _ _ _ _ _ ha hi hj)
    (integral_negative _ _ hp (at_cell _ _ _ _ _ hb hi hj)))

theorem start_at (K m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (start K m) j ≐ initial K j := by
  simpa only [start,initialBody,inst2,subst_initial,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    using sequence_decode initialBody (x := K) hj

theorem step_at (R W K m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (step R W K m) j ≐ next R W K j := by
  refine (sequence_decode body (x := pairT R (pairT W K)) hj).eqTrans ?_
  ipra_eval [body]

theorem first (p K m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integralMatrix p (entry (start K m) j) K := by
  ipra_rw [start_at K m j hj] using [subst_integralMatrix]
  unfold initial
  ipra_by_cases h : j ≐ zero with *
  · ipra_rw [select_one _ _ _ (eqb_of_eq h)] using [subst_integralMatrix]
    exact integral_unit _ _ hp
  · ipra_rw [select_zero _ _ _ (eqb_of_ne h)] using [subst_integralMatrix]
    exact null _ _ hp

theorem advance (p R W K m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j m)
    (root : Γ ⊢[PRAAx] integralMatrix p R K)
    (lo : Γ ⊢[PRAAx] integralMatrix p (entry W (pred j)) K)
    (hi : Γ ⊢[PRAAx] integralMatrix p (entry W j) K) :
    Γ ⊢[PRAAx] integralMatrix p (entry (step R W K m) j) K := by
  ipra_rw [step_at R W K m j hj] using [subst_integralMatrix]
  refine subtract p _ _ K hp ?_ (compose _ _ _ _ hp root hi)
  unfold shifted
  ipra_by_cases h : j ≐ zero with *
  · ipra_rw [select_one _ _ _ (eqb_of_eq h)] using [subst_integralMatrix]
    exact null _ _ hp
  · ipra_rw [select_zero _ _ _ (eqb_of_ne h)] using [subst_integralMatrix]
    exact lo

#print axioms first
#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalConjugateFactor
