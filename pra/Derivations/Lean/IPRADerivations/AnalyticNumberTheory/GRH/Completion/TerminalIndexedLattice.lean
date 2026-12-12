import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedPrice

/-! A fixed integral lattice bounds the cost in power-basis digits
independently of the number of iterations. The columns of B represent
a cleared basis, H is the action, and U contains initial coordinates.
Only the first column of the resulting product is read. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedLattice

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix
  subst_integralRow subst_integral integral_multiply integral_sum integralTerms)
open RationalMatrixProductDeterminant (product product_cell subst_product)
open RationalMonicPlaceIntegralCertificate (denominatorSyntax)
open RationalPrimeValuation (ratio)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open TerminalCrossScalar (rows)
open TerminalLocalCoefficient (transfer)
open TerminalLocalIndex (allowance repetitions)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_cell (p A m i j : PTm n) (h : Γ ⊢[PRAAx] integralMatrix p A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integral p (cell A i j) := by
  ipra_specialize h at i as row with [hi] using [integralMatrix,subst_integralRow]
  ipra_specialize row at j as v with [hj] using [integralRow,subst_integral,subst_cell]
  exact v

private theorem dot (p A B m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralMatrix p A m) (b : Γ ⊢[PRAAx] integralMatrix p B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integral p (cell (product A B m) i j) := by
  refine transfer _ (product_cell _ _ _ _ _ hi hj) (integral_sum columnBody p
    (columnData B (entry A i) j) m hp ?_)
  unfold integralTerms
  ipra_enter [hk] with [hp,a,b,hi,hj] using [Fermat.subst_prime,subst_integralMatrix,
    subst_integral,subst_columnData,subst_entry]
  exact transfer _ (column_body_at _ _ _ _) (integral_multiply _ _ _ hp
    (at_cell _ _ _ _ _ a hi hk) (at_cell _ _ _ _ _ b hk hj))

theorem compose (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralMatrix p A m) (b : Γ ⊢[PRAAx] integralMatrix p B m) :
    Γ ⊢[PRAAx] integralMatrix p (product A B m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,a,b] using [Fermat.subst_prime,subst_integralMatrix,subst_product]
  exact dot _ _ _ _ _ _ hp a b hi hj

private def next : PTm 3 := product (fstT (sndT (var 2))) (var 1) (sndT (sndT (var 2)))

def walk (H U m j : PTm n) :=
  ap2 (rec2 (fstT (var 0)) next) j (pairT U (pairT H m))
ipra_subst walk

theorem start (H U m : PTm n) :
    Γ ⊢[PRAAx] walk H U m zero ≐ U := by
  refine (rec2_zero (fstT (var 0)) next (pairT U (pairT H m))).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem advance (H U m j : PTm n) :
    Γ ⊢[PRAAx] walk H U m (succ j) ≐ product H (walk H U m j) m := by
  have h := snd_pair (Γ := Γ) U (pairT H m)
  refine (rec2_succ (fstT (var 0)) next j (pairT U (pairT H m))).eqTrans ?_
  ipra_congr (product (var 0) (var 1) (var 2) : PTm 3)
    with [h.fstE,.eqRefl (walk H U m j),h.sndE] using [next,walk,subst_product]

private theorem syntax_eq (p A m : PTm n) :
    formula (denominatorSyntax p A m) = integralMatrix p A m := rfl

theorem integral_walk (p H U m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p H m) (u : Γ ⊢[PRAAx] integralMatrix p U m) :
    Γ ⊢[PRAAx] integralMatrix p (walk H U m j) m := by
  let W := walk (Syn.shift H) (Syn.shift U) (Syn.shift m) (var 0)
  let S := denominatorSyntax (Syn.shift p) W (Syn.shift m)
  have all : Γ ⊢[PRAAx] .all (integralMatrix (Syn.shift p) W (Syn.shift m)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,W,syntax_eq,subst_integralMatrix,subst_walk,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      ipra_rw [start H U m] using [subst_integralMatrix]
      exact u
    · simp only [S,W,syntax_eq,subst_integralMatrix,subst_walk,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,h] using [subst_integralMatrix,subst_walk,Fermat.subst_prime]
      ipra_rw [advance (Syn.shift H) (Syn.shift U) (Syn.shift m) (var 0)] using [subst_integralMatrix]
      exact compose _ _ _ _ hp h ih
  ipra_elim all at j using [W,subst_integralMatrix,subst_walk]

def readback (X A m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift X) (var 0) zero ≐ cell (Syn.shift A) (var 0) zero)

theorem output (p B H U m j X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] integralMatrix p B m) (h : Γ ⊢[PRAAx] integralMatrix p H m)
    (u : Γ ⊢[PRAAx] integralMatrix p U m)
    (e : Γ ⊢[PRAAx] readback X (product B (walk H U m j) m) m) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p X m := by
  have mat := compose _ _ _ _ hp b (integral_walk _ _ _ _ j hp h u)
  unfold TerminalLocalCompanion.rows
  ipra_enter [hi] with [mat] using [subst_integralMatrix]
  have eq := e.allOpen.wk.impE hi
  simp only [Syn.shift,subst_product,subst_walk] at eq
  exact transfer _ eq (at_cell _ _ _ _ _ mat hi (le_trans (Common.one_le_succ _) hi))

def test (p F m G S v B H U : PTm n) (a : ZT n) :=
  let j := repetitions m v
  let t := allowance m v a
  let X := iterate (rows F m) (rows G m) m (ratio p t.pos t.neg) (j*S)
  integralMatrix p B m ⋏ integralMatrix p H m ⋏ integralMatrix p U m ⋏
    readback X (product B (walk H U m j) m) m

theorem digits (p F m G S v B H U : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] test p F m G S v B H U a) :
    Γ ⊢[PRAAx] TerminalIndexedPrice.digits p F m G S v a := by
  unfold test at h
  ipra_rcases h as ⟨b,h,u,e⟩
  exact output _ _ _ _ _ _ _ hp b h u e

#print axioms integral_walk
#print axioms digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedLattice
