import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartProduct

/-! If an integral rectangular evaluation map C intertwines X with
an integral endomorphism Z, every row recovered through an integral
linear combination stays integral after arbitrarily many steps. -/

set_option autoImplicit false
set_option maxHeartbeats 435000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalMatrixProductDeterminant (product)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalSupMetric (denominatorOf)
open TerminalIndexedCompanion (unit subst_unit integral_unit)
open TerminalIndexedLattice (walk start advance subst_walk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def intertwines (C X Z r m : PTm n) :=
  same (rightMap (matrix C r m) (matrix X m m) r m m)
    (rightMap (matrix Z r r) (matrix C r m) r r m) r m

def recovers (G L C r m : PTm n) := same (matrix G m m)
  (rightMap (matrix L m r) (matrix C r m) m r m) m m

ipra_subst intertwines [subst_same,subst_matrix,subst_rightMap]
ipra_subst recovers [subst_same,subst_matrix,subst_rightMap]

theorem step (p C X Z Y r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] integralMatrix p Z r) (h : Γ ⊢[PRAAx] intertwines C X Z r m)
    (a : Γ ⊢[PRAAx] rows p (rect C Y r m m) r m) :
    Γ ⊢[PRAAx] rows p (rect C (product X Y m) r m m) r m := by
  refine of_same ?_ (compose p Z _ r r m hp hz a)
  have t := trans (Γ := Γ) (multiply (refl (matrix C r m) r m) (lift_rect X Y m m m))
    (symm (assoc _ _ _ _ _ _ _))
  have u := trans (multiply h (refl (matrix Y m m) m m)) (assoc _ _ _ _ _ _ _)
  exact trans (trans t u) (multiply (refl _ _ _) (symm (lift_rect C Y r m m)))

theorem recover (p G L C Y r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] rows p L m r) (h : Γ ⊢[PRAAx] recovers G L C r m)
    (a : Γ ⊢[PRAAx] rows p (rect C Y r m m) r m) :
    Γ ⊢[PRAAx] integralMatrix p (product G Y m) m := by
  change _ ⊢[PRAAx] rows p (rect G Y m m m) m m
  refine of_same ?_ (compose p L _ m r m hp hl a)
  exact trans (trans (multiply h (refl (matrix Y m m) m m)) (assoc _ _ _ _ _ _ _))
    (multiply (refl _ _ _) (symm (lift_rect C Y r m m)))

def syntaxRows (p A M K : PTm n) : BFm n :=
  .all M (.all (Syn.shift K)
    (.not (.eq (rem (denominatorOf (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))
      (Syn.shift (Syn.shift p))) zero)))

theorem syntax_eq (p A M K : PTm n) : formula (syntaxRows p A M K) = rows p A M K := rfl

theorem powers (p C X Z r m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] rows p C r m) (hz : Γ ⊢[PRAAx] integralMatrix p Z r)
    (h : Γ ⊢[PRAAx] intertwines C X Z r m) :
    Γ ⊢[PRAAx] rows p (rect C (walk X (unit m) m i) r m m) r m := by
  let W := walk (Syn.shift X) (unit (Syn.shift m)) (Syn.shift m) (var 0)
  let S := syntaxRows (Syn.shift p) (rect (Syn.shift C) W (Syn.shift r) (Syn.shift m) (Syn.shift m))
    (Syn.shift r) (Syn.shift m)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,W,syntax_eq,subst_rows,subst_rect,subst_walk,subst_unit,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      ipra_rw [start X (unit m) m] using [subst_rows,subst_rect]
      exact compose _ _ _ _ _ _ hp hc (integral_unit _ _ hp)
    · simp only [S,W,syntax_eq,subst_rows,subst_rect,subst_walk,subst_unit,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hz,h] using [Fermat.subst_prime,subst_integralMatrix,subst_intertwines]
      ipra_scope j sh Δ shifting [X,m]
      ipra_rw [advance X' (unit m') m' j] using [subst_rows,subst_rect]
      exact step _ _ _ _ _ _ _ hp hz h ih
  ipra_elim all at i using [S,W,syntax_eq,subst_rows,subst_rect,subst_walk,subst_unit]

theorem bound (p G L C X Z r m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] rows p C r m) (hz : Γ ⊢[PRAAx] integralMatrix p Z r)
    (hl : Γ ⊢[PRAAx] rows p L m r)
    (h : Γ ⊢[PRAAx] intertwines C X Z r m) (g : Γ ⊢[PRAAx] recovers G L C r m) :
    Γ ⊢[PRAAx] integralMatrix p (product G (walk X (unit m) m i) m) m :=
  recover _ _ _ _ _ _ _ hp hl g (powers _ _ _ _ _ _ i hp hc hz h)

#print axioms step
#print axioms recover
#print axioms powers
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
