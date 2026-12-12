import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDivision

/-! The input to the precision test is computed from the sampled
rational action itself. Each residual is the difference between a
column value and the first-column value times the evaluation weight. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open Primes (prime)
open RationalArithmetic (add add_guard negative subst_negative subst_add)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow)
open RationalGaussianEmbedding (embed embed_add embed_congr embed_negative embed_multiply)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedCompanion (unit)
open TerminalIndexedLattice (walk)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residual (A C i j : PTm n) :=
  add (cell A i j) (negative (RationalArithmetic.multiply (cell A i zero) (cell C i j)))

def rowTests (p A C m i : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  covered (Syn.shift p) (cost (Syn.shift C) (Syn.shift m))
    (residual (Syn.shift A) (Syn.shift C) (Syn.shift i) (var 0)))

def tests (p A C m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  rowTests (Syn.shift p) (Syn.shift A) (Syn.shift C) (Syn.shift m) (var 0))

private def dividedBody : PTm 3 :=
  let C := fstT (sndT (var 2))
  divide (residual (fstT (var 2)) C (var 0) (var 1)) (cost C (sndT (sndT (var 2))))

def divided (A C m : PTm n) := table dividedBody m m (pairT A (pairT C m))

ipra_subst residual [subst_cell,subst_add,subst_negative,RationalArithmetic.subst_multiply]
ipra_subst rowTests [subst_covered,subst_residual,subst_cost,Syn.subst_shift,Syn.shift_subst]
ipra_subst tests [subst_rowTests,Syn.subst_shift,Syn.shift_subst]
ipra_subst divided

private theorem discard (a b : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd a (qnegative b)) (qnegative a) ≐ qnegative b := by
  ipra_gauss_eq

theorem residual_at (F H c T m i j : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (residual (image F H c T m) (vandermonde T m) i j) ≐
      defect F H c T m i j := by
  have a := (embedded (vandermonde T m) (action F H c m) m m m i j hi hj).eqTrans
    (scaled F H c T m i j h hi hj)
  have b := (embed_negative (Γ := Γ) (RationalArithmetic.multiply (cell (image F H c T m) i zero)
    (cell (vandermonde T m) i j))).eqTrans
    (RationalGaussianEmbedding.negative_congr ((embed_multiply _ _).eqTrans
      (qmul_congr (.eqRefl _) (matrix_lookup _ _ _ _ _ hi hj).eqSymm)))
  exact (embed_add _ _).eqTrans ((qadd_congr a b).eqTrans (discard _ _))

theorem divided_at (A C m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (divided A C m) i j ≐ divide (residual A C i j) (cost C m) := by
  refine (table_lookup dividedBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [dividedBody]

theorem integral_divided (p A C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] nonzero (cost C m)) (t : Γ ⊢[PRAAx] tests p A C m) :
    Γ ⊢[PRAAx] integralMatrix p (divided A C m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hd,t] using [Fermat.subst_prime,subst_nonzero,subst_cost,subst_tests,subst_divided]
  ipra_scope [i,j] sh Δ shifting [A,C,m]
  ipra_specialize t at i as u with [hi] using [tests,subst_rowTests]
  ipra_specialize u at j as v with [hj] using [rowTests,subst_covered,subst_residual,subst_cost]
  exact transfer _ (divided_at _ _ _ _ _ hi hj) (divide_integral _ _ _ hp hd (add_guard _ _) v)

#print axioms residual_at
#print axioms integral_divided

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
