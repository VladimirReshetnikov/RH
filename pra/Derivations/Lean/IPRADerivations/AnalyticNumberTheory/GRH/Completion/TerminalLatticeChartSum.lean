import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! An integral correction to the local action can be added before
or after applying the rectangular chart. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRowSpan (columnData subst_columnData)
open Primes (prime)
open RationalAlgebra (multiply_add multiply_congr multiply_commutative add_congr)
open RationalArithmetic (add subst_add)
open RationalDeterminantPrimeIntegral (integral_add integralRow)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalSumAdditivity (sum_additive added_term)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def plusBody : PTm 3 :=
  add (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

def plus (A B M K : PTm n) := table plusBody M K (pairT A B)
ipra_subst plus

theorem plus_at (A B M K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (plus A B M K) i j ≐ add (cell A i j) (cell B i j) := by
  refine (table_lookup plusBody M K _ i j hi hj).eqTrans ?_
  ipra_eval [plusBody]

theorem plus_integral {p A B M K : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rows p A M K) (b : Γ ⊢[PRAAx] rows p B M K) :
    Γ ⊢[PRAAx] rows p (plus A B M K) M K := by
  unfold rows integralRow
  ipra_enter [hi,hj] with [hp,a,b] using [Fermat.subst_prime,subst_rows,subst_plus]
  exact transfer _ (plus_at _ _ _ _ _ _ hi hj)
    (integral_add _ _ _ hp (at_cell a hi hj) (at_cell b hi hj))

theorem distribute (A B C M N K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rect (plus A B M N) C M N K) i j ≐
      add (cell (rect A C M N K) i j) (cell (rect B C M N K) i j) := by
  refine (lookup _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (add_congr (lookup _ _ _ _ _ _ _ hi hj) (lookup _ _ _ _ _ _ _ hi hj)).eqSymm)
  refine Prf.eqTrans ?_ (sum_additive columnBody columnBody N
    (columnData C (entry A i) j) (columnData C (entry B i) j))
  apply RationalFiniteSum.sum_ext
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [hk] with [hi] using [RationalFiniteSum.subst_term,subst_plus,subst_columnData,subst_entry]
  ipra_scope k sh Δ shifting [A,B,C,M,N,i,j]
  have h := (column_body_at (Γ := Δ) C' (entry (plus A' B' M' N') i') j' k).eqTrans
    ((multiply_congr (plus_at _ _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans
      ((multiply_commutative _ _).eqTrans ((multiply_add _ _ _).eqTrans
        (add_congr (multiply_commutative _ _) (multiply_commutative _ _)))))
  have g := (added_term (Γ := Δ) columnBody columnBody k
    (columnData C' (entry A' i') j') (columnData C' (entry B' i') j')).eqTrans
    (add_congr (column_body_at _ _ _ _) (column_body_at _ _ _ _))
  exact (RationalGaussianEmbedding.embed_eq_iff _ _).iffMp (RationalGaussianEmbedding.embed_congr (h.eqTrans g.eqSymm))

#print axioms plus_integral
#print axioms distribute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
