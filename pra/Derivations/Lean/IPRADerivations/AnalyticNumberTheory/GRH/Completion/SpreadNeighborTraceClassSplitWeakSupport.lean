import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakMatrix
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder

/-!
# A split model modulo a finite precision

If the Gram matrix modulo p^(m+2) is supported on the leading-middle pairing
and the unscaled tail square, scaling changes it by a multiple of p^m.
No choice of the values of the cross pairing or of the tail form is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticDivision (qone qmul_congr subst_qone)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalNaturalScale (naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedLatticeGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalHorner (canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianCoefficientNormOrder (qsub_self)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

def fixed (k i j : PTm n) : Fm PTm n :=
  (lt i k ⋏ middle k j) ⋎ (middle k i ⋏ lt j k) ⋎ (le (k+k) i ⋏ le (k+k) j)

def supported (p m k i j g : PTm n) : Fm PTm n :=
  fixed k i j ⋎ qDivisible p (succ (succ m)) g

ipra_subst fixed [subst_middle]
ipra_subst supported [subst_fixed, subst_qDivisible]

private theorem cross {p k i j : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] middle k j) :
    Γ ⊢[PRAAx] qmul (factor p k i) (factor p k j) ≐ qone :=
  (qmul_congr (splitDiagVal_lt _ _ _ _ _ hi)
    (splitDiagVal_mid _ _ _ _ _ hj.andE₁ hj.andE₂)).eqTrans
    (qmul_naturalPoint_ofGaussian_oneCode hp)

theorem fixed_product {p k i j : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] fixed k i j) :
    Γ ⊢[PRAAx] qmul (factor p k i) (factor p k j) ≐ qone := by
  refine .orE h (cross hp.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂) (.orE Prf.hyp0 ?_ ?_)
  · exact (qmul_commutative _ _).eqTrans (cross hp.wk.wk Prf.hyp0.andE₂ Prf.hyp0.andE₁)
  · exact (qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0.andE₁)
      (splitDiagVal_tail _ _ _ _ _ Prf.hyp0.andE₂)).eqTrans
      (qmul_one_right _ qone_canonical)

theorem supported_entry {p m k i j g z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonical g) (hg : Γ ⊢[PRAAx] qIntegral p g)
    (h : Γ ⊢[PRAAx] supported p m k i j g)
    (hz : Γ ⊢[PRAAx] z ≐ qmul (factor p k i) (qmul g (factor p k j))) :
    Γ ⊢[PRAAx] qIntegral p z ⋏ qDivisible p m (qsub z g) := by
  refine .orE h ?_ ?_
  · have pair := fixed_product (le_trans (le_succ_self one) hp.andE₁.wk)
      (k := k) (i := i) (j := j) Prf.hyp0
    have eq := (hz.wk.eqTrans (commute_nested _ _ _)).eqTrans
      ((qmul_congr (.eqRefl g) pair).eqTrans (qmul_one_right _ hc.wk))
    exact .andI (qDivisible_congr p zero eq.eqSymm hg.wk)
      (qDivisible_congr p m ((qsub_congr eq (.eqRefl g)).eqTrans (qsub_self _)).eqSymm
        (qDivisible_qzero p m hp.wk))
  · have zdiv : (qDivisible p (succ (succ m)) g :: Γ) ⊢[PRAAx] qDivisible p m z :=
      qDivisible_congr p m
        (hz.wk.eqTrans (qmul_congr (.eqRefl _) (qmul_commutative _ _))).eqSymm
        (lose_one hp.wk (lose_one hp.wk Prf.hyp0))
    exact .andI (qDivisible_mono hp.wk (zero_le m) zdiv)
      (qDivisible_qsub hp.wk zdiv (qDivisible_mono hp.wk
        (le_trans (le_succ_self m) (le_succ_self (succ m))) Prf.hyp0))

#print axioms supported_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
