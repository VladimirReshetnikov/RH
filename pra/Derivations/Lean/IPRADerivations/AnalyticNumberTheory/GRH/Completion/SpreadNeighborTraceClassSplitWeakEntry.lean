import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedLatticeGeometry

/-!
# Divisibility for a split neighbor with a unit cross pairing

The leading and middle blocks are scaled by p and 1/p. A pairing across these
blocks may be a unit even for a unimodular form. Only the middle square needs
two powers of p, and its pairings with the unscaled tail need one power.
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

def middle (k i : PTm n) : Fm PTm n := le k i ⋏ lt i (k+k)

def blocks (p k i j g : PTm n) : Fm PTm n :=
  qIntegral p g ⋏
    (middle k i ⟶ le k j ⟶ qDivisible p one g) ⋏
    (middle k j ⟶ le k i ⟶ qDivisible p one g) ⋏
    (middle k i ⟶ middle k j ⟶ qDivisible p two g)

ipra_subst middle
ipra_subst blocks [subst_middle, subst_qIntegral, subst_qDivisible]

def factor (p k i : PTm n) : PTm n :=
  splitDiagVal (naturalPoint p) (ofGaussian oneCode p) qone k i

private theorem multiply {p k i g e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] qDivisible p e g)
    (hm : Γ ⊢[PRAAx] middle k i ⟶ qDivisible p (succ e) g) :
    Γ ⊢[PRAAx] qDivisible p e (qmul (factor p k i) g) := by
  refine .orE (lt_or_le i k) ?_ (.orE (lt_or_le i (k+k)) ?_ ?_)
  · refine qDivisible_congr _ _ (qmul_congr ?_ (.eqRefl g)).eqSymm
      (qDivisible_mono hp.wk (le_succ_self e) (qDivisible_mul_prime hp.wk hg.wk))
    exact splitDiagVal_lt _ _ _ _ _ Prf.hyp0
  · refine qDivisible_congr _ _ (qmul_congr ?_ (.eqRefl g)).eqSymm
      (qDivisible_mul_inv_prime hp.wk.wk (.impE hm.wk.wk (.andI Prf.hyp1 Prf.hyp0)))
    exact splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0
  · refine qDivisible_congr _ _ (qmul_congr ?_ (.eqRefl g)).eqSymm
      (qDivisible_congr_exp p _ (zero_add e)
        (qDivisible_qmul hp.wk.wk (qIntegral_qone p hp.wk.wk) hg.wk.wk))
    exact splitDiagVal_tail _ _ _ _ _ Prf.hyp0

/-- Without block information a single diagonal factor costs at most one digit. -/
theorem lose_one {p k i g e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] qDivisible p (succ e) g) :
    Γ ⊢[PRAAx] qDivisible p e (qmul (factor p k i) g) :=
  multiply hp (qDivisible_mono hp (le_succ_self e) hg) (.impI hg.wk)

private theorem cross_pair {p i j k g : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] qIntegral p g) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] qIntegral p (qmul (factor p k j) (qmul (factor p k i) g)) := by
  have h : Γ ⊢[PRAAx] qDivisible p one (qmul (factor p k i) g) :=
    qDivisible_congr _ _
      (qmul_congr (splitDiagVal_lt _ _ _ _ _ hi) (.eqRefl g)).eqSymm (qDivisible_mul_prime hp hg)
  exact multiply hp (qDivisible_mono hp (zero_le one) h) (.impI h.wk)

/-- Entrywise integrality, including the two mixed blocks where p cancels 1/p. -/
theorem scaled_entry {p i j k g : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] blocks p k i j g) :
    Γ ⊢[PRAAx] qIntegral p (qmul (factor p k i) (qmul g (factor p k j))) := by
  refine qDivisible_congr _ _
    (qmul_congr (.eqRefl _) (qmul_commutative (factor p k j) g)) ?_
  refine .orE (lt_or_le i k) ?_ (.orE (lt_or_le j k) ?_ ?_)
  · exact qDivisible_congr _ _ (commute_nested _ _ _) (cross_pair hp.wk h.andE₁.wk Prf.hyp0)
  · exact cross_pair hp.wk.wk h.andE₁.wk.wk Prf.hyp0
  · refine multiply hp.wk.wk (multiply hp.wk.wk h.andE₁.wk.wk (.impI ?_)) (.impI ?_)
    · exact .impE (.impE h.andE₂.andE₂.andE₁.wk.wk.wk Prf.hyp0) Prf.hyp1.wk
    · exact multiply hp.wk.wk.wk
        (.impE (.impE h.andE₂.andE₁.wk.wk.wk Prf.hyp0) Prf.hyp1)
        (.impE h.andE₂.andE₂.andE₂.wk.wk.wk Prf.hyp0)

#print axioms scaled_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
