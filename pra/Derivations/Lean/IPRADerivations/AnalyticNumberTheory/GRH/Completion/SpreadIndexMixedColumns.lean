import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexStacks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAuxiliary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedShort

/-! # Local coefficients of mixed polynomial stacks

The graph basis clears the short columns after multiplication by q.
Padding by the constant one preserves this property. Each remaining
column uses the ordinary integral test for the auxiliary polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup)
open Primes (prime)
open RationalGraphColumns (S subst_S changeTable sliceMaps subst_sliceMaps weighted_change)
open RationalWeightedConvolution (weighted_pad)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalWeightedShort (check row matrix checked)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q A E W h L k l d t i X : PTm n}

/-- The short-column change uses the graph of W at every degree. -/
theorem mixed_short_weighted (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k l) (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] coefficients p q
      (cell (mixed A (S W L k) X h k l d) t i) (succ (d+d)) := by
  let C := changeTable A (S W L k) h k k d
  have e : Γ ⊢[PRAAx] cell (pad C d h k) t i ≐ widen (cell C t i) d := by
    refine (table_lookup padBody h k (pairT C d) t i ht hi).eqTrans ?_
    ipra_eval [padBody]
  ipra_rw [(mixed_short A (S W L k) X h k l d t i ht hi hk).eqTrans e] using [subst_coefficients]
  exact weighted_pad d hp (weighted_change hp maps ht hi)

theorem mixed_check (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (aux : Γ ⊢[PRAAx] auxiliary p A X h k l d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) :
    Γ ⊢[PRAAx] check p q k i (cell (mixed A (S W L k) X h k l d) t i) (succ (d+d)) := by
  refine .andI (.impI (mixed_short_weighted X hp.wk hk.wk maps.wk ht.wk .hyp0)) (.impI ?_)
  have e := mixed_long A (S W L k) X h k l d t i ht.wk hi.wk (Prf.hyp0 (φ := le k i))
  ipra_rw [e] using [TerminalLocalCoefficient.subst_coefficients]
  exact auxiliary_at aux.wk ht.wk hi.wk .hyp0

theorem mixed_columns (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (aux : Γ ⊢[PRAAx] auxiliary p A X h k l d) :
    Γ ⊢[PRAAx] TerminalWeightedGram.columns p q k
      (mixed A (S W L k) X h k l d) h l (d+d) := by
  refine checked _ _ _ _ _ _ _ hp ?_
  unfold matrix row
  ipra_enter [ht,hi] with [hp,hk,maps,aux] using [Fermat.subst_prime,subst_sliceMaps,
    subst_auxiliary,subst_S,subst_mixed,subst_cell,TerminalWeightedShort.subst_check]
  exact mixed_check hp hk maps aux ht hi

#print axioms mixed_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
