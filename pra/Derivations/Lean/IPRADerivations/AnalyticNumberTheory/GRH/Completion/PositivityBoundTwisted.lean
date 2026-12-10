import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkRootSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkSearch

/-!
# The twisted root sum at a point where the twisted tables have a margin

For a table `C` with root list `R` and a point `z`: if `|C(z)| ≥ 1/B`, `|C'(z)| ≤ M` and
`|C'(z)/C(z) − Σ_i 1/(z − R_i)| ≤ ε/D`, then (`root_sum_bounded`)

    `|Σ_i 1/(z − R_i)| ≤ M·B + ε/D = (M·B·D + ε)/D`.

Summed over the twists `e_o = entry (table q d) o`, `o ≤ count q`, at the level `q·d`
(`FarRightSums.twistedRoots q d J k` is the concatenation of the root lists of the splits of stage
`k` of their tables, `FarRightConcat.root_sum_fold`, `KappaLinkSearch.sum_bounded_of_terms`):

* `twisted_bound_of_margin`: **`|Σ_{r ∈ twistedRoots} 1/(c − r)| ≤ (count q + 1)·(M·B·D + ε)/D`**
  from the margin `1/B`, the slope cap `M` and the split error `ε/D` of every twisted table at `c`
  (given for an arbitrary ordinal `o` in the context extended by `o < count q + 1`);
* `twisted_bound_scheduled`: the split error discharged by
  `SplitLogDerivScheduled.nonprincipal_log_derivative`
  (`ε/D = (2B + M·2B²)/2^(k+1)`):

      `|Σ_t(c)| ≤ (count q + 1)·(M·B + (2B + 2·M·B²)/2^(k+1))`,

  for `q ≥ 1`, `d` an odd prime prime to `q`, a split stage `k ≥ 550`, `|c| ≤ anchor J` and
  `2·B ≤ 2^(k+1)`.

The bound does not involve the number of roots: only the number `count q + 1` of twisted tables,
the margin and the slope cap.

Not proved here (explicit hypotheses): the margin `|C_o(c)| ≥ 1/B` and the slope `|C_o'(c)| ≤ M`
of every twisted table at `c` (the twist choice in margin form; a uniform slope cap on the inner
disk is `RetainedTaylorUniformDerivativeBound.split_source_derivative_bounded`), and the
arithmetic hypotheses displayed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundTwisted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open QuarticTaylorCoefficientProgram (anchor)
open SplitLogDerivModel (logValue)
open SplitLogDerivScheduled (nonprincipal_log_derivative)
open FarRightConcat (root_sum_congr blockSumBody blockData block_sum_at root_sum_fold)
open FarRightSums (ownTable ownRoots twistedRoots rootsF levelData twisted_block)
open KappaLinkSearch (sum_bounded_of_terms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- **The root sum of one table at a point with a margin**: `|Σ_i 1/(z − R_i)| ≤ M·B + ε/D`. -/
theorem root_sum_bounded (C R z B M ε D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D)
    (margin : Γ ⊢[PRAAx] lower (evaluate C z) one B)
    (slope : Γ ⊢[PRAAx] bounded (deriv C z) M one)
    (close : Γ ⊢[PRAAx] distanceBounded (logValue C z) (rootSum R (length R) z) ε D) :
    Γ ⊢[PRAAx] bounded (rootSum R (length R) z) (M*B*D+ε) D :=
  have h11 : Γ ⊢[PRAAx] le one (one*one : PTm n) :=
    positive_product one one (le_refl one) (le_refl one)
  have hL : Γ ⊢[PRAAx] bounded (logValue C z) (M*B) (one*one) :=
    bounded_product _ _ M one B one (le_refl one) (le_refl one) slope
      (GaussianRationalLowerBounds.inverse_bound (evaluate C z) one B (le_refl one) hB margin)
  bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (MetricTactics.bounded_of_distance_zero (positive_product _ _ hD h11)
      (GaussianReconstructionRoots.distance_triangle _ _ _ ε D (M*B) (one*one) hD h11
        (distance_symmetric _ _ ε D hD close)
        (MetricTactics.distance_zero_of_bounded h11 hL)))

/-- **The twisted root sum from a margin of every twisted table.** -/
theorem twisted_bound_of_margin (q d J k c B M ε D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D)
    (margin : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx]
      lower (evaluate (ownTable (q*d) (entry (table q d) o) J k) c) one B)
    (slope : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx]
      bounded (deriv (ownTable (q*d) (entry (table q d) o) J k) c) M one)
    (close : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx] distanceBounded
      (logValue (ownTable (q*d) (entry (table q d) o) J k) c)
      (rootSum (ownRoots (q*d) (entry (table q d) o) J k)
        (length (ownRoots (q*d) (entry (table q d) o) J k)) c) ε D) :
    Γ ⊢[PRAAx] bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) c)
      (succ (count q)*(M*B*D+ε)) D :=
  bound_congr
    (root_sum_fold rootsF (table q d) (levelData (q*d) J k) c (succ (count q))).eqSymm
    (.eqRefl _) (.eqRefl _)
    (sum_bounded_of_terms (blockSumBody rootsF) (succ (count q))
      (blockData (table q d) (levelData (q*d) J k) c) (M*B*D+ε) D hD (fun o =>
        bound_congr
          ((block_sum_at rootsF (table q d) (levelData (q*d) J k) c o).eqTrans
            (root_sum_congr (twisted_block q d J k o) (congrFst (twisted_block q d J k o))
              (.eqRefl c))).eqSymm
          (.eqRefl _) (.eqRefl _)
          (root_sum_bounded _ _ c B M ε D hB.wk hD.wk (margin o) (slope o) (close o))))

/-- **The twisted root sum at a point of the anchor disk**, with the split error of the scheduled
tables: `|Σ_t(c)| ≤ (count q + 1)·(M·B + (2B + 2·M·B²)/2^(k+1))`. -/
theorem twisted_bound_scheduled (q d J k c B M : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hz : Γ ⊢[PRAAx] bounded c (anchor J) one) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k)))
    (margin : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx]
      lower (evaluate (ownTable (q*d) (entry (table q d) o) J k) c) one B)
    (slope : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx]
      bounded (deriv (ownTable (q*d) (entry (table q d) o) J k) c) M one) :
    Γ ⊢[PRAAx] bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) c)
      (succ (count q)*(M*B*unit (succ k)+(two*B+M*(two*B*B)))) (unit (succ k)) :=
  twisted_bound_of_margin q d J k c B M (two*B+M*(two*B*B)) (unit (succ k)) hB (unit_positive _)
    margin slope (fun o =>
      have hqd : (lt o (succ (count q)) :: Γ) ⊢[PRAAx] le one (q*d) :=
        (positive_product _ _ hq (le_trans Common.one_le_two
          (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))).wk
      have live : (lt o (succ (count q)) :: Γ) ⊢[PRAAx] lt (entry (table q d) o) (count (q*d)) :=
        (twist_table_live q d o hq.wk hd.wk ho.wk hc.wk Prf.hyp0).andE₁
      nonprincipal_log_derivative (q*d) (entry (table q d) o) J k c B M
        (Common.pos_of_one_le hqd) live
        (RetainedHorizontalNonprincipalCenter.split_success (q*d) (entry (table q d) o) J k hqd
          live hk.wk)
        hz.wk hB.wk (margin o) (slope o) small.wk)

#print axioms root_sum_bounded
#print axioms twisted_bound_of_margin
#print axioms twisted_bound_scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundTwisted
