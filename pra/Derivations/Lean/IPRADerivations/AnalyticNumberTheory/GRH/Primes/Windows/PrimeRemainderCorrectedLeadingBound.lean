import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalCoefficientFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalLocalLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCorrectedLocalPolynomial

/-! Uniform leading coefficients for the retained folds and the corrected chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCorrectedLeadingBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalCoefficientScaling (scaled scaled_lookup)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalPolynomialBuffers (added added_length added_lookup)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one qone_bounded)
open GeneratedExponentTables (count)
open PrimeRemainderCorrectedLocalPolynomial (correctedPolynomial)
open PrimeRemainderMeanCorrectionPolynomial (leading_coefficient_bound polynomial)
open PrimeRemainderLocalCoefficientFold (coefficientRows fold_coefficient_bound)
open PrimeRemainderLocalPolynomialFold (fold)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold)
open PrimeRemainderOriginalLocalLeading (principalLeadingCap principal_local_leading retainedLeadingCap retained_local_leading)
open PrimeRemainderOriginalLocalTail (principalLocalTruncation)
open PrimeRemainderRetainedLocalRows (ordinalsReady polynomials polynomial_at)
open PrimeRemainderSignedLocalMean (baseOrdinals meanFactor mean_factor_bound normalizedPolynomial signedPolynomial)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LeadingBudget

ipra_subst PrimeRemainderComputedQuotientTail.tableCap
ipra_subst PrimeRemainderPhysicalLocalTail.physicalLeadingCap
ipra_subst PrimeRemainderOriginalLocalLeading.retainedLeadingCap

end LeadingBudget

private theorem retained_row_leading (q J s a g K O N i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock s))))
    (hc : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3)))
    (hi : Γ ⊢[PRAAx] lt i N) (live : Γ ⊢[PRAAx] lt (entry O i) (GeneratedExponentTables.count q))
    (centerPaid : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q (entry O i) J) s) :
    Γ ⊢[PRAAx] bounded (entry (entry (polynomials q J s a g K O N) i) zero)
      (retainedLeadingCap q J K) one := by
  have e := entry_congr (polynomial_at q J s a g K O N i hi) (.eqRefl zero)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (retained_local_leading q (entry O i) J s a g K hq live centerPaid ha hk hc)

/-- One center- and stage-independent coefficient cap holds for each
live ordinal, hence for the original retained fold with its row count. -/
theorem retained_fold_leading (q J s a g K O N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock s))))
    (hc : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3)))
    (hReady : Γ ⊢[PRAAx] ordinalsReady q J s O N) :
    Γ ⊢[PRAAx] bounded (entry (fold (polynomials q J s a g K O N) (succ K) N) zero)
      (N*retainedLeadingCap q J K) one := by
  apply fold_coefficient_bound _ _ N zero _ (zero_lt_succ K)
  ipra_enter [hi] with [hq,ha,hk,hc] using [coefficientRows]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have ready : Δ ⊢[PRAAx] lt (entry (sh O) i) (GeneratedExponentTables.count (sh q)) ⋏
      le (RetainedAxisCenter.centerClock (sh q) (entry (sh O) i) (sh J)) (sh s) :=
    .impE hReady.allOpen.wk hi
  exact retained_row_leading (sh q) (sh J) (sh s) (sh a) (sh g) (sh K) (sh O) (sh N) i
    hq ha hk hc hi ready.andE₁ ready.andE₂

def chartLeadingCap (q d J K : PTm n) : PTm n :=
  succ (count q)*retainedLeadingCap (q*d) J K+
    (count q*retainedLeadingCap q J K+principalLeadingCap q J K)+one

private theorem added_leading (P R K A B : PTm n)
    (p : Γ ⊢[PRAAx] bounded (entry P zero) A one)
    (r : Γ ⊢[PRAAx] bounded (entry R zero) B one) :
    Γ ⊢[PRAAx] bounded (entry (added P R (succ K)) zero) (A+B) one :=
  bound_congr (added_lookup P R (succ K) zero (zero_lt_succ K)).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_sum_one p r)

private theorem scaled_leading (P z K A : PTm n)
    (size : Γ ⊢[PRAAx] length P ≐ succ K)
    (scalar : Γ ⊢[PRAAx] bounded z one one)
    (leading : Γ ⊢[PRAAx] bounded (entry P zero) A one) :
    Γ ⊢[PRAAx] bounded (entry (scaled P z) zero) A one :=
  bound_congr (scaled_lookup P z zero (lt_congr (.eqRefl _) size.eqSymm (zero_lt_succ K))).eqSymm
    (one_mul A) (.eqRefl _) (bounded_product_one scalar leading)

/-- The exact corrected chart has a leading bound depending only on the
modulus, twist, chart parameter and order. -/
theorem corrected_leading_bound (q d J L sBase sTwist a g K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (baseModulus : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (twistModulus : Γ ⊢[PRAAx] q*d ≐ succ (pred (q*d)))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a)
    (principalOrder : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (baseOrder : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock sBase))))
    (twistOrder : Γ ⊢[PRAAx] le K (pred (termCountFor (q*d) J (clock sTwist))))
    (principalCenter : Γ ⊢[PRAAx] le (g*principalThreshold q J) (pw a (num 3)))
    (baseCenter : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3)))
    (twistCenter : Γ ⊢[PRAAx] le (g*retainedThreshold (q*d) J) (pw a (num 3)))
    (baseReady : Γ ⊢[PRAAx] ordinalsReady q J sBase (baseOrdinals q) (count q))
    (twistReady : Γ ⊢[PRAAx] ordinalsReady (q*d) J sTwist (PrimeRemainderTwistOrdinal.table q d) (succ (count q))) :
    Γ ⊢[PRAAx] bounded (entry (correctedPolynomial q d J L sBase sTwist a g K) zero)
      (chartLeadingCap q d J K) one := by
  let N := count q
  let base := fold (polynomials q J sBase a g K (baseOrdinals q) N) (succ K) N
  let twist := fold (polynomials (q*d) J sTwist a g K (PrimeRemainderTwistOrdinal.table q d) (succ N))
    (succ K) (succ N)
  let principal := principalLocalTruncation q J L a g K
  let baseline := added base principal (succ K)
  let signed := signedPolynomial q d J L sBase sTwist a g K
  let normalized := normalizedPolynomial q d J L sBase sTwist a g K
  let correction := polynomial (meanFactor q) (pw a (num 3)) g K
  have baseBound := retained_fold_leading q J sBase a g K (baseOrdinals q) N
    baseModulus ha baseOrder baseCenter baseReady
  have twistBound := retained_fold_leading (q*d) J sTwist a g K (PrimeRemainderTwistOrdinal.table q d) (succ N)
    twistModulus ha twistOrder twistCenter twistReady
  have principalBound := principal_local_leading q J L a g K hq hL ha principalOrder principalCenter
  have baselineBound := added_leading base principal K _ _ baseBound principalBound
  have unitSign : Γ ⊢[PRAAx] bounded (minusOne : PTm n) one one :=
    bounded_negative _ one one (le_refl one) qone_bounded
  have negativeBound := scaled_leading baseline minusOne K _ (added_length base principal (succ K))
    unitSign baselineBound
  have signedBound := added_leading twist (scaled baseline minusOne) K _ _ twistBound negativeBound
  have factorBound := mean_factor_bound q hq
  have normalizedBound := scaled_leading signed (meanFactor q) K _ (added_length _ _ _)
    factorBound signedBound
  have correctionBound := leading_coefficient_bound (meanFactor q) (pw a (num 3)) g K (pw_one_le ha _) factorBound
  exact added_leading normalized correction K _ _ normalizedBound correctionBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCorrectedLeadingBound
