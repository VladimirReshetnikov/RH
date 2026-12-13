import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePositive

/-! Show that the finite tests cost no new arithmetic hypothesis.
Local integrality supplies exactly the p-free denominator test,
and the same computed grid supplies its numerical input. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeMixed (requestAt subst_requestAt subst_numerical testedTable
  samples samples_of_table)

open TerminalLatticeMixed (spacing cofactor scaled charged localRow price sampleAt subst_sampleAt)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalSupMetric (denominatorOf)
open TerminalLatticeJoint (charged_target)

open TerminalLatticeCyclic (positive initial_prefix exact_moments annihilates action_matrix op subst_op)
open TerminalLatticeBlocks (ascending subst_ascending)
open TerminalLatticeJoint (charged_trace localLine subst_localLine subst_mixed)
open TerminalLatticeMixed (subst_action subst_localRow subst_charged)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalCorrectedElement (element)
open TerminalStandardCutoff (subst_element)
open SpreadCodedPAdicIntegrality (qDivisible_congr subst_qIntegral)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)

open TerminalLatticeMixed (sample_of_table arithmetic_row target_divides)
open TerminalLatticeJoint (integral_of_trace)

theorem line_of_corrected (p c F D G V m u L j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m) (hj : Γ ⊢[PRAAx] lt j L)
    (w : Γ ⊢[PRAAx] localLine p (op (ascending F m) m)
      (lift (action c (rows F m) (element (rows F m) D G V m u) m) m) m m j) :
    Γ ⊢[PRAAx] localRow p c (targetTable F (element (rows F m) D G V m u) m L) m j := by
  unfold localRow
  ipra_enter [hi] with [hm,int,hj,w] using [subst_op,subst_ascending,subst_localLine,
    subst_element,subst_lift,subst_rows,subst_integral]
  ipra_scope i sh Δ shifting [p,c,F,D,G,V,m,u,L,j]
  ipra_specialize w at i as a with [hi] using [localLine,subst_mixed,subst_qIntegral]
  have e := charged_trace _ c' _ _ _ _ _ _ _ _ _ L' i j' hm hi hj
    (sequence_length _ _ _) (shaped F' m') (initial_prefix _ _ _ _ (exact_moments _ _ int))
    (annihilates _ _ hm) (action_matrix _ D' G' V' _ u' hm)
  exact integral_of_trace (RationalArithmetic.multiply_guard _ _) e a

theorem readings_of_positive (p c F D G V m u L r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hr : Γ ⊢[PRAAx] le (finiteCost p c F (element (rows F m) D G V m u) m L) r)
    (s : Γ ⊢[PRAAx] positive p (op (ascending F m) m)
      (lift (action c (rows F m) (element (rows F m) D G V m u) m) m) m L) :
    Γ ⊢[PRAAx] positiveReadings p c F (element (rows F m) D G V m u) m L r := by
  have w := certified_window _ _ _ _ _ _ _ _ _ hm int rank
    (TerminalCorrectedElement.shaped _ _ _ _ _ _) (rowMargin_pos _ _ _) hr
  unfold positiveReadings
  ipra_enter [hj,hpos] with [hp,hm,int,w,s] using [Fermat.subst_prime,subst_op,subst_ascending,
    subst_element,subst_lift,subst_rows,TerminalLatticeCyclic.subst_positive]
  ipra_scope j sh Δ shifting [p,c,F,D,G,V,m,u,L,r]
  have k := Order.succ_le_succ hj
  ipra_specialize w at j as e with [k] using [window,subst_rows]
  ipra_specialize s at j as a with [hj,hpos] using [positive,subst_localLine]
  have b := line_of_corrected _ _ _ _ _ _ _ _ _ _ hm int k a
  exact sample_of_table _ _ _ _ _ _ _ _ _ _ (rowMargin_pos _ _ _)
    (.andI e (arithmetic_row _ _ _ _ _ _ _ hp b (target_divides _ _ _ _ _ _ _ k)))

#print axioms line_of_corrected
#print axioms readings_of_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
