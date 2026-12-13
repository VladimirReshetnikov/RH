import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicShort
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceReading

/-! Turn finite complex readings for the strictly positive powers
into the actual short trace test. The zeroth power is omitted,
and no assertion about convergence is needed as an input. -/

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

def finiteCost (p c F G m L : PTm n) :=
  windowCost p c F G m (succ L) one (rowMargin (action c (rows F m) G m) m (succ L))

def finiteReading (p c F G m L r j : PTm n) :=
  sampleAt p c (rows F m) G (observed F m r) m one
    (rowMargin (action c (rows F m) G m) m (succ L)) j

def positiveReadings (p c F G m L r : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L) ⟶ le one (var 0) ⟶
    finiteReading (Syn.shift p) (Syn.shift c) (Syn.shift F) (Syn.shift G)
      (Syn.shift m) (Syn.shift L) (Syn.shift r) (var 0))

ipra_subst finiteCost [subst_rows]
ipra_subst finiteReading [subst_rows]
ipra_subst positiveReadings [Syn.subst_shift,Syn.shift_subst]

theorem corrected_line (p c F D G V m u L j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (hj : Γ ⊢[PRAAx] lt j L)
    (w : Γ ⊢[PRAAx] localRow p c (targetTable F (element (rows F m) D G V m u) m L) m j) :
    Γ ⊢[PRAAx] localLine p (op (ascending F m) m)
      (lift (action c (rows F m) (element (rows F m) D G V m u) m) m) m m j := by
  unfold localLine
  ipra_enter [hi] with [hp,hm,int,hj,w] using [Fermat.subst_prime,subst_op,subst_ascending,
    subst_element,subst_lift,subst_rows,subst_mixed,subst_qIntegral]
  ipra_scope i sh Δ shifting [p,c,F,D,G,V,m,u,L,j]
  ipra_specialize w at i as a with [hi] using [localRow,subst_integral]
  have e := charged_trace _ c' _ _ _ _ _ _ _ _ _ L' i j' hm hi hj
    (sequence_length _ _ _) (shaped F' m') (initial_prefix _ _ _ _ (exact_moments _ _ int))
    (annihilates _ _ hm) (action_matrix _ D' G' V' _ u' hm)
  exact qDivisible_congr _ _ e (TerminalLatticeBlocks.integral_entry _ _ hp a)

theorem finite_positive (p c F D G V m u L r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hr : Γ ⊢[PRAAx] le (finiteCost p c F (element (rows F m) D G V m u) m L) r)
    (s : Γ ⊢[PRAAx] positiveReadings p c F (element (rows F m) D G V m u) m L r) :
    Γ ⊢[PRAAx] positive p (op (ascending F m) m)
      (lift (action c (rows F m) (element (rows F m) D G V m u) m) m) m L := by
  have w := certified_window _ _ _ _ _ _ _ _ _ hm int rank
    (TerminalCorrectedElement.shaped _ _ _ _ _ _) (rowMargin_pos _ _ _) hr
  unfold positive
  ipra_enter [hj,hpos] with [hp,hm,int,w,s] using [Fermat.subst_prime,subst_op,subst_ascending,
    subst_element,subst_lift,subst_rows,subst_localLine]
  ipra_scope j sh Δ shifting [p,c,F,D,G,V,m,u,L,r]
  have k := Order.succ_le_succ hj
  ipra_specialize w at j as e with [k] using [window,subst_rows]
  ipra_specialize s at j as a with [hj,hpos] using [positiveReadings,subst_rows]
  exact corrected_line _ _ _ _ _ _ _ _ _ _ hp hm int k
    (cofactor_row _ _ _ _ _ _ _ _ _ hp k e a)

#print axioms corrected_line
#print axioms finite_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
