import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassActions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedReadout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric

/-! # Local measurements of the translated target

The target can have a different shape and class set from the source.
Two integral maps compare its rectangular measurement with the square
test in the class coordinates. The map back also proves injectivity. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open RationalMatrixAlgebra (matEq_symm subst_matEq)
open RationalIndependentColumns (isometry_congr isometries subst_isometries)
open RationalMetricTraceInequalities (subst_isMetricIsometry)
open TerminalSourceFamilyTable (subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open RationalCyclicAction (matchesEntries subst_matchesEntries matchesEntries_at gaugeBody translates_of_gauges_eq)
open RationalFullRankSolver (fullColumns full_of_recovery)
open RationalLocalClearing (integralTranslates readoutBody readoutData integralTranslates_readout)
open RationalMatrixAlgebra (integralRect matEq matMul)
open TerminalSourceFamilyTable (familyAt tableSize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem permutations_of_code {S q c k f r V tags K N : PTm n}
    (valid : Γ ⊢[PRAAx] validActions S q c k f r tags K N)
    (code : Γ ⊢[PRAAx] V ≐ classActions S q c k f r tags K N) :
    Γ ⊢[PRAAx] permutationFamily S q c k f r V tags K N := by
  ipra_rw [code] using [subst_permutationFamily]
  exact permutations_of_actions valid

structure Measurement (n : ℕ) where
  shape : PTm n
  rows : PTm n
  cell : PTm n
  size : PTm n
  places : PTm n
  classes : PTm n
  tags : PTm n
  moves : PTm n
  fibres : PTm n
  determinants : PTm n
  forward : PTm n
  back : PTm n

namespace Measurement

variable (a : Measurement n)

def frame (p : PTm n) :=
  sumTest p a.shape a.rows a.cell a.fibres a.determinants a.size a.places a.classes

def actions (N : PTm n) :=
  classActions a.shape a.rows a.cell a.size a.places a.classes a.tags a.moves N

def coordinates (p m L N : PTm n) :=
  readoutData a.forward a.back L m (pairT (a.frame p) (pairT m (a.actions N)))

def checks (U : PTm 2) (p R L m N y : PTm n) :=
  lt a.cell (tableSize a.shape) ⋏ le one (length (familyAt a.shape a.rows a.cell)) ⋏
  (m ≐ sumWidth a.shape a.rows a.cell a.classes) ⋏
  testRanks a.shape a.rows a.cell a.fibres a.determinants a.size a.places a.classes ⋏
  validActions a.shape a.rows a.cell a.size a.places a.classes a.tags a.moves N ⋏
  supportedFamily p a.shape a.rows a.cell a.fibres a.determinants a.size a.places
    a.classes a.tags a.moves N ⋏
  matchesEntries U (a.actions N) m N y ⋏
  matEq R (matMul a.forward (a.frame p) L m m) L m ⋏
  matEq (a.frame p) (matMul a.back R m L m) m m ⋏
  integralRect p a.forward L m ⋏ integralRect p a.back m L

variable {U : PTm 2} {p R L m N y : PTm n}

theorem measured_translates (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] a.checks U p R L m N y) :
    Γ ⊢[PRAAx] fullColumns R L m ⋏
      integralTranslates U (readoutBody gaugeBody) p R L m N y (a.coordinates p m L N) := by
  unfold checks at h
  ipra_rcases h as ⟨hc,ht,dim,ranks,valid,supported,same,ra,rb,ha,hb⟩
  have rank := full_sum_test hp hc ht dim ranks
  have gauges := permutation_gauges hc ht dim (permutations_of_actions valid) hp ranks supported
  have tr := translates_of_gauges_eq rank gauges same
  exact .andI (full_of_recovery rank rb) (integralTranslates_readout hp tr ra rb ha hb)

theorem permutation_isometries {S q c k f r V tags K G : PTm n}
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] m ≐ sumWidth S q c r)
    (g : Γ ⊢[PRAAx] permutationFamily S q c k f r V tags K N)
    (same : Γ ⊢[PRAAx] matchesEntries U V m N y)
    (form : Γ ⊢[PRAAx] matEq (sumMetric S q c r) G m m) :
    Γ ⊢[PRAAx] isometries U G N m y := by
  ipra_rw [dim] at form using [subst_matEq]
  ipra_rw [dim] at same using [subst_matchesEntries]
  ipra_rw [dim] using [subst_isometries]
  unfold isometries
  ipra_enter [hi] with [hc,ht,g,same,form] using [subst_tableSize,subst_length,subst_familyAt,
    subst_permutationFamily,subst_sumWidth,subst_sumMetric,subst_matEq,subst_matchesEntries,
    subst_isMetricIsometry,subst_inst2]
  exact isometry_congr (matEq_symm form) (matchesEntries_at same hi)
    (sum_isometric hc ht (permutation_at g hi))

theorem measured_isometries {G : PTm n}
    (h : Γ ⊢[PRAAx] a.checks U p R L m N y)
    (form : Γ ⊢[PRAAx] matEq (sumMetric a.shape a.rows a.cell a.classes) G m m) :
    Γ ⊢[PRAAx] isometries U G N m y := by
  unfold checks at h
  ipra_rcases h as ⟨hc,ht,dim,_,valid,_,same,_⟩
  exact permutation_isometries hc ht dim (permutations_of_actions valid) same form

#print axioms measured_isometries
#print axioms measured_translates
#print axioms permutations_of_code

end Measurement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
