import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassActions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedReadout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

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
open RationalCyclicAction (matchesEntries gaugeBody translates_of_gauges_eq)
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

#print axioms measured_translates
#print axioms permutations_of_code

end Measurement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
