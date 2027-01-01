import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianGridWeightCap
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlockPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridTransition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftVacuumRoom

/-! # Permuting places in the lift

The scalar and the two tables describing the permutation are
independent inputs. A permutation of the places acts on full blocks
of coordinates. A pointwise vacuum estimate pays for both the
coefficient norm and its logarithmic cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PermutationBlocks (key forward backward)
open LeanProofs.IPRA.Foundations.PermutationTables (sitePermutation)
open LeanProofs.IPRA.PairedSum (sndB)
open ComplexLogarithmRemainder (normSq subst_normSq)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (coordinate_invAll)
open GaussianGridMatrix (boundedWeights weights_sample)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open QuadraticExponentialBudget (cap)
open RationalLogarithmRate (under)
open TerminalGainCofinalSource (data)
open TerminalLiftVacuumRoom (cost size cost_bound)
open TerminalRateDiagramRows (edgeRank)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

def placeData (s : Inputs) (x t j v A H : PTm 1) :=
  let n := edgeRank s x t (succ j)
  pairT v (key (n*n) A H)

theorem place_tests (s : Inputs) (x t B I M L j k T U C : PTm 1)
    (G : PTm 2) (v b extra xπ z A H : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)
    (hb : Γ ⊢[PRAAx] le one b)
    (perm : Γ ⊢[PRAAx] sitePermutation A H (fullCount s.leftModulus x))
    (scalar : Γ ⊢[PRAAx] le (normSq v * U) (T * (b*b)))
    (hc : Γ ⊢[PRAAx] le C x) :
    let a := adjusted s x t B I M L
    let q := edgeGrid s x t j k extra xπ
    let N := q.size (edgeCoordinates s x t j)
    (Γ ⊢[PRAAx] under T U (a.E*a.F)
      (ZT.ofNat (available (periodAt s x t I M L) (pw x (num 6)) a.E a.F))) →
    (Γ ⊢[PRAAx] boundedWeights G N z (pw (num 3) (cost s x t j C)+one)) →
    (Γ ⊢[PRAAx] edgeTests s x t B I M L j k T U (cap x * cap x) one
      G (sndB forward) (sndB backward) (placeData s x t j v A H) b extra xπ z) := by
  intro a q N base samples
  have hx : Γ ⊢[PRAAx] le (num 18) x := le_trans (by ipra_le!) (size s large)
  have weights := weights_sample (price_positive s x t B I M L src) hx (cost_bound s large hj hc) samples
  exact .andI hb (.andI (Permutation.invAll_sndB v
    (coordinate_invAll (edgeRank s x t (succ j)) perm)) (.andI (by
      unfold placeData
      ipra_rw [fst_pair] using [subst_normSq]
      exact scalar) (.andI base weights)))

#print axioms place_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
