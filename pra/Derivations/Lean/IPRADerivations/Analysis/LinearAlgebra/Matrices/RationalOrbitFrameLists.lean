import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitScans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFrameTest

/-! # Both orbit locations from counts of individual terms

Use the actual mixed and diagonal masks to identify the two lists
of rows. The four indices and inverse maps are computed in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Foundations.FilteredTriples (count data)
open Slots (space threshold normData)
open RationalMatrixFamilies
open PairScan (attach payload)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem frame_locations (S : Fibers.Reference) (a c : PairData)
    (low high : Fibers.FrameList) (P P' tag X C E C' E' L : PTm 2)
    (H N s b K k q r ρ f d z z' R x B l w M Y T D W u u' : PTm n) :
    let mask := Listing.unlisted L
    let mask' := threshold C E C' E'
    let F := PairScan.filter true tag X mask
    let F' := PairScan.filter false tag X mask'
    let idx := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') (pw q f)
    let A := payload H s l w (Listing.data R N x) u
    let A' := payload H s l w idx u'
    let J := count F N B A
    let J' := count F' N B A'
    let U := data N B A
    let U' := data N B A'
    Γ ⊢[PRAAx] le one T ⟶ allLabels tag N B K l ⟶
      S.moments M Y (succ ρ) (pw b (k*f)) W D ⟶
      PairScan.frameTests low S true tag X mask P a.label a.rates.d
        H s N B l w (Listing.data R N x) u M Y T b (succ ρ) f ⟶
      PairScan.frameTests high S false tag X mask' P' c.label c.rates.d
        H s N B l w idx u' M Y T b (succ ρ) f ⟶
      locations S (attach a F tag) (attach c F' tag)
        low.project (low.pairCode F).decoder high.project (high.pairCode F').decoder tag X C E C' E' L
        H N s b K k q r ρ f d z z' R x B l w M Y T D W J U (pairT J U) J' U' (pairT J' U') := by
  intro mask mask' F F' idx A A' J J' U U'
  have applyScans := scanned_locations (Γ := Γ) S a c low.project (low.pairCode F).decoder
    high.project (high.pairCode F').decoder tag X C E C' E' L
    H N s b K k q r ρ f d z z' R x B l w M Y T D W u (pairT J U) u' (pairT J' U')
  ipra_enter [ht,labels,moments,first,second] with [applyScans]
  have start := ((applyScans.impE ht).impE labels).impE moments
  exact (start.impE (PairScan.frame_projection first)).impE (PairScan.frame_projection second)

#print axioms frame_locations

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
