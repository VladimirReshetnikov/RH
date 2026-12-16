import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLocations

/-! # Locations for the two finite orbit tables

Choose the mask, payload and index range for each table. Only the
reference estimates and the two projection witnesses are needed
in addition to the output and tag bounds. -/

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

theorem scanned_locations (S : Fibers.Reference) (a c : PairData)
    (p back p' back' tag X C E C' E' L : PTm 2)
    (H N s b K k q r ρ f d z z' R x B l w M Y T D W u V u' V' : PTm n) :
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
      S.projection a.label a.rates.d p back J M U Y V T (succ ρ) b f ⟶
      S.projection c.label c.rates.d p' back' J' M U' Y V' T (succ ρ) b f ⟶
      locations S (attach a F tag) (attach c F' tag) p back p' back' tag X C E C' E' L
        H N s b K k q r ρ f d z z' R x B l w M Y T D W J U V J' U' V' := by
  intro mask mask' F F' idx A A' J J' U U'
  ipra_enter [ht,labels,moments,low,high]
  refine .andI ht (.andI labels (.andI moments (.andI (.andI low ?_) (.andI high ?_))))
  · exact .andI (PairScan.coverage F N B A)
      (PairScan.routing a true tag X mask H s B N l w (Listing.data R N x) u)
  exact .andI (PairScan.coverage F' N B A')
    (PairScan.routing c false tag X mask' H s B N l w idx u')

#print axioms scanned_locations

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
