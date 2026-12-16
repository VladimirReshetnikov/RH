import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReferenceOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocatedRows

/-! # Location data for both orbit tests

Separate the reference counts, multiplicities and locations from the
norm estimates. Both selection masks are bounded by one everywhere. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open Slots (space threshold normData)
open RationalMatrixFamilies
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def locations (S : Fibers.Reference) (a c : PairData)
    (p back p' back' tag X C E C' E' L : PTm 2)
    (H N s b K k q r ρ f d z z' R x B l w M Y T D W J u V J' u' V' : PTm n) :=
  let e := pw q f
  let idx := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') e
  le one T ⋏ allLabels tag N B K l ⋏
  S.moments M Y (succ ρ) (pw b (k*f)) W D ⋏
  (S.projection a.label a.rates.d p back J M u Y V T (succ ρ) b f ⋏
    covers a.out J N u ⋏
    a.routing true tag X (Listing.unlisted L) H s B N J u l w (Listing.data R N x)) ⋏
  (S.projection c.label c.rates.d p' back' J' M u' Y V' T (succ ρ) b f ⋏
    covers c.out J' N u' ⋏
    c.routing false tag X (threshold C E C' E') H s B N J' u' l w idx)

theorem unlisted_bound (L : PTm 2) (v : PTm n) :
    Γ ⊢[PRAAx] Fm.all (le (inst2 (Listing.unlisted L) (var 0) (Syn.shift v)) one) := by
  refine .allI ?_
  rw [Listing.unlisted_at]
  exact Common.monus_le_self _ _

theorem threshold_bound (C E C' E' : PTm 2) (v : PTm n) :
    Γ ⊢[PRAAx] Fm.all (le (inst2 (threshold C E C' E') (var 0) (Syn.shift v)) one) := by
  refine .allI ?_
  simp only [threshold,inst2,subst_eqb]
  exact Common.eqb_le_one _ _

#print axioms unlisted_bound
#print axioms threshold_bound

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
