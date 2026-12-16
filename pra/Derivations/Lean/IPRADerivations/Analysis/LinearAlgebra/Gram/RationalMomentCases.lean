import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentHalfPower

/-! # Select just the local calculation needed by a retained pair -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

/-- A term estimate depends only on the term's own cut and matrix. -/
def normChecks (s : MomentParameters n) (x : Cut n) (H Z : PTm n) :=
  let boundary := pw s.N s.f*x.minor
  (lt boundary x.term ⟶ s.openNorm x H Z) ⋏
  (le x.term boundary ⟶ s.minorNorm x H Z)

def termChecks (s : MomentParameters n) (mix : Bool)
    (r : PairRow n) (x : Cut n) (H Z : PTm n) :=
  let norms := s.normChecks x H Z
  if mix then norms ⋏
    (lt (pw s.N s.f*x.minor) x.term ⟶ neg ((s.atLevel r).rank ≐ zero))
  else norms

def rate (s : MomentParameters n) (mix : Bool) (r : PairRow n) (x : Cut n) (H Z : PTm n) :=
  if mix then s.mixed r x H Z else s.diagonal r x H Z

theorem rate_of_checks {mix : Bool} {r : PairRow n} {x : Cut n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (ok : Γ ⊢[PRAAx] s.termChecks mix r x H Z) :
    Γ ⊢[PRAAx] s.rate mix (s.atLevel r) x H Z := by
  have norms : Γ ⊢[PRAAx] s.normChecks x H Z := by
    cases mix
    · exact ok
    · exact ok.andE₁
  ipra_rcases lt_or_le (pw s.N s.f*x.minor) x.term as large | small with [h,norms,ok]
  · have top := rates_of_openNorm r h (norms.andE₁.impE large)
    cases mix
    · exact top.andE₂
    · exact top.andE₁.impE (ok.andE₂.impE large)
  · have low := rates_of_minorNorm r h (norms.andE₂.impE small)
    cases mix
    · exact low.andE₂
    · exact low.andE₁

#print axioms rate_of_checks

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
