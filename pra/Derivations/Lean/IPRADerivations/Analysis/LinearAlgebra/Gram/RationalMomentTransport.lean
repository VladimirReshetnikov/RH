import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCases

/-! # Use the bound at the shared level for the actual row programs -/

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

open RationalMatrixFamilies (PairData)

def calibrated (s : MomentParameters n) (r : PairRow n) :=
  r.k ≐ s.k ⋏ r.f ≐ s.f ⋏ r.M ≐ s.level ⋏ r.N ≐ s.N

theorem at_row {mix : Bool} {r : PairRow n} {x : Cut n}
    (cal : Γ ⊢[PRAAx] s.calibrated r)
    (test : Γ ⊢[PRAAx] s.rate mix (s.atLevel r) x H Z) :
    Γ ⊢[PRAAx] s.rate mix r x H Z := by
  unfold calibrated at cal
  ipra_rcases cal as ⟨hk,hf,hm,hn⟩
  cases mix
  · change Γ ⊢[PRAAx] s.diagonal r x H Z
    dsimp only [diagonal,PairRow.localSize,Cut.maximum]
    ipra_rw* [hk,hf,hm,hn] using [PairData.subst_sizeTest,Gauges.subst_peak]
    exact test
  · change Γ ⊢[PRAAx] s.mixed r x H Z
    dsimp only [mixed,PairRow.mixedSize,PairRow.localSize,PairRow.rank,PairRow.index,
      Cut.maximum]
    ipra_rw* [hk,hf,hm,hn] using [PairData.subst_sizeTest,Gauges.subst_peak]
    exact test

theorem row_costs {mix : Bool} {r : PairRow n} {e e' : MomentEvidence n}
    (h : Γ ⊢[PRAAx] s.ready H) (clear : Γ ⊢[PRAAx] r.cleared)
    (cal : Γ ⊢[PRAAx] s.calibrated r)
    (left : Γ ⊢[PRAAx] s.termChecks mix e r r.x.cut H A)
    (right : Γ ⊢[PRAAx] s.termChecks mix e' r r.y.cut H E) :
    Γ ⊢[PRAAx] s.rate mix r r.x.cut H A ⋏ s.rate mix r r.y.cut H E := by
  unfold PairRow.cleared at clear
  ipra_rcases clear as ⟨ht,x,y⟩
  have ix := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) x ht)
  have iy := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) y ht)
  exact .andI (at_row cal (rate_of_checks h ix left)) (at_row cal (rate_of_checks h iy right))

#print axioms row_costs

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
