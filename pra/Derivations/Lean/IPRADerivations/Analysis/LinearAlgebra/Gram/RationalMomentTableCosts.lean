import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRows

/-! # Verify both cost tables from the two local calculations per row -/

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

variable {p : PairRow 2} {e e' : MomentEvidence (n+1)} {X out left right : PTm 2}
variable {J u y z : PTm n}

/-- The local data are allowed to depend on the retained row. Its index
is variable zero, with the original arguments shifted by one. -/
def tableChecks (s : MomentParameters n) (mix : Bool) (p : PairRow 2)
    (e e' : MomentEvidence (n+1)) (X out left right : PTm 2) (H J u y : PTm n) :=
  p.onPair X out left right J u y s.k s.f fun r A B =>
    r.M ≐ s.shift.level ⋏ r.N ≐ s.shift.N ⋏
    s.shift.termChecks mix e r r.x.cut (Syn.shift H) A ⋏
    s.shift.termChecks mix e' r r.y.cut (Syn.shift H) B

theorem mixed_sizes (h : Γ ⊢[PRAAx] s.ready H)
    (rows : Γ ⊢[PRAAx] p.mixedTable J u)
    (ok : Γ ⊢[PRAAx] s.tableChecks true p e e' X out left right H J u y) :
    Γ ⊢[PRAAx] p.mixedSizes X out left right H s.m J u y s.P s.b s.cost s.identityAmount
      s.level s.k s.f := by
  refine .allI (.impI ?_)
  have clear := (rows.allOpen.wk.impE Prf.hyp0).andE₂.andE₁
  ipra_rcases ok.allOpen.wk.impE Prf.hyp0 as ⟨hk,hf,hm,hn,l,r⟩
  have both := row_costs (shift_ready h).wk clear (.andI hk (.andI hf (.andI hm hn))) l r
  simp only [Syn.shift,PTm.subst_mul,pw,subst_ap2,level,cost,identityAmount,
    LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling.subst_bessel]
  exact .andI hk (.andI hf (.andI hm both))

theorem diagonal_sizes (h : Γ ⊢[PRAAx] s.ready H)
    (rows : Γ ⊢[PRAAx] p.sameTable J u z)
    (ok : Γ ⊢[PRAAx] s.tableChecks false p e e' X out left right H J u y) :
    Γ ⊢[PRAAx] p.diagonalSizes X out left right H s.m J u y s.P s.b s.cost s.R s.L s.k s.f := by
  refine .allI (.impI ?_)
  have clear := (rows.allOpen.wk.impE Prf.hyp0).andE₂.andE₁
  ipra_rcases ok.allOpen.wk.impE Prf.hyp0 as ⟨hk,hf,hm,hn,l,r⟩
  have both := row_costs (shift_ready h).wk clear (.andI hk (.andI hf (.andI hm hn))) l r
  simp only [Syn.shift,PTm.subst_mul,pw,subst_ap2,cost]
  exact .andI hk (.andI hf both)

#print axioms mixed_sizes
#print axioms diagonal_sizes

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
