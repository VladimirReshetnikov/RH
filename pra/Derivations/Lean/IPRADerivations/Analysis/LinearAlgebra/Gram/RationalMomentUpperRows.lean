import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentUpperNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentTableCosts

/-! # The two term estimates at every retained pair -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkFilling (subst_bessel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a : MomentParameters n} {mix : Bool} {p : PairRow 2}
  {X out left right : PTm 2} {H J u y : PTm n}

theorem upper_sizes (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (count : Γ ⊢[PRAAx] le (a.P*a.C) a.identityAmount)
    (ok : Γ ⊢[PRAAx] a.tableChecks mix p X out left right H J u y) :
    Γ ⊢[PRAAx] p.coordinateSizes mix X out left right J u y H a.m a.P a.b a.k a.f a.level
      a.upperDivisor (a.cost*a.identityAmount) (a.cost*a.upperAmount) := by
  have h' : Γ.map Fm.shift ⊢[PRAAx] a.shift.clocks := by
    simpa [clocks,shift,level,Fm.shift,Syn.shift,SpreadLinkConditions.subst_tests,
      Gauges.subst_parameters] using h.shift
  have price' : Γ.map Fm.shift ⊢[PRAAx] a.shift.paid := by
    simpa [paid,shift,amount,divisor,level,identityAmount,Fm.shift,Syn.shift,
      Frame.subst_amount,Frame.subst_divisor,subst_bessel] using price.shift
  have count' : Γ.map Fm.shift ⊢[PRAAx] le (a.shift.P*a.shift.C) a.shift.identityAmount := by
    simpa [shift,identityAmount,Fm.shift,Syn.shift,subst_bessel] using count.shift
  refine .allI (.impI ?_)
  ipra_rcases ok.allOpen.wk.impE Prf.hyp0 as ⟨hk,hf,hm,hn,l,r⟩
  have cal := Prf.andI hk (.andI hf (.andI hm hn))
  have L := coordinate_of_checks h'.wk price'.wk count'.wk cal l
  have R := coordinate_of_checks h'.wk price'.wk count'.wk cal r
  simp only [Syn.shift,PTm.subst_mul,pw,subst_ap2,level,cost,identityAmount,upperAmount,
    upperDivisor,PTm.subst_num,subst_bessel]
  exact .andI hk (.andI hf (.andI hm (.andI L R)))

#print axioms upper_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters
