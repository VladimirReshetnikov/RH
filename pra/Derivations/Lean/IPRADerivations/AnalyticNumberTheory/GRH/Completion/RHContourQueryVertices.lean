import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuerySeed

/-! The prescribed principal stage, both root lists and the window
polynomial are held fixed when ranging over the whole report mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryVertices

open_ipra
open FarRightSums (twistedRoots)
open RHContourMellinModel (normalizer regular)
open RHContourQuerySeed (at_vertex table rows clocks parts)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (qF dF bF rF extraF : PTm 1)

def inColumn (x J t C E K κ m T a : PTm n) : Fm PTm n :=
  .all (le (var 0) (two*scalarAt bF (Syn.shift x)) ⟶
    parts qF dF bF rF extraF (Syn.shift x) (Syn.shift J) (Syn.shift t) (Syn.shift C)
      (Syn.shift E) (Syn.shift K) (Syn.shift κ) (Syn.shift m) (Syn.shift T)
      (Syn.shift a) (var 0))

def integrals (x J t C E K κ m T : PTm n) : Fm PTm n :=
  let b := scalarAt bF (Syn.shift x)
  .all (le (two*b) (var 0) ⟶ le (var 0) (num 3*b) ⟶
    inColumn qF dF bF rF extraF (Syn.shift x) (Syn.shift J) (Syn.shift t) (Syn.shift C)
      (Syn.shift E) (Syn.shift K) (Syn.shift κ) (Syn.shift m) (Syn.shift T) (var 0))

ipra_subst inColumn [Syn.shift_subst,Syn.subst_shift,subst_scalarAt]
ipra_subst integrals [Syn.shift_subst,Syn.subst_shift,subst_scalarAt]

theorem vertices (μ : PTm 2) (x J H k L N t C E K κ m T p A W y : PTm n) :
    let q := scalarAt qF x
    let d := scalarAt dF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let extra := scalarAt extraF x
    let Pw := table qF dF bF rF extraF x J N t C E K κ
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) →
    (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] clocks q d J H k L b r extra m p T A W N) →
    (Γ ⊢[PRAAx] rows qF dF bF rF extraF μ x t C E K κ W y) →
    (Γ ⊢[PRAAx] integrals qF dF bF rF extraF x J t C E K κ m T) →
    (Γ ⊢[PRAAx] RHContourRoundedSeed.vertices J b H Pw K C E κ (normalizer q)
      (regular q J k L) (twistedRoots q d J k) p) := by
  intro q d b r extra Pw hq hd odd cop hb budget hw ex
  change Γ ⊢[PRAAx] SegmentPositivityTwisted.coprimeTo q d at cop
  unfold RHContourRoundedSeed.vertices
  ipra_enter [lo,hi] with [hq,hd,odd,cop,hb,budget,hw,ex]
    using [q,d,b,r,extra,Pw,AnalyticNumberTheory.Fermat.subst_prime,par,subst_scalarAt,
      SegmentPositivityTwisted.subst_coprimeTo,
      SegmentPositivityTwisted.subst_twistedRoots]
  ipra_specialize ex at (var 0) as col with [lo,hi] using [integrals,subst_scalarAt]
  unfold RHContourRoundedSeed.onColumn
  ipra_enter [hj] with [hq,hd,odd,cop,hb,budget,hw,lo,hi,col]
    using [AnalyticNumberTheory.Fermat.subst_prime,par,subst_scalarAt,
      SegmentPositivityTwisted.subst_coprimeTo,
      SegmentPositivityTwisted.subst_twistedRoots]
  ipra_specialize col at (var 0) as partsAt with [hj] using [inColumn,subst_scalarAt]
  exact at_vertex qF dF bF rF extraF μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq hd odd cop hb lo hi hj budget hw partsAt

#print axioms vertices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryVertices
