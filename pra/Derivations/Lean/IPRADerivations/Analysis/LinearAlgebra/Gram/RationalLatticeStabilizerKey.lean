import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizer

/-! # The stabilizer test is independent of the chosen integral representative -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open RationalSplitColumn (extend extend_integer extend_compose extend_product subst_extend
  respects respects_identity)

theorem stabilizes_congr (hm : Γ ⊢[PRAAx] le one M) (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M)
    (u : Γ ⊢[PRAAx] stabilizes G J Z X M q t h) : Γ ⊢[PRAAx] stabilizes G J Z Y M q t h := by
  unfold integralFrame at w
  unfold stabilizes at u
  ipra_rcases w as ⟨g,j,z⟩
  ipra_rcases u as ⟨inv,fix,iso,lin⟩
  have first := (rectKey_mul_right hm y x z e.eqSymm).eqTrans fix
  have second := (rectKey_gram hm g g y x (.eqRefl _) e.eqSymm).eqTrans iso
  have third := (rectKey_mul_right hm y x j e.eqSymm).eqTrans
    (Prf.eqTrans lin (rectKey_extend hm j j x y (.eqRefl _) e))
  exact .andI (unitAt_congr hm x y e inv) (.andI first (.andI second third))

theorem stabilizes_read (hm : Γ ⊢[PRAAx] le one M) (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (x : Γ ⊢[PRAAx] integerMatrix X q) :
    Γ ⊢[PRAAx] Fm.iff (stabilizes G J Z (readRect M q q (rectKey X q q M)) M q t h)
      (stabilizes G J Z X M q t h) := by
  have r := readRect_integer (Γ := Γ) M q q (rectKey X q q M)
  have e := rectKey_readRect X q q hm
  exact .iffI (.impI (stabilizes_congr hm.wk w.wk r.wk x.wk e.wk .hyp0))
    (.impI (stabilizes_congr hm.wk w.wk x.wk r.wk e.eqSymm.wk .hyp0))

#print axioms stabilizes_read

end LeanProofs.IPRA.Analysis.RationalLatticeBox
