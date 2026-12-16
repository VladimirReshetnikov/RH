import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScan
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers

/-! # Every required positive pairing has a row in the computed table -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open PairData (keep subst_keep required subst_required)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open FilteredTriples (data count out row col subst_data subst_count)
variable {mixed : Bool} {tag X g K : PTm 2} {p : PairData}
variable {H s B M z y v x i k m w : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open PairData (subst_routes subst_routed)

theorem coverage (K : PTm 2) (M B a : PTm n) :
    Γ ⊢[PRAAx] covers (out K) (count K M B a) M (data M B a) := by
  unfold covers
  ipra_enter [hw] using [subst_count,subst_data]
  exact (FilteredTriples.coordinates hw).andE₁

theorem route (p : PairData) (mixed : Bool) (tag X : PTm 2) (H s z y x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hg : Γ ⊢[PRAAx] neg (inst2 g i v ≐ zero))
    (hk : Γ ⊢[PRAAx] lt k B) (hm : Γ ⊢[PRAAx] lt m B) :
    let F := filter mixed tag X g
    let a := payload H s z y v x
    Γ ⊢[PRAAx] (attach p F tag).routed mixed tag X H s (count F M B a) (data M B a) z y i k m := by
  intro F a
  let b := pairT i y
  let A := hsInner H H (inst2 X k b) (inst2 X m b) s s
  have either : Γ ⊢[PRAAx] rationalLE A (natCode zero) ⋎ neg (rationalLE A (natCode zero)) :=
    eq_or_ne (monus (RationalArgmin.left A (natCode zero)) (RationalArgmin.left (natCode zero) A)) zero
  refine .impI (.orE either.wk (.orI₁ .hyp0) (.orI₂ ?_))
  exact location p hi.wk.wk hk.wk.wk hm.wk.wk x
    (PairData.keep_of hg.wk.wk Prf.hyp0.wk Prf.hyp0)

theorem routing (p : PairData) (mixed : Bool) (tag X g : PTm 2) (H s B M z y v x : PTm n) :
    let F := filter mixed tag X g
    let a := payload H s z y v x
    Γ ⊢[PRAAx] (attach p F tag).routing mixed tag X g H s B M (count F M B a) (data M B a) z y v := by
  intro F a
  unfold PairData.routing a
  ipra_enter [hi,hg] using [subst_routes,subst_count,subst_data,subst_payload]
  unfold PairData.routes
  ipra_enter [hk] with [hi,hg] using [subst_routed,subst_count,subst_data,subst_payload]
  ipra_enter [hm] with [hi,hg,hk] using [subst_routed,subst_count,subst_data,subst_payload]
  exact route p mixed tag X _ _ _ _ _ hi hg hk hm

#print axioms coverage
#print axioms routing

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
