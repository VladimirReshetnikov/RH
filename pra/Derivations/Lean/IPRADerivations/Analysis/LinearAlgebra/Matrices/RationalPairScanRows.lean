import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanRouting

/-! # Recover the enabling conditions of a row of the computed table -/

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

theorem retained
    (hw : Γ ⊢[PRAAx] lt w (count (filter mixed tag X g) M B (payload H s z y v x))) :
    let F := filter mixed tag X g
    let a := data M B (payload H s z y v x)
    let i := inst2 (out F) w a
    let k := inst2 (row F) w a
    let m := inst2 (col F) w a
    let b := pairT i y
    Γ ⊢[PRAAx] lt i M ⋏ lt k B ⋏ lt m B ⋏ neg (inst2 g i v ≐ zero) ⋏
      required mixed (inst2 tag k (pairT i z)) (inst2 tag m (pairT i z)) ⋏
      neg (rationalLE (hsInner H H (inst2 X k b) (inst2 X m b) s s) (natCode zero)) := by
  intro F a i k m b
  have bounds := FilteredTriples.coordinates hw
  have ok := (FilteredTriples.recover hw).andE₁
  have eq := filter_pack mixed tag X g i H s z y v x bounds.andE₂.andE₁ bounds.andE₂.andE₂
  refine .andI bounds.andE₁ (.andI bounds.andE₂.andE₁ (.andI bounds.andE₂.andE₂ ?_))
  exact PairData.of_keep (.impI (ok.wk.impE (eq.wk.eqTrans Prf.hyp0)))

#print axioms retained

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
