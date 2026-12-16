import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairKeep
import IPRADerivations.Foundations.FilteredTriples

/-! # The finite filter for active positive matrix pairings

The last field of the payload is available for the geometric parameters
of the row programs. It does not enter the retention criterion. -/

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

def payload (H s z y v x : PTm n) := pairT (pairT H s) (pairT (pairT z y) (pairT v x))

def test (mixed : Bool) (tag X g : PTm 2) (i k m H s z y v : PTm n) :=
  let a := pairT i z
  let b := pairT i y
  keep mixed (inst2 g i v) (inst2 tag k a) (inst2 tag m a)
    (hsInner H H (inst2 X k b) (inst2 X m b) s s)

ipra_subst payload
ipra_subst test [subst_keep,subst_hsInner]

open TripleIndex

def filter (mixed : Bool) (tag X g : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  let p := sndT (var 1)
  let hs := fstT p
  let zy := fstT (sndT p)
  test mixed tag X g (first B (var 0)) (second B (var 0)) (third B (var 0))
    (fstT hs) (sndT hs) (fstT zy) (sndT zy) (fstT (sndT (sndT p)))

theorem filter_at (mixed : Bool) (tag X g : PTm 2) (t B H s z y v x : PTm n) :
    Γ ⊢[PRAAx] inst2 (filter mixed tag X g) t (pairT B (payload H s z y v x)) ≐
      test mixed tag X g (first B t) (second B t) (third B t) H s z y v := by
  ipra_eval [filter,payload,subst_test,subst_first,subst_second,subst_third]

theorem filter_pack (mixed : Bool) (tag X g : PTm 2) (i H s z y v x : PTm n)
    {B k m : PTm n} (hk : Γ ⊢[PRAAx] lt k B) (hm : Γ ⊢[PRAAx] lt m B) :
    Γ ⊢[PRAAx] inst2 (filter mixed tag X g) (pack B i k m) (pairT B (payload H s z y v x)) ≐
      test mixed tag X g i k m H s z y v := by
  refine (filter_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [first_pack i hk hm,second_pack i hk hm,third_pack i hk hm]

#print axioms filter_pack

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
