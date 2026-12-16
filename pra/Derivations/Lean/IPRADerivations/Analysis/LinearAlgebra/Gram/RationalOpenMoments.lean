import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOpenLocal

/-! # Bound both open-cell contributions from the real-place comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
  (levelPower discPower decay)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (parameters)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left maximum_le)
open RationalMatrixFamilies (PairData)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open RationalMetricTraceInequalities (hsNormSq)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m A E Z P U V X W v b t : PTm n}
variable {u Y c e y : PTm n}
variable {a g d h l p q : PTm 2}

theorem open_moments (r : PairRow n) (x : Cut n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E m m) Z m m)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N t r.f)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw t (num 9)) r.k)
    (hj : Γ ⊢[PRAAx] le x.rank t)
    (cap : Γ ⊢[PRAAx] le x.term (pw b (num 270*pw t two*r.f)))
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term)
    (hp : Γ ⊢[PRAAx] le one P) (hv : Γ ⊢[PRAAx] le one v)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b) (hu : Γ ⊢[PRAAx] le one u)
    (hd : Γ ⊢[PRAAx] le one (ap2 (prodF p) r.f y*e))
    (hg : Γ ⊢[PRAAx] le one (ap2 (prodF g) r.f y))
    (hl : Γ ⊢[PRAAx] le one (ap2 (prodF l) r.f y))
    (main : Γ ⊢[PRAAx] r.principal x H m A t (ap2 (prodF a) r.f y*c) (ap2 (prodF p) r.f y*e))
    (tail : Γ ⊢[PRAAx] r.error H m E b)
    (places : Γ ⊢[PRAAx] Frame.placeCosts a g p h d q l y r.f t r.k b)
    (volume : Γ ⊢[PRAAx] Frame.normalization g h d q l y r.f r.k b c e P r.M x.rank v W X)
    (compare : Γ ⊢[PRAAx] le (u*X) (pw b (quo (r.k*r.f) (num 3))*(v*Y)))
    (normal : Γ ⊢[PRAAx] le (v*P) (W*X*decay b r.k r.f)) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (W*X) ⋏
      r.localSize x H Z m P u (pw b (r.k*r.f)) (W*Y) := by
  have ht := par.andE₂.andE₁
  have room := pw_le_pw_exp (le_trans (by ipra_le!) ht)
    (by ipra_le! : Γ ⊢[PRAAx] le (num 3) (num 9))
  have cube : Γ ⊢[PRAAx] le (pw t (num 3)) r.k := by ipra_le! with [room,hk]
  exact r.open_local x sh ph sum par cube hj cap hi large hp hv hd main tail
    (le_trans (by ipra_pow_le) hb) hu compare (Frame.open_weights hb ht hk hg hl places volume) normal

#print axioms open_moments

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
