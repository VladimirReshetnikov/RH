import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenWeights
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurLocal

/-! # Estimate a cut pairing when the discriminant dominates

No lower bound on the leading minor is needed here. Strict dominance
makes the discriminant positive. A positive orbit index suffices,
even without computing its value at the top rank. -/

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

def principal (r : PairRow n) (x : Cut n) (H m A t U V : PTm n) :=
  rationalLE (multiply (natCode (V*discPower x.term t r.k)) (hsNormSq H H A m m)) (natCode U)

def error (r : PairRow n) (H m E b : PTm n) :=
  rationalLE (multiply (natCode (pw (decay b r.k r.f) two)) (hsNormSq H H E m m)) (natCode one)

theorem open_part (r : PairRow n) (x : Cut n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E m m) Z m m)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N t r.f)
    (hk : Γ ⊢[PRAAx] le (pw t (num 3)) r.k)
    (hj : Γ ⊢[PRAAx] le x.rank t)
    (cap : Γ ⊢[PRAAx] le x.term (pw b (num 270*pw t two*r.f)))
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term)
    (hp : Γ ⊢[PRAAx] le one P) (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one V)
    (main : Γ ⊢[PRAAx] r.principal x H m A t U V)
    (tail : Γ ⊢[PRAAx] r.error H m E b)
    (pairing : Γ ⊢[PRAAx] le (num 4*(v*(U*P*levelPower r.M x.rank r.f r.k)))
      (pw b (r.k*r.f)*(X*(V*W))))
    (small : Γ ⊢[PRAAx] le (num 4*(v*P)) (pw b (r.k*r.f)*(X*(W*decay b r.k r.f)))) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (W*X) := by
  have pos : Γ ⊢[PRAAx] le one x.term := le_trans (Common.one_le_succ _) large
  have top : Γ ⊢[PRAAx] x.maximum r.N r.f ≐ x.term :=
    le_antisymm (maximum_le (le_refl _) (le_of_lt large)) (maximum_left _ _)
  have hb := le_trans Common.one_le_two par.andE₁
  have hm := le_trans (pw_one_le hb _) par.andE₂.andE₂.andE₂.andE₁
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) par.andE₂.andE₁
  have kr := le_trans (pw_one_le ht _) hk
  unfold localSize
  ipra_rw [top] using [PairData.subst_sizeTest]
  exact PairData.separate_costs sh ph sum
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hv hp)
      (pw_one_le (Common.one_le_mul _ _ (pw_one_le hm _) pos) _))
    (Common.one_le_mul _ _ hd (pw_one_le pos _)) (pw_one_le (pw_one_le hb _) two)
    main tail (Frame.open_price kr ht pos hi pairing)
    (Frame.error_price hi (Frame.open_gauge par hk hj cap) small)

#print axioms open_part

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
