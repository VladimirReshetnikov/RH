import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestPlaneCost
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePairings
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionIndex

/-! # A two-dimensional realization of the signed prime test

A line with generator (u,0) and test (0,1) realizes both prescribed
pairings with any nonzero rational u. The first diagonal entry of the
metric chooses the exact local charge. We compute the remaining ratio
explicitly, so the comparison can be made using only scalar valuations. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalFactorialIntegral (value_natCode)
open RationalFullRankSolver (full_of_left_inverse)
open RationalLocalClearing (optimal_target)
open RationalMatrixAlgebra (matMul_id_left identityMat subst_identityMat)
open RationalPrimeValuation (nonzero value congr_value value_multiply)
open RationalPrimeValuationOrder (value_divide)
open RationalTestPlane (metric target probe subst_metric subst_target subst_probe gram_value
  integral_probe probe_target target_probe)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N u d g L a x : PTm n}

def plane (N u : PTm n) : Projection n :=
  ⟨metric N,target u,probe,probe,identityMat (one+one),probe,zero,one+one,one,one+one⟩

theorem plane_at (N u : PTm 2) (i y : PTm n) :
    (plane N u).atEntry i y = plane (inst2 N i y) (inst2 u i y) := by
  simp only [plane,atEntry,inst2,subst_metric,subst_target,subst_probe,subst_identityMat,
    PTm.subst_add,one,PTm.subst_succ,PTm.subst_zero]

theorem plane_setup (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] nonzero u) :
    Γ ⊢[PRAAx] (plane N u).setup p :=
  .andI (gram_value hp hn hu).andE₁
    (.andI (full_of_left_inverse (matMul_id_left (identityMat (one+one)) (one+one) (one+one)))
      (.andI (matMul_id_left probe (one+one) one) (.orI₁ (integral_probe N hp))))

theorem plane_operator (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] nonzero u)
    (price : Γ ⊢[PRAAx] le (val p N) L) :
    let A := plane N u
    Γ ⊢[PRAAx] A.setup p ⋏ A.clearsAt p L (A.optimum p) zero := by
  have setup := plane_setup hp hn hu
  have opt := optimal_target hp setup.andE₁ (identityMat (one+one)) (one+one)
  have cost := le_congr (RationalTestPlane.cost hp hn hu).eqSymm (.eqRefl _) price
  exact .andI setup (.andI opt.andE₂.andE₁ (.andI opt.andE₂.andE₂.andE₁ (.andI
    (PolynomialBisection.zle_congr (ZT.toZ_eq opt.andE₂.andE₂.andE₂).symm rfl
      (le_congr (add_zero _).eqSymm (add_zero _).eqSymm cost)) (.orI₁ opt.andE₁))))

theorem half_of_equal (S c e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] nonzero u) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] rationalEq a u) :
    Γ ⊢[PRAAx] halfTest p S c e a u (natCode d) := by
  have v := value_natCode _ _ hp hd
  have w := congr_value _ _ _ hp hu ha
  refine .andI v.andE₁ (.andI w.andE₁ ?_)
  ipra_zle 𝔞 (c*e) + 𝔞 (two*S*c*val p d) with
    𝔞 (two*S*c)*ZT.toZ_eq v.andE₂ - 𝔞 (two*S)*ZT.toZ_eq w.andE₂

theorem plane_pairs (N S c e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] nonzero u) (hd : Γ ⊢[PRAAx] le one d) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] (plane N u).pairTests p S c e u (natCode d) (natCode g) :=
  .andI hu (.andI (half_of_equal S c e hp hu hd (probe_target N u))
    (half_of_equal S c e hp hu hg (target_probe N u)))

theorem plane_ratio (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] nonzero u)
    (ha : Γ ⊢[PRAAx] le one a) (hx : Γ ⊢[PRAAx] nonzero x) :
    let r := (plane N u).ratio a x
    Γ ⊢[PRAAx] nonzero r ⋏ ZT.eq (-value p r)
      (ZT.ofNat two*value p u + ZT.ofNat (val p N) - ZT.ofNat (val p a) - value p x) := by
  have v := gram_value hp hn hu
  have q := value_divide _ _ _ hp hx v.andE₁
  have b := value_natCode _ _ hp ha
  have t := value_multiply _ _ _ hp b.andE₁ q.andE₁
  refine .andI t.andE₁ ?_
  dsimp only [ratio,gram,plane]
  ipra_lc ZT.toZ_eq v.andE₂ - ZT.toZ_eq b.andE₂ - ZT.toZ_eq q.andE₂ - ZT.toZ_eq t.andE₂

#print axioms plane_operator
#print axioms plane_pairs
#print axioms plane_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
