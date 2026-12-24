import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalGeometricBlocks
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalPrefixExtension
import IPRADerivations.Foundations.DyadicGain

/-! # A uniform bound for a sum with power-saving decay

If 2^(e b) ≤ i+1, term i is at most H/(2^b (i+1)).
The first H positions cost at most H². Each subsequent block
of e doublings costs at most eH/2^b. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation mem_or_iff)
open ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr transitive)

variable {M : PRAModel} {x : M.V} {f : PTm 2} {k y H e : PTm 1}

def dyadicCost {n : ℕ} (H e : PTm n) := H*H + two*(e*H)

theorem dyadic_majorant (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x)
    (rows : ∀ i, lt i k ∈ theory M x → ∀ b, le (pw two (e*b)) (succ i) ∈ theory M x →
      rationalLE (inst2 f i y) (fraction H (pw two b * succ i)) ∈ theory M x) :
    rationalLE (sum f k y) (fraction (dyadicCost H e) one) ∈ theory M x := by
  let W := extendByZero k y f
  have bound (i b : PTm 1) (low : le (pw two (e*b)) (succ i) ∈ theory M x) :
      rationalLE (inst2 W i (var 0)) (fraction H (pw two b * succ i)) ∈ theory M x := by
    rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le i k)) with hi | late
    · ipra_derive [eq := extend_early f y hi,cap := rows i hi b low]
      exact rationalLE_congr eq.eqSymm (.eqRefl _) cap
    · ipra_derive [eq := extend_late f y late]
      refine rationalLE_congr eq.eqSymm (.eqRefl _)
        (fraction_order zero one H _ (le_refl _) ?_ ?_)
      · exact Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) (Common.one_le_succ _)
      · exact le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)
  have one' : le one one ∈ theory M x := of_derivation .nil (le_refl _)
  have start : rationalLE (sum W H (var 0)) (fraction (H*H) one) ∈ theory M x := by
    refine constant_fraction_bound one' ?_
    intro i _
    have small : le (pw two (e*zero)) (succ i) ∈ theory M x := by
      ipra_derive []
      ipra_rw [mul_zero,pw_zero] using [pw]
      exact Common.one_le_succ _
    have den : le one (pw two zero * succ i) ∈ theory M x := by
      ipra_derive []
      exact Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) (Common.one_le_succ _)
    ipra_derive [ok := bound i zero small,den]
    exact transitive ok (fraction_order _ _ _ _ den (le_refl _) (by ipra_le 𝔞 H * sl den))
  have room : le k (H * pw two (e*k)) ∈ theory M x := by
    ipra_derive [hH,he]
    have ek := le_congr (one_mul k) (.eqRefl _) (mul_le_mul_right k he)
    exact le_congr (one_mul _) (.eqRefl _)
      (Common.mul_le_mul hH (le_trans ek (DyadicGain.le_pow_self _)))
  have mass := geometric_blocks (m := e) (V := k) start (by
    intro b t hb _ i _
    let j := H * pw two t + i
    have lower : le (H * pw two t) (succ j) ∈ theory M x := by
      ipra_derive []
      exact le_trans (le_add_right _ _) (le_succ_self _)
    have low : le (pw two (e*b)) (succ j) ∈ theory M x := by
      ipra_derive [hb,hH,lower]
      exact le_trans (le_congr (one_mul _) (.eqRefl _)
        (Common.mul_le_mul hH (pw_le_pw_exp Common.one_le_two hb))) lower
    have pos : le one (pw two b) ∈ theory M x := of_derivation .nil (pw_one_le Common.one_le_two b)
    ipra_derive [ok := bound j b low,lower,pos]
    refine transitive ok (fraction_order _ _ _ _
      (Common.one_le_mul _ _ pos (Common.one_le_succ j))
      (Common.one_le_mul _ _ pos (pw_one_le Common.one_le_two t)) ?_)
    ipra_le 𝔞 (pw two b) * sl lower)
  ipra_derive [mass,eq := extend_sum f y room]
  exact rationalLE_congr eq (.eqRefl _) mass

#print axioms dyadic_majorant

end LeanProofs.IPRA.Analysis.RationalFiniteSum
