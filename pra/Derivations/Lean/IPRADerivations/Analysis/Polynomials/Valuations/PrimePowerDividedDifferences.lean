import IPRADerivations.Analysis.Polynomials.Valuations.DividedDifferenceComparison
import IPRADerivations.Analysis.Polynomials.Valuations.PrimePowerGaussSearch
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePartSum

/-!
# Consecutive nodes at a prime-power radius

For nodes ζ^(1+pi) − 1 with ζ of order p^(h+1), let d = (p−1)p^h.
For r < p^h the endpoint difference at distance r has valuation
p·p^vₚ(r)/d. On j+1 nodes the total loss in divided differences is
therefore at most phj/d. The small last index from the dyadic search
makes this at most 1/C, uniformly in the degree and coefficient field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part total total_zero total_succ total_le)
open DividedDifferences (firstColumn node)
open NewtonDeflation (seed chain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p C d h j m x y z L B : PTm n} {f F D : PTm 2}

def loss (p d r : PTm n) := valFin (p * part p (succ r)) d
ipra_subst loss [subst_valFin,LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum.subst_part]

def lossBody : PTm 2 := loss (fstT (var 1)) (sndT (var 1)) (var 0)

theorem loss_at (p d r : PTm n) :
    Γ ⊢[PRAAx] inst2 lossBody r (pairT p d) ≐ loss p d r := by
  ipra_eval [lossBody,subst_loss]

private theorem loss_step (p j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (ih : Γ ⊢[PRAAx] valEq (valSum lossBody j (pairT p d)) (valFin (p * total p j) d)) :
    Γ ⊢[PRAAx] valEq (valSum lossBody (succ j) (pairT p d))
      (valFin (p * total p (succ j)) d) := by
  have e := valAdd_congr ih (valEq_of_eq (loss_at p d j))
  ipra_rw [valSum_succ,total_succ] using
    [subst_valEq,subst_valFin,LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum.subst_total]
  refine valEq_trans e (valEq_trans (valAdd_valFin _ _ _ _ hd hd)
    (valEq_valFin _ _ _ _ (Common.one_le_mul _ _ hd hd) hd ?_))
  ipra_ring

theorem loss_total (p j : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valEq (valSum lossBody j (pairT p d)) (valFin (p * total p j) d) := by
  ipra_induct j (valEq_QF _ _) using [subst_valEq,subst_valFin,subst_valSum,subst_pairT,
    LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum.subst_total]
  · ipra_rw [valSum_zero,total_zero] using [subst_valEq,subst_valFin]
    exact valEq_valFin zero one _ _ (le_refl _) hd (by ipra_ring)
  · ipra_step [ih] with [hd] using [subst_valEq,subst_valFin,subst_valSum,subst_pairT,
      LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum.subst_total]
    exact loss_step _ _ hd ih

theorem fits (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (small : Γ ⊢[PRAAx] lt (p*C*(h+two)*j) (denom p h)) : Γ ⊢[PRAAx] lt j (pw p h) := by
  have h1 : Γ ⊢[PRAAx] le one (h+two) := by ipra_le sl (zero_le h) + sl Common.one_le_two
  have low : Γ ⊢[PRAAx] le (p*j) (p*C*(h+two)*j) := by
    ipra_le 𝔞 (p*j)*sl (Common.one_le_mul _ _ hC h1)
  have high : Γ ⊢[PRAAx] le (denom p h) (p*pw p h) :=
    mul_le_mul_right _ (le_congr (.eqRefl _) (Common.pos_of_two_le hp).eqSymm (le_succ_self _))
  exact Order.lt_of_mul_lt_mul_left (lt_of_le_of_lt low (lt_of_lt_of_le small high))

theorem loss_bound (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (small : Γ ⊢[PRAAx] lt (p*C*(h+two)*j) (denom p h)) :
    Γ ⊢[PRAAx] valLE (valSum lossBody j (pairT p (denom p h))) (valFin one C) := by
  have hd := denom_pos h hp
  have t := total_le hp (fits hp hC small)
  refine valLE_trans (loss_total p j hd).andE₁ (valLE_valFin _ _ _ _ hd hC ?_)
  ipra_le 𝔞 (p*C)*sl t + sl (le_of_lt small) + 𝔞 (p*C*j)*sl (zero_le two)

/-- The initial weighted row, the quotient rows and the consecutive
divided differences at the selected radius. -/
def grid (f F D : PTm 2) (m x y z p h : PTm n) :=
  let d := denom p h
  let i := gaussMaxIdx f m x one d
  seed (gaussWeightBody f) F m (pairT x (pairT one d)) y ⋏
  chain F (firstColumn D) m y z i ⋏ DividedDifferences.triangle D lossBody z (pairT p d) i
ipra_subst grid [NewtonDeflation.subst_seed,NewtonDeflation.subst_chain,
  DividedDifferences.subst_triangle,subst_denom,subst_gaussMaxIdx]

theorem grid_bound (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (hm : Γ ⊢[PRAAx] le one m)
    (small : Γ ⊢[PRAAx] lt (p*C*(h+two)*gaussMaxIdx f m x one (denom p h)) (denom p h))
    (a : Γ ⊢[PRAAx] grid f F D m x y z p h) :
    let j := gaussMaxIdx f m x one (denom p h)
    Γ ⊢[PRAAx] lt j (pw p h) ⋏ le (node D z j) j ⋏
      valLE (inst2 D (node D z j) (pairT zero z))
        (valAdd (gaussVal f m x one (denom p h)) (valFin one C)) := by
  have e := DividedDifferences.evaluate hm a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂
  exact .andI (fits hp hC small) (.andI (DividedDifferences.node_le _ _ _)
    (valLE_trans e (valAdd_mono (valLE_refl _) (loss_bound hp hC small))))

/-- At the computed level, a computable node gives evaluation slack ≤ 1/C. -/
theorem specialize (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (gaussVal f m x one (denom p L)) (valFin B one))
    (a : Γ ⊢[PRAAx] grid f F D m x y z p (level f m x p (p*C) L B)) :
    let h := level f m x p (p*C) L B
    let j := gaussMaxIdx f m x one (denom p h)
    Γ ⊢[PRAAx] le L h ⋏ lt h (limit L (p*C) B) ⋏ lt j (pw p h) ⋏ le (node D z j) j ⋏
      valLE (inst2 D (node D z j) (pairT zero z))
        (valAdd (gaussVal f m x one (denom p h)) (valFin one C)) := by
  have hm := gaussVal_one_le_of_isFin f x one (denom p L)
    (valIsFin_of_valLE_fin cap (valFin_isFin B one))
  have s := level_spec hp (Common.one_le_mul _ _ (le_trans Common.one_le_two hp) hC) hL cap
  exact .andI s.andE₁ (.andI s.andE₂.andE₁ (grid_bound hp hC hm s.andE₂.andE₂ a))

#print axioms loss_total
#print axioms loss_bound
#print axioms grid_bound
#print axioms specialize

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss
