import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound

/-! On a free product of cyclic orbits, count the full grid and
the interior grid indexing adjacent differences. The size hypotheses
are the cleared bounds f ≤ b and b^9 ≤ N−1 of the short-column
argument. Here N = z+2 is the auxiliary level prime, distinct from
the cutoff used to compute the weight base. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedDimension (ratio estimates index)
open SourceIndexEffectiveProduct (effectiveProduct)
open EffectiveIndexBound (scaleCost effective_product_pow_le_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (c Z f : PTm n) := c*pw Z f

ipra_subst count

theorem exact_ratio (c z f : PTm n) :
    Γ ⊢[PRAAx] ratio z f (count c (succ z) f) (count c z f) := by
  unfold ratio count
  ipra_ring

theorem small (b f : PTm n) (hb : Γ ⊢[PRAAx] le two b) (hf : Γ ⊢[PRAAx] le f b) :
    Γ ⊢[PRAAx] le (accuracy b*f) (pw b (num 9)) := by
  have pos := le_trans Common.one_le_two hb
  have h8 : Γ ⊢[PRAAx] le (num 8) (pw b (num 6)) :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw _ hb))
      (pw_le_pw_exp pos (by ipra_le!))
  have power : Γ ⊢[PRAAx] pw b (num 9) ≐ pw b (num 6)*b*b*b :=
    (pw_succ _ _).eqTrans (congrMul ((pw_succ _ _).eqTrans
      (congrMul (pw_succ _ _) (.eqRefl _))) (.eqRefl _))
  exact le_congr (.eqRefl _) power.eqSymm
    (Common.mul_le_mul (mul_le_mul_right b (mul_le_mul_right b h8)) hf)

theorem dimensions (c z f b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hb : Γ ⊢[PRAAx] le two b)
    (hf : Γ ⊢[PRAAx] le f b) (level : Γ ⊢[PRAAx] le (pw b (num 9)) (succ z)) :
    let d := count c (succ z) f
    let s := count c z f
    Γ ⊢[PRAAx] le one d ⋏ le s d ⋏ le one (succ z) ⋏ le (accuracy b*f) (succ z) ⋏
      le (succ z*d) (succ z*s+f*d) ⋏ le d (two*s) := by
  intro d s
  have h := exact_ratio (Γ := Γ) c z f
  have loss := estimates z f d s h
  have size := le_trans (small b f hb hf) level
  have positive : Γ ⊢[PRAAx] le one d := by ipra_pos with [hc] using [d,count]
  have hA : Γ ⊢[PRAAx] le two (accuracy b) :=
    le_trans (by ipra_le!) (Common.mul_le_mul (mul_le_mul_left (num 8) hb) hb)
  exact .andI positive (.andI loss.andE₁ (.andI (Common.one_le_succ _)
    (.andI size (.andI loss.andE₂ (index z f d s h (le_trans (mul_le_mul_right _ hA) size))))))

theorem index_bound (c z f b X d q m a R t : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hf : Γ ⊢[PRAAx] le f b)
    (level : Γ ⊢[PRAAx] le (pw b (num 9)) (succ z))
    (scale : Γ ⊢[PRAAx] le (two*scaleCost (succ (succ z)) X m a b) R) :
    Γ ⊢[PRAAx] le (pw (effectiveProduct (succ (succ z)) X d q m f a b (count c (succ z) f)) t)
      (pw two (t*(count c z f*(f*R)))) := by
  have size : Γ ⊢[PRAAx] le (two*f) (succ z) :=
    le_trans (Common.mul_le_mul hb hf) (le_trans
      (le_congr (Common.pw_two b) (.eqRefl _)
        (pw_le_pw_exp (le_trans Common.one_le_two hb) (by ipra_le!))) level)
  exact effective_product_pow_le_budget _ _ _ _ _ _ _ _ _ _ _ _ scale
    (index _ _ _ _ (exact_ratio c z f) size)

#print axioms dimensions
#print axioms index_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
