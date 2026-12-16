import IPRADerivations.Combinatorics.WeightedTests.SpreadBesselDegree
import IPRADerivations.Core.SumTactics

/-! # Lower bounds for Bessel products

Each column has k−1 original entries with gaps at least w. The remaining
entries come from earlier lifts and contribute factors at least one. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadBesselColumns

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem head_gap (k w H h i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hH : Γ ⊢[PRAAx] le k H)
    (hi : Γ ⊢[PRAAx] lt i (pred k)) : Γ ⊢[PRAAx] le w (gap k w H h i) := by
  unfold gap
  ipra_rw [head _ _ _ _ hi]
  have p := le_congr (Common.pos_of_one_le hk) (.eqRefl _) hH
  have a := Common.le_add_monus (Γ := Γ) (lifted k w H h) (succ i)
  unfold lifted at a ⊢
  ipra_le sl a + sl hi + sl p + 𝔞 (quo k two) + (2*𝔞 h+1)*𝔞 H + 1

private theorem tail_gap (k w H h i : PTm n)
    (hp : Γ ⊢[PRAAx] le one H) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] le one (gap k w H h (pred k+i)) := by
  unfold gap
  ipra_rw [tail]
  apply Common.one_le_monus_of_lt
  unfold lifted
  ipra_le 2*𝔞 H*sl hi + 2*sl hp + 1

theorem bessel_column_lower (k w H h : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hH : Γ ⊢[PRAAx] le k H) :
    Γ ⊢[PRAAx] le (pw w (pred k)) (column k w H h) := by
  refine le_congr (Common.mul_one_right _) (prod_split_at entry (pred k) h _).eqSymm
    (Common.mul_le_mul ?_ ?_)
  · ipra_prod_le [hi] with [hk,hH] using [subst_data]
    exact le_congr (.eqRefl _) (entry_at _ _ _ _ _).eqSymm (head_gap _ _ _ _ _ hk hH hi)
  · have hp := le_trans hk hH
    ipra_prod_pos [hi] with [hp] using [subst_data]
    ipra_rw [inst2_offB_pair,entry_at]
    exact tail_gap _ _ _ _ _ hp hi

theorem bessel_numerator_lower (k m w H : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hH : Γ ⊢[PRAAx] le k H) :
    Γ ⊢[PRAAx] le (pw w (m*pred k)) (numerator k m w H) := by
  refine le_congr (by ipra_pow_eq : Γ ⊢[PRAAx] pw (pw w (pred k)) m ≐ pw w (m*pred k))
    (.eqRefl _) ?_
  ipra_prod_le [hi] with [hk,hH] using [subst_data]
  exact le_congr (.eqRefl _) (column_at _ _ _ _).eqSymm (bessel_column_lower _ _ _ _ hk hH)

theorem bessel_product_lower (k m b w H u f : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hH : Γ ⊢[PRAAx] le k H) :
    Γ ⊢[PRAAx] le (pw (SpreadLinkRoot.weights b w u f) (m*pred k))
      (SpreadBesselDegree.product k m b w H u f) := by
  unfold SpreadLinkRoot.weights SpreadBesselDegree.product
  exact le_congr (by ipra_pow_eq) (.eqRefl _)
    (Common.mul_le_mul (pw_le_pw u (bessel_numerator_lower k m b H hk hH))
      (pw_le_pw (monus f u) (bessel_numerator_lower k m w H hk hH)))

#print axioms bessel_numerator_lower
#print axioms bessel_product_lower

end LeanProofs.IPRA.Combinatorics.WeightedTests
