import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinalChain

/-! Compute the original lift diagrams from their column multiplicities.
At place weight `w`, the columns of height one number `a`, those of
height `k` number `w+3·halfGap−n₁/2`, and each subsequent height
`n₁,…,nⱼ` has `2·halfGap−(5r+1)` columns. At row `i`, exactly
`j ∸ ((i ∸ k)/(5r+1))` of the latter heights exceed `i`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLiftDiagrams

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_zero_of_le lt_bit_le_one)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchChain (subst_finalRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original column count at the initial rank. -/
def initialColumns (k r w : PTm n) := monus (w+num 3*pw r (num 8)) (quo (finalRank k one r) two)

/-- The original column count at each later rank. -/
def laterColumns (r : PTm n) := monus (two*pw r (num 8)) (num 5*r+one)

/-- Closed form for the row length of lift `j` at a place of weight `w`.
The `a` argument is the original number of columns of height one there. -/
def size (k r a w j i : PTm n) := eqb i zero*a+ltBit i k*initialColumns k r w+
  monus j (quo (monus i k) (num 5*r+one))*laterColumns r

ipra_subst initialColumns [subst_finalRank,subst_ap2]
ipra_subst laterColumns [subst_ap2]
ipra_subst size [subst_eqb,subst_ltBit,subst_initialColumns,subst_laterColumns,subst_ap2]

/-- The largest number of added columns per row is covered by the original
square of the half-gap. -/
theorem half_gap_paid (m r : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le m r) :
    Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8)) := by
  have r₃ : Γ ⊢[PRAAx] le (num 3) r := le_trans (by ipra_le!) hr
  have r₁ : Γ ⊢[PRAAx] le one r := le_trans (by ipra_le!) hr
  have short : Γ ⊢[PRAAx] le (num 3+two*m) (num 3*r) := by ipra_le! with [mul_le_mul_left two hm,r₃]
  have square := le_congr (.eqRefl _) (Common.pw_two r).eqSymm (mul_le_mul_right r r₃)
  have high := pw_le_pw_exp r₁ (show Γ ⊢[PRAAx] le two (num 8) by ipra_le!)
  exact mul_le_mul_right (pw r (num 8)) (le_trans short (le_trans square high))

private theorem head_and_middle_cost (k r a w m j i : PTm n)
    (hj : Γ ⊢[PRAAx] le j m)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    Γ ⊢[PRAAx] le (size k r a w j i) (eqb i zero*a+w+pw r (num 8)*pw r (num 8)) := by
  let h := pw r (num 8)
  let I := initialColumns k r w
  let C := laterColumns r
  let J := monus j (quo (monus i k) (num 5*r+one))
  have hI : Γ ⊢[PRAAx] le (ltBit i k*I) (w+num 3*h) :=
    le_congr (.eqRefl _) (one_mul _)
      (Common.mul_le_mul (lt_bit_le_one i k) (Common.monus_le_self _ _))
  have hC : Γ ⊢[PRAAx] le (J*C) (m*(two*h)) :=
    Common.mul_le_mul (le_trans (Common.monus_le_self _ _) hj) (Common.monus_le_self _ _)
  ipra_le! with [hI,hC,gap] using [size,h,I,C,J]

theorem first (k r a w m j : PTm n)
    (hj : Γ ⊢[PRAAx] le j m)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    Γ ⊢[PRAAx] le (size k r a w j zero) (a+w+pw r (num 8)*pw r (num 8)) := by
  have eq : Γ ⊢[PRAAx] eqb (zero : PTm n) zero*a ≐ a :=
    mul_eq_of_left_one (eqb_of_eq (.eqRefl zero))
  exact le_congr (.eqRefl _) (congrAdd (congrAdd eq (.eqRefl w)) (.eqRefl _))
    (head_and_middle_cost k r a w m j zero hj gap)

theorem middle (k r a w m j i : PTm n)
    (hj : Γ ⊢[PRAAx] le j m) (hi : Γ ⊢[PRAAx] le one i)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    Γ ⊢[PRAAx] le (size k r a w j i) (w+pw r (num 8)*pw r (num 8)) := by
  have no := mul_eq_zero_of_left (b := a) (eqb_zero_of_gt (b := zero) hi)
  exact le_congr (.eqRefl _) ((congrAdd (congrAdd no (.eqRefl w)) (.eqRefl _)).eqTrans
    (congrAdd (zero_add w) (.eqRefl _))) (head_and_middle_cost k r a w m j i hj gap)

theorem tail (k r a w m j i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hj : Γ ⊢[PRAAx] le j m) (hi : Γ ⊢[PRAAx] le k i)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    Γ ⊢[PRAAx] le (size k r a w j i) (pw r (num 8)*pw r (num 8)) := by
  let h := pw r (num 8)
  let J := monus j (quo (monus i k) (num 5*r+one))
  let C := laterColumns r
  have left : Γ ⊢[PRAAx] size k r a w j i ≐ J*C := by
    unfold size
    refine add_eq_of_left_zero ?_
    exact (add_eq_of_left_zero (mul_eq_zero_of_left (eqb_zero_of_gt (b := zero) (le_trans hk hi)))).eqTrans
      (mul_eq_zero_of_left (lt_bit_zero_of_le hi))
  have upper : Γ ⊢[PRAAx] le (J*C) (m*(two*h)) :=
    Common.mul_le_mul (le_trans (Common.monus_le_self _ _) hj) (Common.monus_le_self _ _)
  have reserve : Γ ⊢[PRAAx] le (m*(two*h)) ((num 3+two*m)*h) := by ipra_le!
  exact le_congr left.eqSymm (.eqRefl _) (le_trans upper (le_trans reserve gap))

#print axioms first
#print axioms middle
#print axioms tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLiftDiagrams
