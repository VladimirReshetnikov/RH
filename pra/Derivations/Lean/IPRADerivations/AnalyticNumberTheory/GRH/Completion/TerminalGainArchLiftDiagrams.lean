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
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff subst_ltBit)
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

private theorem bit_le_one (i k : PTm n) : Γ ⊢[PRAAx] le (ltBit i k) one :=
  .orE (lt_bit_cases i k) (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le one))
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl one))

private theorem past_bit (i k : PTm n) (past : Γ ⊢[PRAAx] le k i) : Γ ⊢[PRAAx] ltBit i k ≐ zero :=
  .orE (lt_bit_cases i k) Prf.hyp0
    (lt_irrefl i _ (le_trans ((lt_bit_one_iff i k).iffMp Prf.hyp0) past.wk))

private theorem nonzero_bit (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) : Γ ⊢[PRAAx] eqb i zero ≐ zero :=
  eqb_of_ne (.impI (lt_zero_absurd _ (le_congr (.eqRefl _) Prf.hyp0 hi.wk)))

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
      (Common.mul_le_mul (bit_le_one i k) (Common.monus_le_self _ _))
  have hC : Γ ⊢[PRAAx] le (J*C) (m*(two*h)) :=
    Common.mul_le_mul (le_trans (Common.monus_le_self _ _) hj) (Common.monus_le_self _ _)
  ipra_le! with [hI,hC,gap] using [size,h,I,C,J]

theorem first (k r a w m j : PTm n)
    (hj : Γ ⊢[PRAAx] le j m)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    Γ ⊢[PRAAx] le (size k r a w j zero) (a+w+pw r (num 8)*pw r (num 8)) := by
  have eq : Γ ⊢[PRAAx] eqb (zero : PTm n) zero*a ≐ a :=
    (congrMul (eqb_of_eq (.eqRefl zero)) (.eqRefl a)).eqTrans (one_mul a)
  exact le_congr (.eqRefl _) (congrAdd (congrAdd eq (.eqRefl w)) (.eqRefl _))
    (head_and_middle_cost k r a w m j zero hj gap)

theorem middle (k r a w m j i : PTm n)
    (hj : Γ ⊢[PRAAx] le j m) (hi : Γ ⊢[PRAAx] le one i)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    Γ ⊢[PRAAx] le (size k r a w j i) (w+pw r (num 8)*pw r (num 8)) := by
  have no := mul_eq_zero_of_left (b := a) (nonzero_bit i hi)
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
    have hk₀ := mul_eq_zero_of_left (b := initialColumns k r w) (past_bit i k hi)
    have h₀ := mul_eq_zero_of_left (b := a) (nonzero_bit i (le_trans hk hi))
    exact (congrAdd ((congrAdd h₀ hk₀).eqTrans (zero_add zero)) (.eqRefl _)).eqTrans (zero_add _)
  have upper : Γ ⊢[PRAAx] le (J*C) (m*(two*h)) :=
    Common.mul_le_mul (le_trans (Common.monus_le_self _ _) hj) (Common.monus_le_self _ _)
  have reserve : Γ ⊢[PRAAx] le (m*(two*h)) ((num 3+two*m)*h) := by ipra_le!
  exact le_congr left.eqSymm (.eqRefl _) (le_trans upper (le_trans reserve gap))

#print axioms first
#print axioms middle
#print axioms tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLiftDiagrams
