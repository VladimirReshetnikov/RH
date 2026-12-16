import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorBudget

/-! Absorb the non-open mass into the open estimate. D is an
arbitrary common multiplier, so no division or rounding of a
rational main term is required. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption

open_ipra
open SpreadResidueCount (total restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def remainder (closed : PTm 2) : PTm 2 := monus one closed

theorem split (w closed : PTm 2) (G y z : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF w) G y)
      (total w (remainder closed) G y z + total w closed G y z) := by
  unfold total
  ipra_sum_lin on G [_hi]
  ipra_rw [restrict_at w (remainder closed) _ _ _,restrict_at w closed _ _ _]
  rw [show ∀ (i t : PTm (n+1)), inst2 (remainder closed) i t = monus one (inst2 closed i t) by
    simp [remainder,inst2]]
  have e := Common.le_add_monus (Γ := lt (var 0) (Syn.shift G) :: Γ.map Fm.shift)
    one (inst2 closed (var 0) (Syn.shift z))
  exact le_congr (one_mul _) (by simp only [Syn.shift]; ipra_ring)
    (mul_le_mul_right (inst2 w (var 0) (Syn.shift y)) e)

theorem absorb (P A T O C t : PTm n)
    (ht : Γ ⊢[PRAAx] le two t)
    (sum : Γ ⊢[PRAAx] le T (O+C))
    (main : Γ ⊢[PRAAx] le ((t+one)*(P*O)) ((t+one+num 4)*A))
    (small : Γ ⊢[PRAAx] le ((t+one)*C) T) :
    Γ ⊢[PRAAx] le ((t+one)*(P*T)) ((t+one+num 9)*A) := by
  have e : Γ ⊢[PRAAx] le (t*(P*T)) ((t+one+num 4)*A) := by
    ipra_le (𝔞 t+1)*𝔞 P*sl sum + sl main + 𝔞 P*sl small
  apply Common.mul_cancel_le (le_trans Common.one_le_two ht)
  ipra_le (𝔞 t+1)*sl e + (4*sl ht+3)*𝔞 A

theorem estimate (w closed : PTm 2) (G y z P A b : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 3) b)
    (main : Γ ⊢[PRAAx] le (pw b (num 4)*(P*total w (remainder closed) G y z))
      ((pw b (num 4)+num 4)*A))
    (small : Γ ⊢[PRAAx] le (pw b (num 4)*total w closed G y z) (ap2 (sumF w) G y)) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(P*ap2 (sumF w) G y)) ((pw b (num 4)+num 9)*A) := by
  let B := pw b (num 4)
  have hB : Γ ⊢[PRAAx] le (num 3) B := le_trans hb (le_base_pw (by ipra_le!))
  have e := (Common.pos_of_one_le (le_trans (by ipra_le!) hB)).eqTrans (succ_eq_add_one _)
  have ht : Γ ⊢[PRAAx] le two (pred B) := by
    have h := le_congr (.eqRefl _) e hB
    ipra_le sl h
  have v := (congrAdd e (.eqRefl (num 4)))
  have t := absorb P A _ _ _ _ ht (split w closed G y z)
    (le_congr (congrMul e (.eqRefl _)) (congrMul v (.eqRefl _)) main)
    (le_congr (congrMul e (.eqRefl _)) (.eqRefl _) small)
  exact le_congr (congrMul e.eqSymm (.eqRefl _))
    (congrMul (congrAdd e.eqSymm (.eqRefl _)) (.eqRefl _)) t

#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption
