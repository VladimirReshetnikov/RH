import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPanel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovFold

/-! The fixed-endpoint record uses a+k² digits, where a is
the dimension of the strict upper blocks. Its size bound is
unconditional on the matrix entries. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radix (p r : PTm n) := pw p (r*succ (r+r))

def record (U : PTm 3) (b : PTm 2) (p r k z : PTm n) :=
  panel U b p r k z * radix p r + triangle b p r z

def capacity (p r k : PTm n) := pw p (SpreadDualVolume.upper r k + k*k)

ipra_subst radix
ipra_subst record
ipra_subst capacity

theorem triangle_lt (b : PTm 2) (p r z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (triangle b p r z) (radix p r) :=
  below _ _ _ _ hp

theorem panel_lt (U : PTm 3) (b : PTm 2) (p r k z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (panel U b p r k z) (pw p (k*(r+r+k))) :=
  below _ _ _ _ hp

theorem record_lt (U : PTm 3) (b : PTm 2) (p r k z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (record U b p r k z) (capacity p r k) := by
  refine lt_congr (.eqRefl _) ?_ (Order.mul_add_lt_mul (panel_lt U b p r k z hp) (triangle_lt b p r z hp))
  unfold capacity radix SpreadDualVolume.upper
  ipra_pow_eq

theorem read_record (U : PTm 3) (b : PTm 2) (p r k z : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] quo (record U b p r k z) (radix p r) ≐ panel U b p r k z ⋏
      rem (record U b p r k z) (radix p r) ≐ triangle b p r z := by
  have h := triangle_lt b p r z hp
  exact div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) h))
    (congrAdd (mul_comm _ _) (.eqRefl _)) h

theorem unpack (U : PTm 3) (b : PTm 2) (p r k x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] record U b p r k x ≐ record U b p r k y) :
    Γ ⊢[PRAAx] panel U b p r k x ≐ panel U b p r k y ⋏ triangle b p r x ≐ triangle b p r y := by
  have a := read_record U b p r k x hp
  have c := read_record U b p r k y hp
  exact .andI (a.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans c.andE₁))
    (a.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans c.andE₂))

#print axioms record_lt
#print axioms unpack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
