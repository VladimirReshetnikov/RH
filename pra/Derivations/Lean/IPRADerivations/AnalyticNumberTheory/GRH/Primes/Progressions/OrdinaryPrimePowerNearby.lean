import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerGap

/-! Produce distinct powers of two prescribed primes with
ratio strictly between H/(H+1) and (H+1)/H. The exponents
and their upper bounds are independent of any zero grid. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstPower (p q H : PTm n) := monus (late p q H) (early p q H)
def secondPower (p q H : PTm n) :=
  monus (exponent p q (late p q H)) (exponent p q (early p q H))

theorem nearby (p q H : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] Primes.prime q) (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) :
    let a := firstPower p q H
    let b := secondPower p q H
    let x := pw p a
    let y := pw q b
    Γ ⊢[PRAAx] le one a ⋏ le a (H*q) ⋏ le b (H*q) ⋏ neg (x ≐ y) ⋏
      lt (H*x) (succ H*y) ⋏ lt (H*y) (succ H*x) := by
  let i := early p q H
  let j := late p q H
  have p1 := le_trans Common.one_le_two hp.andE₁
  have q1 := le_trans Common.one_le_two hq.andE₁
  have pq := le_of_lt h
  have hit := collision p q H p1 hq.andE₁ pq hh
  have ij := le_of_lt hit.andE₁
  have cap := hit.andE₂.andE₁
  have e := exponent_bounds p q i p1 hq.andE₁ pq
  have f := exponent_bounds p q j p1 hq.andE₁ pq
  have t := bins_both H (pw p i) (pw p j) _ _ e.andE₂.andE₁ f.andE₂.andE₁
    (pw_one_le q1 _) (pw_one_le q1 _) hit.andE₂.andE₂
  have d := exponent_mono p q i j p1 hq.andE₁ pq ij
  have ha := Common.one_le_monus_of_lt i j hit.andE₁
  exact .andI ha (.andI (le_trans (Common.monus_le_self _ _) cap)
    (.andI (le_trans (Common.monus_le_self _ _) (le_trans f.andE₁ cap))
      (.andI (unequal_powers _ _ _ _ hp hq h ha)
        (cancel_powers _ _ _ _ _ _ _ ij d t.andE₁ t.andE₂))))

#print axioms nearby

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
