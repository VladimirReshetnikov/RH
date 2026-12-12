import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerBins

/-! Put p^i/q^j in [1,q), then take the integer part after
multiplication by H. Two of the first Hq+1 values have the same color. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def color (p q H i : PTm n) :=
  quo (H*pw p i) (pw q (exponent p q i))

def payload (p q H : PTm n) := pairT p (pairT q H)

def paint : PTm 2 :=
  color (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst payload

theorem paint_at (p q H i : PTm n) :
    Γ ⊢[PRAAx] inst2 paint i (payload p q H) ≐ color p q H i := by
  ipra_eval [paint,payload,color,exponent,Search.mu]

theorem color_bound (p q H i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt (color p q H i) (H*q) := by
  have a := (exponent_bounds _ _ i hp hq h).andE₂.andE₂
  have b := pw_one_le (le_trans hp h) (exponent p q i)
  refine Division.quo_lt_of_lt_mul (Common.pos_of_one_le b) ?_
  exact lt_congr (.eqRefl _) (by ipra_ring) (Order.mul_lt_mul_left hh a)

def early (p q H : PTm n) := Pigeonhole.phpI paint (H*q) (payload p q H)
def late (p q H : PTm n) := Pigeonhole.phpJ paint (H*q) (payload p q H)

theorem collision (p q H : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (hh : Γ ⊢[PRAAx] le one H) :
    let i := early p q H
    let j := late p q H
    Γ ⊢[PRAAx] lt i j ⋏ le j (H*q) ⋏ (color p q H i ≐ color p q H j) := by
  have r : Γ ⊢[PRAAx] Permutation.rangeAll paint (H*q) (payload p q H) := by
    unfold Permutation.rangeAll
    ipra_enter with [hp,hq,h,hh] using [subst_payload]
    exact lt_congr (paint_at _ _ _ _).eqSymm (.eqRefl _) (color_bound _ _ _ _ hp hq h hh)
  have a := Pigeonhole.pigeonhole r
  exact .andI a.andE₁ (.andI a.andE₂.andE₁
    ((paint_at _ _ _ _).eqSymm.eqTrans (a.andE₂.andE₂.eqTrans (paint_at _ _ _ _))))

#print axioms paint_at
#print axioms color_bound
#print axioms collision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
