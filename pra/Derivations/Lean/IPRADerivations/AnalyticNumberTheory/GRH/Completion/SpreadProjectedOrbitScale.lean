import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitRaw

/-! Multiply the greedy numerator and height together by the target dimension. The second moment paid by the full family then enters without rounding or any divisibility restriction on the chosen arithmetic scale. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedMoment (limit)
open SpreadTranslatedArray (coordinates)
open SpreadStackProjector (coefficients)
open SpreadProjectorGram (amount read_amount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (T : PTm 3) : PTm 2 := target (var 1)*SpreadPrefixOrbit.numerator T

theorem read (T : PTm 3) (c y v d : PTm n)
    (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) :
    Γ ⊢[PRAAx] inst2 (numerator T) c y ≐
      v*amount (coefficients T) (coordinates T) v (succ (fstT y)*d)
        (pairT c y) (inst2 (SpreadStackProjector.scale T) c y) := by
  change Γ ⊢[PRAAx] Syn.subst ![c,y] (numerator T) ≐ _
  simp only [numerator,PTm.subst_mul,subst_target,Syn.subst_var,Matrix.cons_val_one]
  exact congrMul tv (read_amount _ _ _ c y v d tv td)

theorem multiply_lower (v G d A H w Z : PTm n)
    (a : Γ ⊢[PRAAx] le (A*H*w) (Z+G*d*H)) :
    Γ ⊢[PRAAx] le (A*(v*H)*w) (v*Z+G*d*(v*H)) :=
  le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left v a)

theorem multiply_upper (v G r W B Z : PTm n)
    (a : Γ ⊢[PRAAx] le (Z*Z) (r*W)) (b : Γ ⊢[PRAAx] le (v*W) (G*B)) :
    Γ ⊢[PRAAx] le (v*Z*(v*Z)) (r*G*(v*B)) :=
  le_congr (by ipra_ring) (by ipra_ring) (le_trans (mul_le_mul_left (v*v) a)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (v*r) b)))

theorem reserve (v G d A H : PTm n) :
    Γ ⊢[PRAAx] le (v*(v*limit G d A H)) (limit G d A (v*H)) := by
  unfold limit
  exact le_congr (.eqRefl _) (by ipra_ring) (le_refl _)

#print axioms read
#print axioms multiply_lower
#print axioms multiply_upper
#print axioms reserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
