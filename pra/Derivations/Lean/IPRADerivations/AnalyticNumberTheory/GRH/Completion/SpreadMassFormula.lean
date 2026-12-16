import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassClocks
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassOrbit
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassStep

/-! A sufficient one-sided density estimate stated entirely in
integers. M and J are the marked and unmarked class sums in rank
i+1 with a common denominator. Z/R is a lower cut of the normalized
density. Raising to the fourth power clears D^(1/4), and
rd^(4f(i+1)) is D^(2(i+1)). Only the marked count needs comparison
to the preceding rank. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFormula

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadLinkRoot (root)
open SpreadMassClocks (top bottom)
open SpreadMassOrbit (Classes mass marked valid double_count)
open FinalLevelPiBracket (numerator denominator precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lower (M J D f i Z R A B : PTm n) :=
  let g := f*succ i
  le (D*pw (J*Z*pw A g) (num 4))
    (pw (M*R*pw (fact i) f*pw B g) (num 4)*pw D (two*succ i))

ipra_subst lower [fact]

theorem root_upper (D f W : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le (D*pw W (two*f)) (pw (succ (root D f W)) (two*f)) :=
  le_congr (.eqRefl _) (one_mul _) (le_of_lt
    (FinalLevelRationalCutoff.round_down_bounds _ one _ (le_refl _)
      (Common.one_le_mul _ _ Common.one_le_two hf)).andE₂)

theorem cleared (M J X D f W i Z R A B : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] le one Z) (half : Γ ⊢[PRAAx] le R (two*Z))
    (transfer : Γ ⊢[PRAAx] le M X) (density : Γ ⊢[PRAAx] lower M J D f i Z R A B) :
    Γ ⊢[PRAAx] SpreadMassStep.bound X J (succ (root D f W)*B) (W*A)
      (f*succ i) (pw (fact i) f) := by
  let g := f*succ i
  let T := pw (fact i) f
  let lhs := pw (J*Z*pw A g) (num 4)
  have h := le_trans (le_congr (one_mul lhs) (.eqRefl _) (mul_le_mul_right lhs hd)) density
  have paid := mul_le_mul_right (pw W (num 4*g)) h
  have coeff := pw_le_pw (num 4) (mul_le_mul_right (T*pw B g) (Common.mul_le_mul transfer half))
  have discr := pw_le_pw (two*succ i) (root_upper D f W hf)
  have rhs := Common.mul_le_mul coeff discr
  unfold SpreadMassStep.bound
  apply PowerTactics.pt_le_of_pw_le_pw (Common.one_le_succ (num 3))
  apply Common.mul_cancel_le (pw_one_le hz (num 4))
  dsimp only [g,T,lhs,lower] at paid rhs
  exact le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) paid)
    (le_congr (by ipra_pow_eq) (by ipra_pow_eq) rhs)

theorem from_orbits (C : Classes) (N J x D f W i Z R a : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] le one Z) (half : Γ ⊢[PRAAx] le R (two*Z))
    (orbits : Γ ⊢[PRAAx] valid C N J x)
    (density : Γ ⊢[PRAAx] lower (mass (marked C) N x) (mass C.ambient N x) D f i Z R
      (numerator (precision a)) (denominator (precision a))) :
    Γ ⊢[PRAAx] SpreadMassStep.bound (mass C.source J x) (mass C.ambient N x)
      (top D f W a) (bottom W a) (f*succ i) (pw (fact i) f) :=
  cleared _ _ _ _ _ W _ _ _ _ _ hf hd hz half (double_count C N J x orbits) density

#print axioms from_orbits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFormula
