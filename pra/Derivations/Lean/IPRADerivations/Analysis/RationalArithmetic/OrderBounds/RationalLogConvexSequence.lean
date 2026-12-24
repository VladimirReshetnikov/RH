import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalLogConvexStep
import IPRADerivations.Core.InductTactics

/-! # Positive terms and ratio bounds for log-convex rational sequences

A single induction carries positivity of two consecutive terms and a
cross-multiplied lower bound on their ratio. The codes may be raw and
the numerator of the comparison ratio may have either sign. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalLogConvex

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (positive subst_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n}

def triples (f : PTm 2) (k x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    rationalLE
      (multiply (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 f (succ (var 0)) (Syn.shift x)))
      (multiply (inst2 f (var 0) (Syn.shift x)) (inst2 f (succ (succ (var 0))) (Syn.shift x))))

ipra_subst triples [Syn.subst_shift,Syn.shift_subst,subst_rationalLE,subst_multiply,subst_inst2]

theorem propagate (f : PTm 2) (k x : PTm n)
    (h₀ : Γ ⊢[PRAAx] positive (inst2 f zero x)) (h₁ : Γ ⊢[PRAAx] positive (inst2 f one x))
    (rows : Γ ⊢[PRAAx] triples f k x) (hb : Γ ⊢[PRAAx] positive b)
    (seed : Γ ⊢[PRAAx] rationalLE (multiply a (inst2 f zero x)) (multiply b (inst2 f one x))) :
    Γ ⊢[PRAAx] positive (inst2 f k x) ⋏ positive (inst2 f (succ k) x) ⋏
      rationalLE (multiply a (inst2 f k x)) (multiply b (inst2 f (succ k) x)) := by
  unfold triples at rows
  ipra_induct_upto k (⟨trivial,⟨trivial,trivial⟩⟩) using
    [subst_positive,subst_rationalLE,subst_multiply,subst_inst2]
  · exact .andI h₀ (.andI h₁ seed)
  ipra_step [ih,hi] with [hb] using [subst_positive,subst_rationalLE,subst_multiply,subst_inst2]
  have step := rows.allOpen.wk2.impE hi
  have hy := ih.andE₂.andE₁
  exact .andI hy (.andI (positive_next ih.andE₁ hy step)
    (ratio_next ih.andE₁ hy step hb ih.andE₂.andE₂))

/-- Every adjacent ratio is at least the first one. -/
theorem first_ratio (f : PTm 2) (k x : PTm n)
    (h₀ : Γ ⊢[PRAAx] positive (inst2 f zero x)) (h₁ : Γ ⊢[PRAAx] positive (inst2 f one x))
    (rows : Γ ⊢[PRAAx] triples f k x) :
    Γ ⊢[PRAAx] positive (inst2 f k x) ⋏ positive (inst2 f (succ k) x) ⋏
      rationalLE (multiply (inst2 f one x) (inst2 f k x))
        (multiply (inst2 f zero x) (inst2 f (succ k) x)) :=
  propagate f k x h₀ h₁ rows h₀
    (rationalLE_congr (.eqRefl _) (multiply_commutative (inst2 f one x) (inst2 f zero x))
      (reflexive _))

#print axioms subst_triples
#print axioms propagate
#print axioms first_ratio

end LeanProofs.IPRA.Analysis.RationalLogConvex
