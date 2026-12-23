import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.PrimePowerSupport
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Combinatorics.Binomial

/-! # Divisor contributions to a shifted Ramanujan sum

At the unit divisor the coefficient at j is the modulus and all
other coefficients vanish. Each remaining divisor selects one
residue class modulo the complementary divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (quo_of_eq)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GRH.JacobiCoprimeMobius (coefficient positiveMobius negativeMobius)
open GRH.SpreadNeighborCyclotomic (unit_mu)
open ShiftedDivisors (modSub subst_modSub modSub_residue)
open Mobius (muP muN)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D j i a : PTm n}

/-- The coefficient of the ith power in the column indexed by j. -/
def shiftedPart (side : Bool) : PTm 2 :=
  part side (fstT (var 1)) (modSub (fstT (var 1)) (sndT (var 1)) (var 0))

/-- Hold the divisor a fixed and vary i. -/
def shiftedDivisor (side : Bool) : PTm 2 :=
  let D := fstT (sndT (var 1))
  let j := sndT (sndT (var 1))
  contribution side D (modSub D j (var 0)) (fstT (var 1))

theorem shifted_part_at (side : Bool) (D j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedPart side) i (pairT D j) ≐ part side D (modSub D j i) := by
  ipra_eval [shiftedPart,subst_part,subst_modSub]

theorem shifted_divisor_at (side : Bool) (D j a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedDivisor side) i (pairT a (pairT D j)) ≐
      contribution side D (modSub D j i) a := by
  ipra_eval [shiftedDivisor,subst_contribution,subst_modSub]

theorem divisor_residue (side : Bool) (j i : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (fact : Γ ⊢[PRAAx] D ≐ a * quo D a) :
    let w := quo D a
    Γ ⊢[PRAAx] inst2 (shiftedDivisor side) i (pairT a (pairT D j)) ≐
      coefficient (mobius side) D a * (w * eqb (rem i w) (rem j w)) := by
  exact (shifted_divisor_at side D j a i).eqTrans
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) (modSub_residue j i (Common.pos_of_one_le hD) fact)))

theorem divisor_periodic (side : Bool) (j i b : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (fact : Γ ⊢[PRAAx] D ≐ a * quo D a) :
    Γ ⊢[PRAAx] inst2 (shiftedDivisor side) (quo D a*b+i) (pairT a (pairT D j)) ≐
      inst2 (shiftedDivisor side) i (pairT a (pairT D j)) := by
  let w := quo D a
  have e := (congrAp2 remF (add_comm (w*b) i) (.eqRefl w) (Γ := Γ)).eqTrans (Division.rem_add_mul i w b)
  refine (divisor_residue side j _ hD fact).eqTrans (Prf.eqTrans ?_ (divisor_residue side j i hD fact).eqSymm)
  exact congrMul (.eqRefl _) (congrMul (.eqRefl _) (Common.congrEqb e (.eqRefl _)))

theorem divisor_vanish (side : Bool) (j i : PTm n)
    (h : Γ ⊢[PRAAx] coefficient (mobius side) D a ≐ zero) :
    Γ ⊢[PRAAx] inst2 (shiftedDivisor side) i (pairT a (pairT D j)) ≐ zero :=
  (shifted_divisor_at side D j a i).eqTrans ((congrMul h (.eqRefl _)).eqTrans (zero_mul _))

private theorem unit_weight (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (coefficient (mobius true) D one ≐ one) ⋏
      (coefficient (mobius false) D one ≐ zero) := by
  have h := unit_mu hD
  have mask := (congrMul (Signum.sg_succ zero) (eqb_of_eq (Euler.rem_one (Γ := Γ) D))).eqTrans (one_mul _)
  have e : inst2 (mobius true) one (succ D) = muP (succ D) one := by simp [mobius,positiveMobius,inst2]
  have f : inst2 (mobius false) one (succ D) = muN (succ D) one := by simp [mobius,negativeMobius,inst2]
  unfold coefficient
  rw [e,f]
  exact .andI ((congrMul mask h.andE₁).eqTrans (one_mul _))
    ((congrMul mask h.andE₂).eqTrans (one_mul _))

theorem divisor_one (side : Bool) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] lt j D) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 (shiftedDivisor side) i (pairT one (pairT D j)) ≐
      (if side then D else zero) * eqb i j := by
  have q := quo_of_eq Common.one_pos ((one_mul (Γ := Γ) D).eqSymm)
  have pos := Common.pos_of_one_le hD
  have m := modSub_residue j i pos ((one_mul (Γ := Γ) D).eqSymm)
  have e := m.eqTrans (Common.congrEqb (rem_of_lt pos hi) (rem_of_lt pos hj))
  have both := unit_weight hD
  refine (shifted_divisor_at side D j one i).eqTrans ?_
  unfold contribution amount
  ipra_rw [q,e]
  cases side
  · exact (congrMul both.andE₂ (.eqRefl _)).eqTrans ((zero_mul _).eqTrans (zero_mul _).eqSymm)
  · exact (congrMul both.andE₁ (.eqRefl _)).eqTrans (one_mul _)

#print axioms shifted_part_at
#print axioms shifted_divisor_at
#print axioms divisor_residue
#print axioms divisor_periodic
#print axioms divisor_vanish
#print axioms divisor_one

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
