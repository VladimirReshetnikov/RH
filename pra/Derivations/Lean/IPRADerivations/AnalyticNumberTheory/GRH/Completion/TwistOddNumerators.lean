import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddPartSquare
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.TwistPrimeResidues
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiNumeratorProduct

/-! # Removing powers of two from the twist numerator -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddNumerators

open_ipra
open JacobiCharacter (positive negative subst_positive subst_negative)
open JacobiNumeratorProduct (law_at_prime)
open TwistOddPartSquare (oddPart)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev unitParts (p a : PTm n) : Fm PTm n :=
  (positive p a ≐ one) ⋏ (negative p a ≐ zero)

/-- A power of two has character value one at a prime in the twist class. -/
theorem power_parts_at_class (p k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (residue : Γ ⊢[PRAAx] rem p (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] unitParts p (pw two k) := by
  have odd := (TwistPrimeResidues.half_at_class p residue).andE₂
  have twoParts := TwistPrimeResidues.two_parts_at_class p hp residue
  let P := Syn.shift p
  let i : PTm (n+1) := var 0
  ipra_qfind_at k with (unitParts P (pw two i)) (by trivial)
    [P, i, unitParts, subst_positive, subst_negative]
  · ipra_rw [pw_zero two]
    have a := JacobiCharacter.remainder_parts p one (Common.pos_of_two_le hp.andE₁)
    have b := JacobiCharacter.prime_parts p (rem one p) hp
    exact .andI (a.andE₁.eqSymm.eqTrans (b.andE₁.eqTrans (quad_oneP hp)))
      (a.andE₂.eqSymm.eqTrans (b.andE₂.eqTrans (quad_oneM hp)))
  · ipra_step [ih] with [hp, odd, twoParts] using [P, i, unitParts, subst_positive, subst_negative]
    have prod := law_at_prime P (pw two i) two hp odd
    refine .andI ?_ ?_
    · ipra_rw [pw_succ two i, prod.andE₁]
      exact (congrAdd (congrMul ih.andE₁ twoParts.andE₁) (congrMul ih.andE₂ twoParts.andE₂)).eqTrans (by ipra_ring)
    · ipra_rw [pw_succ two i, prod.andE₂]
      exact (congrAdd (congrMul ih.andE₁ twoParts.andE₂) (congrMul ih.andE₂ twoParts.andE₁)).eqTrans (by ipra_ring)

/-- The literal character of any numerator agrees with the character of its odd part. -/
theorem odd_part_read (p m : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (residue : Γ ⊢[PRAAx] rem p (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] (positive p m ≐ positive p (oddPart m)) ⋏
      (negative p m ≐ negative p (oddPart m)) := by
  let k := val two m
  let b := pw two k
  have factor : Γ ⊢[PRAAx] m ≐ b*oddPart m :=
    eq_of_dvd' (Common.pos_of_one_le (pw_one_le Common.one_le_two k)) val_dvd
  have unit := power_parts_at_class p k hp residue
  have odd := (TwistPrimeResidues.half_at_class p residue).andE₂
  have prod := law_at_prime p b (oddPart m) hp odd
  have readP : Γ ⊢[PRAAx] positive p m ≐ positive p (b*oddPart m) := by
    ipra_congr (positive (var 0) (var 1) : PTm 2) with [.eqRefl p, factor] using [subst_positive]
  have readM : Γ ⊢[PRAAx] negative p m ≐ negative p (b*oddPart m) := by
    ipra_congr (negative (var 0) (var 1) : PTm 2) with [.eqRefl p, factor] using [subst_negative]
  refine .andI (readP.eqTrans (prod.andE₁.eqTrans ?_)) (readM.eqTrans (prod.andE₂.eqTrans ?_))
  · exact (congrAdd (congrMul unit.andE₁ (.eqRefl _)) (congrMul unit.andE₂ (.eqRefl _))).eqTrans (by ipra_ring)
  · exact (congrAdd (congrMul unit.andE₁ (.eqRefl _)) (congrMul unit.andE₂ (.eqRefl _))).eqTrans (by ipra_ring)

#print axioms power_parts_at_class
#print axioms odd_part_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddNumerators
