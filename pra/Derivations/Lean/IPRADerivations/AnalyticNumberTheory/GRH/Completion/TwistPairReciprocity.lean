import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReciprocity
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiImprimitiveReflection
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiNumeratorProduct
import IPRADerivations.Core.LogicTactics

/-! At a twist candidate, the literal signed product of two character
rows equals the reflected Jacobi row at the odd part of their product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPairReciprocity

open_ipra
open TwistOddPartSquare (oddPart)
open JacobiCharacter (positive negative subst_positive subst_negative)
open JacobiImprimitiveReflection (positiveBody negativeBody negative_argument)
open DyadicCharacterReflection (reflectedBody reflected_at reflected_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the literal reflected row as a fixed negative residue. -/
theorem reflected_parts (X m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i X) :
    let data := pairT X (pairT m m)
    Γ ⊢[PRAAx] (inst2 (reflectedBody positiveBody) i data ≐ positive m (pred m*succ i)) ⋏
      (inst2 (reflectedBody negativeBody) i data ≐ negative m (pred m*succ i)) := by
  intro data
  let w := monus (m*succ X) (succ i)
  have pos := Common.pos_of_one_le hm
  have balance := DiophantineNumberTheory.Coprime.eq_of_dvd' pos (reflected_residue X m i hm hi)
  have same := negative_argument m w (succ i) (quo (w+succ i) m) pos balance
  have readP : Γ ⊢[PRAAx] inst2 (reflectedBody positiveBody) i data ≐ positive m (rem w m) := by
    simpa [inst2, positiveBody] using reflected_at (Γ := Γ) positiveBody X m m i
  have readQ : Γ ⊢[PRAAx] inst2 (reflectedBody negativeBody) i data ≐ negative m (rem w m) := by
    simpa [inst2, negativeBody] using reflected_at (Γ := Γ) negativeBody X m m i
  ipra_split
  · ipra_rw [readP, same]
    exact (JacobiCharacter.remainder_parts m (pred m*succ i) pos).andE₁
  · ipra_rw [readQ, same]
    exact (JacobiCharacter.remainder_parts m (pred m*succ i) pos).andE₂

/-- In-range row readback for both sign parts of the product of two
character observations at a prime candidate. -/
theorem at_candidate (X i a b : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ i))
    (residue : Γ ⊢[PRAAx] rem (succ i) (num 8) ≐ num 7) :
    let q := succ i
    let m := oddPart (a*b)
    let data := pairT X (pairT m m)
    Γ ⊢[PRAAx]
      (inst2 (reflectedBody positiveBody) i data ≐ positive q a*positive q b+negative q a*negative q b) ⋏
      (inst2 (reflectedBody negativeBody) i data ≐ positive q a*negative q b+negative q a*positive q b) := by
  intro q m data
  have pos := Common.pos_of_one_le (Common.one_le_mul a b ha hb)
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_of_pos
    (DiophantineNumberTheory.Coprime.pos_of_eq_mul pos (Valuation.cof_eq (le_refl two)))
  ipra_rcases (reflected_parts X m i hm hi) as ⟨rowP, rowQ⟩
  ipra_rcases (TwistReciprocity.reflected_at_positive (a*b) q pos prime residue) as ⟨recP, recQ⟩
  have product := JacobiNumeratorProduct.law_at_prime q a b prime
    (TwistPrimeResidues.half_at_class q residue).andE₂
  ipra_split
  · ipra_rw [rowP, ← recP]
    exact product.andE₁
  · ipra_rw [rowQ, ← recQ]
    exact product.andE₂

#print axioms at_candidate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPairReciprocity
