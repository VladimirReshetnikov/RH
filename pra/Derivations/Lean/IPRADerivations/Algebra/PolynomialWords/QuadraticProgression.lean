import IPRADerivations.Algebra.PolynomialWords.QuadraticSign
import IPRADerivations.Foundations.NumeralParity
import IPRADerivations.Foundations.LabelledInvariant

/-! # Rootless quadratics on progressions

Check the nonsquares at the small prime q by a finite calculation.
The large prime p remains a term throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes
open LeanProofs.IPRA.Foundations.LabelledInvariant (num_cases)
open LeanProofs.IPRA.DiophantineNumberTheory
open QuadraticReciprocityGoal (signBit)
open ReciprocityClasses (sign_cases)
open QuadraticSupplements (root_of_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem clash {a b : ℕ} (ne : a ≠ b) (eq : Γ ⊢[PRAAx] (num a : PTm n) ≐ num b) :
    Γ ⊢[PRAAx] Fm.bot := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact lt_irrefl _ _ (lt_congr eq (.eqRefl _) (num_lt lt))
  · exact lt_irrefl _ _ (lt_congr eq.eqSymm (.eqRefl _) (num_lt gt))

theorem sign_of_residue {p : PTm n} {q r : ℕ} (hq : 1 ≤ q)
    (miss : ∀ i < q, i*i % q ≠ r) (hr : Γ ⊢[PRAAx] rem p (num q) ≐ num r) :
    Γ ⊢[PRAAx] signBit (num q) p ≐ one := by
  ipra_cases (sign_cases (num q) p) as [hz,ho] with [hr]
  · have root := root_of_sign hz
    have eq := root.andE₂.eqTrans hr
    refine num_cases q root.andE₁ (fun i hi => ?_)
    ipra_branch e with [eq]
    ipra_rw [e, num_mul, num_remainder _ _ hq] at eq using [rem]
    exact .botE _ (clash (miss i hi) eq)
  exact ho

private theorem reduce_class {p : PTm n} {M r d k : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (factor : M = d*k)
    (hr : Γ ⊢[PRAAx] rem p (num M) ≐ num r) :
    Γ ⊢[PRAAx] rem p (num d) ≐ num (r % d) :=
  (Division.rem_rem_of_mul (num_pos hd) (num_pos hM) (num_factor factor)).eqSymm.eqTrans
    ((congrAp2 remF hr (.eqRefl _)).eqTrans (num_remainder r d hd))

theorem noRoot_progression {p : PTm n} {q r : ℕ} (hq : q.Prime) (odd : Odd q)
    (one4 : r % 4 = 1) (miss : ∀ i < q, i*i % q ≠ r % q)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] rem p (num (4*q)) ≐ num r) :
    Γ ⊢[PRAAx] rem p (num 4) ≐ one ⋏ noRoot p (num q) := by
  have pos : 1 ≤ 4*q := by have := hq.pos; omega
  have h4 := reduce_class (d := 4) (k := q) (by decide) pos rfl hr
  rw [one4] at h4
  have res := reduce_class (d := q) (k := 4) hq.pos pos (Nat.mul_comm 4 q) hr
  have ne : Γ ⊢[PRAAx] neg (p ≐ num q) := by
    refine .impI ?_
    have eq := (congrAp2 remF (Prf.hyp0 (Γ := Γ) (Ax := PRAAx) (φ := p ≐ num q)) (.eqRefl (num q))).eqSymm
    have z := num_remainder (Γ := Γ) q q hq.pos
    rw [Nat.mod_self] at z
    exact clash (by simpa using miss 0 hq.pos) (z.eqSymm.wk.eqTrans (eq.eqTrans res.wk))
  refine .andI h4 (noRoot_reciprocal hp (num_prime hq) ?_ ne ?_ (sign_of_residue hq.pos miss res))
  · exact (Mobius.rem_par _).eqSymm.eqTrans (num_odd odd)
  · exact (congrAp2 remF (.eqRefl _) (num_mul 2 2)).eqTrans h4

#print axioms sign_of_residue
#print axioms noRoot_progression

end LeanProofs.IPRA.Algebra.PolynomialWords
