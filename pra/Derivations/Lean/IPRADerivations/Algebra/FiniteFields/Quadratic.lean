import IPRADerivations.Algebra.FiniteFields.Words.Product
import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.Algebra.PolynomialWords.RootCount

/-! The field of words modulo `X² + c` when the quadratic has no residue root.
Its basis element `X` is the word `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Algebra.FiniteFields.Quadratic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.PolynomialWords
open WordField (valid mul width)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c : PTm n}

/-- Use the reduced constant as the entire lower word of the quadratic. -/
theorem field (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) (h : Γ ⊢[PRAAx] noRoot p c) :
    Γ ⊢[PRAAx] valid p two (rem c p) := by
  have pos := le_trans le_one_two hp.andE₁
  have hc := rem_lt c p pos
  exact .andI (le_congr (.eqRefl _) (test_of_prime hp).eqSymm (le_refl one))
    (.andI le_one_two (.andI (lt_of_lt_of_le hc (le_base_pw le_one_two))
      (quadratic_irreducible hp.andE₁ hc (noRoot_mod pos h))))

theorem basis_word (p : PTm n) : Γ ⊢[PRAAx] xw p one ≐ p := by
  unfold xw fullWord LeanProofs.IPRA.Foundations.RuntimeWordAppend.append
  exact (zero_add _).eqTrans ((one_mul _).eqTrans (pw_one_eq p))

/-- The square of the second basis vector is the additive inverse of the constant. -/
theorem basis_square (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] mul p two c p p ≐ rootOf p c := by
  have pos := le_trans le_one_two hp
  have room : Γ ⊢[PRAAx] lt two (width two) := by ipra_le! using [width]
  have e : Γ ⊢[PRAAx] one + one ≐ two := (add_succ _ _).eqTrans (congrSucc (add_zero _))
  have sq : Γ ⊢[PRAAx] pmul p (width two) p p ≐ xw p two := by
    refine (four_congr mulProg (.eqRefl _) (.eqRefl _) (basis_word p).eqSymm (basis_word p).eqSymm).eqTrans ?_
    refine (xw_mul_word hp (lt_congr e.eqSymm (.eqRefl _) room)).eqTrans ?_
    exact full_deg_congr e
  refine (rmod_congr_arg sq).eqTrans ?_
  refine rmod_binomial hp le_one_two room hc (rem_lt _ _ pos) ?_
  exact (congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans (root_add pos hc)

#print axioms field
#print axioms basis_square

end LeanProofs.IPRA.Algebra.FiniteFields.Quadratic
