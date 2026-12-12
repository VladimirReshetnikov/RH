import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorFactors
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeTest

/-! Apply the packet test at each proper positive degree.
This gives an accepted irreducible polynomial for every
nonzero principal ideal of a nonconstant monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit)
open HeckeColengthIrreducibleCertificate (monic_irreducible_word_of_no_proper_divisor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H A e W b : PTm n}

private def row (p e W j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift j + one)) ⟶
    app PacketPolynomial.divides (five (Syn.shift p) (Syn.shift j + one) (var 0)
      (Syn.shift e) (Syn.shift W)) ≐ zero)

private theorem checks (h : Γ ⊢[PRAAx] least p m H A e W b)
    (ha : Γ ⊢[PRAAx] lt A (pw p m)) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j (monus e one)) :
    Γ ⊢[PRAAx] row p e W j := by
  have u : Γ ⊢[PRAAx] le one (j + one) := le_add_left one j
  have ev := eq_add_of_le h.andE₂.andE₁
  have v : Γ ⊢[PRAAx] lt (j + one) e := by ipra_le! with [hj,ev]
  unfold row
  ipra_enter [hu] with [h,ha,u,v] using [subst_least,subst_app5]
  exact divisor_test h ha u v hu

theorem irreducible (h : Γ ⊢[PRAAx] least p m H A e W b)
    (ha : Γ ⊢[PRAAx] lt A (pw p m)) :
    Γ ⊢[PRAAx] monicIrreducibleBit p e W ≐ one := by
  have tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus e one)) ⟶
      row (Syn.shift p) (Syn.shift e) (Syn.shift W) (var 0)) := by
    ipra_enter [hj] with [h,ha] using [subst_least]
    exact checks h ha hj
  refine monic_irreducible_word_of_no_proper_divisor p e W h.andE₂.andE₁ ?_
  exact (tests.allOpen.wk.impE .hyp0).allOpen.wk.impE .hyp0

theorem field (h : Γ ⊢[PRAAx] ring p m H) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ha : Γ ⊢[PRAAx] member p m A) :
    Γ ⊢[PRAAx] valid p (degree p m H A) (lowerWord p m H A) := by
  have s := least_spec h hp ha
  exact .andI (le_congr (.eqRefl _) (test_of_prime hp).eqSymm (le_refl one))
    (.andI s.andE₂.andE₁ (.andI s.andE₂.andE₂.andE₂.andE₁ (irreducible s ha.andE₁)))

#print axioms irreducible
#print axioms field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
