import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantDual

/-! Remove a discriminant factor from a denominator. If Δx and
Px are integral with gcd(Δ,P) = 1, then x is integral. This will
be used for x = p² G and any available p-power denominator of G. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoprimeClearing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qmul qmul_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborDiscriminantScalar (factor correction integer_signed combine)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open SpreadNeighborClearing (clear)
open SpreadNeighborIntegral (integer)
open SpreadNeighborIntegralProduct (multiply add)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {a b Δ P p : PTm n}

theorem replace (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] integer a) :
    Γ ⊢[PRAAx] integer b := by
  ipra_rw [e.eqSymm] using [SpreadNeighborIntegral.subst_integer]
  exact h

theorem cancel (hp : Γ ⊢[PRAAx] le two P) (hc : Γ ⊢[PRAAx] coprime Δ P)
    (ha : Γ ⊢[PRAAx] canonical a) (h : Γ ⊢[PRAAx] integer (qmul (signed Δ zero) a))
    (g : Γ ⊢[PRAAx] integer (qmul (signed P zero) a)) :
    Γ ⊢[PRAAx] integer a := by
  have e := commute_nested (Γ := Γ) (correction Δ P) (signed P zero) a
  exact replace (combine hp hc ha) (add (multiply (integer_signed _ _) h)
    (replace e (multiply (integer_signed _ _) g)))

theorem reduce (x D : PTm n) (hp : Γ ⊢[PRAAx] le two P) (hc : Γ ⊢[PRAAx] coprime Δ P)
    (h : Γ ⊢[PRAAx] integer (qmul (signed Δ zero) (clear x D)))
    (g : Γ ⊢[PRAAx] integer (clear x P)) :
    Γ ⊢[PRAAx] integer (clear x D) := by
  refine cancel hp hc (qmul_canonical _ _) h ?_
  have e := (qmul_congr (qmul_commutative (Γ := Γ) x (signed P zero))
    (.eqRefl (signed D zero))).eqTrans (qmul_associative _ _ _)
  exact replace e (multiply g (integer_signed _ _))

theorem powers (k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (good : Γ ⊢[PRAAx] neg (rem Δ p ≐ zero)) :
    Γ ⊢[PRAAx] le two (pw p (succ k)) ⋏ coprime Δ (pw p (succ k)) := by
  have hc : Γ ⊢[PRAAx] coprime Δ p := (SpreadNeighborNormalize.unit_pivot hp good).andE₁
  have hd : Γ ⊢[PRAAx] Δ ≐ succ (pred Δ) := by
    ipra_rcases zero_or_succ Δ as z | h with [good]
    · exact .botE _ (good.impE ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)))
    exact h
  have ht := hp.andE₁
  ipra_induct k using [subst_coprime]
  · ipra_rw [pw_succ,pw_zero,one_mul] using [subst_coprime]
    exact .andI ht hc
  · ipra_step [ih] with [hd,ht,hc] using [subst_coprime]
    ipra_rw [pw_succ] using [subst_coprime]
    exact .andI (by ipra_le! with [ih.andE₁,ht]) (coprime_mul hd ih.andE₂ hc)

#print axioms reduce
#print axioms powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoprimeClearing
