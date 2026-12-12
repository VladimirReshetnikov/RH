import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRelation

/-! Propagate the first m integral powers by a single monic recurrence
of degree m. In particular the index loss used for the finite norm
test does not depend on how far the power sequence is continued. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRecurrence

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedCompanion (companion integral_companion unit integral_unit)
open TerminalIndexedOrbit (basis integral vector)
open TerminalIndexedRelation (relation action initial)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalIndex (repetitions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (p F m G S v C : PTm n) (a : ZT n) :=
  let f := rows F m
  let g := rows G m
  coefficients p C m ⋏ TerminalIndexedOrbit.initial p f g m S a.pos a.neg v ⋏
    relation p f g m S a.pos a.neg v C

theorem all_powers (p F m G S v C : PTm n) (a : ZT n) (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m G S v C a) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p
      (vector p (rows F m) (rows G m) m S a.pos a.neg v j) m := by
  let f := rows F m
  let g := rows G m
  let B := basis p f g m S a.pos a.neg v
  have len := sequence_length (Γ := Γ) TerminalCrossScalar.body m F
  unfold test at h
  ipra_rcases h as ⟨hc,early,recurs⟩
  exact TerminalIndexedBasis.all_powers p f g m S a.pos a.neg v B (companion C m) (unit m) j
    hp hm len (shaped F m) (integral _ _ _ _ _ _ _ _ early) (integral_companion p C m hp hc)
    (integral_unit p m hp) (initial p f g m S a.pos a.neg v)
    (action p f g m S a.pos a.neg v C hp len (shaped F m) recurs)

theorem digits (p F m G S v C : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m G S v C a) :
    Γ ⊢[PRAAx] TerminalIndexedPrice.digits p F m G S v a :=
  all_powers p F m G S v C a (repetitions m v) hp hm h

#print axioms all_powers
#print axioms digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRecurrence
