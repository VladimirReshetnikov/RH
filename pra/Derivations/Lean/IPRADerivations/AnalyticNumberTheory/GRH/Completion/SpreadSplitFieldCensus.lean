import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldCount

/-! A closed iPRA census for the actual bounded program. For
every prime p and positive degree d it selects exactly φ(p^d−1)/d
words, each defining a field generated multiplicatively by X. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive

open_ipra exports
open WordField (evaluation valid generator subst_valid subst_generator)
open Totient (totBody inst2_tot phi)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedCount (p d : PTm n) :=
  let H := firstMonicIrreducibleWord p d
  count evaluation (pw p d) (WordField.size p d) (WordField.args p d H (WordField.maximal p d H))

def selected (p d w : PTm n) :=
  let H := firstMonicIrreducibleWord p d
  accepted p d H (WordField.maximal p d H) w

theorem census_at {p d : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] phi (WordField.size p d) ≐ d * selectedCount p d ⋏
      selectedCount p d ≐ quo (phi (WordField.size p d)) d := by
  have h := WordField.first_valid hp hd
  have t := word_count h (WordField.cyclic h)
  exact .andI t (Division.quo_eq_mul (Common.pos_of_one_le hd) t).eqSymm

theorem primitive_at {p d w : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] selected p d w) :
    Γ ⊢[PRAAx] WordField.OrbitRead.primitive p d w :=
  let h := WordField.first_valid hp hd
  (accepted_primitive h (WordField.cyclic h) hw).andE₁

def census : Fm PTm 0 :=
  Fm.all (Fm.all (Primes.prime (var 1) ⟶ le one (var 0) ⟶
    (phi (WordField.size (var 1) (var 0)) ≐ var 0 * selectedCount (var 1) (var 0) ⋏
      selectedCount (var 1) (var 0) ≐ quo (phi (WordField.size (var 1) (var 0))) (var 0)) ⋏
    Fm.all (selected (var 2) (var 1) (var 0) ⟶ WordField.OrbitRead.primitive (var 2) (var 1) (var 0))))

theorem census_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] census := by
  unfold census
  ipra_enter [hp,hd]
  refine .andI (census_at hp hd) ?_
  ipra_enter [hw] with [hp,hd]
  exact primitive_at hp hd hw

#print axioms census_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive
