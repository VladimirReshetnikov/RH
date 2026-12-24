import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueLayer

/-! # Distribution over the lifts of one residue

A single identity at stride M and multiplier C suffices for a step in
the gcd induction. The identity at p t pays C times the sum at t+jM.
When the terms of positive index vanish, the result is C times the
original value at t. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalNormalForm (wellFormed subst_wellFormed)
open ExpandingResidueOrbit (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x C p M t e : PTm n}

def regular (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (wellFormed (value f (Syn.shift N) (Syn.shift x) (var 0)))
ipra_subst regular [Syn.subst_shift,Syn.shift_subst,subst_value,subst_wellFormed]

def rule (f : PTm 2) (N x C p M : PTm n) : Fm PTm n :=
  .all (value f (Syn.shift N) (Syn.shift x) (Syn.shift p * var 0) ≐
    multiply (natCode (Syn.shift C))
      (ResidueSum.sum f (Syn.shift N) (Syn.shift x) (var 0) (Syn.shift M) (Syn.shift p)))
ipra_subst rule [Syn.subst_shift,Syn.shift_subst,subst_value,subst_multiply,subst_natCode,
  ResidueSum.subst_sum]

def atPrime (f : PTm 2) (N x e p : PTm n) : Fm PTm n :=
  .all (le one (var 0) ⟶ Syn.shift N ≐ Syn.shift p * var 0 ⟶
    rule f (Syn.shift N) (Syn.shift x) (pw (Syn.shift p) (Syn.shift e)) (Syn.shift p) (var 0))
ipra_subst atPrime [Syn.subst_shift,Syn.shift_subst,subst_rule,pw,subst_ap2]

def distributes (f : PTm 2) (N x e : PTm n) : Fm PTm n :=
  .all (Primes.prime (var 0) ⟶ atPrime f (Syn.shift N) (Syn.shift x) (Syn.shift e) (var 0))
ipra_subst distributes [Syn.subst_shift,Syn.shift_subst,Fermat.subst_prime,subst_atPrime]

theorem at_factor (h : Γ ⊢[PRAAx] distributes f N x e) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] le one M) (eq : Γ ⊢[PRAAx] N ≐ p*M) :
    Γ ⊢[PRAAx] rule f N x (pw p e) p M := by
  ipra_elim h at p with [hp] using [distributes,Fermat.subst_prime,subst_atPrime]
    at M with [hm,eq] using [atPrime,subst_rule,pw,subst_ap2]

theorem first_term (h : Γ ⊢[PRAAx] rule f N x C p M)
    (hw : Γ ⊢[PRAAx] regular f N x) (hp : Γ ⊢[PRAAx] le one p)
    (off : Γ ⊢[PRAAx] ResidueSum.vanishes f N x t M p) :
    Γ ⊢[PRAAx] value f N x (p*t) ≐ multiply (natCode C) (value f N x t) := by
  have wf : Γ ⊢[PRAAx] wellFormed (value f N x t) := by
    ipra_elim hw at t using [regular,subst_value,subst_wellFormed]
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) (ResidueSum.sum_first hp wf off))
  ipra_elim h at t using [rule,subst_value,subst_natCode,subst_multiply,ResidueSum.subst_sum]

#print axioms at_factor
#print axioms first_term

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueLayer
