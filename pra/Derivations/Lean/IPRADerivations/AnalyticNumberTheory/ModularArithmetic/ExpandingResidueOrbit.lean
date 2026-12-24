import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResiduePeriod
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalFixedPoint

/-! # Rational values on a multiplicative orbit

A unit acts periodically modulo q. A function on multiples of d modulo dq
which scales by a natural factor C ≥ 2 at each step must vanish there.
Starting the iteration at the first positive power avoids any requirement
that the input rational codes be normal forms. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ExpandingResidueOrbit

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_congr natCode_multiply subst_natCode)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr multiply_associative)
open LeanProofs.IPRA.Analysis.RationalDivision (multiply_recode_left)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.RationalFixedPoint (zero_of_nat_fixed)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (mu)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q d C u x : PTm n} {f : PTm 2}

def value (f : PTm 2) (N x t : PTm n) := inst2 f (rem t N) x
ipra_subst value [subst_inst2,rem,subst_ap2]

def expands (f : PTm 2) (p q d C x : PTm n) : Fm PTm n :=
  .all (gcd (var 0) (Syn.shift q) ≐ one ⟶
    value f (Syn.shift d * Syn.shift q) (Syn.shift x) (Syn.shift p * (Syn.shift d * var 0)) ≐
      multiply (natCode (Syn.shift C)) (value f (Syn.shift d * Syn.shift q) (Syn.shift x) (Syn.shift d * var 0)))
ipra_subst expands [↓Gcd.subst_gcd,subst_value,subst_multiply,subst_natCode,Syn.subst_shift,Syn.shift_subst]

theorem apply_unit (h : Γ ⊢[PRAAx] expands f p q d C x) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] value f (d*q) x (p*(d*u)) ≐ multiply (natCode C) (value f (d*q) x (d*u)) := by
  ipra_elim h at u with [hu] using [expands,↓Gcd.subst_gcd,subst_value,subst_multiply,subst_natCode]

private theorem advance (s : PTm n) (h : Γ ⊢[PRAAx] expands f p q d C x)
    (hpq : Γ ⊢[PRAAx] gcd p q ≐ one) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (ih : Γ ⊢[PRAAx] value f (d*q) x (d*(pw p s*u)) ≐
      multiply (natCode (pw C s)) (value f (d*q) x (d*u))) :
    Γ ⊢[PRAAx] value f (d*q) x (d*(pw p (succ s)*u)) ≐
      multiply (natCode (pw C (succ s))) (value f (d*q) x (d*u)) := by
  have e : Γ ⊢[PRAAx] d*(pw p (succ s)*u) ≐ p*(d*(pw p s*u)) := by
    ipra_lc 𝔞 (d*u) * natEq (pw_succ p s)
  have m := (natCode_multiply (Γ := Γ) C (pw C s)).eqTrans
    (natCode_congr ((mul_comm _ _).eqTrans (pw_succ C s).eqSymm))
  exact ipra_chain [
    congrInst2 f (rem_of_eq (M := d*q) e) (.eqRefl x),
    apply_unit h (ResiduePeriod.iterate_coprime s hpq hu),
    multiply_congr (.eqRefl _) ih,
    ← multiply_associative _ _ _,
    multiply_congr m (.eqRefl _)]

theorem iterate (s : PTm n) (h : Γ ⊢[PRAAx] expands f p q d C x)
    (hpq : Γ ⊢[PRAAx] gcd p q ≐ one) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] value f (d*q) x (d*(pw p (succ s)*u)) ≐
      multiply (natCode (pw C (succ s))) (value f (d*q) x (d*u)) := by
  ipra_induct s using [subst_value,subst_multiply,subst_natCode,pw]
  · have e : Γ ⊢[PRAAx] d*(pw p one*u) ≐ p*(d*u) := by
      ipra_lc 𝔞 (d*u) * natEq (pw_one p)
    exact (congrInst2 f (rem_of_eq e) (.eqRefl x)).eqTrans
      ((apply_unit h hu).eqTrans (multiply_congr (natCode_congr (pw_one C).eqSymm) (.eqRefl _)))
  · ipra_step [ih] with [h,hpq,hu] using [subst_value,subst_multiply,subst_natCode,pw,
      subst_expands,↓Gcd.subst_gcd]
    exact advance _ h hpq hu ih

theorem vanishes_on_units (h : Γ ⊢[PRAAx] expands f p q d C x)
    (hpq : Γ ⊢[PRAAx] gcd p q ≐ one) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le two C) :
    Γ ⊢[PRAAx] value f (d*q) x (d*u) ≐ scalarZero := by
  have back := congrInst2 f (ResiduePeriod.scaled_return d u hpq hq) (.eqRefl x)
  have big := le_trans hc (le_base_pw (Common.one_le_succ (mu p q)))
  exact zero_of_nat_fixed big
    ((back.eqSymm.eqTrans (iterate (mu p q) h hpq hu)).eqTrans (multiply_recode_left _ _).eqSymm)

#print axioms apply_unit
#print axioms iterate
#print axioms vanishes_on_units

end LeanProofs.IPRA.AnalyticNumberTheory.ExpandingResidueOrbit
