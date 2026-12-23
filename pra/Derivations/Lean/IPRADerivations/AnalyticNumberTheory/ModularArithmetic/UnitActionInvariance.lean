import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPermutation
import IPRADerivations.Core.InductTactics

/-! # Invariance along powers of a modular unit

One equality at each index of the reduced residue list suffices for
all iterates. The induction fixes the starting index and the table,
so the induction formula is a single equality of entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open LeanProofs.IPRA.Gcd (subst_gcd)
open Totient (phi totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Carry coprimality through one bound variable without unfolding the gcd algorithm. -/
theorem shift_coprime {a D : PTm n} (cop : Γ ⊢[PRAAx] gcd a D ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift a) (Syn.shift D) ≐ one := by
  simpa only [Fm.shift,Fm.subst_eq,Syn.shift,subst_gcd,one,PTm.subst_succ,PTm.subst_zero]
    using cop.shift

theorem unit_action_one {D s : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (unitAction D one) s ≐ s := by
  have e := (rem_of_eq (M := D) (one_mul (label D s))).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le hD) (below _ _ hs)).andE₂
  exact (unit_action_at D one s hs).eqTrans
    ((congrAp2 (sumF (sgB totBody)) e (.eqRefl _)).eqTrans (rank_label _ _ hD hs))

theorem unit_action_of_coprime {D a s : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] lt (entry (unitAction D a) s) (phi D) ⋏
      label D (entry (unitAction D a) s) ≐ rem (a * label D s) D := by
  have pos := Common.pos_of_one_le hD
  have e : Γ ⊢[PRAAx] pw a (phi D) ≐ a * pw a (pred (phi D)) :=
    (congrAp2 powF (Order.phi_pos pos) (.eqRefl a)).eqTrans
      ((pw_succ a _).eqTrans (mul_comm _ _))
  exact unit_action_label D a _ s hD ((rem_of_eq e.eqSymm).eqTrans (Euler.euler_at cop pos)) hs

/-- After reading the image of s under a, use any congruent
representative c of b*a for the composite action. -/
theorem unit_action_compose {D s t a b c : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] lt s (phi D))
    (image : Γ ⊢[PRAAx] lt t (phi D) ⋏ label D t ≐ rem (a * label D s) D)
    (product : Γ ⊢[PRAAx] rem (b*a) D ≐ rem c D) :
    Γ ⊢[PRAAx] entry (unitAction D b) t ≐ entry (unitAction D c) s := by
  have pos := Common.pos_of_one_le hD
  have e : Γ ⊢[PRAAx] rem (b * label D t) D ≐ rem (c * label D s) D := by
    refine (Division.rem_mul_congr_all (.eqRefl _)
      ((rem_of_eq image.andE₂).eqTrans (Division.rem_idempotent pos))).eqTrans ?_
    exact (rem_of_eq (mul_assoc _ _ _).eqSymm).eqTrans (Division.rem_mul_congr_all product (.eqRefl _))
  exact (unit_action_at D b t image.andE₁).eqTrans
    ((congrAp2 (sumF (sgB totBody)) e (.eqRefl _)).eqTrans (unit_action_at D c s hs).eqSymm)

def invariantUnder (D a M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift D)) ⟶
    entry (Syn.shift M) (entry (unitAction (Syn.shift D) (Syn.shift a)) (var 0)) ≐
      entry (Syn.shift M) (var 0))

ipra_subst invariantUnder [subst_entry,subst_unitAction,phi,subst_ap2,Syn.subst_shift,Syn.shift_subst]

theorem invariant_at {D a M s : PTm n}
    (fixed : Γ ⊢[PRAAx] invariantUnder D a M) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry M (entry (unitAction D a) s) ≐ entry M s := by
  ipra_elim fixed at s with [hs] using [invariantUnder,subst_entry,subst_unitAction,phi,subst_ap2]

theorem invariant_power {D a M s : PTm n} (i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (fixed : Γ ⊢[PRAAx] invariantUnder D a M) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry M (entry (unitAction D (pw a i)) s) ≐ entry M s := by
  ipra_induct i using [subst_entry,subst_unitAction,pw]
  · ipra_rw [pw_zero,unit_action_one hD hs] using [subst_entry,subst_unitAction]
  · ipra_step [ih] with [hD,fixed,hs] using [subst_entry,subst_unitAction,pw,
      subst_invariantUnder,phi,subst_ap2]
    ipra_scope j sh Δ shifting [a,D]
    have image := unit_action_of_coprime hD (coprime_pow_left (shift_coprime cop).wk j) hs
    have prod := rem_of_eq (Γ := Δ) (M := D') ((mul_comm a' (pw a' j)).eqTrans (pw_succ a' j).eqSymm)
    have step := unit_action_compose hD hs image prod
    exact (entry_congr (.eqRefl _) step.eqSymm).eqTrans ((invariant_at fixed image.andE₁).eqTrans ih)

#print axioms shift_coprime
#print axioms unit_action_one
#print axioms unit_action_of_coprime
#print axioms unit_action_compose
#print axioms invariant_at
#print axioms invariant_power

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
