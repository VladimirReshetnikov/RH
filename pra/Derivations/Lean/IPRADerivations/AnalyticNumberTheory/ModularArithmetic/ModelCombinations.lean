import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Residues at a point of a PRA model. An internally bounded sum may have
nonstandard length. Bounded search still names a failed summand test by a term,
so the point need not generate the model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open GRH (rem_add_congr rem_mul_congr rem_sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_reduced_zero (f : PTm 2) (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift y)) (Syn.shift q) ≐ zero)) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N y) q ≐ zero := by
  have triv : Γ ⊢[PRAAx] ap2 (sumF zero) N zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [_hi]
    rw [SumTactics.inst2_zero]
    exact .eqRefl zero
  refine .eqTrans ?_ ((congrAp2 remF triv (.eqRefl q)).eqTrans (rem_zero _))
  apply rem_sum_congr f zero _ _ _ (Common.pos_of_one_le hq)
  ipra_enter [hi]
  rw [SumTactics.inst2_zero]
  exact (hz.allOpen.wk.impE hi).eqTrans (rem_zero _).eqSymm

variable {M : PRAModel} {x : M.V}

theorem sum_vanishes (f : PTm 2) (q N y : PTm 1)
    (hq : le one q ∈ theory M x)
    (hz : ∀ i : PTm 1, lt i N ∈ theory M x → (rem (inst2 f i y) q ≐ zero) ∈ theory M x) :
    (rem (ap2 (sumF f) N y) q ≐ zero) ∈ theory M x := by
  have allZero := bounded M x
    (rem (inst2 f (var 0) (Syn.shift y)) (Syn.shift q) ≐ zero) trivial N
  simp only [Fm.subst_eq, rem, subst_ap2, subst_inst2, PTm.subst_zero, Syn.subst_inst_shift,
    Syn.subst_var, Syn.inst_zero] at allZero
  exact of_derivation (ipra_uses [hq, allZero hz]) (sum_reduced_zero f q N y Prf.hyp0 Prf.hyp1)

/-- Close a family of terms under equality of residues, linear combinations
and internally bounded sums. Summands can have different justifications. -/
inductive Combination (Ω : Set (Fm PTm 1)) (q : PTm 1) (P : PTm 1 → Prop) : PTm 1 → Prop where
  | generator {z : PTm 1} (hz : P z) : Combination Ω q P z
  | origin : Combination Ω q P zero
  | congr {z a : PTm 1} (eq : (rem z q ≐ rem a q) ∈ Ω)
      (ha : Combination Ω q P a) : Combination Ω q P z
  | scale {a : PTm 1} (b : PTm 1) (ha : Combination Ω q P a) : Combination Ω q P (b*a)
  | add {a b : PTm 1} (ha : Combination Ω q P a) (hb : Combination Ω q P b) :
      Combination Ω q P (a+b)
  | sum (f : PTm 2) (N y : PTm 1)
      (h : ∀ j : PTm 1, lt j N ∈ Ω → Combination Ω q P (inst2 f j y)) :
      Combination Ω q P (ap2 (sumF f) N y)

variable {q z : PTm 1} {P : PTm 1 → Prop}

theorem zero_residue (q : PTm 1) (hz : (z ≐ zero) ∈ theory M x) :
    (rem z q ≐ zero) ∈ theory M x :=
  of_derivation (ipra_uses [hz]) ((congrAp2 remF Prf.hyp0 (.eqRefl q)).eqTrans (rem_zero _))

theorem Combination.vanishes (h : Combination (theory M x) q P z) (hq : le one q ∈ theory M x)
    (allZero : ∀ a, P a → (rem a q ≐ zero) ∈ theory M x) :
    (rem z q ≐ zero) ∈ theory M x := by
  induction h with
  | generator hz => exact allZero _ hz
  | origin => exact of_derivation .nil (rem_zero _)
  | congr eq _ ih => exact of_derivation (ipra_uses [eq, ih]) (Prf.hyp0.eqTrans Prf.hyp1)
  | scale b _ ih =>
    refine of_derivation (ipra_uses [hq, ih]) ?_
    refine (rem_mul_congr (Common.pos_of_one_le Prf.hyp0) (.eqRefl (rem b q))
      (Prf.hyp1.eqTrans (rem_zero _).eqSymm)).eqTrans ?_
    exact (congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _)
  | add _ _ ia ib =>
    refine of_derivation (ipra_uses [hq, ia, ib]) ?_
    refine (rem_add_congr (Common.pos_of_one_le Prf.hyp0)
      (Prf.hyp1.eqTrans (rem_zero _).eqSymm) (Prf.hyp2.eqTrans (rem_zero _).eqSymm)).eqTrans ?_
    exact (congrAp2 remF (zero_add _) (.eqRefl _)).eqTrans (rem_zero _)
  | sum f N y _ ih => exact sum_vanishes f q N y hq ih

theorem Combination.live_generator (h : Combination (theory M x) q P z)
    (hq : le one q ∈ theory M x) (live : (rem z q ≐ zero) ∉ theory M x) :
    ∃ a, P a ∧ (rem a q ≐ zero) ∉ theory M x := by
  by_contra! none
  exact live (h.vanishes hq none)

#print axioms sum_reduced_zero
#print axioms sum_vanishes
#print axioms zero_residue
#print axioms Combination.vanishes
#print axioms Combination.live_generator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
