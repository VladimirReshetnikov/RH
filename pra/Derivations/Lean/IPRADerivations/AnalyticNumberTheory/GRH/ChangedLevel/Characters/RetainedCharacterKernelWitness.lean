import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterDescent

/-! Bounded reflection exposes an actual nonzero exponent in a proper
reduction kernel of the selected retained primitive packet. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterKernelWitness

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst bounded_decidable)
open GeneratedExponentTables (count)
open RetainedCharacterDescent (selected_kernel_nontrivial)
open RetainedCharacterReductionKernel (kernelTrivial)
open RetainedCharacterUnitExponent (exponent subst_exponent)
open RetainedPrimitivePacket (conductor primitiveOrdinal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def witnessSyntax (Q o m : PTm n) : BFm (n+1) :=
  .and (.eq (gcd (var 0) (Syn.shift Q)) one)
    (.and (.eq (rem (var 0) (Syn.shift m)) (rem one (Syn.shift m)))
      (.not (.eq (exponent (Syn.shift Q) (Syn.shift o) (var 0)) zero)))

def kernelWitness (Q o m : PTm n) : Fm PTm n := formula (.ex Q (witnessSyntax Q o m))

theorem subst_kernelWitness {k : ℕ} (σ : Fin n → PTm k) (Q o m : PTm n) :
    (kernelWitness Q o m).subst σ =
      kernelWitness (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ m) := by
  simp only [kernelWitness, ← formula_subst, witnessSyntax, BFm.subst, subst_gcd', subst_exponent,
    rem, subst_ap2, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst,
    one, PTm.subst_succ, PTm.subst_zero]

theorem witness_intro (Q o m u : PTm n)
    (hl : Γ ⊢[PRAAx] lt u Q) (hu : Γ ⊢[PRAAx] gcd u Q ≐ one)
    (hr : Γ ⊢[PRAAx] rem u m ≐ rem one m) (he : Γ ⊢[PRAAx] neg (exponent Q o u ≐ zero)) :
    Γ ⊢[PRAAx] kernelWitness Q o m := by
  refine .exI u ?_
  simpa only [formula, witnessSyntax, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_imp, Fm.subst_bot,
    subst_lt, subst_gcd', subst_exponent, rem, subst_ap2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, one, PTm.subst_succ, PTm.subst_zero] using
      Prf.andI hl (.andI hu (.andI hr he))

theorem witness_of_nontrivial (Q o m : PTm n) (hne : Γ ⊢[PRAAx] neg (kernelTrivial Q o m)) :
    Γ ⊢[PRAAx] kernelWitness Q o m := by
  have decide : Γ ⊢[PRAAx] kernelWitness Q o m ⋎ neg (kernelWitness Q o m) := by
    simpa only [kernelWitness, Fm.subst_id] using
      bounded_decidable (Γ := Γ) (BFm.ex Q (witnessSyntax Q o m)) (var : Fin n → PTm n)
  refine .orE decide Prf.hyp0 ?_
  ipra_branch noWitness with [hne]
  refine .botE _ (hne.impE ?_)
  ipra_enter [hl, hu, hr] with [noWitness] using [kernelTrivial, subst_kernelWitness, rem, subst_ap2]
  let sh (r : PTm n) := Syn.shift r
  refine .orE (eq_or_ne (exponent (sh Q) (sh o) (var 0)) zero) Prf.hyp0 ?_
  ipra_branch he with [noWitness, hl, hu, hr]
  exact .botE _ (noWitness.impE (witness_intro (sh Q) (sh o) (sh m) (var 0) hl hu hr he))

/-- Every proper divisor of the selected primitive modulus has a unit
in its reduction kernel whose original retained exponent is nonzero. -/
theorem selected_kernel_witness (Q target m : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt target (count Q))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmq : Γ ⊢[PRAAx] dvd m (conductor Q target)) (hproper : Γ ⊢[PRAAx] lt m (conductor Q target)) :
    Γ ⊢[PRAAx] kernelWitness (conductor Q target) (primitiveOrdinal Q target) m :=
  witness_of_nontrivial _ _ _ (selected_kernel_nontrivial Q target m hQ ho hm hmq hproper)

#print axioms selected_kernel_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterKernelWitness
