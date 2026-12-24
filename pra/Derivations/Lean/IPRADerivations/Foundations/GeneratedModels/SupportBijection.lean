import IPRADerivations.Combinatorics.FiniteBijection
import IPRADerivations.Foundations.BooleanBits
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # Counting a bijection between supports

It suffices to check the two maps at named indices. Neither bound needs
to be standard, and both maps may behave arbitrarily off the supports. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteBijection (mapsAll retAll' inst2_sgB finite_bijection)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open BooleanBits (Bit)
open ModelCompleteness (PRAModel)
open TermHull (bounded_iff)

/-- On the support of P, the map F lands in the support of Q and G undoes F. -/
def supportInverse (M : PRAModel) (x : M.V) (F G P Q : PTm 2) (B D z : PTm 1) : Prop :=
  ∀ i, lt i B ∈ theory M x → (inst2 P i z ≐ one) ∈ theory M x →
    lt (inst2 F i z) D ∈ theory M x ∧
    (inst2 Q (inst2 F i z) z ≐ one) ∈ theory M x ∧
    (inst2 G (inst2 F i z) z ≐ i) ∈ theory M x

variable {M : PRAModel} {x : M.V} {P Q F G : PTm 2} {B D z : PTm 1}

private theorem sg_of_bit {a : PTm 1} (h : Bit a ∈ theory M x) :
    (sg a ≐ a) ∈ theory M x := by
  rcases mem_or_iff.mp h with off | on
  · exact ipra_fact [off] => (BoundedFormulas.sg_of_zero off).eqTrans off.eqSymm
  · exact ipra_fact [on] => (BoundedFormulas.sg_of_pos (c := zero) on).eqTrans on.eqSymm

private theorem sum_bits (bits : ∀ i, lt i B ∈ theory M x → Bit (inst2 P i z) ∈ theory M x) :
    (ap2 (sumF (sg P)) B z ≐ ap2 (sumF P) B z) ∈ theory M x := by
  refine sum_eq_model (sg P) P B z z ?_
  intro i hi
  rw [inst2_sgB]
  exact sg_of_bit (bits i hi)

private theorem maps_on_support (h : supportInverse M x F G P Q B D z)
    (bits : ∀ i, lt i B ∈ theory M x → Bit (inst2 P i z) ∈ theory M x) :
    mapsAll F P Q B D z ∈ theory M x ∧ retAll' F G P B z ∈ theory M x := by
  have hit : ∀ i, lt i B ∈ theory M x → (sg (inst2 P i z) ≐ one) ∈ theory M x →
      ((sg (inst2 Q (inst2 F i z) z) ≐ one) ∈ theory M x ∧ lt (inst2 F i z) D ∈ theory M x) ∧
        (inst2 G (inst2 F i z) z ≐ i) ∈ theory M x := by
    intro i hi active
    obtain ⟨fit,on,back⟩ := h i hi (ipra_fact [e := sg_of_bit (bits i hi), active] =>
      e.eqSymm.eqTrans active)
    exact ⟨⟨ipra_fact [on] => BoundedFormulas.sg_of_pos (c := zero) on, fit⟩, back⟩
  constructor
  · rw [mapsAll, bounded_iff M x]
    case q => exact ⟨trivial,trivial,trivial⟩
    simp only [Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_lt,sg,Signum.sg,one,
      PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_inst2,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift,mem_imp_iff,mem_and_iff]
    exact fun i hi on => (hit i hi on).1
  · rw [retAll', bounded_iff M x]
    case q => exact ⟨trivial,trivial⟩
    simp only [Fm.subst_imp,Fm.subst_eq,sg,Signum.sg,one,PTm.subst_monus,
      PTm.subst_succ,PTm.subst_zero,subst_inst2,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift,mem_imp_iff]
    exact fun i hi on => (hit i hi on).2

theorem sum_eq_of_bijection (F G : PTm 2)
    (pbit : ∀ i, lt i B ∈ theory M x → Bit (inst2 P i z) ∈ theory M x)
    (qbit : ∀ j, lt j D ∈ theory M x → Bit (inst2 Q j z) ∈ theory M x)
    (fwd : supportInverse M x F G P Q B D z)
    (rev : supportInverse M x G F Q P D B z) :
    (ap2 (sumF P) B z ≐ ap2 (sumF Q) D z) ∈ theory M x := by
  obtain ⟨a,c⟩ := maps_on_support fwd pbit
  obtain ⟨b,d⟩ := maps_on_support rev qbit
  ipra_derive [a,b,c,d,l := sum_bits pbit,r := sum_bits qbit]
  exact l.eqSymm.eqTrans ((finite_bijection F G P Q a b c d).eqTrans r)

#print axioms sum_eq_of_bijection

end LeanProofs.IPRA.Foundations.GeneratedModels
