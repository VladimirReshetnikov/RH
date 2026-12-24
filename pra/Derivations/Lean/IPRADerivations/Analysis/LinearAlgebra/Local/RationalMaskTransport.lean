import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMask
import IPRADerivations.Foundations.GeneratedModels.SupportBijection

/-! # Transporting counts of classes across matching labels

Check the two translations only on active matching addresses.
The class test itself supplies the bounds on the images. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory sum_eq_of_bijection supportInverse)
open ModelCompleteness (PRAModel)
open BooleanBits (Bit band_bit band_iff)
open private sum_bits from IPRADerivations.Foundations.GeneratedModels.SupportBijection

variable {M : PRAModel} {x : M.V} {u w : ClassMask} {F G : PTm 2}

theorem keep_bit (u : ClassMask) (i : PTm 1) :
    Bit (inst2 u.keep i (var 0)) ∈ theory M x := by
  rw [keep_at]
  ipra_derive []
  exact band_bit (classBit_cases _ _ _ _ _) (Common.eqb_zero_or_one _ _)

def transports (M : PRAModel) (x : M.V) (u w : ClassMask) (F G : PTm 2) : Prop :=
  ∀ i, (classBit u.E u.e u.d u.D i ≐ one) ∈ theory M x →
    (inst2 u.f i (var 0) ≐ u.b) ∈ theory M x →
    let j := inst2 F i (var 0)
    (classBit w.E w.e w.d w.D j ≐ one) ∈ theory M x ∧
    (inst2 w.f j (var 0) ≐ w.b) ∈ theory M x ∧ (inst2 G j (var 0) ≐ i) ∈ theory M x

theorem transports.support (h : transports M x u w F G)
    (ord : orderData w.E w.e w.d w.D ∈ theory M x) :
    supportInverse M x F G u.keep w.keep (classLimit u.d u.D) (classLimit w.d w.D) (var 0) := by
  intro i _ on
  rw [keep_at] at on
  have bits := ipra_fact [on] => (band_iff (classBit_cases _ _ _ _ _)
    (Common.eqb_zero_or_one _ _)).iffMp on
  obtain ⟨active,hit,back⟩ := h i (ipra_fact [bits] => bits.andE₁)
    (ipra_fact [bits] => Common.eq_of_eqb bits.andE₂)
  refine ⟨ipra_fact [active,ord] => (class_entry ord active).andE₁,?_,back⟩
  rw [keep_at]
  exact ipra_fact [active,hit] => (mul_eq_of_left_one active).eqTrans (eqb_of_eq hit)

theorem count_eq (left : orderData u.E u.e u.d u.D ∈ theory M x)
    (right : orderData w.E w.e w.d w.D ∈ theory M x)
    (f : transports M x u w F G) (g : transports M x w u G F) :
    (u.count ≐ w.count) ∈ theory M x := by
  have a := f.support right
  have b := g.support left
  have p := fun i (_ : lt i (classLimit u.d u.D) ∈ theory M x) => u.keep_bit (M := M) (x := x) i
  have q := fun i (_ : lt i (classLimit w.d w.D) ∈ theory M x) => w.keep_bit (M := M) (x := x) i
  ipra_derive [l := sum_bits p,r := sum_bits q,h := sum_eq_of_bijection F G p q a b]
  exact l.eqTrans (h.eqTrans r.eqSymm)

#print axioms keep_bit
#print axioms transports.support
#print axioms count_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
