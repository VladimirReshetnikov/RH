import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassList
import IPRADerivations.Foundations.FilteredRankBound
import IPRADerivations.Foundations.FiniteGluing

/-! # Retain active classes with a specified value

Number only the addresses that pass both the class test and
the value test. No assumption is made about inactive addresses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BooleanBits (band_bit band_iff)
open FilteredEnumeration (rank sel rank_cap rank_lt_size sel_rank sel_spec)

structure ClassMask where
  E : PTm 1
  e : PTm 1
  d : PTm 1
  D : PTm 1
  f : PTm 2
  b : PTm 1

namespace ClassMask

def keep (u : ClassMask) : PTm 2 :=
  let up (t : PTm 1) := inst1 t (var 1)
  classBit (up u.E) (up u.e) (up u.d) (up u.D) (var 0) * eqb u.f (up u.b)

theorem keep_at (u : ClassMask) (a : PTm 1) :
    inst2 u.keep a (var 0) =
      classBit u.E u.e u.d u.D a * eqb (inst2 u.f a (var 0)) u.b := by
  simp only [keep,inst2,PTm.subst_mul,subst_classBit,subst_eqb,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

def position (u : ClassMask) (a : PTm 1) := rank u.keep a (var 0)
def count (u : ClassMask) := u.position (classLimit u.d u.D)
def address (u : ClassMask) (p : PTm 1) := sel u.keep p (classLimit u.d u.D) (var 0)

variable {Γ : List (Fm PTm 1)} {u : ClassMask} {v t a k r z : PTm 1}

theorem count_bound (u : ClassMask) : Γ ⊢[PRAAx] le u.count (classLimit u.d u.D) :=
  rank_cap _ _ _

theorem position_spec (ord : Γ ⊢[PRAAx] orderData u.E u.e u.d u.D)
    (on : Γ ⊢[PRAAx] classBit u.E u.e u.d u.D a ≐ one)
    (hit : Γ ⊢[PRAAx] inst2 u.f a (var 0) ≐ u.b) :
    Γ ⊢[PRAAx] lt (u.position a) u.count ⋏ (u.address (u.position a) ≐ a) := by
  have bound := (class_entry ord on).andE₁
  have eq : Γ ⊢[PRAAx] inst2 u.keep a (var 0) ≐ one := by
    rw [keep_at]
    exact (mul_eq_of_left_one on).eqTrans (eqb_of_eq hit)
  have nz : Γ ⊢[PRAAx] neg (inst2 u.keep a (var 0) ≐ zero) :=
    .impI (succ_ne_zero (eq.wk.eqSymm.eqTrans Prf.hyp0))
  exact .andI (rank_lt_size u.keep bound nz) (sel_rank u.keep bound nz)

theorem address_spec (hk : Γ ⊢[PRAAx] lt k u.count) :
    Γ ⊢[PRAAx] (classBit u.E u.e u.d u.D (u.address k) ≐ one) ⋏
      (inst2 u.f (u.address k) (var 0) ≐ u.b) ⋏ (u.position (u.address k) ≐ k) := by
  ipra_rcases sel_spec u.keep hk as ⟨_,nz,pos⟩
  change Γ ⊢[PRAAx] neg (inst2 u.keep (u.address k) (var 0) ≐ zero) at nz
  rw [keep_at] at nz
  have bit := classBit_cases (Γ := Γ) u.E u.e u.d u.D (u.address k)
  have test := Common.eqb_zero_or_one (Γ := Γ) (inst2 u.f (u.address k) (var 0)) u.b
  have h := (band_iff bit test).iffMp (FiniteGluing.one_of_ne (band_bit bit test) nz)
  exact ipra_and [h.andE₁,Common.eq_of_eqb h.andE₂,pos]

#print axioms keep_at
#print axioms count_bound
#print axioms position_spec
#print axioms address_spec

end ClassMask

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
