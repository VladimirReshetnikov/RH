import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ResidueFibers
import IPRADerivations.Algebra.FiniteFields.Words.NormResidue

/-! # Primitive Ramanujan weights cancel on each norm fiber

For a generator g of a degree d > 1 extension and an arbitrary y, sum
C_{p^d−1}(i) over exponents i with Norm(g^i) = y. The same cancellation
applies to the powers of any element with proper order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open GRH.WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H g a t : PTm n}

theorem power_residues (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] residueFibers powers (size p d) (order p d H a) (args p d H a) := by
  unfold residueFibers sameFiber
  ipra_enter [_hi,_hj] with [h,ha] using [subst_size,subst_order,subst_args,
    subst_inst2,subst_valid,subst_member]
  exact (Common.congrEqb (powers_at _ _ _ _ _) (powers_at _ _ _ _ _)).eqTrans (power_test h ha _ _)

theorem power_fiber (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (e : Γ ⊢[PRAAx] size p d ≐ t * order p d H a) (ht : Γ ⊢[PRAAx] le two t) (y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (fiber powers (size p d) (args p d H a) y) (ZT.ofNat zero) :=
  fiber_zero (Common.pos_of_one_le (size_pos h)) e ht (power_residues h ha) y

def normArgs (p d H g : PTm n) := args p d H (fieldNorm p d H g)

ipra_subst normArgs [subst_args,subst_fieldNorm]

theorem norm_term (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fiberTerms powers).val i (pairT (pairT y (normArgs p d H g)) (size p d)))
      (ZT.ofNat (eqb (fieldNorm p d H (power p d H g i)) y) * samples.val i (size p d)) := by
  have k := (powers_at p d H (fieldNorm p d H g) i).eqTrans (norm_power h hg.andE₁.andE₁ i).eqSymm
  apply ZT.derive
  unfold normArgs
  rw [ZT.toZ_eq (fiber_term _ _ _ _ _),ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,
    ZT.toZ_ofNat,natEq (Common.congrEqb k (.eqRefl y))]

theorem norm_fiber (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hd : Γ ⊢[PRAAx] le two d) (y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (fiber powers (size p d) (normArgs p d H g) y) (ZT.ofNat zero) :=
  power_fiber h (power_mem h hg.andE₁ (normIndex p d))
    ((normIndex_size h).eqTrans (congrMul (.eqRefl _) (norm_generator_order h hg).eqSymm))
    (le_trans hd (normIndex_lower (pos h) d)) y

#print axioms power_fiber
#print axioms norm_term
#print axioms norm_fiber

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
