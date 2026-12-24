import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowBox

/-! # Accepting each occupied class row at exactly its true size

The grade of an address comes from division by a fixed stride. Check
it against the intrinsic relative size, so that a retained row can
be recovered from just its class address and word. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit band_iff)
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v t i k z : PTm n}

def rawBit (E e d D v z : PTm n) :=
  let i := rawClass e d D v z
  let k := rawWord e d D v z
  classRow E e d D v i k * eqb (rawSize e d D v z) (classSize E e d D v i k)

ipra_subst rawBit [subst_rawClass,subst_rawWord,subst_classRow,subst_eqb,subst_rawSize,subst_classSize]

theorem rawBit_cases (E e d D v z : PTm n) :
    Γ ⊢[PRAAx] Bit (rawBit E e d D v z) :=
  band_bit (classRow_cases _ _ _ _ _ _ _) (Common.eqb_zero_or_one _ _)

theorem raw_entry (h : Γ ⊢[PRAAx] rawBit E e d D v z ≐ one) :
    let i := rawClass e d D v z
    let k := rawWord e d D v z
    Γ ⊢[PRAAx] (classRow E e d D v i k ≐ one) ⋏
      (rawSize e d D v z ≐ classSize E e d D v i k) ⋏ (rowPosition E e d D v i k ≐ z) := by
  intro i k
  have r := (band_iff (classRow_cases E e d D v i k)
    (Common.eqb_zero_or_one (rawSize e d D v z) (classSize E e d D v i k))).iffMp h
  have eq := Common.eq_of_eqb r.andE₂
  refine .andI r.andE₁ (.andI eq ?_)
  unfold rowPosition
  ipra_rw [← eq] using [GradedBox.subst_pack]
  exact GradedBox.pack_unpack _ _ _

theorem raw_position {Δ : List (Fm PTm 1)} {E e d D v i k : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData E e d D)
    (h : Δ ⊢[PRAAx] classRow E e d D v i k ≐ one) :
    Δ ⊢[PRAAx] rawBit E e d D v (rowPosition E e d D v i k) ≐ one := by
  ipra_rcases row_position ord h as ⟨_,hs,hi,hk⟩
  dsimp only [rawBit]
  ipra_rw [hi,hk,hs] using [subst_classRow,subst_classSize,subst_eqb]
  exact BoundedFormulas.and_both h (eqb_of_eq (.eqRefl _))

#print axioms subst_rawBit
#print axioms rawBit_cases
#print axioms raw_entry
#print axioms raw_position

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
