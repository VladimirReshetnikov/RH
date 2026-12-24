import IPRADerivations.Foundations.NaturalMinimum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedSupport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalZeroNorm

/-! # Counting selected nonzero columns with a norm cutoff

Two inclusive comparisons retain the interval 0 < norm ≤ t.
On selected integral columns the lower cutoff excludes exactly zero.
This characterization also covers a zero upper cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BooleanBits (Bit band_bit band_iff bnot bnot_bit zero_of_bnot)
open BoundedFormulas (and_both not_of_zero clash)
open NaturalMinimum (choose subst_choose)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalColumnSearch (read index count)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {R H t q : PTm n}

def orbitBit (E e d D C t X : PTm n) :=
  let a := norm E d X
  selectedBit E e d D C X * (choose a t * bnot (choose a zero))

ipra_subst orbitBit [subst_selectedBit,subst_choose,subst_norm,bnot]

theorem orbitBit_cases (E e d D C t X : PTm n) :
    Γ ⊢[PRAAx] Bit (orbitBit E e d D C t X) :=
  band_bit (selectedBit_cases E e d D C X)
    (band_bit (Common.eqb_zero_or_one _ _) (bnot_bit (Common.eqb_zero_or_one _ _)))

theorem orbitBit_spec (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] orbitBit E e d D C t X ≐ one) :
    Γ ⊢[PRAAx] selected E e d D C X ⋏ le (norm E d X) t ⋏ neg (vecZero X d) := by
  have a : Γ ⊢[PRAAx] Bit (choose (norm E d X) t) := Common.eqb_zero_or_one _ _
  have b : Γ ⊢[PRAAx] Bit (choose (norm E d X) zero) := Common.eqb_zero_or_one _ _
  have ok := (band_iff (selectedBit_cases E e d D C X) (band_bit a (bnot_bit b))).iffMp h
  have r := (band_iff a (bnot_bit b)).iffMp ok.andE₂
  have off := zero_of_bnot b r.andE₂
  refine .andI (selected_of_bit ok.andE₁) (.andI (Common.eq_of_eqb r.andE₁) (.impI ?_))
  have z := norm_of_zero base.wk ix.wk hd.wk Prf.hyp0
  exact clash _ off.wk (eqb_of_eq ((monus_zero _).eqTrans z))

theorem orbitBit_of_selected (s : Γ ⊢[PRAAx] selected E e d D C X)
    (h : Γ ⊢[PRAAx] le (norm E d X) t) (live : Γ ⊢[PRAAx] neg (vecZero X d)) :
    Γ ⊢[PRAAx] orbitBit E e d D C t X ≐ one := by
  have nz := OrderTactics.ne_zero_of_one_le (balanced_norm_pos live s.andE₁)
  exact and_both (bit_of_selected s) (and_both (eqb_of_eq h) (not_of_zero
    (eqb_of_ne (.impI (nz.wk.impE ((monus_zero _).eqSymm.eqTrans Prf.hyp0))))))

theorem orbitBit_box (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] orbitBit E e d D C t X ≐ one)
    (ht : Γ ⊢[PRAAx] le t (pw R d)) (wide : Γ ⊢[PRAAx] le (C * R) H) :
    let k := index X d H
    Γ ⊢[PRAAx] lt k (count d H) ⋏ matEq (read d H k) X d one := by
  ipra_rcases orbitBit_spec base ix hd h as ⟨s,cap,_⟩
  exact selected_box hd ix s cap ht wide

#print axioms subst_orbitBit
#print axioms orbitBit_cases
#print axioms orbitBit_spec
#print axioms orbitBit_of_selected
#print axioms orbitBit_box

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
