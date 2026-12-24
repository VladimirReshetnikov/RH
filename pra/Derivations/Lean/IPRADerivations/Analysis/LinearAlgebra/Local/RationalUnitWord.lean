import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredRecovery
import IPRADerivations.Foundations.GuardedTotalization

/-! # Enumerate bounded units by centered words

Decode each word to an integral column and test its absolute norm.
Use the identity for rejected words. This gives a total list of
units that contains every integral unit in the box. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalColumnHeight (height)
open RationalColumnSearch (read subst_read read_integer read_index index index_lt count)
open RationalIntegralBlocks (subst_integerRect)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y V W k H D C : PTm n}

def unitWord (E e d H k : PTm n) :=
  let U := read d H k
  sel (eqb (norm E d U) one) U e

ipra_subst unitWord [sel,subst_eqb,subst_norm,subst_read]

theorem unit_word (H k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) :
    let V := unitWord E e d H k
    Γ ⊢[PRAAx] inversePair E e d V (unitInverse E e d V) := by
  dsimp only
  ipra_cases eq_or_ne (norm E d (read d H k)) one as [yes,no] with [alg,base,ie]
  · have h : _ ⊢[PRAAx] unitWord E e d H k ≐ read d H k := sel_one (eqb_of_eq yes)
    ipra_rw [h] using [subst_inversePair,subst_unitInverse]
    exact inverse_of_norm base ie (read_integer d H k) yes
  · have h : _ ⊢[PRAAx] unitWord E e d H k ≐ e := sel_zero (eqb_of_ne no)
    ipra_rw [h] using [subst_inversePair,subst_unitInverse]
    exact inverse_of_norm base ie ie (norm_unit alg base ie)

theorem word_of_inverse (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W) (h : Γ ⊢[PRAAx] le (height V d) H) :
    let k := index V d H
    Γ ⊢[PRAAx] lt k (count d H) ⋏ matEq (unitWord E e d H k) V d one := by
  have eq := read_index inv.andE₁ h
  have unit := (norm_congr E eq).eqTrans (norm_of_inverse alg base ie inv)
  have chosen : Γ ⊢[PRAAx] unitWord E e d H (index V d H) ≐ read d H (index V d H) :=
    sel_one (eqb_of_eq unit)
  refine .andI (index_lt V d H) ?_
  ipra_rw [chosen] using [RationalMatrixAlgebra.subst_matEq]
  exact eq

#print axioms subst_unitWord
#print axioms unit_word
#print axioms word_of_inverse

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
