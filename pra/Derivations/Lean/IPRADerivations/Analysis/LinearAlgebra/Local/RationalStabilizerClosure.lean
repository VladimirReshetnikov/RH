import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerInside
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerProduct

/-! # The scaled stabilizer as a lattice closed under multiplication

Each basis vector multiplies the whole lattice into its dilation
by C. It suffices to check products of two basis vectors. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem subst_latticeMem code_zero_of_product)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_regular subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T j k : PTm n}

def overClosed (E G d C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ stabilizes (Syn.shift E) (Syn.shift G) (Syn.shift d)
    (colOfMat (Syn.shift G) (var 0) (Syn.shift d)) (Syn.shift C))

ipra_subst overClosed [subst_stabilizes,subst_colOfMat]

theorem stabilizer_contains (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] latticeMem (stage E A d C d) d (scaleMat (natCode C) X d one) :=
  (stabilizer_membership ord a hc (integer_scale C ix)).iffMpr (stabilizer_scaled ord a ix hc)

theorem stabilizer_generator (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (hj : Γ ⊢[PRAAx] lt j d) :
    let G := stage E A d C d
    Γ ⊢[PRAAx] stabilizes E A d (colOfMat G j d) C := by
  intro G
  have f := stage_full ord a hc (le_refl d)
  have i := integer_column f.andE₁ hj
  exact (stabilizer_membership ord a hc i).iffMp
    (code_zero_of_product f.andE₁ f.andE₂ ord.andE₂.andE₂.andE₂.andE₂ i
      (integer_standard hj) (matEq_symm (matMul_stdCol G d d j hj)))

theorem stabilizer_closure (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one)) :
    Γ ⊢[PRAAx] overClosed E (stage E A d C d) d C := by
  unfold overClosed stabilizes columnsIn
  ipra_enter [hj,hk] with [ord,a,hc,unit] using [subst_orderData,subst_fullIdeal,subst_stage,
    subst_latticeMem,subst_scaleMat,subst_natCode,subst_multiplied,subst_colOfMat]
  have f := stage_full ord a hc (le_refl _)
  have ix := integer_column f.andE₁ hj
  have iy := integer_column f.andE₁ hk
  have sx := stabilizer_generator ord a hc hj
  have sy := stabilizer_generator ord a hc hk
  have my := stabilizer_inside ord a iy hc sy unit
  ipra_rcases stabilizer_image ord a ix hc sx iy my as ⟨iz,_,eq⟩
  have sz := stabilizer_product ord a ix iy iz hc sx sy eq
  have int := integer_mul (integer_regular ord.andE₂.andE₁ ix) f.andE₁
  exact member_of_scale f.andE₁ f.andE₂ hc ord.andE₂.andE₂.andE₂.andE₂ (integer_column int hk)
    iz ((stabilizer_membership ord a hc iz).iffMpr sz)
    (matEq_trans (matEq_symm (multiplied_column _ _ _ hk)) eq)

#print axioms subst_overClosed

#print axioms stabilizer_contains
#print axioms stabilizer_generator
#print axioms stabilizer_closure

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
