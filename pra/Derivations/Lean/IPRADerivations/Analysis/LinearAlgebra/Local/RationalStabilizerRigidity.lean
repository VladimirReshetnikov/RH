import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMinimum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMinimalIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerDescent

/-! # A minimizing stabilizer admits no strict enlargement on the class list

If the stabilizer at j contains the minimizing lattice, their
indices agree. A multiplier at denominator Cm for that entry
then descends to a member of the minimizing lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem minimal_index_mem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {E e d D j X T m : PTm 1}

theorem stabilizer_rigid (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (incl : Γ ⊢[PRAAx] columnsIn (stage E (classBasis d D j) d (classDenominator d D) d)
      (stage E (classBasis d D (stabilizerIndex E e d D)) d (classDenominator d D) d) d d)
    (h : Γ ⊢[PRAAx] stabilizes E (classBasis d D j) d X (classDenominator d D)) :
    Γ ⊢[PRAAx] latticeMem
      (stage E (classBasis d D (stabilizerIndex E e d D)) d (classDenominator d D) d) d X := by
  have hc := classDenominator_pos (Γ := Γ) d D
  have a := (class_entry ord hit).andE₂.andE₁
  have b := (class_entry ord (stabilizer_minimum ord)).andE₂.andE₁
  have f := stage_full ord a hc (le_refl d)
  have g := stage_full ord b hc (le_refl d)
  exact minimal_index_mem f.andE₁ f.andE₂ g.andE₁ g.andE₂ ord.andE₂.andE₂.andE₂.andE₂ ix
    incl (stabilizer_minimal ord hit) ((stabilizer_membership ord a hc ix).iffMpr h)

theorem stabilizer_lift (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hit : Γ ⊢[PRAAx] classBit E e d D j ≐ one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (incl : Γ ⊢[PRAAx] columnsIn (stage E (classBasis d D j) d (classDenominator d D) d)
      (stage E (classBasis d D (stabilizerIndex E e d D)) d (classDenominator d D) d) d d)
    (h : Γ ⊢[PRAAx] stabilizes E (classBasis d D j) d T (classDenominator d D*m)) :
    let C := classDenominator d D
    let Y := kernelValue E (classBasis d D j) d T (C*m) (scaleMat (natCode C) e d one)
    let G := stage E (classBasis d D (stabilizerIndex E e d D)) d C d
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem G d Y ⋏
      matEq T (scaleMat (natCode m) Y d one) d one := by
  have a := (class_entry ord hit).andE₂.andE₁
  ipra_rcases stabilizer_descent ord a it (classDenominator_pos d D) hm h
    (class_denominator ord hit) as ⟨iy,sy,eq⟩
  exact ipra_and [iy,stabilizer_rigid ord hit iy incl sy,eq]

#print axioms stabilizer_rigid
#print axioms stabilizer_lift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
