import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderInclusion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerRigidity

/-! # Divisibility at every positive modulus in the enlarged order

Transfer the ideal and multiplier back to the old order. The
bounded representative has a stabilizer containing the minimizing
lattice. Rigidity puts the quotient in that same lattice, so the
change of basis can be cancelled. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_mul)

variable {Γ : List (Fm PTm 1)} {p : OrderProgram} {B T X m : PTm 1}

theorem OrderProgram.maximal_test (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (b : Γ ⊢[PRAAx] fullIdeal p.enlarged.E B p.d)
    (it : Γ ⊢[PRAAx] integerRect T p.d one) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] stabilizes p.enlarged.E B p.d T m) :
    Γ ⊢[PRAAx] latticeMem (border m p.d) p.d T := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a,hc,unit⟩
  have f := stage_full ord a hc (le_refl _)
  have g := over_ideal ord a hc unit b
  have i := integer_mul f.andE₁ it
  have lift := over_multiplier ord a hc unit b it hm h
  have rep := (stabilizer_class ord g i (Common.one_le_mul _ _ hc hm)).iffMp lift
  ipra_rcases class_list ord g as ⟨_,hit,_⟩
  have inc := over_inclusion ord a hc unit b
  ipra_rcases stabilizer_lift ord hit i hm inc rep as ⟨iy,my,eq⟩
  exact over_divisible ord f.andE₁ f.andE₂ hm it iy my eq

#print axioms OrderProgram.maximal_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
