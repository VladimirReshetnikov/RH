import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChainScale

/-! # Transporting a multiplier from the new order

If T maps B into mB then G T maps G B into Cm G B.
The integral factor for the first action works for the second. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 920000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (factor_of_columns scaled_chain)
open RationalCosetCode (latticeMem subst_latticeMem subst_columnsIn transport_columns)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U B m j k : PTm n}

theorem over_multiplier (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one))
    (b : Γ ⊢[PRAAx] fullIdeal (overTable E (stage E A d C d) d C) B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] stabilizes (overTable E (stage E A d C d) d C) B d T m) :
    let G := stage E A d C d
    Γ ⊢[PRAAx] stabilizes E (matMul G B d d d) d (matMul G T d d one) (C*m) := by
  intro G
  have f := stage_full ord a hc (le_refl d)
  have g := over_ideal ord a hc unit b
  have p := dilation_full ord g (Common.one_le_mul _ _ hc hm)
  have o := stabilizer_order ord a hc unit
  have q := dilation_full o b hm
  have i := integer_mul (integer_regular o.andE₂.andE₁ it) b.andE₁
  have act := factor_of_columns q.andE₁ q.andE₂.andE₁ i h
  have iy := integer_mul (integer_regular ord.andE₂.andE₁ (integer_mul f.andE₁ it)) g.andE₁
  exact transport_columns p.andE₁ p.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ iy act.andE₁
    (scaled_chain C m G B d) (over_change T ord f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc unit))
    act.andE₂

#print axioms over_multiplier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
