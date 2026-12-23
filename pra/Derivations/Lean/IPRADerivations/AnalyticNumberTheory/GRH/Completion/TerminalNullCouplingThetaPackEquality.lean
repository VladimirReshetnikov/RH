import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.Algebra.FiniteAlgebra.Monic.PacketEquality

/-! Packing remembers precisely the reduced entries. Its equality
therefore suffices for any initial projection and for reduced vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthResidueSums (scalarVector)

export LeanProofs.IPRA.Algebra.FiniteAlgebra (project_eq_of_pack_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_eq_of_pack_eq (p F X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (_hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] packResidueVector p F X ≐ packResidueVector p F Y) :
    Γ ⊢[PRAAx] scalarVector p F one X ≐ scalarVector p F one Y :=
  project_eq_of_pack_eq _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) (le_refl _) eq

theorem monic_eq_of_pack_eq (p F X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] packResidueVector p F X ≐ packResidueVector p F Y)
    (hx : Γ ⊢[PRAAx] scalarVector p F one X ≐ X) (hy : Γ ⊢[PRAAx] scalarVector p F one Y ≐ Y) :
    Γ ⊢[PRAAx] X ≐ Y :=
  hx.eqSymm.eqTrans ((scalar_eq_of_pack_eq _ _ _ _ hp hF eq).eqTrans hy)

#print axioms project_eq_of_pack_eq
#print axioms scalar_eq_of_pack_eq
#print axioms monic_eq_of_pack_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
