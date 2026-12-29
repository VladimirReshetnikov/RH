import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameKeys
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedOrbit

/-! # The listed filter agrees at matching frame indices

Recover the pullback modulo p to compare the unit tests. For the
signature test, use both intertwining congruences at full depth.
The scalar input D is arbitrary and is kept fixed throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (subst_contains)
open RationalMatrixAlgebra
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U X Y h : PTm n}

theorem frameKeys_unit (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (depth : Γ ⊢[PRAAx] le (a+one) k)
    (eq : Γ ⊢[PRAAx] sourceKey p a k B C D U m b r X ≐ targetKey p a k B C D U m b r Y) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m X) ≐
      frameTest p m m (localPack p one m m Y) := by
  ipra_obtain ⟨iz,code,_⟩ := frameKeys_recover zero hp x ix iy depth eq
  have tr := (frameScale_links (a := a) (Y := Y) hp x (matEq_refl _ _ _)).andE₂.andE₂
  ipra_rw [code] using [subst_frameTest]
  exact frameTest_eq_of_traces hp iz iy tr

theorem listedValue.of_frameKeys (G : PTm 2) (L z v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (eq : let s := signatureDepth a m h
      Γ ⊢[PRAAx] sourceKey p a s B C D U m b r X ≐ targetKey p a s B C D U m b r Y) :
    Γ ⊢[PRAAx] listedValue G p a m h L z X v ≐ listedValue G p a m h L z Y v := by
  have depth := le_trans (add_le_add_left a (pieceDepth_pos (Γ := Γ) a)) (signatureDepth_piece a m h)
  have unit := frameKeys_unit hp x ix iy depth eq
  have digits := (frameKeys_recover (m+a) hp x ix iy depth eq).andE₂.andE₂
  dsimp only [listedValue]
  ipra_rw [unit,digits] using [subst_condVal,subst_eqb,subst_contains]

#print axioms frameKeys_unit
#print axioms listedValue.of_frameKeys

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
