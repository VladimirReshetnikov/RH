import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFibre
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlagChoice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTransport

/-! # Finite precision of the shear family of a polynomial

For a polynomial with integral coefficients the family test is
constant on integral matrices agreeing modulo p^(4a+1).
The polynomial need only act like a scaled projection on the
tested matrices, with no exact idempotence assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixHorner
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m b r A A' K L B C D U W T d y : PTm n}

def polynomialFibre (F : PTm 2) (p a m b r B C D U W T d y K : PTm n) :=
  shearFibre p a m b r B C D U W T (scalarHorner F K m d y (succ d)) K

ipra_subst polynomialFibre [subst_shearFibre,subst_scalarHorner]

theorem shearFibre.congr (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (f : Γ ⊢[PRAAx] modAt p (a+(a+(a+(a+one)))) A A' m m)
    (e : Γ ⊢[PRAAx] modAt p (a+(a+one)) K L m m) :
    Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A' L := by
  ipra_obtain ⟨g,ik,low,w,t⟩ := h
  have frame := g.andE₁
  dsimp only [plane] at frame
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := frame
  have le := lowerAt (le_add_left _ a) e
  have left := localPack_eq_of_modAt hp (compress_integral hp ic ib ik)
    (compress_integral hp ic ib il) (compress_at hp ic ib le)
  have right := localPack_eq_of_modAt hp (compress_integral hp iu id ik)
    (compress_integral hp iu id il) (compress_at hp iu id le)
  exact ipra_and [strongPlane.congr hp g f,il,transfer hp low (compress_at hp iu ib e),
    left.eqSymm.eqTrans w,right.eqSymm.eqTrans t]

theorem polynomialFibre.congr (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y K)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (e : Γ ⊢[PRAAx] modAt p (a+(a+(a+(a+one)))) K L m m) :
    Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y L := by
  have f := scalarHorner_modAt F hp h.andE₂.andE₁ il hf (le_refl (succ d)) e
  exact shearFibre.congr hp h il f (lowerAt (le_add_left _ a) (lowerAt (le_add_left _ a) e))

#print axioms shearFibre.congr
#print axioms polynomialFibre.congr

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
