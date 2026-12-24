import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPreimageMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDenominator
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! # A unit-preserving map contracts a prime-index ideal to the same index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (prime_dvd_pw)
open RationalCosetCode (latticeMem_congr)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLatticePreimage (basis preimage_mem_iff)
open RationalMatrixAlgebra (matEq matEq_trans matMul)
open RationalMatrixScaling (scaleMat_mul_left scaleMat_congr_matEq)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D B V h f : PTm n}

theorem index_dvd_preimage_power (ord : Γ ⊢[PRAAx] orderData E e d D)
    (b : Γ ⊢[PRAAx] fullIdeal E B d) (iv : Γ ⊢[PRAAx] integerRect V d h)
    (hh : Γ ⊢[PRAAx] le one h) (if' : Γ ⊢[PRAAx] integerRect f h one)
    (unit : Γ ⊢[PRAAx] matEq (matMul V f d h one) e d one) :
    Γ ⊢[PRAAx] dvd (weight B d) (pw (weight (basis B V d h) h) d) := by
  let w := weight (basis B V d h) h
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have ie := ord.andE₂.andE₂.andE₁
  have s := RationalLatticePreimage.spec iv b.andE₁ b.andE₂.andE₁
  have wf := lattice_of_index_dvd s.andE₁ s.andE₂.andE₁ hh if' (dvd_refl w)
  have mem := (preimage_mem_iff iv b.andE₁ b.andE₂.andE₁ hd hh (integer_scale w if')).iffMp wf
  apply ideal_weight_dvd_power ord b
  exact latticeMem_congr b.andE₁ b.andE₂.andE₁ hd (integer_mul iv (integer_scale w if'))
    (integer_scale w ie) (matEq_trans (scaleMat_mul_left (natCode w) V f d h one)
      (scaleMat_congr_matEq (rationalEq_refl _) unit)) mem

theorem prime_contraction (ord : Γ ⊢[PRAAx] orderData E e d D)
    (b : Γ ⊢[PRAAx] fullIdeal E B d) (iv : Γ ⊢[PRAAx] integerRect V d h)
    (hh : Γ ⊢[PRAAx] le one h) (if' : Γ ⊢[PRAAx] integerRect f h one)
    (unit : Γ ⊢[PRAAx] matEq (matMul V f d h one) e d one)
    (hp : Γ ⊢[PRAAx] prime (weight B d)) :
    Γ ⊢[PRAAx] weight (basis B V d h) h ≐ weight B d := by
  ipra_rcases RationalLatticePreimage.spec iv b.andE₁ b.andE₂.andE₁ as ⟨_,_,_,_,dv,_⟩
  exact dvd_antisymm dv (prime_dvd_pw hp (index_dvd_preimage_power ord b iv hh if' unit))

#print axioms index_dvd_preimage_power
#print axioms prime_contraction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
