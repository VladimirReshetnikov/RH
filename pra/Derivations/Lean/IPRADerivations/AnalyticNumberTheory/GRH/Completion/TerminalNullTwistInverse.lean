import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Translation

/-! A factor with nonzero reduction is invertible at every precision.
Compute its inverse over the residue field, then correct the resulting
approximation in the same lifted monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResiduePrimeDefect (primeDefectQuotient monic_residue_unit_lift_of_prime_congruence)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitLift (correctedInverse)
open HeckeColengthSelectedDeterminant (residueWordVector)
open Primes (prime)
open private packed_agreement from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twistSeed (p F X : PTm n) :=
  residueWordVector p F (WordField.back p F (firstMonicIrreducibleWord p F) (packResidueVector p F X))
ipra_subst twistSeed [residueWordVector,TerminalRowMultiplicity.subst_digitRows,
  WordField.subst_back,subst_firstMonicIrreducibleWord,subst_packResidueVector]

def twistInverse (p F S H X : PTm n) :=
  let P := liftPacket p F S H
  let q := modulus P
  let d := width P
  let Y := twistSeed p F X
  let R := primeDefectQuotient q p d (unit P) (liftMul p F S H X Y)
  correctedInverse q (productTable P (liftTensor p F H)) d Y (scalarVector q d p R) H

variable (p F S H X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (nz : Γ ⊢[PRAAx] neg (packResidueVector p F X ≐ zero))

include hp hF nz

theorem twist_seed :
    Γ ⊢[PRAAx] packResidueVector p F (liftMul p F S H X (twistSeed p F X)) ≐ one := by
  have ok := WordField.first_valid hp hF
  have live : Γ ⊢[PRAAx] WordField.member p F (packResidueVector p F X) :=
    .andI (pack_residue_vector_lt _ _ _ (WordField.pos ok)) nz
  have read := pack_decode p F _ hp (WordField.back_mem ok live).andE₁
  refine (pack_product_lift _ _ _ _ _ _ hp hF).eqTrans ?_
  exact (times_congr _ _ (.eqRefl _) read).eqTrans
    ((WordField.comm ok _ _).eqTrans (WordField.back_mul ok live))

theorem twist_inverse :
    Γ ⊢[PRAAx] liftMul p F S H X (twistInverse p F S H X) ≐ unit (liftPacket p F S H) := by
  let q := pw p (succ H)
  let G := prescribedMonicWord p (succ H) F
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have fit : Γ ⊢[PRAAx] lt G (pw q F) := lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)
  have eq := (twist_seed p F S H X hp hF nz).eqTrans (pack_unit_lift p F S H hp hF).eqSymm
  have fields := lift_fields (Γ := Γ) p F S H
  exact monic_residue_unit_lift_of_prime_congruence q F G S p X (twistSeed p F X) H hq hF fit pos
    fields.andE₁.eqSymm (packed_agreement p F _ _ _ pos fields.andE₂ eq)

#print axioms twist_seed
#print axioms twist_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
