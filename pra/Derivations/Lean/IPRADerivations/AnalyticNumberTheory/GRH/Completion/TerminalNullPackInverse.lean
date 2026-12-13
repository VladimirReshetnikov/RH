import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackUnimodular

/-! An explicit inverse for the determinant of a lifted null frame.
It reduces to one, so start the correction with the packet unit at
the prescribed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_at)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResiduePrimeDefect (primeDefectQuotient monic_residue_unit_lift_of_prime_congruence)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitLift (correctedInverse)
open TerminalJetResidueProducts (equalResidues)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftMul (p D S H X Y : PTm n) :=
  let P := liftPacket p D S H
  productVector (modulus P) (productTable P (liftTensor p D H)) (width P) X Y

ipra_subst liftMul

def liftInverse (p D S H X : PTm n) :=
  let P := liftPacket p D S H
  let C := liftTensor p D H
  let q := modulus P
  let d := width P
  let B := unit P
  let M := liftMul p D S H X B
  let R := primeDefectQuotient q p d (unit P) M
  correctedInverse q (productTable P C) d B (scalarVector q d p R) H

ipra_subst liftInverse

private theorem packed_agreement (p D d X Y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] d ≐ D)
    (eq : Γ ⊢[PRAAx] packResidueVector p D X ≐ packResidueVector p D Y) :
    Γ ⊢[PRAAx] equalResidues p d X Y := by
  unfold equalResidues
  ipra_enter [hi] with [hp,hd,eq]
  have live := lt_congr (.eqRefl _) hd hi
  exact (pack_residue_vector_at _ _ _ _ hp live).eqSymm.eqTrans
    ((digit_congr (.eqRefl _) eq (.eqRefl _)).eqTrans
      (pack_residue_vector_at _ _ _ _ hp live))

theorem lift_inverse (p D S H X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (read : Γ ⊢[PRAAx] packResidueVector p D X ≐ one) :
    Γ ⊢[PRAAx] liftMul p D S H X (liftInverse p D S H X) ≐ unit (liftPacket p D S H) := by
  let q := pw p (succ H)
  let G := prescribedMonicWord p (succ H) D
  let P := liftPacket p D S H
  let U := unit P
  have valid := WordField.first_valid hp hD
  have pos := WordField.pos valid
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have fit : Γ ⊢[PRAAx] lt G (pw q D) := lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)
  have e : Γ ⊢[PRAAx] packResidueVector p D (liftMul p D S H X U) ≐ packResidueVector p D U := by
    refine (pack_product_lift p D S H X U hp hD).eqTrans ?_
    ipra_rw [read] using [WordField.subst_mul]
    exact WordField.left_one valid (HeckeColengthMonicResidueRepack.pack_residue_vector_lt _ _ _ pos)
  have fields := lift_fields (Γ := Γ) p D S H
  exact monic_residue_unit_lift_of_prime_congruence q D G S p X U H hq hD fit pos
    fields.andE₁.eqSymm (packed_agreement p D _ _ _ pos fields.andE₂ e)

/-- The very same matrix which has determinant one in the field has
invertible determinant at every positive precision. -/
theorem lift_det_inverse (p D S H A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] unimodular (packet p D S) (tensor p D) A m) :
    let X := liftDet p D S H A m
    Γ ⊢[PRAAx] liftMul p D S H X (liftInverse p D S H X) ≐ unit (liftPacket p D S H) := by
  exact lift_inverse p D S H _ hp hD (pack_det_one p D S H A m hp hD ha)

#print axioms lift_inverse
#print axioms lift_det_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
