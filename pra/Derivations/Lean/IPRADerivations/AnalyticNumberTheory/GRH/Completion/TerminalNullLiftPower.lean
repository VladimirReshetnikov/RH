import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackCancel

/-! Compute the powers in the monic algebra at arbitrary positive precision. Packing their residue gives the original finite field powers, with no nonzero assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open WordField (power subst_power)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftPower (p D S H X k : PTm n) :=
  let P := liftPacket p D S H
  productFold (var 1) (modulus P) (productTable P (liftTensor p D H)) (width P) (unit P) k X
ipra_subst liftPower [subst_productFold,subst_unit,subst_productTable,subst_liftPacket,subst_liftTensor,
  modulus,width]

theorem lift_power_read (p D S H X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (liftPower p D S H X k) ≐
      power p D (firstMonicIrreducibleWord p D) (packResidueVector p D X) k := by
  ipra_induct k using [subst_liftPower,subst_packResidueVector,subst_power,subst_firstMonicIrreducibleWord]
  · exact (packed_fold_zero (var 1) p D S H X hp hD).eqTrans (WordField.initial _ _ _ _).eqSymm
  · ipra_step [ih] with [hp,hD] using [Fermat.subst_prime,subst_liftPower,subst_packResidueVector,
      subst_power,subst_firstMonicIrreducibleWord]
    ipra_scope i sh Δ shifting [p,D,S,H,X]
    refine (packed_fold_succ (var 1) p' D' S' H' i X' hp hD).eqTrans ?_
    exact (times_congr p' D' ih (.eqRefl (packResidueVector p' D' X'))).eqTrans
      (WordField.advance _ _ _ _ _).eqSymm

def liftPairedTerm (p D S H e X Y i j k : PTm n) :=
  liftMul p D S H (liftPower p D S H (cell X i k) (pw p e)) (cell Y j k)
ipra_subst liftPairedTerm [subst_liftMul,subst_liftPower,subst_cell]

theorem lift_paired_term (p D S H e X Y i j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (liftPairedTerm p D S H e X Y i j k) ≐
      pairedTerm p D e X Y i j k :=
  (pack_product_lift p D S H _ _ hp hD).eqTrans
    (times_congr p D (lift_power_read p D S H _ (pw p e) hp hD) (.eqRefl _))

#print axioms lift_power_read
#print axioms lift_paired_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
