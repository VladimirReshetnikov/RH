import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullUnimodular
import IPRADerivations.Core.SumTactics

/-! Reducing a product fold after the last factor gives exactly the
same word at every positive precision. In particular the products in
the two determinant sums have congruent live coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold product_fold_zero product_fold_succ)
open HeckeColengthResidueDeterminant (factorBody factorData productTerm)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packedFold (f : PTm 2) (p D S H N x : PTm n) :=
  let P := liftPacket p D S H
  let T := productTable P (liftTensor p D H)
  packResidueVector p D (productFold f (modulus P) T (width P) (unit P) N x)

ipra_subst packedFold

theorem packed_fold_zero (f : PTm 2) (p D S H x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packedFold f p D S H zero x ≐ one := by
  dsimp only [packedFold]
  ipra_rw [product_fold_zero]
  exact pack_unit_lift p D S H hp hD

theorem packed_fold_succ (f : PTm 2) (p D S H N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packedFold f p D S H (succ N) x ≐
      WordField.mul p D (firstMonicIrreducibleWord p D) (packedFold f p D S H N x)
        (packResidueVector p D (inst2 f N x)) := by
  dsimp only [packedFold]
  ipra_rw [product_fold_succ] using [WordField.subst_mul]
  exact pack_product_lift p D S H _ _ hp hD

theorem packed_fold_reduce (f : PTm 2) (p D S H N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packedFold f p D S H N x ≐ packedFold f p D S zero N x := by
  ipra_induct N
  · exact (packed_fold_zero f p D S H x hp hD).eqTrans (packed_fold_zero f p D S zero x hp hD).eqSymm
  · ipra_step [ih] with [hp,hD] using [Fermat.subst_prime]
    ipra_scope i sh Δ shifting [p,D,S,H,x]
    refine (packed_fold_succ f p' D' S' H' i x' hp hD).eqTrans ?_
    refine .eqTrans ?_ (packed_fold_succ f p' D' S' zero i x' hp hD).eqSymm
    ipra_rw [ih] using [WordField.subst_mul]

def liftTerm (p D S H A m s : PTm n) :=
  let P := liftPacket p D S H
  let T := productTable P (liftTensor p D H)
  productTerm (modulus P) T (width P) (unit P) A m s

ipra_subst liftTerm

theorem lift_term_at (p D S H A m s l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (liftTerm p D S H A m s) l) p ≐
      rem (entry (liftTerm p D S zero A m s) l) p := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have e := packed_fold_reduce factorBody p D S H m (factorData A m (wordCode m s)) hp hD
  exact (pack_residue_vector_at p D _ l pos hl).eqSymm.eqTrans
    ((digit_congr (.eqRefl p) e (.eqRefl l)).eqTrans (pack_residue_vector_at p D _ l pos hl))

#print axioms packed_fold_zero
#print axioms packed_fold_succ
#print axioms packed_fold_reduce
#print axioms lift_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
