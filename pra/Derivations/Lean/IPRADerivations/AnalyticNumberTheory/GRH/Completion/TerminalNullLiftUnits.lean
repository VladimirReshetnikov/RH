import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftNetwork

/-! Products with a variable number of factors and arbitrary powers retain residue one whenever their factors do. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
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

def liftedProduct (f : PTm 2) (p D S H m x : PTm n) :=
  let P := liftPacket p D S H
  productFold f (modulus P) (productTable P (liftTensor p D H)) (width P) (unit P) m x
ipra_subst liftedProduct

def unitFactors (f : PTm 2) (p D m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    packResidueVector (Syn.shift p) (Syn.shift D) (inst2 f (var 0) (Syn.shift x)) ≐ one)
ipra_subst unitFactors [Syn.subst_shift,Syn.shift_subst]

theorem unit_factor_at (f : PTm 2) (p D m x i : PTm n)
    (h : Γ ⊢[PRAAx] unitFactors f p D m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] packResidueVector p D (inst2 f i x) ≐ one := by
  ipra_elim h at i with [hi] using [unitFactors,subst_packResidueVector,subst_inst2]

theorem product_unit (f : PTm 2) (p D S H m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] unitFactors f p D m x) :
    Γ ⊢[PRAAx] packedFold f p D S H m x ≐ one := by
  ipra_induct_upto m using [subst_packedFold]
  · exact packed_fold_zero f p D S H x hp hD
  · ipra_step [ih,hi] with [hp,hD,h] using [Fermat.subst_prime,subst_unitFactors,subst_packedFold]
    ipra_scope i sh Δ shifting [p,D,S,H,x]
    have ok := WordField.first_valid hp hD
    have last := unit_factor_at f p' D' _ x' i h hi
    exact (packed_fold_succ f p' D' S' H' i x' hp hD).eqTrans
      ((times_congr _ _ ih last).eqTrans (WordField.left_one ok (WordField.identity ok).andE₁))

theorem lift_power_unit (p D S H X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (unitX : Γ ⊢[PRAAx] packResidueVector p D X ≐ one) :
    Γ ⊢[PRAAx] packResidueVector p D (liftPower p D S H X k) ≐ one := by
  refine (lift_power_read _ _ _ _ _ _ hp hD).eqTrans ?_
  ipra_rw [unitX] using [subst_power]
  exact WordField.one_power (WordField.first_valid hp hD) k

#print axioms unit_factor_at
#print axioms product_unit
#print axioms lift_power_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
