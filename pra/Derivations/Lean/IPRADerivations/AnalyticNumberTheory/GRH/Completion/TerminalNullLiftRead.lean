import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackLiftAdd

/-! Reducing the lifted pairing gives the pairing of the reduced words. Consequently a zero residue pairing gives divisibility by p in every coordinate of the lifted algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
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

theorem lift_pairing_read (p D S H e X Y i j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (liftPairing p D S H e X Y i j m) ≐
      pairing p D e X Y i j m := by
  ipra_induct m using [subst_packResidueVector,subst_liftPairing,subst_pairing]
  · ipra_rw [lift_pairing_zero,pairing_zero] using [subst_packResidueVector]
    exact lift_start _ _ _ hp
  · ipra_step [ih] with [hp,hD] using [Fermat.subst_prime,subst_liftPairing,
      subst_packResidueVector,subst_pairing]
    ipra_scope k sh Δ shifting [p,D,S,H,e,X,Y,i,j]
    ipra_rw [lift_pairing_next,pairing_next] using [subst_packResidueVector]
    exact (pack_lift_add p' D' S' H' _ _ hp hD).eqTrans
      (WordField.congr_plus p' D' ih (lift_paired_term p' D' S' H' e' X' Y' i' j' k hp hD))

def multiple (p D Z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶ rem (entry (Syn.shift Z) (var 0)) (Syn.shift p) ≐ zero)
ipra_subst multiple [Syn.subst_shift,Syn.shift_subst]

theorem multiple_of_pack (p D Z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (z : Γ ⊢[PRAAx] packResidueVector p D Z ≐ zero) :
    Γ ⊢[PRAAx] multiple p D Z := by
  unfold multiple
  ipra_enter [hl] with [hp,z] using [Fermat.subst_prime,subst_packResidueVector,subst_entry]
  exact pack_zero_at _ _ _ _ hp hl z

theorem pairing_divisible (p D S H e X Y U V i j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] sameRow p D X U i m) (hy : Γ ⊢[PRAAx] sameRow p D Y V j m)
    (z : Γ ⊢[PRAAx] pairing p D e U V i j m ≐ zero) :
    Γ ⊢[PRAAx] multiple p D (liftPairing p D S H e X Y i j m) :=
  multiple_of_pack p D _ hp ((lift_pairing_read p D S H e X Y i j m hp hD).eqTrans
    ((pairing_congr p D e X Y U V i j m hx hy).eqTrans z))

#print axioms lift_pairing_read
#print axioms multiple_of_pack
#print axioms pairing_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
