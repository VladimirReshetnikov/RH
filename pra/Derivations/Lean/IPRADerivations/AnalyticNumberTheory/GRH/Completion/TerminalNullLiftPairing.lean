import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPower

/-! Evaluate the actual pairing in the lifted residue tensor. The initial vector and every arithmetic operation use precision p^(H+1). -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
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
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftZero (p D H : PTm n) := digitRows (pw p (succ H)) D zero
ipra_subst liftZero [subst_digitRows]

def addTerm (p D S H e X Y i j k Z : PTm n) :=
  let P := liftPacket p D S H
  sumVector (modulus P) (width P) Z (liftPairedTerm p D S H e X Y i j k)
ipra_subst addTerm [subst_sumVector,subst_liftPacket,subst_liftPairedTerm,width,modulus]

private def dataList (p D S H e X Y i j : PTm n) :=
  pairT (pairT (pairT p D) (pairT S H)) (pairT e (pairT (pairT X i) (pairT Y j)))

private def initialPair : PTm 1 :=
  let a := fstT (var 0)
  liftZero (fstT (fstT a)) (sndT (fstT a)) (sndT (sndT a))

private def nextPair : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let c := sndT b
  addTerm (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (fstT b)
    (fstT (fstT c)) (fstT (sndT c)) (sndT (fstT c)) (sndT (sndT c)) (var 0) (var 1)

def liftPairing (p D S H e X Y i j m : PTm n) :=
  ap2 (rec2 initialPair nextPair) m (dataList p D S H e X Y i j)
ipra_subst liftPairing [dataList]

theorem lift_pairing_zero (p D S H e X Y i j : PTm n) :
    Γ ⊢[PRAAx] liftPairing p D S H e X Y i j zero ≐ liftZero p D H := by
  refine (rec2_zero initialPair nextPair (dataList p D S H e X Y i j)).eqTrans ?_
  ipra_eval [dataList,initialPair,subst_liftZero]

theorem lift_pairing_next (p D S H e X Y i j k : PTm n) :
    Γ ⊢[PRAAx] liftPairing p D S H e X Y i j (succ k) ≐
      addTerm p D S H e X Y i j k (liftPairing p D S H e X Y i j k) := by
  refine (rec2_succ initialPair nextPair k (dataList p D S H e X Y i j)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nextPair k (liftPairing p D S H e X Y i j k) (dataList p D S H e X Y i j) ≐ _
  ipra_eval [dataList,nextPair,subst_addTerm]

theorem lift_start (p D H : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] packResidueVector p D (liftZero p D H) ≐ zero :=
  pack_zero_of_coordinates _ _ _ (le_trans Common.one_le_two hp.andE₁) (packed_zero_coordinates _ _)

#print axioms lift_pairing_zero
#print axioms lift_pairing_next
#print axioms lift_start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
