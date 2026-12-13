import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftUnits

/-! For a height h>0, raise the actual frame determinant to the number of columns of height h. The packed word is one, even at zero multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1840000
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

def heightPower (p D S H m J U M K A B E N r s h : PTm n) :=
  let v := siteAt U M K A B E r s
  liftPower p D S H (liftDet p D S H (v.basisAt p D S m J N h) h) (entry (entry K s) h)
ipra_subst heightPower [siteAt,Site.basisAt,Site.tests,Site.fees,Site.columns,subst_frame,
  subst_matrix,subst_edgePrices,subst_rightFactor,subst_oppositeList,subst_incidentFlags,
  subst_incidentExponents,subst_liftDet,subst_liftPower,subst_entry]

theorem height_power_unit (p D S H m J U M K A B E N r s h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] packResidueVector p D (heightPower p D S H m J U M K A B E N r s h) ≐ one := by
  let v := siteAt U M K A B E r s
  exact lift_power_unit p D S H _ _ hp hD
    (pack_det_one p D S H _ h hp hD (v.basis_unit p D S m J N h hp hD hh))

/-- The loop over positive heights uses h = i+1. Empty columns have determinant one. -/
def heightBody : PTm 2 :=
  let data := sndT (sndT (var 1))
  let z := fstT data
  let w := sndT data
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  heightPower (fstT p) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT (var 1)))
    (fstT (sndT w)) (sndT p) (sndT (sndT w)) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (sndT (sndT (sndT z))) (fstT (var 1)) (succ (var 0))

theorem height_body_at (p D S H m J U M K A B E N r s i : PTm n) :
    Γ ⊢[PRAAx] inst2 heightBody i (pairT s (pairT H (networkData p D S m J U M K A B E N r))) ≐
      heightPower p D S H m J U M K A B E N r s (succ i) := by
  ipra_eval [heightBody,networkData,siteData,subst_heightPower]

def placeProduct (p D S H m J U M K A B E N r s : PTm n) :=
  liftedProduct heightBody p D S H (pred N)
    (pairT s (pairT H (networkData p D S m J U M K A B E N r)))
ipra_subst placeProduct [subst_liftedProduct,subst_networkData]

theorem place_product_unit (p D S H m J U M K A B E N r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] packResidueVector p D (placeProduct p D S H m J U M K A B E N r s) ≐ one := by
  apply product_unit heightBody p D S H (pred N) _ hp hD
  unfold unitFactors
  ipra_enter [_hi] with [hp,hD] using [Fermat.subst_prime,subst_networkData]
  ipra_scope i sh Δ shifting [p,D,S,H,m,J,U,M,K,A,B,E,N,r,s]
  ipra_rw [height_body_at p' D' S' H' m' J' U' M' K' A' B' E' N' r' s' i] using [subst_packResidueVector]
  exact height_power_unit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hD (Common.one_le_succ _)

#print axioms height_power_unit
#print axioms height_body_at
#print axioms place_product_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
