import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftHeight

/-! The product of all direction determinants, with the actual height multiplicities, is invertible in the same lifted algebra. Its cancellation preserves the full modulus p^(H+1). -/

set_option autoImplicit false
set_option maxHeartbeats 1820000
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
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeBody : PTm 2 :=
  let data := sndT (var 1)
  let z := fstT data
  let w := sndT data
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  placeProduct (fstT p) (fstT (fstT w)) (sndT (fstT w)) (fstT (var 1))
    (fstT (sndT w)) (sndT p) (sndT (sndT w)) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (sndT (sndT (sndT z))) (var 0)

theorem place_body_at (p D S H m J U M K A B E N r s : PTm n) :
    Γ ⊢[PRAAx] inst2 placeBody s (pairT H (networkData p D S m J U M K A B E N r)) ≐
      placeProduct p D S H m J U M K A B E N r s := by
  ipra_eval [placeBody,networkData,siteData,subst_placeProduct]

def networkProduct (p D S H m J U M K A B E N r Q : PTm n) :=
  liftedProduct placeBody p D S H Q (pairT H (networkData p D S m J U M K A B E N r))
ipra_subst networkProduct [subst_liftedProduct,subst_networkData]

variable (p D S H m J U M K A B E N r Q : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
include hp hD

theorem product_residue :
    Γ ⊢[PRAAx] packResidueVector p D (networkProduct p D S H m J U M K A B E N r Q) ≐ one := by
  apply product_unit placeBody p D S H Q _ hp hD
  unfold unitFactors
  ipra_enter [_hs] with [hp,hD] using [Fermat.subst_prime,subst_networkData]
  ipra_scope s sh Δ shifting [p,D,S,H,m,J,U,M,K,A,B,E,N,r]
  ipra_rw [place_body_at p' D' S' H' m' J' U' M' K' A' B' E' N' r' s] using [subst_packResidueVector]
  exact place_product_unit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hD

theorem product_inverse :
    let Z := networkProduct p D S H m J U M K A B E N r Q
    Γ ⊢[PRAAx] liftMul p D S H Z (liftInverse p D S H Z) ≐ unit (liftPacket p D S H) :=
  lift_inverse p D S H _ hp hD (product_residue p D S H m J U M K A B E N r Q hp hD)

theorem cancel_network (Y : PTm n) :
    let Z := networkProduct p D S H m J U M K A B E N r Q
    (Γ ⊢[PRAAx] zeroCoordinates (liftMul p D S H Z Y) (width (liftPacket p D S H))) →
    (Γ ⊢[PRAAx] multiple (pw p (succ H)) D Y) := by
  intro Z van
  have inv := product_inverse p D S H m J U M K A B E N r Q hp hD
  unfold multiple
  dsimp only [Z] at van
  ipra_enter [hl] with [hp,hD,inv,van] using [Fermat.subst_prime,subst_networkProduct,
    subst_liftMul,subst_liftInverse,subst_liftPacket,subst_unit,subst_zeroCoordinates,subst_entry,width]
  ipra_scope l sh Δ shifting [p,D,S,H,Y]
  exact lift_cancel_at p' D' S' H' _ _ Y' l hp hD hl inv van

#print axioms place_body_at
#print axioms product_residue
#print axioms product_inverse
#print axioms cancel_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
