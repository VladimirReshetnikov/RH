import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldExpansion

/-! Multiply a given lift vector by successive powers of the entries of the supplied value list. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold product_fold_zero product_fold_succ product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poweredFactor : PTm 2 :=
  let u := fstT (var 1)
  let x := sndT (var 1)
  let p := fstT (fstT u)
  liftPower p (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (entry (sndT x) (var 0)) (pw p (entry (fstT x) (var 0)))

def poweredValues (p F S H B J X m : PTm n) :=
  let P := liftPacket p F S H
  productFold poweredFactor (modulus P) (productTable P (liftTensor p F H))
    (width P) B m (params p F S H J X)
ipra_subst poweredValues [subst_productFold,modulus,width,subst_liftPacket,subst_liftTensor,
  subst_productTable,subst_params]

theorem powered_factor_at (p F S H J X i : PTm n) :
    Γ ⊢[PRAAx] inst2 poweredFactor i (params p F S H J X) ≐
      liftPower p F S H (entry X i) (pw p (entry J i)) := by
  ipra_eval [poweredFactor,params,subst_liftPower,subst_entry]

theorem powered_values_zero (p F S H B J X : PTm n) :
    Γ ⊢[PRAAx] poweredValues p F S H B J X zero ≐ B :=
  product_fold_zero poweredFactor _ _ _ _ _

theorem powered_values_succ (p F S H B J X i : PTm n) :
    Γ ⊢[PRAAx] poweredValues p F S H B J X (succ i) ≐
      liftMul p F S H (poweredValues p F S H B J X i)
        (liftPower p F S H (entry X i) (pw p (entry J i))) :=
  (product_fold_succ poweredFactor _ _ _ _ i _).eqTrans
    (product_congr _ _ _ (.eqRefl _) (powered_factor_at _ _ _ _ _ _ _))

#print axioms powered_factor_at
#print axioms powered_values_zero
#print axioms powered_values_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
