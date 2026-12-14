import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Multiply the entries of the lambda table selected by two parallel
index lists, starting at the unit of the packed monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productFold subst_productFold product_fold_zero product_fold_succ product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lambdaBody : PTm 2 :=
  let Λ := fstT (var 1)
  let A := fstT (sndT (var 1))
  let B := sndT (sndT (var 1))
  entry (entry Λ (entry A (var 0))) (entry B (var 0))

theorem lambda_body_at (Λ A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 lambdaBody i (pairT Λ (pairT A B)) ≐ entry (entry Λ (entry A i)) (entry B i) := by
  ipra_eval [lambdaBody,subst_entry]

def lambdaProduct (q F R S Λ A B L : PTm n) :=
  let P := monicPacket q F R S
  productFold lambdaBody (modulus P) (productTable P (monicProductWord q F R)) (width P) (unit P) L
    (pairT Λ (pairT A B))
ipra_subst lambdaProduct [subst_monicPacket,subst_productFold,subst_productTable,subst_monicProductWord,subst_unit]

theorem lambda_zero (q F R S Λ A B : PTm n) :
    Γ ⊢[PRAAx] lambdaProduct q F R S Λ A B zero ≐ unit (monicPacket q F R S) :=
  product_fold_zero lambdaBody _ _ _ _ _

theorem lambda_succ (q F R S Λ A B L : PTm n) :
    Γ ⊢[PRAAx] lambdaProduct q F R S Λ A B (succ L) ≐
      monicMul q F R S (lambdaProduct q F R S Λ A B L) (entry (entry Λ (entry A L)) (entry B L)) :=
  (product_fold_succ lambdaBody _ _ _ _ L (pairT Λ (pairT A B))).eqTrans
    (product_congr _ _ _ (.eqRefl _) (lambda_body_at Λ A B L))

#print axioms lambda_body_at
#print axioms subst_lambdaProduct
#print axioms lambda_zero
#print axioms lambda_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
