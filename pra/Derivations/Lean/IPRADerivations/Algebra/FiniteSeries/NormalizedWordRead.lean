import IPRADerivations.Algebra.FiniteSeries.RootPowerBlocks
import IPRADerivations.Algebra.FiniteSeries.WordIndex

/-! # Read a top-degree coordinate after normalization -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordRead

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the coefficient vector first, multiply by the common degree
factor and then take the requested algebra coordinate. -/
def normalizedRead (p D d L F R S X V Y j l : PTm n) :=
  let q := pw p (d+d)
  let v := entry Y (wordIndex d L j d)
  entry (coeffMul q F R S (degreeFactor q F R S X V D d) v) l

theorem normalized_read_congr (p D d L F R S X V Y Z j l : PTm n)
    (eq : Γ ⊢[PRAAx] Y ≐ Z) :
    Γ ⊢[PRAAx] normalizedRead p D d L F R S X V Y j l ≐
      normalizedRead p D d L F R S X V Z j l :=
  entry_congr (mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr eq (.eqRefl _))) (.eqRefl _)

theorem normalized_read_of_entry (p D d L F R S X V Y Z j l T : PTm n)
    (eq : Γ ⊢[PRAAx] Y ≐ Z)
    (top : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q F R S (degreeFactor q F R S X V D d)
        (entry Z (wordIndex d L j d)) ≐ T) :
    Γ ⊢[PRAAx] normalizedRead p D d L F R S X V Y j l ≐ entry T l :=
  (normalized_read_congr _ _ _ _ _ _ _ _ _ _ _ _ _ eq).eqTrans (entry_congr top (.eqRefl _))

#print axioms normalized_read_congr
#print axioms normalized_read_of_entry

end LeanProofs.IPRA.Algebra.FiniteSeries.WordRead
