import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectDigits
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueColumn
import IPRADerivations.Core.Pigeonhole

/-! # Residues of rounding corrections for multiples of a column

Write Rᵢ = iV + J Cᵢ with digits of Rᵢ below J. Use the residues of
Cᵢ modulo Q as a key. Its range bound is independent of J and V. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open RationalLatticeBox (rectKey rectKey_lt subst_rectKey)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalResidueColumn (correction subst_correction)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V d J Q : PTm n}

def adjust (V d J i : PTm n) :=
  correction (scaleMat (natCode i) V d one) d J (succ J)

def args (V d J Q : PTm n) := pairT (pairT V d) (pairT J Q)

def key : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  rectKey (adjust (fstT a) (sndT a) (fstT b) (var 0)) (sndT a) one (sndT b)

ipra_subst adjust [subst_correction,subst_scaleMat,subst_natCode]
ipra_subst args

theorem key_at (V d J Q i : PTm n) :
    Γ ⊢[PRAAx] inst2 key i (args V d J Q) ≐ rectKey (adjust V d J i) d one Q := by
  unfold args
  ipra_eval [key,subst_rectKey,subst_adjust]

theorem key_range (V d J : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] Permutation.rangeAll key (pw Q d) (args V d J Q) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hq] using [subst_args]
  exact lt_congr (key_at _ _ _ _ _).eqSymm (congrAp2 powF (.eqRefl _) (pw_one _))
    (rectKey_lt _ _ _ hq)

#print axioms key_at
#print axioms key_range

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
