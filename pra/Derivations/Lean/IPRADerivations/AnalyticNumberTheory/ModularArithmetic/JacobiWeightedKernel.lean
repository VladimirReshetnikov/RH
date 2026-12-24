import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiFactor

/-! # Weights on the residues of the Jacobi kernel

The weight is an arbitrary natural array on the prime field. In
particular, the equality indicator at any nonzero residue counts the
corresponding coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q j z : PTm n) := pairT q (pairT j z)
ipra_subst data [subst_pairT]

def matrix (f : PTm 2) : PTm 3 :=
  let q := fstT (var 2)
  let j := fstT (sndT (var 2))
  inst2 f (rem (kernel q j (var 0) (var 1)) q) (sndT (sndT (var 2)))

def powers (f : PTm 2) : PTm 2 :=
  inst2 f (rem (pw (var 0) (fstT (sndT (var 1)))) (fstT (var 1))) (sndT (sndT (var 1)))

def factors (f : PTm 2) : PTm 3 :=
  let q := fstT (var 2)
  let j := fstT (sndT (var 2))
  inst2 f (rem (argument q j (var 0) * companion q j (var 1)) q) (sndT (sndT (var 2)))

theorem matrix_at (f : PTm 2) (q j z r s : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f) r s (data q j z) ≐ inst2 f (rem (kernel q j r s) q) z := by
  ipra_eval! [matrix,data,subst_inst2,rem,subst_kernel]

theorem powers_at (f : PTm 2) (q j z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers f) a (data q j z) ≐ inst2 f (rem (pw a j) q) z := by
  ipra_eval! [powers,data,subst_inst2,pw,rem]

theorem factors_at (f : PTm 2) (q j z a s : PTm n) :
    Γ ⊢[PRAAx] inst3 (factors f) a s (data q j z) ≐
      inst2 f (rem (argument q j a * companion q j s) q) z := by
  ipra_eval! [factors,data,subst_inst2,rem,subst_argument,subst_companion]

theorem row_at (f : PTm 2) (q j z r s : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (matrix f)) s (pairT r (data q j z)) ≐
      inst2 f (rem (kernel q j r s) q) z :=
  (Fubini.row_pt _ _ _ _).eqTrans (matrix_at _ _ _ _ _ _)

theorem column_at (f : PTm 2) (q j z r s : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (matrix f)) r (pairT s (data q j z)) ≐
      inst2 f (rem (kernel q j r s) q) z :=
  (Fubini.col_pt _ _ _ _).eqTrans (matrix_at _ _ _ _ _ _)

theorem product_at (f : PTm 2) (q j z a s : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (factors f)) a (pairT s (data q j z)) ≐
      inst2 f (rem (argument q j a * companion q j s) q) z :=
  (Fubini.col_pt _ _ _ _).eqTrans (factors_at _ _ _ _ _ _)

def powerTotal (f : PTm 2) (q j z : PTm n) :=
  ap2 (sumF (powers f)) q (data q j z)

def productTotal (f : PTm 2) (q j z : PTm n) :=
  ap2 (sumF (shiftBody (shiftBody (pB (factors f))))) (monus q two) (pairT q (data q j z))

ipra_subst powerTotal [subst_data,subst_ap2]
ipra_subst productTotal [subst_data,subst_pairT,subst_ap2]

#print axioms subst_data
#print axioms matrix_at
#print axioms powers_at
#print axioms factors_at
#print axioms row_at
#print axioms column_at
#print axioms product_at
#print axioms subst_powerTotal
#print axioms subst_productTotal

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
