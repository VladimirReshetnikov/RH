import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialPolynomialTail

/-! # Maximum cost over a family of exponential sums

Each row i uses input (i,x) and has N terms. The two maxima
for amplitudes and arguments determine a common exponential
order before choosing the rotation grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open LeanProofs.IPRA.Foundations.RangeMaximum (mx le_mx)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i M : PTm n}

def costBody (f : PTm 2) : PTm 2 :=
  cost f (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def largest (f : PTm 2) (N M x : PTm n) := mx (costBody f) M (pairT N x)

def commonOrder (f : PTm 2) (N M x Q : PTm n) :=
  order N (largest (fstT f) N M x) (largest (sndT f) N M x) Q

ipra_subst largest [mx,subst_ap2,subst_pairT]
ipra_subst commonOrder [subst_order,subst_largest]

theorem cost_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (costBody f) i (pairT N x) ≐ cost f N (pairT i x) := by
  ipra_eval! [costBody,subst_cost,subst_pairT]

theorem cost_le_largest (f : PTm 2) (N x : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] le (cost f N (pairT i x)) (largest f N M x) :=
  le_congr (cost_at f N x i) (.eqRefl _) (le_mx (costBody f) hi)

def tables (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  table f (fstT a) (sndT a) (fstT b) (sndT b) (pairT (var 0) x)

def tableData (m r K N x : PTm n) := pairT (pairT m r) (pairT (pairT K N) x)

ipra_subst tableData

theorem tables_at (f : PTm 2) (m r K N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tables f) i (tableData m r K N x) ≐ table f m r K N (pairT i x) := by
  ipra_eval! [tables,tableData,subst_table,subst_pairT]

#print axioms cost_at
#print axioms cost_le_largest
#print axioms tables_at

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
