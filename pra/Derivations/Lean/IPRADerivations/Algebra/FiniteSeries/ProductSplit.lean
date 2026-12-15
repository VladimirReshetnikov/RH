import IPRADerivations.Algebra.FiniteSeries.TupleProduct
import IPRADerivations.Algebra.FiniteSeries.UnitAction
import IPRADerivations.Core.SumSplit

/-! # Splitting indexed products at a variable cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_product_unit (f : PTm 2) (q F R S N m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetProduct f q F R S N m x) (jetUnit q F R S N) ≐
      jetProduct f q F R S N m x := by
  ipra_induct m using [subst_jetMul,subst_jetUnit,subst_jetProduct]
  · ipra_rw [jet_product_zero] using [subst_jetMul]
    exact jet_unit_square _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetMul,subst_jetUnit,subst_jetProduct]
    ipra_rw [jet_product_succ] using [subst_jetMul]
    exact jet_mul_unit_left _ _ _ _ _ _ _ hq hF hR ih

theorem jet_product_length (f : PTm 2) (q F R S N x : PTm n) {a b : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] jetProduct f q F R S N a x ≐ jetProduct f q F R S N b x := by
  ipra_rw [e] using [subst_jetProduct]

theorem jet_product_split (f : PTm 2) (q F R S N x M K : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetProduct f q F R S N (M+K) x ≐ jetMul q F R S N
      (jetProduct f q F R S N M x) (jetProduct (offB f) q F R S N K (pairT M x)) := by
  ipra_induct K using [subst_jetProduct,subst_jetMul]
  · refine (jet_product_length _ _ _ _ _ _ _ (add_zero _)).eqTrans (Prf.eqSymm ?_)
    exact (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_product_zero _ _ _ _ _ _ _)).eqTrans
      (jet_product_unit _ _ _ _ _ _ _ _ hq hF hR)
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetProduct,subst_jetMul]
    ipra_scope k sh Δ shifting [q,F,R,S,N,M,x]
    have tail := (jet_product_succ (Γ := Δ) (offB f) q' F' R' S' N' k (pairT M' x')).eqTrans
      (jet_mul_congr _ _ _ _ _ (.eqRefl _) (inst2_offB_pair f k M' x'))
    refine (jet_product_length _ _ _ _ _ _ _ (add_succ _ _)).eqTrans
      ((jet_product_succ _ _ _ _ _ _ _ _).eqTrans ?_)
    exact (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans
      ((jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) tail.eqSymm))

#print axioms jet_product_unit
#print axioms jet_product_length
#print axioms jet_product_split

end LeanProofs.IPRA.Algebra.FiniteSeries
