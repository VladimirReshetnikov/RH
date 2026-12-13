import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralLabels

/-! Evaluate the bounded sum of a constant Gaussian code times a delta at any in-range index. Both orders of multiplication are covered. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul canonical subst_qmul)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMatrixFiniteSums (sum_delta_canonical delta_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def spike (t : PTm 2) (N x q i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    inst2 t (var 0) (Syn.shift x) ≐ qmul (Syn.shift q) (delta (Syn.shift i) (var 0)))
ipra_subst spike [Syn.subst_shift,Syn.shift_subst]

theorem fold (t : PTm 2) (N x q i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hq : Γ ⊢[PRAAx] canonical q) (e : Γ ⊢[PRAAx] spike t N x q i) :
    Γ ⊢[PRAAx] sum t N x ≐ q := by
  refine Prf.eqTrans ?_ (sum_delta_canonical (var 1) N i q hi hq)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hr]
  exact (e.allOpen.wk.impE hr).eqTrans ((qmul_commutative _ _).eqTrans
    (delta_body_at (var 1) _ _ _).eqSymm)

#print axioms fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
