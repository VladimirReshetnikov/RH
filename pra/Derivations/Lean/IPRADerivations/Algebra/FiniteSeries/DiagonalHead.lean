import IPRADerivations.Algebra.FiniteSeries.LacunarySquare

/-! # Isolate the first square in the diagonal expansion -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap_diagonal_zero (q F R S N A p : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] gapPower q F R S N A p zero zero ≐ jetPower q F R S N A two := by
  refine (gap_diagonal _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (jet_power_add _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine jet_power_congr _ _ _ _ _ (.eqRefl _) ?_
  ipra_rw [pw_zero]
  ipra_ring

def diagonalTail (q F R S N A p t : PTm n) :=
  jetSum (offB diagonalRowsBody) q F N t (pairT one (lacunaryData q F R S N A p one (succ t)))
omit [Coefficients] in
ipra_subst diagonalTail [subst_jetSum,subst_lacunaryData]

theorem diagonal_head (q F R S N A p t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let G := gapRow q F R S N A p one (succ t) zero
    let add := jetAdd q F N
    Γ ⊢[PRAAx] diagonalRows q F R S N A p (succ t) ≐
      add (jetPower q F R S N A two) (add (add G G) (diagonalTail q F R S N A p t)) := by
  intro G add
  let d := lacunaryData q F R S N A p one (succ t)
  have pos := le_trans Common.one_le_two hq
  refine (jet_sum_head diagonalRowsBody (offB diagonalRowsBody) q F N t d (pairT one d) pos ?_).eqTrans ?_
  · ipra_enter [_hi]
    exact ((inst2_offB_pair _ _ _ _).eqTrans (congrInst2 _ (by ipra_ring) (.eqRefl _))).eqSymm
  · have head := (diagonal_rows_at q F R S N A p (succ t) zero (Γ := Γ)).eqTrans
      (jet_add_congr _ _ _ (gap_diagonal_zero _ _ _ _ _ _ _ hq hF hR) (.eqRefl _))
    exact (jet_add_congr _ _ _ head (.eqRefl _)).eqTrans (jet_add_assoc _ _ _ _ _ _ pos)

#print axioms gap_diagonal_zero
#print axioms diagonal_head

end LeanProofs.IPRA.Algebra.FiniteSeries
