import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianBoundedResidue
import IPRADerivations.Core.OrderTactics

/-! A congruence is exact when the modulus exceeds the sum
of the signed magnitudes of the two entries. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadNeighborIntegral (integer)
open SpreadNeighborScalar (residue plus minus)
open SourceCoefficientReductionSignedScalar (signed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D a b c d q z r A : PTm n}

theorem cross (hd : Γ ⊢[PRAAx] le two D)
    (e : Γ ⊢[PRAAx] rem (a+pred D*b) D ≐ rem (c+pred D*d) D) :
    Γ ⊢[PRAAx] rem (a+d) D ≐ rem (c+b) D := by
  have p := Common.pos_of_two_le hd
  have u := rem_add_congr p e (.eqRefl (rem (b+d) D))
  refine (rem_add_mul' (q := b) p).eqSymm.eqTrans (Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _))
    (u.eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_mul' (q := d) p))))
  all_goals ipra_rw [p,pred_succ]; ipra_ring

theorem recover (hd : Γ ⊢[PRAAx] le two D)
    (h : Γ ⊢[PRAAx] tracks q D r A) (hc : Γ ⊢[PRAAx] canonical q)
    (hz : Γ ⊢[PRAAx] integer z) (zc : Γ ⊢[PRAAx] canonical z)
    (large : Γ ⊢[PRAAx] lt (A + magnitude z) D)
    (hit : Γ ⊢[PRAAx] rem r D ≐ rem (residue z D) D) :
    Γ ⊢[PRAAx] q ≐ z := by
  have v := cross hd (h.andE₁.andE₂.eqTrans hit)
  refine (recode_eq _ hc).eqSymm.eqTrans (h.andE₁.andE₁.eqTrans (Prf.eqTrans (signed_congr ?_)
    (hz.eqSymm.eqTrans (recode_eq _ zc))))
  have bound : Γ ⊢[PRAAx] lt (plus q+minus q+(plus z+minus z)) D :=
    lt_of_le_of_lt (add_le_add_right _ h.andE₂) large
  exact (Euler.rem_small hd (show Γ ⊢[PRAAx] lt (plus q + minus z) D by ipra_le! with [bound])).eqSymm.eqTrans
    (v.eqTrans (Euler.rem_small hd (by ipra_le! with [bound])))

#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
