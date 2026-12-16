import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenAllowance

/-! # The two comparisons needed to transfer an open-cell estimate

The mixed test uses the frame amount and the diagonal test uses
the main moment. Both use the same cutoff and its normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts unipotent wide)
open SpreadLinkConditions (tests)
open SpreadLinkFilling (bessel)
open SpreadNeighborRankWeights.Program (factorials numerator payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b q r k f ρ N w u H P Q B d C : PTm n}
open SpreadBesselFactorials (series)
open SpreadLinkReserve (reserve)
open SpreadNeighborRankWeights.Program (cardinalities)

variable {R L X J W : PTm n}

def budgets (R d L b q r N k f ρ w u H P Q B C : PTm n) :=
  let X := amount B d C N P Q b k f ρ
  let v := divisor P Q b w H u k f ρ
  le one v ⋏
  le (L*X) (pw b (quo (k*f) (num 3))*(v*(R*(d*d)))) ⋏
  le (v*(bessel q r k f ρ B*d)) (pw N (k*f)*X*decay b k f)

ipra_subst budgets [subst_amount,subst_divisor,SpreadLinkFilling.subst_bessel,subst_decay]

theorem budgets_of_volume (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (gap : Γ ⊢[PRAAx] le k H)
    (hw : Γ ⊢[PRAAx] le one W)
    (forward : Γ ⊢[PRAAx] SpreadLinkRatio.volume P Q k f ρ (X*reserve f (lifts ρ)) J
      (series k (pred (lifts ρ))))
    (card : Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C X (numerator b w H u k f ρ J) W) :
    Γ ⊢[PRAAx] budgets R d L b q r N k f ρ w u H P Q B C := by
  have size : Γ ⊢[PRAAx] le (k+(two*ρ+one)) b := by
    unfold tests at arith
    ipra_rcases arith as ⟨_,_,_,_,_,hk,_,wb,_,small⟩
    unfold lifts SpreadBesselColumns.extra at small
    ipra_le! with [small,hk,wb]
  exact .andI (divisor_positive arith hp gap) (.andI (main_bound arith hp hq hw forward card)
    (allowance B d arith size card.andE₁))

#print axioms budgets_of_volume

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
