import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFirstShift

/-! The negative part of the sampled complete sum costs at most four
units per word whenever the quadratic phase is nonconstant on
its polar radical. This holds at even and composite conductors. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (panel bias realBody reverse_balance)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direct_column (A : System) (F : PTm 2) (α x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] column A.valueBody F (inst1 A.q x) (inst1 A.d x) α zero x x ≐
      ap2 (sumF (A.read F)) (A.size x) x := by
  apply sum_congr_bounded
  ipra_enter [_hi] with [hq] using [subst_orbitData,subst_inst1]
  rw [read_at]
  refine (column_at A.valueBody F _ _ _ _ _ _).eqTrans (congrInst2 F ?_ (.eqRefl _))
  rw [value_at]
  ipra_rw [zero_mul,add_zero] using [subst_argument]
  exact rem_rem' _ (Common.pos_of_two_le hq)

theorem direct (A : System) (W : PTm 1) (h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hw : Γ ⊢[PRAAx] le one (inst1 W x))
    (rad : Γ ⊢[PRAAx] A.radical h x)
    (nz : Γ ⊢[PRAAx] le one (rem (A.response h x) (inst1 A.q x))) :
    Γ ⊢[PRAAx] le (loss (A.samples (panel A.q W)) (A.size x) x) (A.size x*num 4) := by
  have m := mean _ _ _ _ _ _ _ _ _ _ hq (A.affine_slope h x hq rad)
    (reverse_balance A.q W _ _ (le_trans Common.one_le_two hq) hw nz)
  exact Order.monus_le_of_le_add (le_congr (A.direct_column _ _ _ hq)
    (congrAdd (A.direct_column _ _ _ hq) (.eqRefl _)) m)

theorem pay_four (q k d f L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ k))
    (low : Γ ⊢[PRAAx] le L (pw q d*num 4)) :
    Γ ⊢[PRAAx] le (pw q (f+num 3)*L) (common k f (num 11) d) := by
  let C := pw q (f+num 3)
  have p := le_trans Common.one_le_two hq
  have paid := scale_paid k f (num 11) d q p cut
  have c : Γ ⊢[PRAAx] le (C*num 4) (num 4*C*C*num 11) := by
    have t : Γ ⊢[PRAAx] le one (C*num 11) :=
      Common.one_le_mul _ _ (pw_one_le p _) (by ipra_le!)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (C*num 4) t)
  exact le_trans (mul_le_mul_left C low) (le_congr (by ipra_ring) paid.andE₂
    (mul_le_mul_left (pw q d) (le_trans c paid.andE₁)))

#print axioms direct
#print axioms pay_four

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
