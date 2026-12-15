import IPRADerivations.Algebra.DividedPowers.SignedTheta
import IPRADerivations.Algebra.DividedPowers.TableActionSlope

/-! # The signed theta column and its initial segments

Longer histories leave all earlier entries unchanged. Any encoding
that gives the same reduced column may replace the theta output of
the second-order system. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integerTheta (b : ℕ) (C d : PTm n) := sequence readT (succ d) (integerHistory b C d)
ipra_subst integerTheta [subst_sequence,subst_integerHistory]

theorem integer_theta_prefix (b : ℕ) (C d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] sameThrough (integerTheta b C m) (integerTheta b C d) m := by
  have eq := readT_through (integer_history_prefix b C d m hm)
  unfold sameThrough
  ipra_enter [hi] with [hm] using [subst_integerTheta,subst_integerHistory]
  refine (sequence_decode readT (Common.lt_succ_of_le hi)).eqTrans ?_
  refine .eqTrans ?_ (sequence_decode readT (Common.lt_succ_of_le (le_trans hi hm))).eqSymm
  simpa only [Syn.shift,subst_integerHistory] using eq.allOpen.wk.impE hi

variable [Coefficients] [ModularCoefficients] (c : TableContext Γ)

theorem integer_second_order_of_column (b : ℕ) (C T : PTm n)
    (eq : Γ ⊢[PRAAx] T ≐ integerColumn b readT c.q c.F c.R c.S c.N C) :
    let col := fun f => integerColumn b f c.q c.F c.R c.S c.N C
    SecondOrderTheta c (constantTable c (pairImage c.q c.F c.R c.S C)) 0
      (col readX) (col readY) (col readV) T (b : Carrier c) := by
  intro col
  have s := integer_second_order c b C
  refine ⟨s.ix,s.iu,s.iv,(entry_congr eq (.eqRefl _)).eqTrans s.it,s.sx,s.su,s.sv,?_⟩
  rw [slope_congr c eq,of_table_congr c eq]
  exact s.st

#print axioms integer_theta_prefix
#print axioms integer_second_order_of_column

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
