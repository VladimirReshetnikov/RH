import IPRADerivations.Algebra.DividedPowers.TableVanishing
import IPRADerivations.Algebra.DividedPowers.TableOrder
import IPRADerivations.Algebra.FiniteSeries.CongruencePart

/-! # A denominator with constant term one in a first-order recurrence

If an error vanishes through degree n−1, its derivative vanishes
through degree n−2. A positive-order factor therefore kills that
derivative at length n. In particular the factor 1−XZ acts as
the identity on the derivative when X has zero constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem zero_times_slope (X E : PTm n)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (he : ofTable c E = 0) :
    ofTable c X * slope c E = 0 := by
  have low := jet_vanish_of_constant c.q c.F c.N X hx
  have vanish := of_table_zero_vanish c _ (of_table_diff_zero c E he)
  have prod := table_vanish_full _ _ c.R c.S _ _ _ low vanish
  unfold slope
  rw [← of_table_reduced c (tableDiff c.N E)]
  exact of_table_congr c prod

variable [ModularCoefficients]

theorem table_zero_step (X Z E : PTm n)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (init : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F)
    (he : ofTable c E = 0)
    (hd : (1 - ofTable c X * ofTable c Z) * slope c E = 0) :
    ofTable {c with N := succ c.N} E = 0 := by
  apply of_table_zero_of_slope c E init
  rw [_root_.sub_mul, _root_.one_mul, _root_.mul_comm (ofTable c X),
    _root_.mul_assoc, zero_times_slope c X E hx he] at hd
  simpa using hd

#print axioms zero_times_slope
#print axioms table_zero_step

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
