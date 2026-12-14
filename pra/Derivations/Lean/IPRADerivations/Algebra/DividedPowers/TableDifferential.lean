import IPRADerivations.Algebra.DividedPowers.TablePrefix
import IPRADerivations.Algebra.DividedPowers.TableDerivative

/-! # Differentiating expressions in the divided-power ring

The input precision must include one more entry than the desired
output. Both the value and its derivative are read in the same
quotient at the smaller precision. -/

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

def slope (A : PTm n) : Carrier c := ofTable c (tableDiff c.N A)

theorem slope_mul (M A B : PTm n) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (tableMul c.q c.F c.R c.S M A B) =
      slope c A * ofTable c B + ofTable c A * slope c B :=
  of_table_congr c (table_diff_mul _ _ _ _ _ _ _ _ (table_modulus_pos c) h)

theorem slope_add (M A B : PTm n) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetAdd c.q c.F M A B) = slope c A + slope c B :=
  of_table_congr c (table_diff_add _ _ _ _ _ _ h)

theorem slope_neg (M A : PTm n) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetScale c.q c.F M (pred c.q) A) = -slope c A :=
  of_table_congr c (table_diff_scale _ _ _ _ _ _ h)

theorem slope_const (M a : PTm n) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetConst c.q c.F M a) = 0 :=
  of_table_congr c (table_diff_const _ _ _ _ _ h)

theorem of_table_unit_long (M : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetUnit c.q c.F c.R c.S M) = 1 :=
  of_table_const_long c _ _ h

theorem slope_unit (M : PTm n) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetUnit c.q c.F c.R c.S M) = 0 :=
  slope_const c _ _ h

#print axioms slope_mul
#print axioms slope_add
#print axioms slope_neg
#print axioms slope_const
#print axioms of_table_unit_long
#print axioms slope_unit

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
