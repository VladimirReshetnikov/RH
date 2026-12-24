import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.RadixUniqueness

/-! # Base-b digits as a column of rational integers

The input word need not fit into the available rows. Only the
uniqueness statement needs the bound by the number of words. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell table subst_table)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {m b z w i j : PTm n}

def digitBody : PTm 3 :=
  natCode (dg (fstT (var 2)) (var 0) (sndT (var 2)))

def column (m b z : PTm n) := table digitBody m one (pairT b z)

ipra_subst column [subst_table,subst_pairT]

theorem cell_read (b z : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (column m b z) i j ≐ natCode (dg b i z) := by
  ipra_table hi hj [digitBody,subst_natCode,dg]

theorem digit_le (r i z : PTm n) :
    Γ ⊢[PRAAx] le (dg (succ r) i z) r :=
  Order.le_of_lt_succ (dg_lt (Common.pos_of_one_le (Common.one_le_succ r)) i z)

theorem word_eq (hb : Γ ⊢[PRAAx] le one b) (hz : Γ ⊢[PRAAx] lt z (pw b m))
    (hw : Γ ⊢[PRAAx] lt w (pw b m))
    (same : lt (var 0) (Syn.shift m) :: Γ.map Fm.shift ⊢[PRAAx]
      dg (Syn.shift b) (var 0) (Syn.shift z) ≐ dg (Syn.shift b) (var 0) (Syn.shift w)) :
    Γ ⊢[PRAAx] z ≐ w :=
  eq_of_digits b m z w hb hz hw same

#print axioms cell_read
#print axioms digit_le
#print axioms word_eq

end LeanProofs.IPRA.Analysis.RationalDigitColumns
