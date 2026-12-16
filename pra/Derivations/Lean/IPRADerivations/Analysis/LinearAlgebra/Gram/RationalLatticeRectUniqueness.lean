import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRestore
import IPRADerivations.Foundations.RadixUniqueness

/-! # Two layers of digits determine a bounded rectangular key -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalSupMetric (subst_denominatorOf)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

private theorem unique_word {B L x y : PTm n} (hm : Γ ⊢[PRAAx] le one B)
    (hx : Γ ⊢[PRAAx] lt x (pw B L)) (hy : Γ ⊢[PRAAx] lt y (pw B L))
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      rem (quo (Syn.shift x) (pw (Syn.shift B) (var 0))) (Syn.shift B) ≐
      rem (quo (Syn.shift y) (pw (Syn.shift B) (var 0))) (Syn.shift B))) :
    Γ ⊢[PRAAx] x ≐ y :=
  eq_of_digits B L x y hm hx hy (e.allOpen.wk.impE .hyp0)

def sameDigits (M q t k l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
    readDigit (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift k))
      (var 1) (var 0) ≐
    readDigit (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift l))
      (var 1) (var 0)))

theorem eq_of_readDigit {l : PTm n} (hm : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] lt k (pw (pw M t) q)) (hl : Γ ⊢[PRAAx] lt l (pw (pw M t) q))
    (e : Γ ⊢[PRAAx] sameDigits M q t k l) : Γ ⊢[PRAAx] k ≐ l := by
  apply unique_word (pw_one_le hm t) hk hl
  have row := e.allOpen.wk.impE (Prf.hyp0 (Γ := Γ.map Fm.shift))
  ipra_enter [hi] with [hm]
  refine unique_word hm (div_mod_at (Common.pos_of_one_le (pw_one_le hm _))).andE₂
    (div_mod_at (Common.pos_of_one_le (pw_one_le hm _))).andE₂ ?_
  simp only [Syn.shift,pw,rem,quo,subst_ap2,Syn.subst_var]
  exact row

#print axioms eq_of_readDigit

end LeanProofs.IPRA.Analysis.RationalLatticeBox
