import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramExtension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramMixedHadamard
import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramCauchySchwarz
import IPRADerivations.Core.SpecializeTactic

/-! Complete an aggregate squared covolume bound by charging only
the squared lengths of the new columns. The original columns do not
need individual estimates. The two completed self bounds pay for the
cross determinant at a pair of conjugate places. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign sign_multiply subst_sign)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet)
open RationalAlgebra (multiply_associative multiply_congr multiply_monotone₂)
open RationalArgmin (rationalLE rationalLE_congr eq_le transitive subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (embed_multiply embed_one embed_canonical rational_equal_of_embed)
open RationalIntegerNormalization (normalize)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open TerminalCrossGramCauchySchwarz (cross_gram_bound_of_self_caps)
open TerminalGramExtension (extension)
open TerminalGramPivot (sign_det sign_diag)
open TerminalHadamardScalar (power_sign)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramMixedHadamard (auxiliaryColumns subst_auxiliaryColumns)
open TerminalRowGramPivotOrder (determinantValue subst_determinantValue)
open TerminalRowMinorGram (crossGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (w : PTm 2) (A b r x L M j : PTm n) :=
  rationalLE (determinantValue w A b (r+j) x) (multiply L (power M j))

ipra_subst budget

theorem start (w : PTm 2) (A b r x L M : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (determinantValue w A b r x) L) :
    Γ ⊢[PRAAx] budget w A b r x L M zero := by
  unfold budget
  ipra_rw [add_zero r,power_zero M] using [subst_determinantValue,subst_multiply,subst_rationalLE]
  exact transitive h (eq_le (rational_equal_of_embed _ _
    ((embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) embed_one).eqTrans
      (qmul_one_right _ (embed_canonical _)))).eqSymm))

theorem advance (w : PTm 2) (A b N r x L M j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r N)
    (hl : Γ ⊢[PRAAx] sign L) (hm : Γ ⊢[PRAAx] sign M)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w A b N r x M)
    (hj : Γ ⊢[PRAAx] lt j (monus N r))
    (ih : Γ ⊢[PRAAx] budget w A b r x L M j) :
    Γ ⊢[PRAAx] budget w A b r x L M (succ j) := by
  have live : Γ ⊢[PRAAx] lt (r+j) N :=
    le_congr (add_succ r j) (eq_add_of_le hr).eqSymm (add_le_add_left r hj)
  ipra_specialize aux at (r+j) as cap with [live,le_add_right r j] using [auxiliaryColumns,subst_diagonalValue]
  have base := extension w A b (r+j) x hb
  have bound := transitive base (multiply_monotone₂ _ _ _ _ (sign_diag w A b x (r+j))
    (sign_multiply _ _ hl (power_sign M j hm)) ih cap)
  unfold budget
  ipra_rw [add_succ r j,power_succ M j] using [subst_determinantValue,subst_multiply,subst_rationalLE]
  exact rationalLE_congr (.eqRefl _) (multiply_associative _ _ _) bound

theorem aggregate (w : PTm 2) (A b N r x L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r N)
    (hm : Γ ⊢[PRAAx] sign M)
    (selected : Γ ⊢[PRAAx] rationalLE (determinantValue w A b r x) L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w A b N r x M) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (multiply L (power M (monus N r))) := by
  have hl := nonnegative_of_lower _ _ (sign_det w A b r x hb) selected
  have result : Γ ⊢[PRAAx] budget w A b r x L M (monus N r) := by
    ipra_induct_upto (monus N r) (by exact le_QF _ _) using [subst_budget]
    · exact start w _ _ _ _ _ _ selected
    · ipra_step [ih,hj] with [hb,hr,hl,hm,aux] using [subst_sign,subst_auxiliaryColumns,subst_budget]
      exact advance w _ _ _ _ _ _ _ _ hb hr hl hm aux hj ih
  unfold budget at result
  ipra_rw [(eq_add_of_le hr).eqSymm] at result using [subst_determinantValue,subst_rationalLE]
  exact result

def side (w : PTm 2) (A b N r x L M : PTm n) :=
  rationalLE (determinantValue w A b r x) L ⋏ auxiliaryColumns w A b N r x M

ipra_subst side

theorem paired (w : PTm 2) (A B b N r x L M U V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r N)
    (hm : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (left : Γ ⊢[PRAAx] side w A b N r x L M)
    (right : Γ ⊢[PRAAx] side w B b N r x L M)
    (price : Γ ⊢[PRAAx] rationalLE (multiply L (power M (monus N r))) (normalize (ZT.ofNat U) V)) :
    Γ ⊢[PRAAx] bounded (scalarDet (crossGram w A B b N x) N) U V :=
  cross_gram_bound_of_self_caps w A B b N x U V hb hv
    (transitive (aggregate w A b N r x L M hb hr hm left.andE₁ left.andE₂) price)
    (transitive (aggregate w B b N r x L M hb hr hm right.andE₁ right.andE₂) price)

#print axioms aggregate
#print axioms paired

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion

namespace LeanProofs.IPRA.Analysis.RowGramCompletion

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion
  (budget subst_budget start advance aggregate side subst_side paired)

end LeanProofs.IPRA.Analysis.RowGramCompletion
