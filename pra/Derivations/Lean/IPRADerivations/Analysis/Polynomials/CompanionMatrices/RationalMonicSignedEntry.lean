import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIntegralAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedProduct

/-! # Signed regular representation of a monic quotient

For a monic polynomial F with integral tail and a signed vector f,
read each entry of the multiplication matrix of f as a signed
integer. Re-encoding gives exactly the original entry, and the
column for multiplication by 1 is the input vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion
  (integerRows subst_integerRows)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical)
open GaussianSignedAction (code read subst_read subst_code reads subst_reads integers)
open GaussianSignedScalar (signed_balance)
open GaussianTranslatedNonconstant (recode_eq)
open RationalSignedPowerBasis (polynomial subst_polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedMatrix (f : ZB) (F m y : PTm n) := action F (polynomial f m y) m

def signedEntry (f : ZB) (F m i j y : PTm n) : ZT n :=
  read (cell (signedMatrix f F m y) i j)

ipra_subst signedMatrix [subst_action,subst_polynomial]
ipra_subst signedEntry [subst_read,subst_cell,subst_signedMatrix]

theorem action_integers (F G m : PTm n) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (hg : Γ ⊢[PRAAx] integerRows G m zero) :
    Γ ⊢[PRAAx] integers (action F G m) m := by
  unfold integers
  ipra_enter [hi,hj] with [hf,hg] using [subst_action,subst_integerRows]
  exact integer_at _ _ _ _ _ hf hg hi hj

theorem signed_integers (f : ZB) (F m y : PTm n) (hf : Γ ⊢[PRAAx] integerRows F m zero) :
    Γ ⊢[PRAAx] integers (signedMatrix f F m y) m :=
  action_integers _ _ _ hf (RationalSignedPowerBasis.integer f m y)

theorem signed_entry (f : ZB) (F m i j y : PTm n) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (signedMatrix f F m y) i j ≐ code (signedEntry f F m i j y) := by
  have hc : Γ ⊢[PRAAx] canonical (cell (signedMatrix f F m y) i j) :=
    GaussianScalarDeterminant.evaluated_canonical _ _ _ _ _ hi hj
  exact (recode_eq _ hc).eqSymm.eqTrans
    (GaussianSignedAction.integer_at (signed_integers f F m y hf) hi hj)

theorem signed_first (f : ZB) (F m i y : PTm n) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq (signedEntry f F m i zero y) (f.val i y) := by
  have h := reads_polynomial (Γ := Γ) f F m y
  refine signed_balance ((signed_entry f F m i zero y hf hi (le_trans (Common.one_le_succ i) hi)).eqSymm.eqTrans ?_)
  change Γ ⊢[PRAAx] cell (action F (polynomial f m y) m) i zero ≐ code (f.val i y)
  ipra_elim h at i with [hi] using [reads,subst_cell,subst_code,ZB.subst_val]

#print axioms action_integers
#print axioms signed_integers
#print axioms signed_entry
#print axioms signed_first

end LeanProofs.IPRA.Analysis.RationalMonicAction
