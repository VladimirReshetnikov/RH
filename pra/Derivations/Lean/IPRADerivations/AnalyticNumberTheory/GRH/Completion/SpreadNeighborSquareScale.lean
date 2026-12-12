import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormTargets

/-! The test of a trace equation is unchanged when its matrix
and target carry the same positive integer factor. This uses
cancellation in the canonical rational coding before taking any
residue, so it needs no coprimality with the eventual modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianPolynomialDeterminantTerms (cell)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadOrthogonalProjector (product_canonical)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborTraceScale (scaled times after entry)
open SpreadNeighborShellCheck (miss matched)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q z D T A N u : PTm n}

theorem cancel_price (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] canonical q) (b : Γ ⊢[PRAAx] canonical z)
    (h : Γ ⊢[PRAAx] qmul (signed D zero) q ≐ qmul (signed D zero) z) :
    Γ ⊢[PRAAx] q ≐ z := by
  have e := (qmul_commutative _ _).eqTrans (h.eqTrans (qmul_commutative _ _))
  exact (recode_eq _ a).eqSymm.eqTrans ((SpreadNeighborClearing.recover hd q).eqSymm.eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans ((SpreadNeighborClearing.recover hd z).eqTrans (recode_eq _ b))))

theorem miss_price (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] canonical q) (b : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] miss (qmul (signed D zero) q) (qmul (signed D zero) z) ≐ miss q z := by
  ipra_rcases eq_or_ne q z as e | e with [hd,a,b]
  · exact (matched (qmul_congr (.eqRefl _) e)).eqTrans (matched e).eqSymm
  · refine congrMonus (.eqRefl _) ((eqb_of_ne ?_).eqTrans (eqb_of_ne e).eqSymm)
    exact .impI (e.wk.impE (cancel_price hd.wk a.wk b.wk Prf.hyp0))

theorem miss_pull (X : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] lt zero N)
    (h : Γ ⊢[PRAAx] scaled T A (signed D zero) N)
    (e : Γ ⊢[PRAAx] u ≐ qmul (signed D zero) z) (b : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] miss (cell (pull T X N) zero zero) u ≐
      miss (cell (pull A X N) zero zero) z := by
  have g : Γ ⊢[PRAAx] scaled (pull T X N) (pull A X N) (signed D zero) N :=
    after _ (times _ h)
  exact (congrMonus (.eqRefl _) (Common.congrEqb (entry g hn hn) e)).eqTrans
    (miss_price hd (product_canonical _ _ _ _ _ _ _ hn hn) b)

#print axioms miss_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
