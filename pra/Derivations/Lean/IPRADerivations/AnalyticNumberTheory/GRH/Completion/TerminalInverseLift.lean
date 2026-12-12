import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossInverse

/-! Lift an inverse from a representative G of E modulo C. If
E = C P + G and G U = C Q + 1, the second decomposition of U E
has quotient U P + Q and constant remainder. Uniqueness gives the
exact buffer equality used by the original test. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMonicReduction (constant reducedQuotient reducedRemainder reduction_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation leftPad pad_length pad_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open TerminalCrossInverse (inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combine (U P Q a b : PTm n) :=
  let A := product U P a b
  added (leftPad A (length Q)) (leftPad Q (succ (a+b))) (succ (a+b)+length Q)

ipra_subst combine

theorem combined (U P Q a b z : PTm n)
    (hU : Γ ⊢[PRAAx] length U ≐ succ a) (hP : Γ ⊢[PRAAx] length P ≐ succ b) :
    Γ ⊢[PRAAx] evaluate (combine U P Q a b) z ≐
      qadd (qmul (evaluate U z) (evaluate P z)) (evaluate Q z) := by
  let A := product U P a b
  have left := (pad_length A (length Q) (Γ := Γ)).eqTrans
    ((congrAdd (.eqRefl _) (product_length U P a b)).eqTrans (add_comm _ _))
  have right := pad_length (Γ := Γ) Q (succ (a+b))
  exact (added_evaluation _ _ _ z left right).eqTrans
    (qadd_congr ((pad_evaluation _ _ _).eqTrans (product_evaluation U P a b z hU hP)) (pad_evaluation _ _ _))

private theorem rearrange (C U P G Q R : PTm n)
    (h : Γ ⊢[PRAAx] qmul G U ≐ qadd (qmul C Q) R) :
    Γ ⊢[PRAAx] qmul U (qadd (qmul C P) G) ≐ qadd (qmul C (qadd (qmul U P) Q)) R := by
  have e : Γ ⊢[PRAAx] qmul U (qadd (qmul C P) G) ≐ qadd (qmul C (qmul U P)) (qmul G U) := by
    ipra_gauss_eq
  exact e.eqTrans ((qadd_congr (.eqRefl _) h).eqTrans (by ipra_gauss_eq))

theorem decomposition (C E U P Q G m a b d z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (head : Γ ⊢[PRAAx] entry C zero ≐ qone) (hE : Γ ⊢[PRAAx] length E ≐ succ d)
    (hU : Γ ⊢[PRAAx] length U ≐ succ a) (hP : Γ ⊢[PRAAx] length P ≐ succ b)
    (residue : Γ ⊢[PRAAx] evaluate E z ≐ qadd (qmul (evaluate C z) (evaluate P z)) (evaluate G z))
    (unit : Γ ⊢[PRAAx] qmul (evaluate G z) (evaluate U z) ≐
      qadd (qmul (evaluate C z) (evaluate Q z)) (evaluate (constant qone m) z)) :
    let S := product U E a d
    Γ ⊢[PRAAx] qadd (qmul (evaluate C z) (evaluate (reducedQuotient C S m (a+d)) z))
        (evaluate (reducedRemainder C S m (a+d)) z) ≐
      qadd (qmul (evaluate C z) (evaluate (combine U P Q a b) z)) (evaluate (constant qone m) z) := by
  intro S
  have e := reduction_evaluation C S m (a+d) z hm hC head (product_length U E a d)
  refine e.eqSymm.eqTrans ((product_evaluation U E a d z hU hE).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) residue).eqTrans ((rearrange _ _ _ _ _ _ unit).eqTrans
    (qadd_congr (qmul_congr (.eqRefl _) (combined U P Q a b z hU hP).eqSymm) (.eqRefl _)))

theorem lifted (C E U P Q m a b d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (head : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (h : Γ ⊢[PRAAx] sameDecomposition C (reducedQuotient C (product U E a d) m (a+d))
      (combine U P Q a b) (reducedRemainder C (product U E a d) m (a+d)) (constant qone m)) :
    Γ ⊢[PRAAx] inverse C m U a E d :=
  TerminalInverseConstant.unique _ _ _ _ _ (a+b+length Q) hm hC head
    ((added_length _ _ _).eqTrans (by ipra_ring)) h

#print axioms decomposition
#print axioms lifted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseLift
