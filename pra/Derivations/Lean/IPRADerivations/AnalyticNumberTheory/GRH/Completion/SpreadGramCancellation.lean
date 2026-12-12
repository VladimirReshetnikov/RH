import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramSplit

/-! If the mixed term vanishes, the energy of the discarded
columns equals their pairing against all columns. This cancellation
uses rational values and allows arbitrary codes at the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subtract (u a b y : PTm n)
    (e : Γ ⊢[PRAAx] relation qone qone a u a)
    (f : Γ ⊢[PRAAx] relation qone qone u b y) :
    Γ ⊢[PRAAx] qmul qone b ≐ qmul qone y := by
  unfold relation at e f
  have t : Γ ⊢[PRAAx] qsub (qadd u (qmul qone b)) (qadd a (qmul qone u)) ≐
      qsub (qmul qone y) (qmul qone a) := by
    ipra_rw [f,e] using [subst_qsub]
  refine Prf.eqTrans ?_ ((qadd_congr t (.eqRefl a)).eqTrans ?_) <;> ipra_gauss_eq

theorem cancel_mixed {x t y z a c u b : PTm n}
    (ex : Γ ⊢[PRAAx] x ≐ t) (ea : Γ ⊢[PRAAx] a ≐ c)
    (h : Γ ⊢[PRAAx] relation qone qone t y z)
    (e : Γ ⊢[PRAAx] relation qone qone a u c)
    (f : Γ ⊢[PRAAx] relation qone qone u b y) :
    Γ ⊢[PRAAx] relation qone qone x b z := by
  ipra_rw [← ea] at e using [subst_relation]
  exact (qadd_congr ex (subtract u a b y e f)).eqTrans h

#print axioms cancel_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
