import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceReadout

/-! With the natural address layout the sampled image and every one of its
coefficients are now determined from the local data, without a separate grid hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (setup)
open MinorSubst (volume)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem addressed_samples (T D Z Q G C m N H : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] addressed T D Q G C m N) :
    Γ ⊢[PRAAx] matchesGrid T D Z Q (succ (degree T D Q))
      (image T D Q (table T D Z Q) G C m N) H :=
  coherent_samples _ _ _ _ _ _ _ _ _ H a (addressed_coherent T D Z Q G C m N h)

theorem addressed_coefficient (T D Z Q G C m N e : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] addressed T D Q G C m N)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    let d := degree T D Q
    Γ ⊢[PRAAx] exponentCoefficient (image T D Q (table T D Z Q) G C m N)
      (d * pw (succ d) (volume Q N m)) e ≐ coefficients T D Z Q (succ d) e :=
  coherent_coefficient _ _ _ _ _ _ _ _ _ e a (addressed_coherent T D Z Q G C m N h) ok

theorem addressed_coefficient_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (let T := var 0
     let D := var 1
     let Z := var 2
     let Q := var 3
     let G := var 4
     let C := var 5
     let m := var 6
     let N := var 7
     let e := var 8
     let d := degree T D Q
     setup T D Q ⟶ addressed T D Q G C m N ⟶ MinorSite.valid D Q ⟶
       exponentCoefficient (image T D Q (table T D Z Q) G C m N)
         (d * pw (succ d) (volume Q N m)) e ≐ coefficients T D Z Q (succ d) e) :=
  closeUniv 9 (.impI (.impI (.impI
    (addressed_coefficient _ _ _ _ _ _ _ _ _ Prf.hyp2 Prf.hyp1 Prf.hyp0))))

#print axioms addressed_samples
#print axioms addressed_coefficient
#print axioms addressed_coefficient_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
