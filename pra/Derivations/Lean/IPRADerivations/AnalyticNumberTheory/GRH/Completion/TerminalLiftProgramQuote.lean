import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadTransition

/-! # The edge estimate in the lift program

The observation determines the level widths. The control program
can inspect either incident class label and the entire observation.
It suffices to verify the numerical tests for the values it returns. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (squaredGain subst_squaredGain)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftDiagramReader (controls)
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates)
open TerminalLiftPayload.Family (observationInput extraData)
open TerminalLiftTuple (edge)

variable {Γ : List (Fm PTm 1)}

theorem quoted_program (F : Program) (s : Inputs) (x t B I M L j J k T U P Q : PTm 1)
    (G σ τ choose : PTm 2) (v b extra p xπ z path t₀ a₀ l q h V w : PTm 1)
    (dim : F.dim = widthProgram) (act : F.jet = jetProgram G σ choose)
    (hJ : Γ ⊢[PRAAx] le one J)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] lt j (adjusted s x t B I M L).k)
    (tests : Γ ⊢[PRAAx] edgeTests s x t B I M L j k T U P Q G σ τ v b extra xπ z) :
    let a := adjusted s x t B I M L
    let R := a.E*a.F
    let u := packed x J R a.y (extraData l q h V w)
    let o := observationInput t₀ a₀ x J R a.y l q h V w
    (Γ ⊢[PRAAx] inst2 choose (edge F.radix o path j) o ≐ controls k v b extra p xπ z) →
    (Γ ⊢[PRAAx] squaredGain (F.matrix F.jet o path j) (F.width o (succ j)) (F.width o j)
      (ratio (quoteNum rates j J u) (quoteDen rates j J u))) := by
  intro a R u o c
  have read := jet_read s x t B I M L j t₀ a₀ J R l q h V w G σ choose (edge F.radix o path j)
    k v b extra p xπ z srcF srcG six large hj (fst_pair _ _) c
  have size (i : PTm 1) := width_read s x t B I M L i t₀ a₀ J R l q h V w srcF six large
  have estimate := quoted_transition s x t B I M L j J k T U P Q G σ τ v b extra p xπ z
    (extraData l q h V w) hJ srcF srcG six large hB hM fit hj tests
  unfold Program.matrix Program.width
  rw [dim,act]
  ipra_rw [read,size (succ j),size j] using [subst_squaredGain]
  exact estimate

#print axioms quoted_program

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
