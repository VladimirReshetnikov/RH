import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalActionComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossFinite

/-! An ordinary comparison on the rational translation program and
the polynomial matrix. Test the two polynomial inverses by remainders. Use the full value of the two original place
sums at denominator one. Both the multiplicity of these sums and
the number of selected rows are the computed greedy rank. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRationalComparison

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PolynomialBisection (zle_refl)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open TerminalActionComparison (Action)
open TerminalCrossCertificate (Model Witness)
open TerminalJoinNearBound (base)
open TerminalOrbitCeiling (selected target)
open TerminalSourceCredit (count levelBudget)
open TerminalSourceGain (mesh length)
open TerminalSourceTarget (check value)

structure Data where
  action : Action
  model : Model
  sample : Witness
  lattice : PTm 1
  logScale : PTm 1
  baseMesh : PTm 1
  modulus : PTm 1
  numerator : model.weights.baseLogNum = logNumerator baseMesh modulus model.weights.far
  denominator : model.weights.baseLogDen = logDenominator baseMesh model.weights.far

variable {Γ : List (Fm PTm 1)}

def payment (w : Model) (s : Witness) (r : PTm 1) (b : ZT 1) :=
  let u := w.weights
  let D := w.denominator
  let g := ZT.ofNat one*ZT.ofNat (value u r D)
  levelBudget u (mesh u r (count u) D) (fact (length u r (count u) D)) ⋏
    check u r D w.power one (w.exponent (w.sample s) r) b g

theorem height (a : Data) (r : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (polys : Γ ⊢[PRAAx] a.model.tests a.sample)
    (rows : Γ ⊢[PRAAx] a.model.observations (a.model.sample a.sample) r b)
    (src : Γ ⊢[PRAAx] a.model.source a.baseMesh a.modulus)
    (paid : Γ ⊢[PRAAx] payment a.model a.sample r b) :
    let z := a.model.norm.ceiling r b
    Γ ⊢[PRAAx] z.nonzero ⋏ z.determinant := by
  let g := ZT.ofNat one*ZT.ofNat (value a.model.weights r a.model.denominator)
  exact a.model.finite a.sample a.baseMesh a.modulus r one b g a.numerator a.denominator
    guards polys rows src (.andI paid.andE₁ (.andI (le_refl one) (.andI (zle_refl g) paid.andE₂)))

variable (S : Inputs) (t : PTm 1) (a : Data)

def checks :=
  let M := a.logScale
  let cols := a.action.stack.columns
  let r := selected S t M cols
  let b := target S t M cols zero zero zero
  let w := a.model
  let z := w.norm.ceiling r b
  le one M ⋏ a.action.tests (base S cutoffCoordinate t) ⋏ z.guards ⋏
    w.tests a.sample ⋏ w.observations (w.sample a.sample) r b ⋏ w.source a.baseMesh a.modulus ⋏
    payment w a.sample r b ⋏ z.latticeTests a.lattice

theorem comparison (h : Γ ⊢[PRAAx] checks S t a) :
    Γ ⊢[PRAAx] TerminalProjectorComparison.checks S t a.logScale a.action.stack a.model.norm a.lattice := by
  unfold checks at h
  ipra_rcases h as ⟨hm,action,guards,polys,rows,src,paid,tests⟩
  have cap := height a _ _ guards polys rows src paid
  exact TerminalActionComparison.comparison S t _ _ _ _
    (.andI hm (.andI action (.andI guards (.andI cap.andE₁ (.andI cap.andE₂ tests)))))

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRationalComparison
