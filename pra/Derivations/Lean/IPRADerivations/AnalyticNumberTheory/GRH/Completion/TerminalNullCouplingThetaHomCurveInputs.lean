import IPRADerivations.Algebra.FiniteSeries.TowerMatrixBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveInputs

/-! # One reduced curve equation at each form, under any coefficient homomorphism

`curveRow` states, for one weighted form, the reduced curve equation of the
branch in an auxiliary packet of modulus `p`, and the agreement of the
projection of the high-precision exponent with the projection of the reduced
one. `shrink_of_curve_row` turns it into the input of the degree-one
resolution.

Here the projection is replaced by any coefficient map `φ` into the packet of
modulus `p` in which the curve equation holds, as for the residue map of a
ramified tower into its residue packet.

* `homCurveRow φ s …`: support and vanishing of the exponent `A`, the curve
  equation of the branch for `Y, E` in the packet `(p, G, R, T)`, and
  `jetMap φ N x A ≐ E`.
* `hom_form_input_of_curve_row`: it gives `homFormInput`, the input of
  `FiniteSeries.hom_form_sum`, with the gaps, the table and the count of the
  branch. The curve equation is used through `inert_form_gaps` and
  `ramified_form_gaps`, which hold in any packet of modulus `p`.
* `homCurveInputs`, `hom_form_inputs_of_curve`: in a generated model, a row
  for every form, with `Y, E` chosen separately for each form, gives
  `homFormInputs`.

The curve equations themselves are hypotheses; no curve is constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

/-- One reduced curve equation at a weighted form, with the high-precision exponent compared
through a coefficient map. -/
def homCurveRow (φ : PTm 2) (s : CurveBranch) (q F p G R T x d L U h C X Y E A : PTm n) :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q F N A ⋏
    jetVanish q F N A (FiniteSeries.wordBlock d L * two) ⋏
    s.equations p G R T d L U h C X Y E ⋏
    (jetMap φ N x A ≐ E)

/-- A curve row gives the input of the transport of form sums. -/
theorem hom_form_input_of_curve_row (φ : PTm 2) (s : CurveBranch)
    (q F p G R T x d L U h C X Y E A t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G))
    (hT : Γ ⊢[PRAAx] le (succ t) d) (cut : Γ ⊢[PRAAx] lt d (pw p (succ t)))
    (valid : Γ ⊢[PRAAx] s.guard p)
    (data : Γ ⊢[PRAAx] homCurveRow φ s q F p G R T x d L U h C X Y E A) :
    Γ ⊢[PRAAx] homFormInput φ q F p G R T x d L L U (variableTable p G d L) (s.gaps t)
      (s.table p G R T t C X) (s.count t) h A := by
  unfold homCurveRow at data
  dsimp only at data
  ipra_rcases data as ⟨supp,low,eqn,read⟩
  unfold homFormInput
  refine .andI supp (.andI low (read.eqTrans ?_))
  cases s with
  | inert => exact inert_form_gaps _ _ _ _ _ _ _ _ _ _ _ _ _ hp hG hR cut eqn
  | ramified => exact ramified_form_gaps _ _ _ _ _ _ _ _ _ _ _ _ _ hp hG hR hT cut valid eqn

/-- A curve row for every form, in the theory of a model; the two local tables may depend on the
form. -/
def homCurveInputs (φ : PTm 2) (s : CurveBranch) (Ω : Set (Fm PTm 1)) (f : PTm 2)
    (q F p G R T x' d L U W C X y : PTm 1) : Prop :=
  ∀ h : PTm 1, lt h W ∈ Ω → ∃ Y E : PTm 1,
    homCurveRow φ s q F p G R T x' d L U h C X Y E (inst2 f h y) ∈ Ω

/-- In a generated model the curve rows give the inputs of the transport of form sums. -/
theorem hom_form_inputs_of_curve (φ : PTm 2) (s : CurveBranch) (gen : Generated M x)
    (f : PTm 2) (q F p G R T x' d L U W C X y t : PTm 1)
    (hp : prime p ∈ theory M x) (hG : le one G ∈ theory M x)
    (hR : lt R (pw p G) ∈ theory M x)
    (hT : le (succ t) d ∈ theory M x) (cut : lt d (pw p (succ t)) ∈ theory M x)
    (valid : s.guard p ∈ theory M x)
    (data : homCurveInputs φ s (theory M x) f q F p G R T x' d L U W C X y) :
    homFormInputs φ f q F p G R T x' d L L U (variableTable p G d L) (s.gaps t)
      (s.table p G R T t C X) (s.count t) W y ∈ theory M x := by
  unfold homFormInputs
  rw [all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_homFormInput,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro h hh
  obtain ⟨Y,E,eqn⟩ := data h hh
  have ctx := prepend hp (prepend hG (prepend hR (prepend hT (prepend cut (prepend valid
    (prepend eqn (by simp [Uses] : Uses (theory M x) [])))))))
  exact close (maximal M x) ctx (hom_form_input_of_curve_row φ s q F p G R T x' d L U h C X Y E
    (inst2 f h y) t (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4)
    (item ctx 5) (item ctx 6))

#print axioms hom_form_input_of_curve_row
#print axioms hom_form_inputs_of_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
