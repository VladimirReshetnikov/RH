import IPRADerivations.Analysis.Barnes.FunctionalEquations.GaussianBarnesCanonicalNamedFunctionalEquation
import IPRADerivations.Analysis.Gamma.FunctionalEquations.ReciprocalGamma.GaussianGammaC7NamedInverse
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The usual Barnes functional equation on certified pole-free Gaussian names

Multiplying the cleared recurrence by the original named Gamma and
cancelling the matched reciprocal pair yields the usual formula.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedPoleFreeRecurrence

open_ipra
open GaussianBarnesCanonicalNamedDemand (source data)
open GaussianBarnesCanonicalNamedFunctionalEquation (shifted_source)
open GaussianEulerNamedShiftInput (shiftF shiftData)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "G" => GaussianBarnesCanonicalNamed.nameF
local notation "P" => GaussianGammaNamedPoleFree.nameF
local notation "pd" => GaussianGammaNamedPoleFree.data
local notation "dom" => GaussianGammaNamedPoleFree.source

abbrev resultF (f : PR 2) : PR 2 := multiplyF (G f) (P (shiftF f))

def resultData (f : PR 2) (x R E : PTm n) : PTm n :=
  multiplyData (G f) (P (shiftF f)) (data x R) (pd (shiftData x) (R+one) E)

theorem recurrence (f : PR 2) (x R E : PTm n) (h : Γ ⊢[PRAAx] source f x R)
    (hp : Γ ⊢[PRAAx] dom (shiftF f) (shiftData x) (R+one) E) : Γ ⊢[PRAAx]
    crossEquivalent (G (shiftF f)) (resultF f) (data (shiftData x) (R+one)) (resultData f x R E) := by
  let sf := shiftF f
  let sx := shiftData x
  let S := R+one
  have hs := shifted_source f x R h
  have hc : Γ ⊢[PRAAx] GaussianGammaC7Named.source sf sx S := .andI hs (le_add_left one R)
  have hfe := GaussianBarnesCanonicalNamedFunctionalEquation.functional_equation f x R h
  have hinv := GaussianGammaC7NamedInverse.inverse_product sf sx S E hc hp
  dsimp only [GaussianBarnesCanonicalNamedFunctionalEquation.resultData] at hfe
  dsimp only [GaussianGammaC7NamedInverse.productData] at hinv
  dsimp only [resultData]
  ipra_name_ring with [GaussianBarnesCanonicalNamed.name_regular f x R h,
    GaussianBarnesCanonicalNamed.name_regular sf sx S hs,
    GaussianGammaC7Named.name_regular sf sx S hc,
    GaussianGammaNamedPoleFree.name_regular sf sx S E hp,
    hfe, hinv]

theorem actual_Barnes_named_pole_free_functional_equation_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (let x := var 0
       let R := var 1
       let E := var 2
       source f x R ⟶ dom (shiftF f) (shiftData x) (R+one) E ⟶
          crossEquivalent (G (shiftF f)) (resultF f) (data (shiftData x) (R+one)) (resultData f x R E)) :=
  closeUniv 3 (.impI (.impI (recurrence f _ _ _ Prf.hyp0.wk Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedPoleFreeRecurrence
