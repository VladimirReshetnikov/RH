import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassSelection

/-! Averaging the trace over selected conjugations preserves the
squared norm of its full class average. The comparison uses the
two original class functions as test vectors and hence does not
require a basis of irreducibles or any scalar extension. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point_congr)
open SpreadGramError (inner)
open SpreadClassPairing (average meanEnergy average_pair reverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (Y V p r : PTm 2) (N G H x y : PTm n) :=
  let z := args G x y
  le one H ⋏ selection r H G z y ⋏
    matchesAt V (average Y (pick (repack p) r)) N y (args H z y)

theorem test_vector (Y V Z p q r : PTm 2) (N G H x y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G)
    (fixed : Γ ⊢[PRAAx] invariant Z p q N G x y)
    (h : Γ ⊢[PRAAx] sample Y V p r N G H x y) :
    let z := args G x y
    Γ ⊢[PRAAx] inner (average Z p) (average V p) N z z ≐
      inner (average Z p) (average Y p) N z z := by
  intro z
  dsimp only [sample] at h
  ipra_rcases h as ⟨hh,sel,eq⟩
  have hc := class_mean Z p q N G x y fixed
  have refl : Γ ⊢[PRAAx] matchesAt (average Z p) (average Z p) N z z := .allI (.impI (.eqRefl _))
  have full (T : PTm 2) : Γ ⊢[PRAAx] inner (average Z p) (average T p) N z z ≐
      inner (average Z p) T N z y :=
    (inner_eq _ _ _ _ _ _ _ _ _ refl (same_mean T p N G x y)).eqTrans
      (average_pair _ _ _ _ _ _ _ _ hg hc)
  exact (full V).eqTrans ((inner_eq _ _ _ _ _ _ _ _ _ refl eq).eqTrans
    ((selected_pair _ _ _ _ _ _ _ _ _ _ hh sel hc).eqTrans (full Y).eqSymm))

theorem sample_energy (Y V p q a b r : PTm 2) (N G H x y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G)
    (act : Γ ⊢[PRAAx] action p q a b N G x y)
    (h : Γ ⊢[PRAAx] sample Y V p r N G H x y) :
    Γ ⊢[PRAAx] meanEnergy V p N G x y ≐ meanEnergy Y p N G x y := by
  let A := average Y p
  let B := average V p
  let z := args G x y
  have l := test_vector Y V V p q r N G H x y hg (invariant_of_action _ _ _ _ _ _ _ _ _ act) h
  have t := test_vector Y V Y p q r N G H x y hg (invariant_of_action _ _ _ _ _ _ _ _ _ act) h
  exact l.eqTrans ((reverse A B N z z).eqSymm.eqTrans ((point_congr t).eqTrans (reverse A A N z z)))

#print axioms sample_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
