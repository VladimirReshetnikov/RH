import IPRADerivations.Algebra.FiniteSeries.IsogenyEquation
import IPRADerivations.Algebra.FiniteSeries.ProjectedKernel
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.OffsetRescaleLeading
import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleInitial

/-! # From the unscaled endomorphism to the finite parameter recursion

The input has a linear term P, a unit b in degree m, and a remainder
of order at least I+m. The root relation uses the inverse J of b.
Only the power X^I must map to zero. The projected width L is independent of I. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def endomorphismTail (q D N m b W : PTm n) := jetAdd q D N (jetMonomial q D N m b) W

def endomorphismSeries (q D N P m b W : PTm n) :=
  jetAdd q D N (endomorphismTail q D N m b W) (jetMonomial q D N one P)

def unscaledIsogenyAt (q p D I R S d X P J T m b W : PTm n) :=
  let N := succ d
  le two m ⋏ coeffMul q D R S (coeffUnit q D R S) P ≐ P ⋏
    coeffMul q D R S J b ≐ coeffUnit q D R S ⋏
    coeffAdd q D (coeffMul q D R S P J) (coeffPower q D R S X (monus m one)) ≐ coeffZero q D ⋏
    jetVanish q D N W (I+m) ⋏ jetVanish q D N T one ⋏
    entry T one ≐ coeffScale q D p (coeffUnit q D R S) ⋏
    jetRescale q D R S N P T ≐ evalJet q D R S d N T (endomorphismSeries q D N P m b W)

def scaledEndomorphismAt (q D R S N X J m b W : PTm n) :=
  rescaledTail q D R S N X J m (endomorphismTail q D N m b W)

/-- Rescaling uses the association with X but does not yet require
the coefficient b to be a unit. -/
theorem rescale_isogeny_equation (q p D I R S d X P J T m b W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hm : Γ ⊢[PRAAx] le two m)
    (fixed : Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) P ≐ P)
    (assoc : Γ ⊢[PRAAx] coeffAdd q D (coeffMul q D R S P J)
      (coeffPower q D R S X (monus m one)) ≐ coeffZero q D)
    (gap : Γ ⊢[PRAAx] jetVanish q D (succ d) W (I+m))
    (start : Γ ⊢[PRAAx] jetVanish q D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScale q D p (coeffUnit q D R S))
    (eq : Γ ⊢[PRAAx] jetRescale q D R S (succ d) P T ≐
      evalJet q D R S d (succ d) T (endomorphismSeries q D (succ d) P m b W)) :
    let N := succ d
    let A := shiftRescale q D R S N X T
    let E := scaledEndomorphismAt q D R S N X J m b W
    Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E := by
  intro N A E
  let H := endomorphismTail q D N m b W
  let g := endomorphismSeries q D N P m b W
  have order : Γ ⊢[PRAAx] jetVanish q D N H m :=
    jet_vanish_add _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _)
      (jet_vanish_weaken _ _ _ _ _ _ gap (le_add_left _ _))
  have split := rescaled_tail_split q D R S N X P J m H g hq hD hR
    (le_trans Common.one_le_two hm) order assoc fixed (.eqRefl _)
  have rel := shift_rescale_split q D R S d X P T g E hq hD hR start eq split
  exact .andI (offset_rescale_normal _ _ _ _ _ _ _ _ hq hD hR)
    (.andI (offset_rescale_vanish _ _ _ _ _ _ _ _ _ start)
    (.andI (offset_rescale_initial _ _ _ _ _ _ _ _ _ hq hD hR (Common.succ_le_succ hd) tan)
    (.andI (jet_vanish_weaken _ _ _ _ _ _ (rescaled_tail_vanish _ _ _ _ _ _ _ _ _ order) hm) rel)))

theorem unscaled_isogeny_at [CoordinateCoefficients] (q p D I R S L r s d X P J T m b W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p L r s (pairT p L))
    (kill : Γ ⊢[PRAAx] inst2 projectBody (coeffPower q D R S X I) (pairT p L) ≐ coeffZero p L)
    (data : Γ ⊢[PRAAx] unscaledIsogenyAt q p D I R S d X P J T m b W) :
    let N := succ d
    let A := shiftRescale q D R S N X T
    let E := scaledEndomorphismAt q D R S N X J m b W
    Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E ⋏
      projectJet p L N E ≐ jetMonomial p L N m (coeffUnit p L r s) := by
  intro N A E
  unfold unscaledIsogenyAt at data
  ipra_rcases data as ⟨hm,fixed,unitB,assoc,gap,start,tan,eq⟩
  refine .andI (rescale_isogeny_equation _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hd hq hD hR hm fixed assoc gap start tan eq) ?_
  have expansion := rescaled_tail_expansion q D R S N X J m I b W hq hD hR unitB gap
  refine (projected_kernel_jet _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom kill expansion).eqTrans ?_
  exact (jet_map_monomial _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) hom.andE₂.andE₁)

#print axioms rescale_isogeny_equation
#print axioms unscaled_isogeny_at

end LeanProofs.IPRA.Algebra.FiniteSeries
