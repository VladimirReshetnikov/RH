import IPRADerivations.Algebra.FiniteSeries.MapTaylor
import IPRADerivations.Algebra.FiniteSeries.MonicMatrixProjection

/-! # The image of a Taylor value at a linear form

A coefficient homomorphism sends the Taylor value of a family of coefficients
at a linear form in the packed variables to the evaluation, at the image
form, of the image coefficients. The form is transported by its matrix row
(`map_network_rows`), the Taylor sum by its coefficients (`jet_map_taylor`).

Both sides of the conclusion then live in the target algebra, so a comparison
of two such values no longer mentions the source. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable [Coefficients] [MonicCoefficients]

/-- The image of the Taylor value of `f` at the form with row `P h` is the evaluation of the
image coefficients `A` at the form with row `M j`. -/
theorem map_taylor_network_form (g f : PTm 2) (q F R S p J r t y d L P M h j x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom g q F R S p J r t y)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 g (entry (Syn.shift (entry P h)) (var 0)) (Syn.shift y) ≐
        entry (Syn.shift (entry M j)) (var 0)))
    (coeff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      inst2 g (inst2 f (var 0) (Syn.shift x)) (Syn.shift y) ≐ entry (Syn.shift A) (var 0))) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y
        (taylorAt f q F R S (wordLength d L) (succ d) (networkForm q F R S d L P h) x) ≐
      evalJet p J r t d (wordLength d L) (networkForm p J r t d L M j) A :=
  (jet_map_taylor g f q F R S p J r t y d (wordLength d L) _ x A hom coeff).eqTrans
    (eval_jet_congr p J r t d (wordLength d L)
      (map_network_rows g q F R S p J r t y d L P M h j hq hp hF hR hJ hr hom row) (.eqRefl _))

#print axioms map_taylor_network_form

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
