import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPool

/-! The redirection map acts entrywise on the three parts of an
address packet. Obtain a conjugacy estimate for all three directly
from the test on the common scalar library. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr subst_point point_mul)
open GaussianRationalConjugationFiniteOperations (pointBody point_sum point_body_at)
open GaussianScalarColumnSelection (cell_congr)
open TerminalGeneratorProjection (approx subst_approx subst_target error transport multiply accumulate)
open TerminalThetaPolynomial (response support group)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_response (W U N G X t x j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (response (selected W U N G X) t) x j ≐ get W (cell (response U t) x j) :=
  (cell_congr (response_at W U N G X t ht) (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ hx hj)

theorem read_support (W U N G X x : PTm n) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (support (selected W U N G X)) x zero ≐ get W (cell (support U) x zero) :=
  (cell_congr (snd_pair _ _).fstE (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ hx (le_refl one))

theorem read_group (W U N G X t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (group (selected W U N G X)) t zero ≐ get W (cell (group U) t zero) :=
  (cell_congr (snd_pair _ _).sndE (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ ht (le_refl one))

def shadow (W D U N G X : PTm n) := selected W (mirror W D U N G X) N G X

ipra_subst shadow [subst_selected,subst_mirror]

variable (W D U N G X m i E B R : PTm n)

theorem mirror_response (t x j : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) (hj : Γ ⊢[PRAAx] lt j N) :
    let v := fun Z => TerminalGeneratorProjection.target (cell (response Z t) x j) m i
    Γ ⊢[PRAAx] approx (point (v (shadow W D U N G X))) (v (selected W U N G X)) E B R :=
  paired_factor W D m i E B R _ _ _ p (read_response W U N G X _ _ _ ht hx hj)
    ((read_response W (mirror W D U N G X) N G X _ _ _ ht hx hj).eqTrans
      (get_congr W (read_response (redirect W D) U N G X _ _ _ ht hx hj)))

theorem mirror_support (x : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (hx : Γ ⊢[PRAAx] lt x X) :
    let v := fun Z => TerminalGeneratorProjection.target (cell (support Z) x zero) m i
    Γ ⊢[PRAAx] approx (point (v (shadow W D U N G X))) (v (selected W U N G X)) E B R :=
  paired_factor W D m i E B R _ _ _ p (read_support W U N G X _ hx)
    ((read_support W (mirror W D U N G X) N G X _ hx).eqTrans
      (get_congr W (read_support (redirect W D) U N G X _ hx)))

theorem mirror_group (t : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (ht : Γ ⊢[PRAAx] lt t G) :
    let v := fun Z => TerminalGeneratorProjection.target (cell (group Z) t zero) m i
    Γ ⊢[PRAAx] approx (point (v (shadow W D U N G X))) (v (selected W U N G X)) E B R :=
  paired_factor W D m i E B R _ _ _ p (read_group W U N G X _ ht)
    ((read_group W (mirror W D U N G X) N G X _ ht).eqTrans
      (get_congr W (read_group (redirect W D) U N G X _ ht)))

#print axioms read_response
#print axioms read_support
#print axioms read_group
#print axioms mirror_response
#print axioms mirror_support
#print axioms mirror_group

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
