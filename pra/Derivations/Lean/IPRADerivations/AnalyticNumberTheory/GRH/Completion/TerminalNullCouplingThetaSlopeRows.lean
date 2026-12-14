import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeTaylor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeWeights
import IPRADerivations.Algebra.FiniteSeries.TaylorWeights

/-! # One test through degree d, independent of the form

The correction coefficients f are evaluated on B. In degree j
the velocity side acquires X^j, while the clearing argument has
the fixed factor X^(p+1). The weight test retains that distinction. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeRowTest (f : PTm 2) (q F R S C X t x y p z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    coeffScale (Syn.shift q) (Syn.shift F) (inst2 derivativeWeight (var 0) (Syn.shift p))
      (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift C) (inst2 f (var 0) (Syn.shift x))) ≐
    coeffScale (Syn.shift q) (Syn.shift F) (inst2 degreeClassWeight (var 0) (Syn.shift z))
      (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (inst2 slopeBody (var 0) (Syn.shift y))
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (var 0))))
ipra_subst slopeRowTest [subst_coeffScale,subst_inst2,subst_coeffMul,subst_coeffPower,
  Syn.subst_shift,Syn.shift_subst]

def slopeRows (f : PTm 2) (p k F R S X d a h m x : PTm n) :=
  let q := pw p k
  slopeRowTest f q F R S (monicPower q F R S X (p+one)) X (succ d) x
    (slopeData p k F R S d a h) p (pairT m (succ p))
ipra_subst slopeRows [subst_slopeRowTest,subst_monicPower,subst_slopeData,pw]

theorem slope_agreement_of_rows (f : PTm 2) (p k F R S X d L a h m x B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B)
    (rows : Γ ⊢[PRAAx] slopeRows f p k F R S X d a h m x) :
    let A := taylorAt f (pw p k) F R S (wordLength d L) (succ d) B x
    Γ ⊢[PRAAx] slopeAgreement p k F R S X d L a h B A m := by
  let q := pw p k
  let C := monicPower q F R S X (p+one)
  have eq := taylor_weights derivativeWeight degreeClassWeight f slopeBody q F R S d L (succ d)
    B C X x (slopeData p k F R S d a h) p (pairT m (succ p)) hq hF hR form hom rows
  have src := curve_slope_taylor p k F R S X d L a h B hq hF hR hom
  exact (cleared_derivative_weights p k F R S X d L _ hp hF).eqTrans
    (eq.eqTrans (degree_weights_congr degreeClassWeight _ _ _ _ _ src.eqSymm))

#print axioms slope_agreement_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
