import IPRADerivations.Algebra.DividedPowers.TranslatedSlope
import IPRADerivations.Algebra.FiniteSeries.DilationWeights
import IPRADerivations.Algebra.FiniteSeries.TaylorWeights

/-! # One coefficient test for slope matching after substitution

The slope side uses the j-th power of X while the clearing side
uses the fixed power X^(p+1). -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def slopeRowTest (f : PTm 2) (q F R S C X t x y p z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    coeffScale (Syn.shift q) (Syn.shift F) (inst2 derivativeWeight (var 0) (Syn.shift p))
      (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift C) (inst2 f (var 0) (Syn.shift x))) ≐
    coeffScale (Syn.shift q) (Syn.shift F) (inst2 degreeClassWeight (var 0) (Syn.shift z))
      (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (inst2 slopeBody (var 0) (Syn.shift y))
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (var 0))))
omit [Coefficients] in
ipra_subst slopeRowTest [subst_coeffScale,subst_inst2,subst_coeffMul,subst_coeffPower,
  Syn.subst_shift,Syn.shift_subst]

def slopeRows (f : PTm 2) (p k F R S X d a h m x : PTm n) :=
  let q := pw p k
  slopeRowTest f q F R S (coeffPower q F R S X (p+one)) X (succ d) x
    (slopeData p k F R S d a h) p (pairT m (succ p))
omit [Coefficients] in
ipra_subst slopeRows [subst_slopeRowTest,subst_coeffPower,subst_slopeData,pw]

theorem slope_weights_of_rows (f : PTm 2) (p k F R S X d L a h m x B : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B)
    (rows : Γ ⊢[PRAAx] slopeRows f p k F R S X d a h m x) :
    let A := taylorAt f (pw p k) F R S (wordLength d L) (succ d) B x
    let N := wordLength d L
    let q := pw p k
    let C := coeffPower q F R S X (p+one)
    let Y := taylorAt slopeBody q F R S N (succ d) (jetAct q F R S N X B) (slopeData p k F R S d a h)
    Γ ⊢[PRAAx] degreeWeights derivativeWeight q F d L (jetAct q F R S N C A) p ≐
      degreeClass q F d L m (succ p) Y := by
  let q := pw p k
  let C := coeffPower q F R S X (p+one)
  exact taylor_weights derivativeWeight degreeClassWeight f slopeBody q F R S d L (succ d)
    B C X x (slopeData p k F R S d a h) p (pairT m (succ p)) hq hF hR form hom rows

#print axioms subst_slopeRows
#print axioms slope_weights_of_rows

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
