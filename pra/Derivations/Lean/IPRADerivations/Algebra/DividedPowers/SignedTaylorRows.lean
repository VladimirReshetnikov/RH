import IPRADerivations.Algebra.DividedPowers.DerivativeRows
import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticResidues
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalSignedResidues

/-! # Signed derivatives in a coefficient algebra

Represent a signed integer by a scalar multiple of the unit. A
comparison on the fourth component of each raw derivative row gives
a comparison on all the factorial-weighted rows. A common rescaling
of the variable can be performed before or after clearing. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (signedWeight subst_signedWeight)
open LeanProofs.IPRA.Analysis.FiniteExponential (signedResidue subst_signedResidue)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarImage (q F R S x : PTm n) := coeffScale q F x (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst scalarImage [subst_coeffScale,subst_coeffUnit]

def rawTaylorRow (p k F R S H A i : PTm n) :=
  inst2 readT i H ≐ scalarImage (pw p k) F R S (signedResidue p k (entry A i))
omit [Coefficients] in
ipra_subst rawTaylorRow [subst_inst2,subst_scalarImage,pw,subst_signedResidue,subst_entry]

def rawTaylorRows (p k F R S H A d : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶
    rawTaylorRow (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (Syn.shift H) (Syn.shift A) (var 0))
omit [Coefficients] in
ipra_subst rawTaylorRows [subst_rawTaylorRow,Syn.subst_shift,Syn.shift_subst]

theorem taylor_row (p k F R S H A d i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] le i d)
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d) :
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    Γ ⊢[PRAAx] entry T i ≐ scalarImage (pw p k) F R S (signedWeight p k i (entry A i)) := by
  have e : Γ ⊢[PRAAx] rawTaylorRow p k F R S H A i := by
    unfold rawTaylorRows at rows
    refine Prf.impE ?_ hi
    ipra_elims rows at [i] using [subst_rawTaylorRow]
  refine (sequence_decode readT (Common.lt_succ_of_le hi)).eqTrans ?_
  refine (readT_row (derivative_row_at _ _ _ _ _ _ hi)).eqTrans ?_
  unfold rawTaylorRow at e
  exact (scalar_right_congr _ _ _ e).eqTrans (scale_mul _ _ _ _ _ hq)

def weightedRows (p k F R S T A d : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶
    entry (Syn.shift T) (var 0) ≐ scalarImage (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (signedWeight (Syn.shift p) (Syn.shift k) (var 0) (entry (Syn.shift A) (var 0))))
omit [Coefficients] in
ipra_subst weightedRows [subst_entry,subst_scalarImage,subst_signedWeight,pw,Syn.subst_shift,Syn.shift_subst]

theorem weighted_rows_of_raw (p k F R S H A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k))
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d) :
    Γ ⊢[PRAAx] weightedRows p k F R S (sequence readT (succ d) (derivativeRows p k F d H)) A d := by
  unfold weightedRows
  ipra_enter [hi] with [hq,rows] using [pw,subst_sequence,subst_derivativeRows,subst_rawTaylorRows]
  exact taylor_row _ _ _ _ _ _ _ _ _ hq hi rows

def scaledRawRow (p k F R S z H A i : PTm n) :=
  let q := pw p k
  coeffMul q F R S (coeffPower q F R S z i) (inst2 readT i H) ≐
    scalarImage q F R S (signedResidue p k (entry A i))
omit [Coefficients] in
ipra_subst scaledRawRow [pw,subst_coeffMul,subst_coeffPower,subst_inst2,subst_scalarImage,
  subst_signedResidue,subst_entry]

theorem weighted_after_rescale (p k F R S z H A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift d) ⟶
      scaledRawRow (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift z) (Syn.shift H) (Syn.shift A) (var 0))) :
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    Γ ⊢[PRAAx] weightedRows p k F R S (jetRescale (pw p k) F R S (succ d) z T) A d := by
  unfold weightedRows
  ipra_enter [hi] with [hq,hF] using [subst_jetRescale,subst_sequence,subst_derivativeRows,pw]
  have live := Common.lt_succ_of_le hi
  refine (jet_rescale_at _ _ _ _ _ _ _ _ live).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _)
    ((sequence_decode readT live).eqTrans (readT_row (derivative_row_at _ _ _ _ _ _ hi)))).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans ?_
  exact (scalar_right_congr _ _ _ (rows.allOpen.wk.impE hi)).eqTrans (scale_mul _ _ _ _ _ hq)

def signedTableBody : PTm 2 :=
  let t := fstT (var 1)
  let u := sndT (var 1)
  let p := fstT (fstT t)
  let k := sndT (fstT t)
  let F := sndT t
  scalarImage (pw p k) F (fstT (fstT u)) (sndT (fstT u))
    (signedResidue p k (entry (sndT u) (var 0)))

def signedTable (p k F R S d A : PTm n) :=
  sequence signedTableBody (succ d) (pairT (pairT (pairT p k) F) (pairT (pairT R S) A))
omit [Coefficients] in
ipra_subst signedTable [subst_sequence]

theorem signed_table_at (p k F R S d A i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (signedTable p k F R S d A) i ≐
      scalarImage (pw p k) F R S (signedResidue p k (entry A i)) := by
  refine (sequence_decode signedTableBody (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [signedTableBody,subst_scalarImage,pw,subst_signedResidue,subst_entry]

#print axioms taylor_row
#print axioms weighted_rows_of_raw
#print axioms weighted_after_rescale
#print axioms signed_table_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
