import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairConjugation

/-! One positive demand for the entire list of rational scalars.
It is computed before the mesh or the label is selected. Only
one conjugation estimate is needed, for the generator itself. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalConjugation (point)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open TerminalGeneratorReadback (value)
open TerminalLatticeSource (accuracy_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (F C P m R : PTm n) :=
  succ (loss F C P m)*(R+R) + demand F P m R

private def body : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  charge (fstT a) (sndT a) (entry (fstT b) (var 0)) (fstT (sndT b)) (sndT (sndT b))

def budget (F C L m R : PTm n) :=
  succ (ap2 (sumF body) (length L) (pairT (pairT F C) (pairT L (pairT m R))))

def conjugates (F C m u i D : PTm n) :=
  let z := root F m u i
  distanceBounded (point (value C m z)) z one D

ipra_subst charge [subst_demand,subst_loss]
ipra_subst budget
ipra_subst conjugates [subst_root,TerminalGeneratorReadback.subst_value]

theorem budget_at (F C L m R j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] le (charge F C (entry L j) m R) (budget F C L m R) := by
  have e : Γ ⊢[PRAAx] inst2 body j (pairT (pairT F C) (pairT L (pairT m R))) ≐
      charge F C (entry L j) m R := by ipra_eval [body,subst_charge]
  exact le_trans (le_congr e (.eqRefl _) (term_le_sum body hj)) (le_succ_self _)

theorem at_entry (F C L m u i R j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (budget F C L m R) u)
    (hc : Γ ⊢[PRAAx] conjugates F C m u i (budget F C L m R)) (hj : Γ ⊢[PRAAx] lt j (length L)) :
    let z := root F m u i
    let P := entry L j
    let Q := partner F C P m
    Γ ⊢[PRAAx] distanceBounded (point (value Q m z)) (value P m z) one R ⋏
      distanceBounded (point (value P m z)) (value Q m z) one R := by
  intro z P Q
  have h := budget_at F C L m R j hj
  have d : Γ ⊢[PRAAx] le one (demand F P m R) :=
    accuracy_positive _ _ _ (le_trans hR (le_add_right _ _))
  have e := paired F C P m u i R hi rank hR (le_trans (le_add_right _ _) (le_trans h hu))
    (distance_radius_mono_den d (le_trans (le_add_left _ _) h) hc)
  exact .andI e (two_sides _ _ _ _ _ hR e)

#print axioms budget_at
#print axioms at_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
