import IPRADerivations.Algebra.FiniteSeries.Extend

/-! A finite sum of jets with natural multiplicities stored in a table.
Weights need no bounds or normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def weightedData (p F N W x : PTm n) :=
  pairT (pairT (pairT p F) (pairT N W)) x
omit [Coefficients] in
ipra_subst weightedData

def weightedBody (f : PTm 2) : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  jetScale (fstT u) (sndT u) (fstT v) (entry (sndT v) (var 0)) (inst2 f (var 0) (sndT (var 1)))

theorem weighted_at (f : PTm 2) (p F N W x h : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody f) h (weightedData p F N W x) ≐
      jetScale p F N (entry W h) (inst2 f h x) := by
  ipra_eval [weightedBody,weightedData,subst_jetScale,subst_entry,subst_inst2]
  exact jet_scale_congr _ _ _ (.eqRefl _) (congrInst2 f (.eqRefl _) (snd_pair _ _))

def weightedSum (f : PTm 2) (p F N m W x : PTm n) :=
  jetSum (weightedBody f) p F N m (weightedData p F N W x)
omit [Coefficients] in
ipra_subst weightedSum [subst_jetSum,subst_weightedData]

theorem weighted_sum_zero (f : PTm 2) (p F N W x : PTm n) :
    Γ ⊢[PRAAx] weightedSum f p F N zero W x ≐ jetZero p F N :=
  jet_sum_zero _ _ _ _ _

theorem weighted_sum_succ (f : PTm 2) (p F N m W x : PTm n) :
    Γ ⊢[PRAAx] weightedSum f p F N (succ m) W x ≐
      jetAdd p F N (weightedSum f p F N m W x) (jetScale p F N (entry W m) (inst2 f m x)) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans (jet_add_congr _ _ _ (.eqRefl _) (weighted_at _ _ _ _ _ _ _))

theorem weighted_sum_congr (f g : PTm 2) (p F N m W x y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] weightedSum f p F N m W x ≐ weightedSum g p F N m W y := by
  unfold weightedSum
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_weightedData]
  exact (weighted_at f _ _ _ _ _ _).eqTrans
    ((jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hi)).eqTrans
      (weighted_at g _ _ _ _ _ _).eqSymm)

#print axioms subst_weightedData
#print axioms weighted_at
#print axioms subst_weightedSum
#print axioms weighted_sum_zero
#print axioms weighted_sum_succ
#print axioms weighted_sum_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
