import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.Blocks
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.SumDelta
import IPRADerivations.Foundations.SequenceEntries

/-! # Evaluation along an arithmetic progression

For outer coefficients supported in class b modulo I, take just the
powers b + rI. We use the same number of summands as the original
evaluation. Every term of degree past the precision vanishes because
the argument has zero constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def sparseData (q F R S N I b Z A : PTm n) :=
  pairT (pairT b I) (taylorData q F R S N Z A)
omit [Coefficients] in
ipra_subst sparseData [subst_taylorData]

def sparseBody : PTm 2 :=
  let t := fstT (var 1)
  inst2 (taylorBody jetEntry) (fstT t + var 0 * sndT t) (sndT (var 1))

private theorem taylor_jet_entry (q F R S N Z A j : PTm n) :
    Γ ⊢[PRAAx] inst2 (taylorBody jetEntry) j (taylorData q F R S N Z A) ≐
      jetAct q F R S N (entry A j) (jetPower q F R S N Z j) :=
  (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans (jet_act_congr _ _ _ _ _ (jet_entry _ _) (.eqRefl _))

theorem sparse_body_at (q F R S N I b Z A r : PTm n) :
    Γ ⊢[PRAAx] inst2 sparseBody r (sparseData q F R S N I b Z A) ≐
      jetAct q F R S N (entry A (b + r * I)) (jetPower q F R S N Z (b + r * I)) := by
  ipra_eval [sparseBody,sparseData,taylorData,subst_inst2,subst_jetAct,subst_jetPower,subst_entry]

/-- Terms beyond the output precision vanish for arbitrary outer coefficients. -/
theorem jet_act_power_out (q F R S N C Z j : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one) (late : Γ ⊢[PRAAx] le N j) :
    Γ ⊢[PRAAx] jetAct q F R S N C (jetPower q F R S N Z j) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [low,late] using [subst_jetAct,subst_jetPower,subst_jetZero,subst_jetVanish]
  refine Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm
  exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _
    (jet_vanish_power _ _ _ _ _ _ _ _ low)) hi
    (lt_congr (.eqRefl _) (one_mul _).eqSymm (lt_of_lt_of_le hi late))

private theorem sparse_off (q F R S N I b Z A r j : PTm n)
    (hb : Γ ⊢[PRAAx] lt b I) (low : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I b A)
    (hj : Γ ⊢[PRAAx] lt j I) (miss : Γ ⊢[PRAAx] neg (b ≐ j)) :
    Γ ⊢[PRAAx] inst2 (taylorBody jetEntry) (I * r + j) (taylorData q F R S N Z A) ≐
      jetZero q F N := by
  refine (taylor_jet_entry _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_cases (lt_or_le (I * r + j) N) as [live,late] with [hb,low,supp,hj,miss]
  · have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le b) hb)
    have hit := (div_mod_unique_at pos (.eqRefl (I * r + j)) hj).andE₂
    have base := (Division.div_mod_of_lt pos hb).andE₂
    refine (jet_act_congr _ _ _ _ _ (congruence_support_at _ _ _ _ _ _ _ supp live ?_) (.eqRefl _)).eqTrans
      (jet_act_coeff_zero _ _ _ _ _ _)
    exact .impI (miss.wk.impE (base.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans hit.wk)))
  · exact jet_act_power_out _ _ _ _ _ _ _ _ low late

private theorem sparse_block (q F R S N I b Z A r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b I)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I b A) :
    Γ ⊢[PRAAx] jetSum (offB (taylorBody jetEntry)) q F N I (pairT (I*r) (taylorData q F R S N Z A)) ≐
      inst2 sparseBody r (sparseData q F R S N I b Z A) := by
  refine (jet_sum_delta _ _ _ _ _ _ b hq hb ?_).eqTrans ?_
  · ipra_enter [hj,miss] with [hb,low,supp] using [subst_pairT,subst_taylorData,subst_jetVanish,
      subst_congruenceSupport]
    exact (inst2_offB_pair _ _ _ _).eqTrans (sparse_off _ _ _ _ _ _ _ _ _ _ _ hb low supp hj miss)
  refine Prf.eqTrans ?_ (sparse_body_at _ _ _ _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (jet_zero_add_act _ _ _ _ _ _ _ hq)
  refine jet_add_congr _ _ _ (.eqRefl _) ((inst2_offB_pair _ _ _ _).eqTrans ?_)
  have index : Γ ⊢[PRAAx] I*r + b ≐ b + r*I := by ipra_ring
  exact (congrInst2 _ index (.eqRefl _)).eqTrans (taylor_jet_entry _ _ _ _ _ _ _ _)

theorem eval_jet_sparse (q F R S d I b Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b I)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Z one)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F (succ d) I b A) :
    Γ ⊢[PRAAx] evalJet q F R S d (succ d) Z A ≐
      jetSum sparseBody q F (succ d) (succ d) (sparseData q F R S (succ d) I b Z A) := by
  have bound := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (succ d) (lt_of_le_of_lt (zero_le b) hb))
  refine (jet_sum_extend _ _ _ _ _ _ _ hq bound ?_).eqSymm.eqTrans ?_
  · ipra_enter [_hi,late] with [low] using [subst_taylorData,subst_jetVanish]
    exact (taylor_jet_entry _ _ _ _ _ _ _ _).eqTrans (jet_act_power_out _ _ _ _ _ _ _ _ low late)
  refine jet_sum_blocks _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hr] with [hq,hb,low,supp] using [subst_taylorData,subst_sparseData,subst_jetVanish,
    subst_congruenceSupport]
  exact sparse_block _ _ _ _ _ _ _ _ _ _ hq hb low supp

#print axioms sparse_body_at
#print axioms jet_act_power_out
#print axioms eval_jet_sparse

end LeanProofs.IPRA.Algebra.FiniteSeries
