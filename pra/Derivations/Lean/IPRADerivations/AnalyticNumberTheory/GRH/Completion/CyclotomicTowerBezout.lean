import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerProduct

/-! The proper-factor product for X^d − 1 evaluated at z^r is coprime to Φ_(rd) at z. The coefficient lists are computed independently of the point. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (power_composition)
open CyclotomicFactorPrimeExact (binomial_value)
open CoprimeStagesLists (mul plus nil unit mul_value plus_value nil_value unit_value subst_nil subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep binomial_split)
open CoprimeStagesPairwise (binomial_coprime binomial_congr pairA pairBeta)
open TerminalVacuumCyclotomicExactness (exact_through)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
open CyclotomicTowerSubstitution (compose compose_value)
open CoprimeStagesLists (bezout_product bezout_cofactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relation (d r z j : PTm n) : Fm PTm n :=
  qadd (qmul (evaluate (fstT (coeffs d r j)) z) (evaluate (phi (r*d)) z))
    (qmul (evaluate (sndT (coeffs d r j)) z) (evaluate (gauss d j) (power z r))) ≐ qone

def law (d r z j : PTm n) : Fm PTm n :=
  le one r ⟶ le j d ⟶ relation d r z j

ipra_subst relation
ipra_subst law

theorem base (d r z : PTm n) : Γ ⊢[PRAAx] law d r z zero := by
  refine .impI (.impI ?_)
  unfold relation
  ipra_gauss_eq with [
    (evaluate_congr ((congrFst (initial d r)).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans (nil_value z),
    (evaluate_congr ((congrSnd (initial d r)).eqTrans (snd_pair _ _)) (.eqRefl z)).eqTrans (unit_value z),
    (evaluate_congr (gauss_zero d) (.eqRefl (power z r))).eqTrans (unit_value _)]

theorem unchanged (d r z j : PTm n)
    (hc : Γ ⊢[PRAAx] coeffs d r (succ j) ≐ coeffs d r j)
    (hg : Γ ⊢[PRAAx] gauss d (succ j) ≐ gauss d j)
    (prev : Γ ⊢[PRAAx] relation d r z j) : Γ ⊢[PRAAx] relation d r z (succ j) :=
  (qadd_congr (qmul_congr (evaluate_congr (congrFst hc) (.eqRefl z)) (.eqRefl _))
    (qmul_congr (evaluate_congr (congrSnd hc) (.eqRefl z))
      (evaluate_congr hg (.eqRefl (power z r))))).eqTrans prev

theorem include_factor (d r z j : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hj : Γ ⊢[PRAAx] j ≐ succ (pred j)) (hlt : Γ ⊢[PRAAx] lt j d)
    (dvd : Γ ⊢[PRAAx] rem d j ≐ zero) (prev : Γ ⊢[PRAAx] relation d r z j) :
    Γ ⊢[PRAAx] relation d r z (succ j) := by
  have bit := (Common.congrSg hj).eqTrans (Signum.sg_succ _)
  have take := (next d r j).eqTrans ((RationalArithmetic.select_one _ _ _ bit).eqTrans
    (RationalArithmetic.select_zero _ _ _ ((Common.congrSg dvd).eqTrans Signum.sg_zero)))
  have ha := (evaluate_congr ((congrFst take).eqTrans (fst_pair _ _)) (.eqRefl z)).eqTrans
    ((plus_value _ _ z).eqTrans (qadd_congr (.eqRefl _)
      ((mul_value _ _ z).eqTrans (qmul_congr ((mul_value _ _ z).eqTrans
        (qmul_congr (.eqRefl _) (compose_value (gauss d j) r z hr))) (.eqRefl _)))))
  have hb := (evaluate_congr ((congrSnd take).eqTrans (snd_pair _ _)) (.eqRefl z)).eqTrans (mul_value _ _ z)
  have hg := (evaluate_congr (gauss_take d j hj dvd) (.eqRefl (power z r))).eqTrans (mul_value _ _ _)
  have hj' := le_congr (.eqRefl _) hj.eqSymm (Common.one_le_succ _)
  exact (qadd_congr (qmul_congr ha (.eqRefl _)) (qmul_congr hb hg)).eqTrans
    (bezout_product prev (partner_law d r j z hr hj' hlt))

theorem advance (d r z j : PTm n) (ih : Γ ⊢[PRAAx] law d r z j) :
    Γ ⊢[PRAAx] law d r z (succ j) := by
  unfold law
  ipra_enter [hr,hlt] with [ih]
  have prev := (ih.impE hr).impE (le_trans (le_succ_self _) hlt)
  ipra_cases zero_or_succ j as [h0,hj] with [hr,hlt,prev]
  · exact unchanged d r z j ((next d r j).eqTrans (RationalArithmetic.select_zero _ _ _
      ((Common.congrSg h0).eqTrans Signum.sg_zero))) (gauss_skip d j h0) prev
  · ipra_cases zero_or_succ (rem d j) as [hd,hn] with [hr,hlt,prev,hj]
    · exact include_factor d r z j hr hj hlt hd prev
    · have bit := (Common.congrSg hj).eqTrans (Signum.sg_succ _)
      have keep := (next d r j).eqTrans ((RationalArithmetic.select_one _ _ _ bit).eqTrans
        (RationalArithmetic.select_one _ _ _ ((Common.congrSg hn).eqTrans (Signum.sg_succ _))))
      exact unchanged d r z j keep (gauss_keep d j hj hn) prev

theorem inductive_law (d r z j : PTm n) : Γ ⊢[PRAAx] law d r z j := by
  ipra_induct j (⟨le_QF _ _,le_QF _ _,trivial⟩) using [subst_law]
  · exact base d r z
  · ipra_step [ih]
    exact advance _ _ _ _ ih

theorem bezout (d r z : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] relation d r z d :=
  ((inductive_law d r z d).impE hr).impE (le_refl _)

#print axioms base
#print axioms unchanged
#print axioms include_factor
#print axioms advance
#print axioms inductive_law
#print axioms bezout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
