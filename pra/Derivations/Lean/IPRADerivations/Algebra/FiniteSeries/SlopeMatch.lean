import IPRADerivations.Algebra.FiniteSeries.EulerSeeds
import IPRADerivations.Algebra.FiniteSeries.EulerMap
import IPRADerivations.Algebra.FiniteSeries.JetMapSupport

/-! # Separate the integral twist from the two derivative equations

The latter can be checked in the original algebra even when the
twist uses an extension. Only the scalar-compatible forward map
is needed to transport the equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistRelation (p k F R S d L e z g W Y : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let m := pred (pw p e)
  let t := twistExponent p k d g
  primitiveResidue p k F R S z m ⋏
    jetSupport wordMask (pairT d L) q F N W ⋏
    (Y ≐ jetMul q F R S N (wordTwist q F R S d L z t Y) (wordDilation q F d L p W))
omit [Coefficients] in
ipra_subst twistRelation [pw,subst_wordLength,subst_twistExponent,subst_primitiveResidue,
  subst_jetSupport,subst_jetMul,subst_wordTwist,subst_wordDilation]

def projectedSlopes (q F R S d L m a Y H U : PTm n) :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q F N U ⋏
    (jetMul q F R S N U (jetUnit q F R S N) ≐ U) ⋏
    logEuler q F R S d L Y U ⋏
    logEuler q F R S d L H (jetScale q F N (pred q) (degreeClass q F d L m a U))
omit [Coefficients] in
ipra_subst projectedSlopes [subst_wordLength,subst_jetSupport,subst_jetMul,subst_jetUnit,
  subst_logEuler,subst_jetScale,subst_degreeClass]

theorem euler_match_of_slopes (p k F R S d L e z g W Y H U : PTm n)
    (rel : Γ ⊢[PRAAx] twistRelation p k F R S d L e z g W Y)
    (data : Γ ⊢[PRAAx] projectedSlopes (pw p k) F R S d L (pred (pw p e)) (succ p) Y H U) :
    Γ ⊢[PRAAx] eulerMatch p k F R S d L e z g W Y H U :=
  .andI rel.andE₁ (.andI rel.andE₂.andE₁ (.andI rel.andE₂.andE₂ data))

theorem projected_slopes_map (f : PTm 2) (q F R S J r t x d L m a Y H U : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r t x)
    (scal : Γ ⊢[PRAAx] homNatScale f q F q J x)
    (data : Γ ⊢[PRAAx] projectedSlopes q F R S d L m a Y H U) :
    let N := wordLength d L
    Γ ⊢[PRAAx] projectedSlopes q J r t d L m a (jetMap f N x Y) (jetMap f N x H)
      (jetMap f N x U) := by
  refine .andI (jet_map_support f wordMask _ _ _ _ _ _ _ _ _ _ _ _ hom data.andE₁) ?_
  refine .andI (jet_map_fixed f _ _ _ _ _ _ _ _ _ _ _ hom data.andE₂.andE₁) ?_
  refine .andI (jet_map_log_euler f _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal data.andE₂.andE₂.andE₁) ?_
  have inv := jet_map_log_euler f _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal data.andE₂.andE₂.andE₂
  have neg := jet_map_scale f q F q J x (wordLength d L) (pred q) (degreeClass q F d L m a U)
    (hom_nat_scale_at _ _ _ _ _ _ _ scal)
  have proj := jet_map_degree_class f q F q J x d L m a U scal
  exact inv.eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (neg.eqTrans (jet_scale_congr _ _ _ (.eqRefl _) proj)))

#print axioms euler_match_of_slopes
#print axioms projected_slopes_map

end LeanProofs.IPRA.Algebra.FiniteSeries
