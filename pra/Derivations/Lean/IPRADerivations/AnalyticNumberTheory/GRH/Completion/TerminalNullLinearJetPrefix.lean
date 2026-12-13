import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetConvolution

/-! Multiply the divided powers of the individual sparse linear forms.
Each slot contributes its own factorial denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Products (fact)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length)
open GaussianRationalPolynomialProduct (product subst_product product_length)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalMonicReduction (subst_singleton singleton_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dividedPower (M m b H A i : PTm n) :=
  scaled (linearPower M m b H A i) (reciprocalWeight (fact (entry A i)))
ipra_subst dividedPower [subst_scaled,subst_linearPower,subst_reciprocalWeight,fact,subst_entry]

def dividedAppend (M m b H A i P : PTm n) :=
  product P (dividedPower M m b H A i) (totalDegree A i * H) (entry A i * H)
ipra_subst dividedAppend [subst_product,subst_dividedPower,subst_entry,totalDegree]

def dividedStep : PTm 3 :=
  let t := fstT (var 2)
  let u := sndT (var 2)
  let v := fstT u
  dividedAppend (fstT t) (sndT t) (fstT v) (sndT v) (sndT u) (var 0) (var 1)

def dividedSeed : PTm n :=
  scaled (GaussianRationalMonicReduction.singleton qone) (reciprocalWeight one)
ipra_subst dividedSeed [subst_scaled,subst_singleton,subst_qone,subst_reciprocalWeight,one]

def dividedPrefix (M m b H A i : PTm n) :=
  ap2 (rec2 dividedSeed dividedStep) i (linearPrefixData M m b H A)
ipra_subst dividedPrefix

theorem divided_prefix_zero (M m b H A : PTm n) :
    Γ ⊢[PRAAx] dividedPrefix M m b H A zero ≐ dividedSeed := by
  simpa only [dividedPrefix,subst_dividedSeed] using rec2_zero (Γ := Γ)
    dividedSeed dividedStep (linearPrefixData M m b H A)

theorem divided_prefix_step (M m b H A i : PTm n) :
    Γ ⊢[PRAAx] dividedPrefix M m b H A (succ i) ≐
      dividedAppend M m b H A i (dividedPrefix M m b H A i) := by
  refine (rec2_succ dividedSeed dividedStep i (linearPrefixData M m b H A)).eqTrans ?_
  ipra_eval [dividedStep,linearPrefixData,dividedPrefix,subst_dividedAppend]

theorem divided_prefix_length (M m b H A i : PTm n) :
    Γ ⊢[PRAAx] length (dividedPrefix M m b H A i) ≐ succ (totalDegree A i * H) := by
  ipra_induct_upto i using [subst_length,subst_dividedPrefix,totalDegree]
  · refine (congrFst (divided_prefix_zero _ _ _ _ _)).eqTrans ((scaled_length _ _).eqTrans
      ((singleton_length _).eqTrans ?_))
    exact (congrSucc ((congrMul (degree_zero _) (.eqRefl _)).eqTrans (zero_mul _))).eqSymm
  · ipra_step [_ih,_hi] using [subst_length,subst_dividedPrefix,totalDegree]
    refine (congrFst (divided_prefix_step _ _ _ _ _ _)).eqTrans ((product_length _ _ _ _).eqTrans ?_)
    exact congrSucc ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul (degree_succ _ _).eqSymm (.eqRefl _)))

#print axioms divided_prefix_zero
#print axioms divided_prefix_step
#print axioms divided_prefix_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
