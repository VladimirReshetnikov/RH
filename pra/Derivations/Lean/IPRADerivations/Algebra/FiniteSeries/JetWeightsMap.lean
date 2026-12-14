import IPRADerivations.Algebra.FiniteSeries.JetWeights
import IPRADerivations.Algebra.FiniteSeries.ScalarMap
import IPRADerivations.Algebra.FiniteSeries.CongruenceMap
import IPRADerivations.Algebra.FiniteSeries.ActionInverse

/-! # Transport row weights under a change of coefficients

A map that commutes with all natural scalars works on every table.
For a coefficient homomorphism it suffices to check scaling by one
on the source and target tables. Multiplication by the unit fixing
the source already gives both checks. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_weights (f w : PTm 2) (Q D q J x N t A : PTm n)
    (scal : Γ ⊢[PRAAx] homNatScale f Q D q J x) :
    Γ ⊢[PRAAx] jetMap f N x (jetWeights w Q D N t A) ≐ jetWeights w q J N t (jetMap f N x A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [scal] using [subst_homNatScale,subst_jetMap,subst_jetWeights]
  refine (jet_map_at f _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_weights_at w _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 f (jet_weights_at w _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale f _ _ _ _ _ _ _ _ (hom_nat_scale_at f _ _ _ _ _ _ scal)).eqTrans
    (scalar_right_congr _ _ _ (jet_map_at f _ _ _ _ hi).eqSymm)

private theorem scale_one_at {q F N A i : PTm n}
    (h : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffScale q F one (entry A i) ≐ entry A i :=
  (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr h (.eqRefl i))

private theorem scale_one_of_act {q F R S N u A : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (fixed : Γ ⊢[PRAAx] jetAct q F R S N u A ≐ A) :
    Γ ⊢[PRAAx] jetScale q F N one A ≐ A :=
  (jet_scale_congr _ _ _ (.eqRefl _) fixed.eqSymm).eqTrans ((jet_one_act _ _ _ _ _ _ _ hq).eqTrans fixed)

variable [ModularCoefficients]

theorem jet_map_weights_of_one (f w : PTm 2) (Q D R S q J r s x N t A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x)
    (src : Γ ⊢[PRAAx] jetScale Q D N one A ≐ A)
    (dst : Γ ⊢[PRAAx] jetScale q J N one (jetMap f N x A) ≐ jetMap f N x A) :
    Γ ⊢[PRAAx] jetMap f N x (jetWeights w Q D N t A) ≐ jetWeights w q J N t (jetMap f N x A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hQ,hq,hom,src,dst] using [subst_coeffHom,subst_jetMap,subst_jetWeights,subst_jetScale]
  ipra_scope i sh Δ shifting [N,x,A]
  have mapped := jet_map_at f N' x' A' i hi
  refine (jet_map_at f _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_weights_at w _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 f (jet_weights_at w _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scale_of_one f _ _ _ _ _ _ _ _ _ _ _ hQ hq hom ?_).eqTrans (scalar_right_congr _ _ _ mapped.eqSymm)
  refine (congrInst2 f (scale_one_at src hi) (.eqRefl _)).eqTrans ?_
  exact mapped.eqSymm.eqTrans ((scale_one_at dst hi).eqSymm.eqTrans (scalar_right_congr _ _ _ mapped))

theorem jet_map_weights_of_fixed (f w : PTm 2) (Q D R S q J r s x N t A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x)
    (fixed : Γ ⊢[PRAAx] jetAct Q D R S N (coeffUnit Q D R S) A ≐ A) :
    Γ ⊢[PRAAx] jetMap f N x (jetWeights w Q D N t A) ≐ jetWeights w q J N t (jetMap f N x A) :=
  jet_map_weights_of_one f w _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom
    (scale_one_of_act hQ fixed) (scale_one_of_act hq (jet_map_action_fixed _ _ _ _ _ _ _ _ _ _ _ _ hom fixed))

#print axioms jet_map_weights
#print axioms jet_map_weights_of_one
#print axioms jet_map_weights_of_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
