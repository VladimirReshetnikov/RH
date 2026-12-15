import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # The kernel of a projection of finite series

A coefficient killed by projection contributes nothing to a product.
A projected code is already normalized, so its sum with this zero
agrees as an actual coefficient code. Apply this fact at every row. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_kernel_product (f : PTm 2) (Q D R S p I r s x z H : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (kill : Γ ⊢[PRAAx] inst2 f z x ≐ coeffZero p I) :
    Γ ⊢[PRAAx] inst2 f (coeffMul Q D R S z H) x ≐ coeffZero p I :=
  (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    ((mul_pair_congr _ _ _ _ kill (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

variable [CoordinateCoefficients]

theorem zero_add_projected (p I A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffAdd p I (coeffZero p I) (scalarVector p I one A) ≐ scalarVector p I one A := by
  have h := zero_scalar p I one A hp
  rw [coordinate_scale] at h
  exact h

theorem projected_difference (Q D R S p I r s z A B E : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I r s (pairT p I))
    (kill : Γ ⊢[PRAAx] inst2 projectBody z (pairT p I) ≐ coeffZero p I)
    (eq : Γ ⊢[PRAAx] A ≐ coeffAdd Q D B (coeffMul Q D R S z E)) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  refine (project_body _ _ _).eqSymm.eqTrans ((congrInst2 projectBody eq (.eqRefl _)).eqTrans ?_)
  refine (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (sum_congr _ _ (project_body _ _ _) (map_kernel_product _ _ _ _ _ _ _ _ _ _ _ _ hom kill)).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans (zero_add_projected _ _ _ hp)

theorem projected_kernel_jet (Q D R S p I r s z N A B E : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I r s (pairT p I))
    (kill : Γ ⊢[PRAAx] inst2 projectBody z (pairT p I) ≐ coeffZero p I)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd Q D N B (jetAct Q D R S N z E)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B := by
  apply sequence_congr_bounded (jetMapBody projectBody) (jetMapBody projectBody)
  ipra_enter [hj] with [hp,hom,kill,eq] using
    [subst_coeffHom,subst_inst2,subst_coeffZero,subst_jetAdd,subst_jetAct]
  ipra_scope j sh Δ shifting [p,I,N,A,B,E]
  refine (sequence_decode _ hj).eqSymm.eqTrans (Prf.eqTrans ?_ (sequence_decode _ hj))
  refine (project_jet_at p' I' N' A' j hj).eqTrans
    (Prf.eqTrans ?_ (project_jet_at p' I' N' B' j hj).eqSymm)
  refine projected_difference _ _ _ _ _ _ _ _ _ _ _ (entry E' j) hp hom kill ?_
  exact (entry_congr eq (.eqRefl j)).eqTrans ((jet_add_at _ _ _ _ _ _ hj).eqTrans
    (sum_congr _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hj)))

#print axioms map_kernel_product
#print axioms projected_difference
#print axioms projected_kernel_jet

end LeanProofs.IPRA.Algebra.FiniteSeries
