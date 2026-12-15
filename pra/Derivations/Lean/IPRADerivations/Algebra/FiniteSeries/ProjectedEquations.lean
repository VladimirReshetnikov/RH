import IPRADerivations.Algebra.FiniteSeries.ProjectedKernel
import IPRADerivations.Algebra.FiniteSeries.JetMapDouble
import IPRADerivations.Algebra.FiniteSeries.ParameterFirstPower

/-! # Project equations modulo a coefficient in the kernel

The coefficient map can have an arbitrary target relation. The
exponent of the power term and the exceptional row of the doubled
equation are independent of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_normalized (p I N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let B := projectJet p I N A
    Γ ⊢[PRAAx] jetAdd p I N (jetZero p I N) B ≐ B := by
  intro B
  unfold B
  apply sequence_congr_bounded jetAddBody (jetMapBody projectBody)
  ipra_enter [hj] with [hp] using [subst_jetAddData,subst_jetZero,subst_projectJet]
  ipra_scope j sh Δ shifting [p,I,N,A]
  have read := project_jet_at p' I' N' A' j hj
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (sequence_decode _ hj))
  exact (sum_congr _ _ (jet_zero_at _ _ _ _ hj) read).eqTrans
    ((zero_add_projected _ _ _ hp).eqTrans read.eqSymm)

variable {p Q D I R S r s z : PTm n}
  (hp : Γ ⊢[PRAAx] le one p)
  (hom : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I r s (pairT p I))
  (kill : Γ ⊢[PRAAx] inst2 projectBody z (pairT p I) ≐ coeffZero p I)

include hp hom kill in
theorem projected_parameter (N Y m W : PTm n)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd Q D N
      (jetAdd Q D N (indeterminateJet Q D R S N) (jetPower Q D R S N Y m))
      (jetAct Q D R S N z W)) :
    let y := projectJet p I N Y
    Γ ⊢[PRAAx] y ≐ jetAdd p I N (indeterminateJet p I r s N) (jetPower p I r s N y m) := by
  refine (projected_kernel_jet _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom kill eq).eqTrans ?_
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ _ hom)
    (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom)

include hom kill in
theorem projected_parameter_row (N Y m W : PTm n)
    (prime : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one I)
    (hr : Γ ⊢[PRAAx] lt r (pw p I)) (hm : Γ ⊢[PRAAx] le two m)
    (live : Γ ⊢[PRAAx] lt m N) (low : Γ ⊢[PRAAx] jetVanish Q D N Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd Q D N
      (jetAdd Q D N (indeterminateJet Q D R S N) (jetPower Q D R S N Y m))
      (jetAct Q D R S N z W)) :
    Γ ⊢[PRAAx] scalarVector p I one (entry Y m) ≐ coeffUnit p I r s := by
  have proj := projected_parameter (le_trans Common.one_le_two prime) hom kill N Y m W eq
  have vanish := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low
  exact (project_jet_at _ _ _ _ _ live).eqSymm.eqTrans
    (parameter_first_power _ _ _ _ _ _ _ prime hi hr hm live vanish proj).andE₂

include hp hom kill in
theorem projected_scaled_power (N Y L A W m : PTm n)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd Q D N (jetAct Q D R S N L (jetPower Q D R S N Y m))
      (jetAct Q D R S N z W)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ jetAct p I r s N (scalarVector p I one L)
      (jetPower p I r s N (projectJet p I N Y) m) := by
  refine (projected_kernel_jet _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom kill eq).eqTrans ?_
  exact (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_act_congr _ _ _ _ _ (project_body _ _ _) (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom))

include hp hom kill in
theorem projected_double_square (N Y L A W b : PTm n)
    (eq : Γ ⊢[PRAAx] doubleAt Q D N A
      (jetAdd Q D N (jetAct Q D R S N L (jetMul Q D R S N Y Y))
        (jetAct Q D R S N z W)) b) :
    let y := projectJet p I N Y
    Γ ⊢[PRAAx] doubleAt p I N (projectJet p I N A)
      (jetAct p I r s N (scalarVector p I one L) (jetMul p I r s N y y)) b := by
  intro y
  let B := jetAct Q D R S N L (jetMul Q D R S N Y Y)
  let C := jetAct Q D R S N z W
  have proj := projected_kernel_jet Q D R S p I r s z N (jetAdd Q D N B C) B W
    hp hom kill (.eqRefl _)
  have same := proj.eqTrans ((jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_act_congr _ _ _ _ _ (project_body _ _ _) (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hom)))
  have mapped := jet_map_double_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom eq
  ipra_rw [same.eqSymm] using [subst_doubleAt]
  exact mapped

#print axioms project_normalized
#print axioms projected_parameter
#print axioms projected_parameter_row
#print axioms projected_scaled_power
#print axioms projected_double_square

end LeanProofs.IPRA.Algebra.FiniteSeries
