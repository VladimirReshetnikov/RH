import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward
import IPRADerivations.Algebra.FiniteSeries.JetMapDouble

/-! Reduce the parameter and exponent equations through the parameter ideal, including the exceptional quadratic term. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
    ((zero_scalar _ _ _ _ hp).eqTrans read.eqSymm)

theorem project_parameter (p Q D I R S s U N Y m W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd Q D N
      (jetAdd Q D N (indeterminateJet Q D R S N) (jetPower Q D R S N Y m))
      (jetAct Q D R S N (generatorPower Q D R S I) W)) :
    let y := projectJet p I N Y
    Γ ⊢[PRAAx] y ≐ jetAdd p I N (indeterminateJet p I zero s N) (jetPower p I zero s N y m) := by
  have h := projection_hom p Q D I R S s hp hQ hd hi hD hR low
  refine (project_kernel_jet _ _ _ _ _ _ _ _ _ _ _ hp hQ hd hi hD big hR low root eq).eqTrans ?_
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ _ h)
    (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ h)

theorem project_inert_equation (p Q D I R S s U N Y L A W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd Q D N (jetAct Q D R S N L (jetPower Q D R S N Y (succ p)))
      (jetAct Q D R S N (generatorPower Q D R S I) W)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ jetAct p I zero s N (scalarVector p I one L)
      (jetPower p I zero s N (projectJet p I N Y) (succ p)) := by
  have h := projection_hom p Q D I R S s hp hQ hd hi hD hR low
  refine (project_kernel_jet _ _ _ _ _ _ _ _ _ _ _ hp hQ hd hi hD big hR low root eq).eqTrans ?_
  exact (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (jet_act_congr _ _ _ _ _ (project_body _ _ _) (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ h))

theorem project_ramified_equation (p Q D I R S s U N Y L A W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] doubleAt Q D N A
      (jetAdd Q D N (jetAct Q D R S N L (jetMul Q D R S N Y Y))
        (jetAct Q D R S N (generatorPower Q D R S I) W)) two) :
    let y := projectJet p I N Y
    Γ ⊢[PRAAx] doubleAt p I N (projectJet p I N A)
      (jetAct p I zero s N (scalarVector p I one L) (jetMul p I zero s N y y)) two := by
  intro y
  have h := projection_hom p Q D I R S s hp hQ hd hi hD hR low
  let B := jetAct Q D R S N L (jetMul Q D R S N Y Y)
  let C := jetAct Q D R S N (generatorPower Q D R S I) W
  have proj := project_kernel_jet p Q D I R S U N (jetAdd Q D N B C) B W
    hp hQ hd hi hD big hR low root (.eqRefl _)
  have same := proj.eqTrans ((jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (jet_act_congr _ _ _ _ _ (project_body _ _ _) (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ h)))
  have mapped := jet_map_double_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ h eq
  ipra_rw [same.eqSymm] using [subst_doubleAt]
  exact mapped

#print axioms project_normalized
#print axioms project_parameter
#print axioms project_inert_equation
#print axioms project_ramified_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
