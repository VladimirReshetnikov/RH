import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.CutBelow

/-! Compute a finite series quotient by the parameter with any common initial zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientData (Q p D I R S V A B : PTm n) :=
  pairT (pairT (pairT Q p) (pairT D I)) (pairT (pairT R S) (pairT V (pairT A B)))
ipra_subst quotientData

def parameterBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  parameterQuotient (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT d)
    (entry (fstT (sndT d)) (var 0)) (entry (sndT (sndT d)) (var 0))

def parameterJet (Q p D I R S V N A B : PTm n) :=
  sequence parameterBody N (quotientData Q p D I R S V A B)
ipra_subst parameterJet [subst_sequence,subst_quotientData]

theorem parameter_jet_at (Q p D I R S V N A B j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (parameterJet Q p D I R S V N A B) j ≐
      parameterQuotient Q p D I R S V (entry A j) (entry B j) := by
  refine (sequence_decode parameterBody hj).eqTrans ?_
  ipra_eval [parameterBody,quotientData,subst_parameterQuotient,subst_entry]

theorem kernel_jet (Q p D I R S U V N A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (inv : Γ ⊢[PRAAx] monicMul Q D R S U V ≐ unit (monicPacket Q D R S))
    (same : Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B) :
    let X := generatorPower Q D R S I
    let E := parameterJet Q p D I R S V N A B
    Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ jetAdd Q D N B (jetAct Q D R S N X E) := by
  intro X E
  unfold E X
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hj] with [hQ,hp,hd,hD,hi,hR,root,inv,same] using
    [subst_jetAddData,subst_jetZero,subst_jetAct,subst_parameterJet,subst_generatorPower,
     subst_projectJet,subst_monicMul,subst_scalarVector,subst_unit,subst_monicPacket,dvd]
  ipra_scope j sh Δ shifting [p,I,N,A,B]
  have eq := (project_jet_at p' I' N' A' j hj).eqSymm.eqTrans
    ((entry_congr same (.eqRefl j)).eqTrans (project_jet_at p' I' N' B' j hj))
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hj) (.eqRefl _)).eqTrans ((one_vec _ _ _).eqSymm.eqTrans ?_)
  refine (kernel_lift _ _ _ _ _ _ _ _ _ _ hQ hp hd hD hi hR root inv eq).eqTrans ?_
  refine sum_congr _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (parameter_jet_at _ _ _ _ _ _ _ _ _ _ _ hj).eqSymm

def residualJet (Q p D I R S V N A B a : PTm n) :=
  cutBelow Q D N (parameterJet Q p D I R S V N A B) a
ipra_subst residualJet [subst_cutBelow,subst_parameterJet]

theorem residual_jet (Q p D I R S U V N A B a : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (inv : Γ ⊢[PRAAx] monicMul Q D R S U V ≐ unit (monicPacket Q D R S))
    (same : Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B)
    (norm : Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish Q D N A a) (hB : Γ ⊢[PRAAx] jetVanish Q D N B a) :
    let X := generatorPower Q D R S I
    let E := residualJet Q p D I R S V N A B a
    Γ ⊢[PRAAx] jetVanish Q D N E a ⋏ (A ≐ jetAdd Q D N B (jetAct Q D R S N X E)) := by
  have eq := kernel_jet _ _ _ _ _ _ _ _ _ _ _ hQ hp hd hD hi hR root inv same
  exact .andI (cut_below_vanish _ _ _ _ _) (cut_below_equation _ _ _ _ _ _ _ _ _ _ hA hB (norm.eqSymm.eqTrans eq))

#print axioms parameter_jet_at
#print axioms kernel_jet
#print axioms residual_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
