import IPRADerivations.Algebra.FiniteSeries.MonicParameter
import IPRADerivations.Algebra.FiniteSeries.MonicKernelLift
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates
import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws

/-! # Divide a jet difference by a power of the monic generator

The first I coordinates must agree modulo p. Zeroing an initial
segment of the quotient preserves an equation when both sides
already vanish there. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (one_vec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quotientData (Q p D I R S V A B : PTm n) :=
  pairT (pairT (pairT Q p) (pairT D I)) (pairT (pairT R S) (pairT V (pairT A B)))
omit [Coefficients] in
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
omit [Coefficients] in
ipra_subst parameterJet [subst_sequence,subst_quotientData]

theorem parameter_jet_at (Q p D I R S V N A B j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (parameterJet Q p D I R S V N A B) j ≐
      parameterQuotient Q p D I R S V (entry A j) (entry B j) := by
  refine (sequence_decode parameterBody hj).eqTrans ?_
  ipra_eval [parameterBody,quotientData,subst_parameterQuotient,subst_entry]

theorem kernel_jet [MonicCoefficients] [CoordinateCoefficients] (Q p D I R S U V N A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ coeffScale Q D p U)
    (inv : Γ ⊢[PRAAx] coeffMul Q D R S U V ≐ coeffUnit Q D R S)
    (same : Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B) :
    let X := generatorPower Q D R S I
    let E := parameterJet Q p D I R S V N A B
    Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ jetAdd Q D N B (jetAct Q D R S N X E) := by
  intro X E
  unfold E X
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [hQ,hp,hd,hD,hi,hR,root,inv,same] using
    [subst_jetAdd,subst_jetZero,subst_jetAct,subst_parameterJet,subst_generatorPower,
     subst_projectJet,subst_coeffMul,subst_coeffScale,subst_coeffUnit,dvd]
  ipra_scope j sh Δ shifting [p,I,N,A,B]
  have eq := (project_jet_at p' I' N' A' j hj).eqSymm.eqTrans
    ((entry_congr same (.eqRefl j)).eqTrans (project_jet_at p' I' N' B' j hj))
  refine (jet_add_at _ _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hj).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hj) (.eqRefl _)).eqTrans ?_
  have sameRow : Δ ⊢[PRAAx] coeffScale p' I' one (entry A' j) ≐ coeffScale p' I' one (entry B' j) := by
    simp only [coordinate_scale]
    exact eq
  refine Prf.eqTrans ?_ ((kernel_lift _ _ _ _ _ _ _ _ _ _ hQ hp hd hD hi hR root inv sameRow).eqTrans ?_)
  · simp only [coordinate_zero,coordinate_add,coordinate_scale]
    exact (one_vec _ _ _).eqSymm
  refine sum_congr _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (parameter_jet_at _ _ _ _ _ _ _ _ _ _ _ hj).eqSymm

def residualJet (Q p D I R S V N A B a : PTm n) :=
  cutBelow Q D N (parameterJet Q p D I R S V N A B) a
omit [Coefficients] in
ipra_subst residualJet [subst_cutBelow,subst_parameterJet]

theorem residual_jet [MonicCoefficients] [CoordinateCoefficients] (Q p D I R S U V N A B a : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ coeffScale Q D p U)
    (inv : Γ ⊢[PRAAx] coeffMul Q D R S U V ≐ coeffUnit Q D R S)
    (same : Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B)
    (norm : Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish Q D N A a) (hB : Γ ⊢[PRAAx] jetVanish Q D N B a) :
    let X := generatorPower Q D R S I
    let E := residualJet Q p D I R S V N A B a
    Γ ⊢[PRAAx] jetVanish Q D N E a ⋏ (A ≐ jetAdd Q D N B (jetAct Q D R S N X E)) := by
  have eq := kernel_jet _ _ _ _ _ _ _ _ _ _ _ hQ hp hd hD hi hR root inv same
  exact .andI (cut_below_vanish _ _ _ _ _) (cut_below_equation _ _ _ _ _ _ _ _ _ _ hA hB (norm.eqSymm.eqTrans eq))

theorem packet_residual [MonicCoefficients] [CoordinateCoefficients] (Q p D I R S U V N A B a : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (same : Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B)
    (norm : Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish Q D N A a) (hB : Γ ⊢[PRAAx] jetVanish Q D N B a) :
    let E := residualJet Q p D I R S V N A B a
    Γ ⊢[PRAAx] jetVanish Q D N E a ⋏
      (A ≐ jetAdd Q D N B (jetAct Q D R S N (generatorPower Q D R S I) E)) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hQ,hd,_,hD,big,hR,_,root,inv⟩
  exact residual_jet _ _ _ _ _ _ _ _ _ _ _ _ hQ (le_trans Common.one_le_two hp)
    hd big hD hR root inv same norm hA hB

#print axioms packet_residual
#print axioms parameter_jet_at
#print axioms kernel_jet
#print axioms residual_jet

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
