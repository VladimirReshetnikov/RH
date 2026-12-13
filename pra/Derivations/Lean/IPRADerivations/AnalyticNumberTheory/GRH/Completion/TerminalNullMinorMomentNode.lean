import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftNormalize

/-! Each site contributes its interpolation kernel times a power of
one grid coordinate. Keep the two families of parameters separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalReciprocal (power subst_power power_canonical)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorLift (gate subst_gate kernel subst_kernel left subst_left scalarBody scalar_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def node : PTm 3 :=
  power (gridPoint (var 1)) (digit (fstT (var 2)) (sndT (var 2)) (var 0))

theorem node_at (b e s u : PTm n) :
    Γ ⊢[PRAAx] inst3 node s u (pairT b e) ≐ power (gridPoint u) (digit b e s) := by
  ipra_eval [node,subst_power,subst_gridPoint,subst_digit]

def coupled : PTm 3 :=
  qmul (inst3 MinorLift.scalarBody (var 0) (var 1) (fstT (var 2)))
    (inst3 node (var 0) (var 1) (sndT (var 2)))

theorem coupled_at (a z s u : PTm n) :
    Γ ⊢[PRAAx] inst3 coupled s u (pairT a z) ≐
      qmul (inst3 MinorLift.scalarBody s u a) (inst3 node s u z) := by
  have h : inst3 coupled s u (pairT a z) =
      qmul (inst3 MinorLift.scalarBody s u (fstT (pairT a z))) (inst3 node s u (sndT (pairT a z))) := by
    unfold inst3
    simp only [coupled,subst_qmul,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    rfl
  rw [h]
  exact qmul_congr (congrInst3 _ (.eqRefl _) (.eqRefl _) (fst_pair a z))
    (congrInst3 _ (.eqRefl _) (.eqRefl _) (snd_pair a z))

theorem site_term (p J c F w U b e s u : PTm n) :
    Γ ⊢[PRAAx] inst3 coupled s u (pairT (left p J c F w U) (pairT b e)) ≐
      qmul (kernel (siteWeight p J c s) (digit F w s) U u) (power (gridPoint u) (digit b e s)) :=
  (coupled_at _ _ _ _).eqTrans (qmul_congr (scalar_at _ _ _ _ _ _ _ _) (node_at _ _ _ _))

#print axioms node_at
#print axioms coupled_at
#print axioms site_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
