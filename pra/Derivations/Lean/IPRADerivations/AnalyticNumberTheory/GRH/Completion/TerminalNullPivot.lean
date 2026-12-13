import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.Foundations.ApproximateWitness
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.BinderTactics

/-! Choose a live pivot of least current row weight. Penalizing a zero evaluation by more than the sum of all weights keeps the search total even if the entire form vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin subst_argmin argmin_spec argmin_minimal)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def weightBody : PTm 2 := entry (var 1) (var 0)

def weight (W n : PTm k) := ap2 (sumF weightBody) n W
ipra_subst weight

theorem weight_at (W i : PTm k) : inst2 weightBody i W = entry W i := by
  simp only [weightBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem entry_le_weight (W n i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] le (entry W i) (weight W n) := by
  simpa only [weight,weight_at] using term_le_sum weightBody (x := W) hi

def score (p D W Z n i : PTm k) :=
  entry W i + eqb (packResidueVector p D (entry Z i)) zero * succ (weight W n)
ipra_subst score [subst_packResidueVector]

private def inputs (p D W Z n : PTm k) := pairT p (pairT D (pairT W (pairT Z n)))
private def scoreBody : PTm 2 :=
  let x := var 1
  score (fstT x) (fstT (sndT x)) (fstT (sndT (sndT x))) (fstT (sndT (sndT (sndT x))))
    (sndT (sndT (sndT (sndT x)))) (var 0)

def pivot (p D W Z n : PTm k) := argmin scoreBody (pred n) (inputs p D W Z n)
ipra_subst pivot [inputs]

private theorem read_score (p D W Z n i : PTm k) :
    Γ ⊢[PRAAx] inst2 scoreBody i (inputs p D W Z n) ≐ score p D W Z n i := by
  ipra_eval [scoreBody,inputs]

theorem pivot_lt (p D W Z n : PTm k) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] lt (pivot p D W Z n) n :=
  lt_of_le_of_lt (argmin_spec _ _ _).andE₁ (Common.pred_lt (Common.pos_of_one_le hn))

theorem cheapest (p D W Z n i : PTm k) (hn : Γ ⊢[PRAAx] le one n) (hi : Γ ⊢[PRAAx] lt i n)
    (nz : Γ ⊢[PRAAx] neg (packResidueVector p D (entry Z i) ≐ zero)) :
    let r := pivot p D W Z n
    Γ ⊢[PRAAx] neg (packResidueVector p D (entry Z r) ≐ zero) ⋏ le (entry W r) (entry W i) := by
  intro r
  have live : Γ ⊢[PRAAx] score p D W Z n i ≐ entry W i := by
    unfold score
    ipra_rw [eqb_of_ne nz,zero_mul,add_zero]
  have bound := Common.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le hn) hi)
  have low := le_congr (read_score p D W Z n r) ((read_score p D W Z n i).eqTrans live)
    (argmin_minimal scoreBody bound)
  refine .andI (.impI ?_) (le_trans (le_add_right _ _) low)
  have over := le_trans low (entry_le_weight W n i hi)
  unfold score at over
  have bad := over.wk (ψ := packResidueVector p D (entry Z r) ≐ zero)
  ipra_rw [eqb_of_eq Prf.hyp0,one_mul] at bad
  exact lt_irrefl _ _ (le_trans (le_add_left _ _) bad)

#print axioms weight_at
#print axioms entry_le_weight
#print axioms pivot_lt
#print axioms cheapest

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
