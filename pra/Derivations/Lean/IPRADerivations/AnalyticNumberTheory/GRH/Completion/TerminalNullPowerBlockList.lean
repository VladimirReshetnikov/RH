import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraEstimate

/-! Block i holds the p^j occurrences of a powered coupling in
the normal form. Select the last occurrence, leaving a prefix of
length p^j - 1. All operations still index the original m blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockMapBody (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let J := fstT (sndT (var 1))
  let X := sndT (sndT (var 1))
  inst2 f (pw p (entry J (var 0))) (entry X (var 0))

def blockMap (f : PTm 2) (p J X m : PTm n) :=
  sequence (blockMapBody f) m (pairT p (pairT J X))
ipra_subst blockMap

def blockLast : PTm 2 := entry (var 1) (pred (var 0))
def blockPrefix : PTm 2 := gradeInput (var 1) (pred (var 0))
def blockProduct : PTm 2 := gradeInput (var 1) (var 0)
def blockGrade : PTm 2 := totalDegree (var 1) (var 0)

theorem block_map_at (f : PTm 2) (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap f p J X m) i ≐ inst2 f (pw p (entry J i)) (entry X i) := by
  refine (sequence_decode (blockMapBody f) hi).eqTrans ?_
  unfold blockMapBody
  rw [inst2]
  simp only [subst_inst2,pw,subst_ap2,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inst2,subst_entry]

theorem block_last_at (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockLast p J X m) i ≐
      entry (entry X i) (pred (pw p (entry J i))) := by
  simpa only [blockLast,inst2,subst_entry,PTm.subst_pred,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero] using block_map_at blockLast p J X m i hi

theorem block_last_lt (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (pred (pw p j)) (pw p j) :=
  le_congr (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) j))
    (.eqRefl _) (le_refl _)

#print axioms block_map_at
#print axioms block_last_at
#print axioms block_last_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
