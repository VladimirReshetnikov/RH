import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Family
import IPRADerivations.Foundations.SequenceHistory

/-!
# Primitive recursion selecting one common root per coordinate

The history contains a dummy entry followed by the selected
(level, column) pairs in order of substitution. The root at step
t can be read from any longer history.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceHistory (history subst_history history_prefix history_next)
open CyclotomicPowers (height subst_height select subst_select pick)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q t : PTm n}

def program (p U m H D s d N K M L C B : PTm n) :=
  pairT (pairT (pairT (pairT p U) (pairT m H)) (pairT (pairT D s) (pairT d N)))
    (pairT (pairT K M) (pairT L (pairT C B)))
ipra_subst program

private def record (p U m H D s d N K M L C B R t : PTm n) :=
  let z := args p U m H D s d N R t
  let h := height slices p U m H N z K M L C B
  pairT h (select slices costs exponents p U m H h N z K M)
ipra_subst record [subst_height,subst_select,subst_args]

private def step : PTm 3 :=
  let a := fstT (fstT (var (n := 3) 2))
  let b := sndT (fstT (var (n := 3) 2))
  let c := sndT (var (n := 3) 2)
  record (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b))
    (fstT (fstT c)) (sndT (fstT c)) (fstT (sndT c)) (fstT (sndT (sndT c)))
    (sndT (sndT (sndT c))) (var 1) (var 0)

def table (v t : PTm n) := history zero step t v
ipra_subst table [subst_history]

theorem table_extends (v : PTm n) (b : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] extendsThrough (table v t) (table v q) t := by
  unfold extendsThrough
  ipra_enter [hi] with [b] using [subst_entry,subst_table]
  exact history_prefix _ _ _ _ _ _ b hi

private theorem record_at (p U m H D s d N K M L C B R t : PTm n) :
    Γ ⊢[PRAAx] inst3 step t R (program p U m H D s d N K M L C B) ≐
      record p U m H D s d N K M L C B R t := by
  ipra_eval [inst3,step,program,subst_record]

theorem chosen_at (p U m H D s d N K M L C B : PTm n) (b : Γ ⊢[PRAAx] lt t q) :
    let v := program p U m H D s d N K M L C B
    Γ ⊢[PRAAx] chosen p U m H (table v q) t ≐
      pick slices costs exponents p U m H N (args p U m H D s d N (table v t) t) K M L C B := by
  let v := program p U m H D s d N K M L C B
  have e := (history_next zero step q v t b).eqTrans (record_at p U m H D s d N K M L C B _ _)
  dsimp only [chosen,table]
  ipra_rw [e] using [CyclotomicAverage.subst_root]
  dsimp only [record]
  ipra_rw [fst_pair,snd_pair] using [CyclotomicAverage.subst_root]

#print axioms table_extends
#print axioms chosen_at

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
