import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelIndices

/-! # Installing the polynomial seeds by column and first digit

Each input record contains a column label and a list of matrix
sequences. The output at a path pairs the corresponding matrix
sequence with its initial column of constant polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 55000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate renaming entry → item, subst_entry → subst_item
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.Table (table table_length subst_table)
open RationalConstantEvaluation (constantColumn subst_constantColumn evaluated subst_evaluated)
open TerminalLiftResidual (close subst_close)
open TerminalLiftTuple (digit subst_digit)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Family) (Y r L g f R : PTm 2)

private def seedBody : PTm 3 :=
  let B := item (fstT (var 2)) (var 0)
  let c := fstT (sndT (var 2))
  let b := fstT (sndT (sndT (var 2)))
  let m := sndT (sndT (sndT (var 2)))
  let l := digit R c (var 1) zero
  pairT (item (sndT B) (var 1)) (constantColumn (sourceBlock Y r L g f b (fstT B) l c) b m)

def seeded (B P v b m : PTm n) :=
  table (seedBody Y r L g f R) (length B) P (pairT B (pairT v (pairT b m)))

ipra_subst seeded [subst_table,subst_length,subst_pairT]

variable (B P v b m k p : PTm n)

theorem seeded_length :
    Γ ⊢[PRAAx] length (seeded Y r L g f R B P v b m) ≐ length B := table_length _ _ _ _

theorem seeded_at (hk : Γ ⊢[PRAAx] lt k (length B)) (hp : Γ ⊢[PRAAx] lt p P) :
    let j := fstT (item B k)
    let l := digit R v p zero
    Γ ⊢[PRAAx] item (item (seeded Y r L g f R B P v b m) k) p ≐
      pairT (item (sndT (item B k)) p) (constantColumn (sourceBlock Y r L g f b j l v) b m) := by
  intro j l
  ipra_table hk hp [seedBody,subst_constantColumn,subst_sourceBlock,subst_digit,subst_item]

theorem seeded_source (d : Data n) (A T t a W J D y i j h U z q : PTm n)
    (dim : Γ ⊢[PRAAx] s.program.width (observationInput t a W J D y i j h U (info d A T v)) zero ≐ b)
    (hm : Γ ⊢[PRAAx] le one m) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] lt k (length B)) (hp : Γ ⊢[PRAAx] lt p P)
    (hj : Γ ⊢[PRAAx] fstT (item B k) ≐ j) :
    let x := observationInput t a W J D y i j h U (info d A T v)
    let G := (s.classSource Y r L g f).program
    let H := sndT (item (item (seeded Y r L g f R B P v b m) k) p)
    Γ ⊢[PRAAx] close (evaluated H b m z) (inst2 G.source (digit (labelReader R) x p zero) x)
      b zero zero one q := by
  intro x G H
  have read := (label_indices (Γ := Γ) R d A T t a W J D y i j h U v zero p zero).andE₂.andE₁
  have pair := seeded_at Y r L g f R B P v b m k p hk hp
  have e := (congrSnd pair).eqTrans (snd_pair _ _)
  unfold H x
  ipra_rw [e,hj,read] using [subst_close,subst_evaluated,subst_constantColumn,subst_sourceBlock,subst_inst2]
  exact s.initial_close Y r L g f d A T t a W J D y i j h U v (digit R v p zero) b m z q dim hm hq

#print axioms subst_seeded
#print axioms seeded_length
#print axioms seeded_at
#print axioms seeded_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
