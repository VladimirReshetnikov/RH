import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairNormal

/-! Individual coefficient checks and individual lower bounds in a
maximal family suffice to supply the split presentation. Index
the separation comparisons by the larger index first, so both
quantifiers are bounded. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianNameReciprocal (lower subst_lower)
open GaussianRationalMetric (qsub qnormSq squaredTolerance subst_qsub)
open GaussianRationalSeparatedDeflation (separation separationFrom)
open RationalArgmin (left)
open TerminalContext (Uses Consistent close and_mem all_of_instances)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Ω : Set (Fm PTm n)}

def apart (A Q i j : PTm n) := lower (qsub (entry A j) (entry A i)) Q

def earlier (A Q j : PTm n) := Fm.all (lt (var 0) (Syn.shift j) ⟶
  apart (Syn.shift A) (Syn.shift Q) (var 0) (Syn.shift j))

def comparisons (A Q : PTm n) := Fm.all (lt (var 0) (length (Syn.shift A)) ⟶
  earlier (Syn.shift A) (Syn.shift Q) (var 0))

ipra_subst apart [subst_lower,subst_qsub,subst_entry]
ipra_subst earlier [subst_apart,Syn.subst_shift,Syn.shift_subst]
ipra_subst comparisons [subst_earlier,Syn.subst_shift,Syn.shift_subst]

theorem from_comparisons (A Q : PTm n) (h : Γ ⊢[PRAAx] comparisons A Q) :
    Γ ⊢[PRAAx] separation A Q := by
  unfold separation separationFrom
  ipra_enter [hj,hij] with [h] using [subst_comparisons]
  ipra_specialize h at (var 0) as u with [hj] using [comparisons,subst_earlier]
  ipra_specialize u at (var 1) as v with [hij] using [earlier,subst_apart]
  exact v

private def earlierSyntax (A Q j : PTm n) : BFm n :=
  let a := squaredTolerance one (Syn.shift Q)
  let b := qnormSq (qsub (entry (Syn.shift A) (Syn.shift j)) (entry (Syn.shift A) (var 0)))
  .all j (.le (left a b) (left b a))

theorem separation_of_pairs (max : Maximal Consistent Ω) (A Q : PTm n)
    (h : ∀ i j : PTm n, lt i j ∈ Ω → lt j (length A) ∈ Ω → apart A Q i j ∈ Ω) :
    separation A Q ∈ Ω := by
  let r := earlierSyntax (Syn.shift A) (Syn.shift Q) (var 0)
  have b : comparisons A Q ∈ Ω := by
    have f : formula (.all (length A) r) ∈ Ω := by
      refine all_of_instances r _ max ?_
      intro j hj
      change (earlier (Syn.shift A) (Syn.shift Q) (var 0)).subst (Syn.inst j) ∈ Ω
      simp only [subst_earlier,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      let a := squaredTolerance one (Syn.shift Q)
      let b := qnormSq (qsub (entry (Syn.shift A) (Syn.shift j)) (entry (Syn.shift A) (var 0)))
      refine all_of_instances (.le (left a b) (left b a)) j max ?_
      intro i hij
      change (apart (Syn.shift A) (Syn.shift Q) (var 0) (Syn.shift j)).subst (Syn.inst i) ∈ Ω
      simpa only [subst_apart,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h i j hij hj
    simp only [formula,r,Syn.shift,Foundations.SequenceComposition.subst_length] at f
    exact f
  exact close max (Γ := [comparisons A Q]) (by simp [Uses,b]) (from_comparisons A Q Prf.hyp0)

theorem endomorphisms_of_entries (max : Maximal Consistent Ω) (F L m : PTm n)
    (h : ∀ j : PTm n, lt j m ∈ Ω → preserves F (entry L j) m ∈ Ω) :
    endomorphisms F L m ∈ Ω := by
  let G := Syn.shift F
  let C := entry (Syn.shift L) (var 0)
  let d := Syn.shift m
  refine all_of_instances (.eq (coeffs (reduce G (composite G C d) d (degree d)) d)
    (GaussianRationalPolynomialBuffers.zeros d)) m max ?_
  intro j hj
  change (preserves (Syn.shift F) (entry (Syn.shift L) (var 0)) (Syn.shift m)).subst (Syn.inst j) ∈ Ω
  simpa only [subst_preserves,subst_entry,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h j hj

theorem split_of_entries (max : Maximal Consistent Ω) (F L m Q i : PTm n)
    (hL : (length L ≐ m) ∈ Ω) (hq : le one Q ∈ Ω)
    (h : ∀ j : PTm n, lt j m ∈ Ω → preserves F (entry L j) m ∈ Ω)
    (sep : ∀ j k : PTm n, lt j k ∈ Ω → lt k m ∈ Ω →
      apart (images F L m (stage F L m Q) i) Q j k ∈ Ω) :
    split F L m Q i ∈ Ω := by
  let A := images F L m (stage F L m Q) i
  refine and_mem max hL (and_mem max (endomorphisms_of_entries max F L m h)
    (and_mem max hq (separation_of_pairs max A Q ?_)))
  intro j k hj hk
  exact sep j k hj (close max (Γ := [lt k (length A)]) (by simp [Uses,hk])
    (lt_congr (.eqRefl _) (sequence_length _ _ _) Prf.hyp0))

#print axioms from_comparisons
#print axioms separation_of_pairs
#print axioms endomorphisms_of_entries
#print axioms split_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
